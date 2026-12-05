module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2312_07312.PolarChart
public import Papers.arxiv_2312_07312.VacuumVanishing
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Vacuum Cosmological Solutions with Parallel Ricci Tensor (`sec:parallel-R`)

Formalization of the non-FRW vacuum parallel-Ricci equations and solutions in Section 3.1.2
(`sec:parallel-R`, `aff_inflation.tex:344-381`) of *Inflationary scenarios in an effective
polynomial affine model of gravity* (`arXiv:2312.07312v1`) under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

private lemma deriv_mul_exp (c k : ℝ) :
    deriv (fun s ↦ c * Real.exp (k * s)) = fun s ↦ c * k * Real.exp (k * s) := funext fun s ↦
  HasDerivAt.deriv (by
    simpa only [Function.comp_def, mul_assoc, mul_left_comm, mul_comm, mul_one] using
      (((Real.hasDerivAt_exp (k * s)).comp s ((hasDerivAt_id' s).const_mul k)).const_mul c))

private lemma hasDerivAt_tan {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  convert (Real.hasDerivAt_sin x).fun_div (Real.hasDerivAt_cos x) hcos using 1
  · ext y; exact Real.tan_eq_sin_div_cos y
  · have hsc := Real.cos_sq_add_sin_sq x; field_simp [hcos]; linarith

private lemma hasDerivAt_inv_sub (t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    HasDerivAt (fun s ↦ 1 / (s - t₀)) (-(1 / (t - t₀) ^ 2)) t := by
  convert (hasDerivAt_const t (1 : ℝ)).fun_div
    ((hasDerivAt_id' t).sub_const t₀) (sub_ne_zero.mpr ht) using 1; ring

private lemma hasDerivAt_rat_sol (κ g₀ t₀ c : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    HasDerivAt (fun s ↦ -(g₀ + c * s * κ * (s - 2 * t₀)) / (s - t₀))
      ((g₀ - c * κ * t₀ ^ 2) / (t - t₀) ^ 2 - c * κ) t := by
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  have hnum : HasDerivAt (fun s ↦ -(g₀ + c * s * κ * (s - 2 * t₀)))
      (-(c * κ * (2 * t - 2 * t₀))) t := by
    convert ((((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).sub_const (2 * t₀))).const_mul
      (c * κ)).const_add g₀).fun_neg using 1
    · ext s; ring
    · ring
  convert hnum.fun_div ((hasDerivAt_id' t).sub_const t₀) hsub using 1; field_simp [hsub]; ring

section ParallelRicci

/-- Vacuum field equations for a parallel Ricci tensor (`aff_inflation.tex:349-351`):
Eqs. (15)–(17). -/
def parallelRicciODEs (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv h) t + 2 * h t * deriv h t = 0 ∧
    2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t = 0 ∧
    2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t - deriv (deriv g) t = 0

theorem parallelRicciODEs_def :
    parallelRicciODEs = fun κ g h t ↦
      deriv (deriv h) t + 2 * h t * deriv h t = 0 ∧
        2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t = 0 ∧
        2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t -
          deriv (deriv g) t = 0 := by rfl

@[simp, grind =]
theorem parallelRicciODEs_iff (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    parallelRicciODEs κ g h t ↔
      deriv (deriv h) t + 2 * h t * deriv h t = 0 ∧
        2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t = 0 ∧
        2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t -
          deriv (deriv g) t = 0 := by rfl

/-- **Global parallel-Ricci equivalence (`sec:parallel-R`)**: on `ℝ × S` with `dim S = 3` and
`Ric^S = 2 κ g_S`, the Ricci tensor of `cosmologicalConn 0 g h` is parallel iff
`parallelRicciODEs κ g h t` holds for all `t`. -/
theorem isParallelBilin_cosmologicalConn_ricci_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [Nonempty S] [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {κ : ℝ} (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    IsParallelBilin (cosmologicalConn (I := I) (S := S) 0 g h)
        (fun p ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
          p).toContinuousBilinearMap) ↔
      ∀ t, parallelRicciODEs κ g h t := by
  intro _; let α : ℝ → ℝ := fun t ↦ -3 * (deriv h t + h t ^ 2)
  let β : ℝ → ℝ := fun t ↦ deriv g t + g t * h t + 2 * κ
  have hg' := hg.deriv' (n := ∞); have hh' := hh.deriv' (n := ∞)
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (hh'.add (hh.pow 2))
  have hβ : ContDiff ℝ ∞ β := (hg'.add (hg.mul hh)).add contDiff_const
  have hRicEq : (fun p : ℝ × S ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
      p).toContinuousBilinearMap) = isoHomogBilin (I := I) α β := funext fun p ↦ by
    ext u v; exact (ricciTensor_cosmologicalConn_apply hg hh hdim hRic p u v).trans
      (isoHomogBilin_apply α β p u v).symm
  rw [hRicEq, isParallelBilin_cosmologicalConn_isoHomogBilin_iff (I := I) (S := S)
    (by rw [hdim]; norm_num : 1 ≤ Module.finrank ℝ E) hα hβ]
  refine forall_congr' fun t ↦ ?_
  have hda : deriv α t = -3 * (deriv (deriv h) t + 2 * h t * deriv h t) := HasDerivAt.deriv (by
    convert (((hh'.differentiable (by simp) t).hasDerivAt.fun_add
      ((hh.differentiable (by simp) t).hasDerivAt.pow 2)).const_mul (-3 : ℝ)) using 1; ring)
  have hdb : deriv β t = deriv (deriv g) t + (deriv g t * h t + g t * deriv h t) :=
    HasDerivAt.deriv (by convert (((hg'.differentiable (by simp) t).hasDerivAt.fun_add
      ((hg.differentiable (by simp) t).hasDerivAt.fun_mul
        (hh.differentiable (by simp) t).hasDerivAt)).add_const (2 * κ)) using 1)
  rw [parallelRicciODEs_iff, hda, hdb]; dsimp only [α, β]
  constructor <;> rintro ⟨e1, e2, e3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Any neighborhood solution of `vanishingRicciODEs` satisfies `parallelRicciODEs`. -/
theorem parallelRicciODEs_of_vanishingRicciODEs {κ : ℝ} {g h : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t)
    (hvan : ∀ᶠ s in 𝓝 t, vanishingRicciODEs κ g h s) :
    parallelRicciODEs κ g h t := by
  have ht := (vanishingRicciODEs_iff κ g h t).mp hvan.self_of_nhds
  have hev_h : deriv h =ᶠ[𝓝 t] fun s ↦ -(h s ^ 2) :=
    hvan.mono fun s hs ↦ by linarith [(vanishingRicciODEs_iff κ g h s).mp hs |>.1]
  have hev_g : deriv g =ᶠ[𝓝 t] fun s ↦ -(g s * h s + 2 * κ) :=
    hvan.mono fun s hs ↦ by linarith [(vanishingRicciODEs_iff κ g h s).mp hs |>.2]
  have hd2h : deriv (deriv h) t = -(2 * h t * deriv h t) :=
    hev_h.deriv_eq ▸ HasDerivAt.deriv (by convert (hh.hasDerivAt.pow 2).fun_neg using 1; ring)
  have hd2g : deriv (deriv g) t = -(deriv g t * h t + g t * deriv h t) := by
    rw [hev_g.deriv_eq]; exact HasDerivAt.deriv (by
      convert ((hg.hasDerivAt.fun_mul hh.hasDerivAt).add_const (2 * κ)).fun_neg using 1)
  rw [parallelRicciODEs_iff, hd2h, hd2g, show deriv h t = -(h t ^ 2) by linarith [ht.1],
    show deriv g t = -(g t * h t + 2 * κ) by linarith [ht.2]]; exact ⟨by ring, by ring, by ring⟩

private lemma parallelRicciODEs_of_invariants {κ c₀ : ℝ} {g h β : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hg' : DifferentiableAt ℝ (deriv g) t)
    (hh : DifferentiableAt ℝ h t) (hd2h : deriv (deriv h) t = -2 * h t * deriv h t)
    (h1 : deriv h t + h t ^ 2 = c₀)
    (hβ_ev : (fun s ↦ deriv g s + g s * h s + 2 * κ) =ᶠ[𝓝 t] β)
    (hc1 : deriv β t - 2 * h t * β t = 0) (hc2 : h t * β t + g t * (-(3 * c₀)) = 0) :
    parallelRicciODEs κ g h t := by
  have hdβ : deriv β t = deriv (deriv g) t + (deriv g t * h t + g t * deriv h t) := by
    rw [← hβ_ev.deriv_eq]; exact HasDerivAt.deriv (by
      convert ((hg'.hasDerivAt.fun_add (hg.hasDerivAt.fun_mul hh.hasDerivAt)).add_const
        (2 * κ)) using 1)
  rw [parallelRicciODEs_iff]
  refine ⟨by linarith [hd2h], ?_, ?_⟩
  · linear_combination -hc2 - h t * hβ_ev.self_of_nhds + 3 * g t * h1
  · linear_combination -hc1 + hdβ + 2 * h t * hβ_ev.self_of_nhds

private lemma pos_sol_derivs {c₀ : ℝ} (hc₀ : 0 < c₀) (κ t₀ : ℝ) :
    let w := Real.sqrt c₀
    let g : ℝ → ℝ := fun s ↦ κ * Real.sinh (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ w * Real.tanh (w * (s - t₀))
    let β : ℝ → ℝ := fun s ↦ 3 * κ * Real.cosh (w * (s - t₀)) ^ 2
    (deriv h = fun s ↦ w ^ 2 - h s ^ 2) ∧ (deriv g = fun s ↦ κ * Real.cosh (2 * w * (s - t₀))) ∧
      (∀ t, deriv h t + h t ^ 2 = c₀ ∧ deriv g t + g t * h t + 2 * κ = β t ∧
        deriv β t - 2 * h t * β t = 0 ∧ h t * β t + g t * (-(3 * c₀)) = 0) := by
  intro w g h β; have hw : w ≠ 0 := (Real.sqrt_pos.mpr hc₀).ne'
  have hsq : w ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  have hdh : deriv h = fun s ↦ w ^ 2 - h s ^ 2 := funext fun s ↦ by
    have hd := ((Real.hasDerivAt_tanh (w * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul w)).const_mul w
    simp only [Function.comp_def] at hd
    dsimp only [h]; rw [hd.deriv, ← Real.one_sub_tanh_sq (w * (s - t₀))]; ring
  have hdg : deriv g = fun s ↦ κ * Real.cosh (2 * w * (s - t₀)) := funext fun s ↦
    HasDerivAt.deriv (by
      convert (((Real.hasDerivAt_sinh (2 * w * (s - t₀))).comp s
        (((hasDerivAt_id' s).sub_const t₀).const_mul (2 * w))).const_mul (κ / (2 * w))) using 1
      · ext y; simp only [g, Function.comp_def]; ring
      · field_simp [hw])
  refine ⟨hdh, hdg, fun t ↦ ?_⟩
  let u := w * (t - t₀); have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hdβ : HasDerivAt β (6 * κ * w * Real.cosh u * Real.sinh u) t := by
    have hch_d := (Real.hasDerivAt_cosh u).comp t (((hasDerivAt_id' t).sub_const t₀).const_mul w)
    simp only [Function.comp_def] at hch_d
    dsimp only [β]; convert ((hch_d.pow 2).const_mul (3 * κ)) using 1; dsimp only [u]; ring
  have hgh : g t * h t = κ * Real.sinh u ^ 2 := by
    dsimp only [g, h]; rw [show 2 * w * (t - t₀) = 2 * u by dsimp only [u]; ring,
      show w * (t - t₀) = u from rfl, Real.sinh_two_mul u, Real.tanh_eq_sinh_div_cosh u]
    field_simp [hw, hch]
  refine ⟨by rw [hdh]; linarith [hsq], ?_, ?_, ?_⟩
  · rw [hdg, hgh]; dsimp only
    rw [show 2 * w * (t - t₀) = 2 * u by dsimp only [u]; ring, Real.cosh_two_mul u]
    dsimp only [β, u]; linear_combination -2 * κ * Real.cosh_sq_sub_sinh_sq u
  · rw [hdβ.deriv]; dsimp only [h, β]
    rw [show w * (t - t₀) = u from rfl, Real.tanh_eq_sinh_div_cosh u]; field_simp [hch]; ring
  · rw [show -(3 * c₀) = -(3 * w ^ 2) by linarith]; dsimp only [g, h, β]
    rw [show 2 * w * (t - t₀) = 2 * u by dsimp only [u]; ring, show w * (t - t₀) = u from rfl,
      Real.sinh_two_mul u, Real.tanh_eq_sinh_div_cosh u]; field_simp [hw, hch]; ring

/-- **Analytic `c₀ > 0` parallel-Ricci solution (`eq:affine-solution-parallel-ricci-h`, `-g`,
`aff_inflation.tex:361, 371`)**: for `w = √c₀ > 0`, `h(t) = w tanh(w (t - t₀))` and
`g(t) = κ sinh(2 w (t - t₀)) / (2 w)` solve `parallelRicciODEs` globally on `ℝ`. -/
theorem parallelRicciODEs_pos_sol {c₀ : ℝ} (hc₀ : 0 < c₀) (κ t₀ t : ℝ) :
    let w := Real.sqrt c₀
    parallelRicciODEs κ (fun s ↦ κ * Real.sinh (2 * w * (s - t₀)) / (2 * w))
      (fun s ↦ w * Real.tanh (w * (s - t₀))) t := by
  intro w; let h : ℝ → ℝ := fun s ↦ w * Real.tanh (w * (s - t₀))
  obtain ⟨hdh, hdg, hpt⟩ := pos_sol_derivs hc₀ κ t₀
  have hh_diff : Differentiable ℝ h := by fun_prop
  have hd2h : deriv (deriv h) t = -2 * h t * deriv h t := by
    rw [hdh]; exact HasDerivAt.deriv (by
      convert ((hh_diff t).hasDerivAt.pow 2).const_sub (w ^ 2) using 1
      rw [hdh]; dsimp only [h, w]; ring)
  exact parallelRicciODEs_of_invariants (by fun_prop) (by rw [hdg]; fun_prop) (hh_diff t) hd2h
    (hpt t).1 (Filter.Eventually.of_forall fun s ↦ (hpt s).2.1) (hpt t).2.2.1 (hpt t).2.2.2

section EmergentMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]

/-- Emergent nondegenerate Ricci metric for the `c₀ > 0`, `κ ≠ 0` parallel-Ricci solution
(`aff_inflation.tex:380`): `-(3 c₀) dt² + 3 κ cosh²(√c₀ (t - t₀)) g_Σ`. -/
def emergentRicciMetricPos {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκ : κ ≠ 0) (t₀ : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S) :=
  isoHomogMetric (fun _ ↦ -(3 * c₀)) (fun t ↦ 3 * κ * Real.cosh (Real.sqrt c₀ * (t - t₀)) ^ 2)
    contDiff_const (contDiff_const.mul (((Real.contDiff_cosh (n := ∞)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2))
    (fun _ ↦ neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc₀.ne'))
    (fun _ ↦ mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero 2 (Real.cosh_pos _).ne'))

theorem emergentRicciMetricPos_def {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκ : κ ≠ 0) (t₀ : ℝ) :
    (emergentRicciMetricPos (I := I) (S := S) hc₀ hκ t₀ :
        ∀ p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p →L[ℝ]
          TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ) =
      isoHomogBilin (I := I) (fun _ ↦ -(3 * c₀))
        (fun t ↦ 3 * κ * Real.cosh (Real.sqrt c₀ * (t - t₀)) ^ 2) :=
  isoHomogMetric_def _ _ _ _ _ _

@[simp, grind =]
theorem emergentRicciMetricPos_apply {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκ : κ ≠ 0) (t₀ : ℝ)
    (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    emergentRicciMetricPos (I := I) (S := S) hc₀ hκ t₀ p u v =
      -(3 * c₀) * (tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p u).1 *
        tangentSpaceCastModel 𝓘(ℝ) p.1 (tangentSpaceProdEquiv p v).1) +
      (3 * κ * Real.cosh (Real.sqrt c₀ * (p.1 - t₀)) ^ 2) *
        inner ℝ (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [emergentRicciMetricPos_def, isoHomogBilin_apply]

/-- The emergent metric `emergentRicciMetricPos` equals `(cosmologicalConn 0 g h).ricciTensor`
for the `c₀ > 0, κ ≠ 0` parallel-Ricci solution. -/
theorem emergentRicciMetricPos_eq_ricciTensor [T2Space S]
    {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκ : κ ≠ 0) (t₀ : ℝ) (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    (p : ℝ × S) (u v : TangentSpace (𝓘(ℝ).prod I) p) :
    let w := Real.sqrt c₀
    let g : ℝ → ℝ := fun s ↦ κ * Real.sinh (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ w * Real.tanh (w * (s - t₀))
    let hg : ContDiff ℝ ∞ g := (contDiff_const.mul ((Real.contDiff_sinh (n := ∞)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).div_const _
    let hh : ContDiff ℝ ∞ h := contDiff_const.mul
      ((Real.contDiff_tanh (n := ∞)).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    emergentRicciMetricPos (I := I) (S := S) hc₀ hκ t₀ p u v =
      (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p u v := by
  intro w g h hg hh _; obtain ⟨_, _, hco⟩ := pos_sol_derivs hc₀ κ t₀
  rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic p u v, (hco p.1).1, (hco p.1).2.1]
  simp only [emergentRicciMetricPos_apply]; ring

/-- **Metric compatibility (`aff_inflation.tex:380`)**: for `c₀ > 0`, `κ ≠ 0`, `Ric` is
nondegenerate and `cosmologicalConn 0 g h` is Levi-Civita for `emergentRicciMetricPos`. -/
theorem emergentRicciMetricPos_isLeviCivitaConnection [T2Space S] [Nonempty S]
    {c₀ κ : ℝ} (hc₀ : 0 < c₀) (hκ : κ ≠ 0) (t₀ : ℝ) (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v) :
    let w := Real.sqrt c₀
    let g : ℝ → ℝ := fun s ↦ κ * Real.sinh (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ w * Real.tanh (w * (s - t₀))
    let hg : ContDiff ℝ ∞ g := (contDiff_const.mul ((Real.contDiff_sinh (n := ∞)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).div_const _
    let hh : ContDiff ℝ ∞ h := contDiff_const.mul
      ((Real.contDiff_tanh (n := ∞)).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    (emergentRicciMetricPos (I := I) (S := S) hc₀ hκ t₀).IsLeviCivitaConnection
        (cosmologicalConn (I := I) (S := S) 0 g h) ∧
      ∀ (p : ℝ × S) (u : TangentSpace (𝓘(ℝ).prod I) p),
        (∀ v, (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor p u v = 0) → u = 0 := by
  intro w g h hg hh _
  have hβ_cd : ContDiff ℝ ∞ (fun t ↦ 3 * κ * Real.cosh (w * (t - t₀)) ^ 2) :=
    contDiff_const.mul (((Real.contDiff_cosh (n := ∞)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2)
  have heq : (fun p : ℝ × S ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
      p).toContinuousBilinearMap) = isoHomogBilin (I := I) (fun _ ↦ -(3 * c₀))
      (fun t ↦ 3 * κ * Real.cosh (w * (t - t₀)) ^ 2) := funext fun p ↦ ContinuousLinearMap.ext
    fun u ↦ ContinuousLinearMap.ext fun v ↦ (emergentRicciMetricPos_eq_ricciTensor hc₀ hκ t₀
      hdim hRic p u v).symm.trans (by rw [emergentRicciMetricPos_apply, isoHomogBilin_apply])
  refine ⟨(isParallelBilin_const_iff_isLeviCivitaConnection (I := I) (S := S)
    (mul_ne_zero (by norm_num) hc₀.ne') hβ_cd fun _ ↦
      mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero 2 (Real.cosh_pos _).ne')).mp
    (heq ▸ (isParallelBilin_cosmologicalConn_ricci_iff hg hh hdim hRic).mpr
      (parallelRicciODEs_pos_sol hc₀ κ t₀)), fun p u hu ↦
    (emergentRicciMetricPos (I := I) (S := S) hc₀ hκ t₀).nondegenerate p |>.1 u fun v ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply,
        emergentRicciMetricPos_eq_ricciTensor hc₀ hκ t₀ hdim hRic p u v]; exact hu v⟩

end EmergentMetric

/-- Concrete vacuum and emergent Ricci metric compatibility witnesses on `ℝ × S³` (`κ = 1`):
(1) `h = 0, g(t) = -2 t` has vanishing Ricci tensor;
(2) `h = tanh, g(t) = sinh(2 t) / 2` has Levi-Civita-compatible `emergentRicciMetricPos`. -/
theorem sphere3_vanishing_and_emergent_witnesses :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : IsManifold (𝓡 3) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ TangentSpace (𝓡 3) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3)
      (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f := 0) (g := fun t ↦ -2 * t) (h := fun _ ↦ 0)
      contDiff_const (contDiff_const.mul contDiff_id) contDiff_const
    ((cosmologicalConn (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      0 (fun t ↦ -2 * t) (fun _ ↦ 0)).ricciTensor = 0) ∧
    ((emergentRicciMetricPos (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (c₀ := 1) (κ := 1) one_pos one_ne_zero 0).IsLeviCivitaConnection
        (cosmologicalConn (I := 𝓡 3) (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          0 (fun s ↦ Real.sinh (2 * s) / 2) Real.tanh)) := by
  intro _ _ _ _; have _ := sphere3_nonempty; refine ⟨?_, ?_⟩
  · refine (cosmologicalConn_ricciTensor_eq_zero_iff (contDiff_const.mul contDiff_id)
      contDiff_const sphere3_finrank sphere3_ricciTensor).mpr fun t ↦ ?_
    rw [vanishingRicciODEs_iff, deriv_const, show deriv (fun x ↦ (-2 : ℝ) * id x) t = -2 from
      HasDerivAt.deriv (by convert (hasDerivAt_id t).const_mul (-2 : ℝ) using 1; ring)]
    exact ⟨by norm_num, by ring⟩
  · simpa [Real.sqrt_one] using (emergentRicciMetricPos_isLeviCivitaConnection (I := 𝓡 3)
      (S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      one_pos one_ne_zero 0 sphere3_finrank sphere3_ricciTensor).1

private lemma neg_sol_derivs {c₀ : ℝ} (hc₀ : c₀ < 0) (κ t₀ : ℝ) :
    let w := Real.sqrt (-c₀)
    let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
    let β : ℝ → ℝ := fun s ↦ 3 * κ * Real.cos (w * (s - t₀)) ^ 2
    (deriv g = fun s ↦ κ * Real.cos (2 * w * (s - t₀))) ∧
      (∀ s, HasDerivAt β
        (-6 * κ * w * Real.cos (w * (s - t₀)) * Real.sin (w * (s - t₀))) s) ∧
      (∀ s, Real.cos (w * (s - t₀)) ≠ 0 →
        HasDerivAt h (-(w ^ 2) - h s ^ 2) s ∧ deriv h s + h s ^ 2 = c₀ ∧
          deriv g s + g s * h s + 2 * κ = β s ∧ deriv β s - 2 * h s * β s = 0 ∧
          h s * β s + g s * (-(3 * c₀)) = 0) := by
  intro w g h β; have hw : w ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hc₀)).ne'
  have hsq : w ^ 2 = -c₀ := Real.sq_sqrt (neg_pos.mpr hc₀).le
  have hdg : deriv g = fun s ↦ κ * Real.cos (2 * w * (s - t₀)) := funext fun s ↦
    HasDerivAt.deriv (by
      convert (((Real.hasDerivAt_sin (2 * w * (s - t₀))).comp s
        (((hasDerivAt_id' s).sub_const t₀).const_mul (2 * w))).const_mul (κ / (2 * w))) using 1
      · ext y; simp only [g, Function.comp_def]; ring
      · field_simp [hw])
  have hdβ : ∀ s, HasDerivAt β
      (-6 * κ * w * Real.cos (w * (s - t₀)) * Real.sin (w * (s - t₀))) s := fun s ↦ by
    have hcos_d := (Real.hasDerivAt_cos (w * (s - t₀))).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul w)
    simp only [Function.comp_def] at hcos_d
    dsimp only [β]; convert ((hcos_d.pow 2).const_mul (3 * κ)) using 1; ring
  refine ⟨hdg, hdβ, fun s hs ↦ ?_⟩
  let u := w * (s - t₀); have hcu : Real.cos u ≠ 0 := hs
  have hdh : HasDerivAt h (-(w ^ 2) - h s ^ 2) s := by
    convert ((hasDerivAt_tan hcu).comp s
      (((hasDerivAt_id' s).sub_const t₀).const_mul w)).const_mul (-w) using 1
    · ext y; rfl
    · dsimp only [h]; rw [show w * (s - t₀) = u from rfl, Real.tan_eq_sin_div_cos u]
      calc -(w ^ 2) - (-w * (Real.sin u / Real.cos u)) ^ 2
          = -(w ^ 2) * (Real.cos u ^ 2 + Real.sin u ^ 2) / Real.cos u ^ 2 := by
            field_simp [hcu]; ring
        _ = -w * (1 / Real.cos u ^ 2 * (w * 1)) := by rw [Real.cos_sq_add_sin_sq u]; ring
  have hgh : g s * h s = -(κ * Real.sin u ^ 2) := by
    dsimp only [g, h]; rw [show 2 * w * (s - t₀) = 2 * u by dsimp only [u]; ring,
      show w * (s - t₀) = u from rfl, Real.sin_two_mul u, Real.tan_eq_sin_div_cos u]
    field_simp [hw, hcu]
  refine ⟨hdh, by rw [hdh.deriv]; linarith [hsq], ?_, ?_, ?_⟩
  · rw [hdg, hgh]; dsimp only
    rw [show 2 * w * (s - t₀) = 2 * u by dsimp only [u]; ring, Real.cos_two_mul u]
    dsimp only [β, u]; linear_combination -κ * Real.cos_sq_add_sin_sq u
  · rw [(hdβ s).deriv]; dsimp only [h, β]
    rw [show w * (s - t₀) = u from rfl, Real.tan_eq_sin_div_cos u]; field_simp [hcu]; ring
  · rw [show -(3 * c₀) = 3 * w ^ 2 by linarith]; dsimp only [g, h, β]
    rw [show 2 * w * (s - t₀) = 2 * u by dsimp only [u]; ring, show w * (s - t₀) = u from rfl,
      Real.sin_two_mul u, Real.tan_eq_sin_div_cos u]; field_simp [hw, hcu]; ring

/-- **Analytic `c₀ < 0` parallel-Ricci solution (`eq:affine-solution-parallel-ricci-h`, `-g`,
`aff_inflation.tex:361, 371, 378`)**: for `w = √(-c₀) > 0`, `h(t) = -w tan(w (t - t₀))` and
`g(t) = κ sin(2 w (t - t₀)) / (2 w)` solve `parallelRicciODEs` where `cos(w (t - t₀)) ≠ 0`. -/
theorem parallelRicciODEs_neg_sol {c₀ : ℝ} (hc₀ : c₀ < 0) (κ t₀ : ℝ) {t : ℝ}
    (hcos : Real.cos (Real.sqrt (-c₀) * (t - t₀)) ≠ 0) :
    let w := Real.sqrt (-c₀)
    parallelRicciODEs κ (fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w))
      (fun s ↦ -w * Real.tan (w * (s - t₀))) t := by
  intro w; let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
  let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
  obtain ⟨hdg, _, hpt⟩ := neg_sol_derivs hc₀ κ t₀
  have hcos_ev : ∀ᶠ s in 𝓝 t, Real.cos (w * (s - t₀)) ≠ 0 := (Real.continuous_cos.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.eventually_ne hcos
  have hev : deriv h =ᶠ[𝓝 t] fun s ↦ -(w ^ 2) - h s ^ 2 :=
    hcos_ev.mono fun s hs ↦ (hpt s hs).1.deriv
  have hd2h : deriv (deriv h) t = -2 * h t * deriv h t := by
    rw [hev.deriv_eq]; exact HasDerivAt.deriv (by
      convert ((hpt t hcos).1.differentiableAt.hasDerivAt.pow 2).const_sub (-(w ^ 2)) using 1; ring)
  exact parallelRicciODEs_of_invariants (by fun_prop) (by rw [hdg]; fun_prop)
    (hpt t hcos).1.differentiableAt hd2h (hpt t hcos).2.1
    (hcos_ev.mono fun s hs ↦ (hpt s hs).2.2.1) (hpt t hcos).2.2.2.1 (hpt t hcos).2.2.2.2

section EmergentMetricNeg

/-- On `polarSpacetimeDomain κ`, for `c₀ < 0` (`w = √(-c₀)`) and `cos(w (x 0 - t₀)) ≠ 0`,
`polarAnsatzRicci κ 0 g h x` equals `polarIsoTensor (fun _ ↦ -(3 * c₀))
(fun s ↦ 3 * κ * cos²(w (s - t₀))) κ x` (`aff_inflation.tex:380`). -/
theorem polarAnsatzRicci_neg_branch_eq {c₀ : ℝ} (hc₀ : c₀ < 0) (κ t₀ : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ polarSpacetimeDomain κ)
    (hcos : Real.cos (Real.sqrt (-c₀) * (x 0 - t₀)) ≠ 0) (μ ν : Fin 4) :
    let w := Real.sqrt (-c₀)
    let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
    polarAnsatzRicci κ 0 g h x μ ν =
      polarIsoTensor (fun _ ↦ -(3 * c₀))
        (fun s ↦ 3 * κ * Real.cos (w * (s - t₀)) ^ 2) κ x μ ν := by
  intro w g h; obtain ⟨_, _, hpt⟩ := neg_sol_derivs hc₀ κ t₀; have hpt0 := hpt (x 0) hcos
  have hg_d := (by dsimp only [g]; fun_prop : DifferentiableAt ℝ g (x 0)).hasDerivAt
  cases μ using Fin.cases <;> cases ν using Fin.cases
  · rw [polarAnsatzRicci_zero_zero_eq hpt0.1, polarIsoTensor_zero_zero]
    linarith [hpt0.2.1, hpt0.1.deriv]
  · rw [polarAnsatzRicci_zero_succ, polarIsoTensor_zero_succ]
  · rw [polarAnsatzRicci_succ_zero, polarIsoTensor_succ_zero]
  · rw [polarAnsatzRicci_succ_succ_eq hx hg_d, polarIsoTensor_succ_succ, hpt0.2.2.1]

/-- Symmetry of `polarAnsatzRicci` on the `c₀ < 0` parallel-Ricci branch. -/
theorem polarAnsatzRicci_neg_branch_symm {c₀ : ℝ} (hc₀ : c₀ < 0) (κ t₀ : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ polarSpacetimeDomain κ)
    (hcos : Real.cos (Real.sqrt (-c₀) * (x 0 - t₀)) ≠ 0) (μ ν : Fin 4) :
    let w := Real.sqrt (-c₀)
    let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
    polarAnsatzRicci κ 0 g h x μ ν = polarAnsatzRicci κ 0 g h x ν μ := by
  intro w g h; rw [polarAnsatzRicci_neg_branch_eq hc₀ κ t₀ hx hcos μ ν,
    polarAnsatzRicci_neg_branch_eq hc₀ κ t₀ hx hcos ν μ]; exact polarIsoTensor_symm _ _ κ x μ ν

/-- **Nondegeneracy (`aff_inflation.tex:380`)**: for `c₀ < 0`, `κ ≠ 0`, `cos(√(-c₀)(x 0 - t₀)) ≠ 0`,
`polarAnsatzRicci κ 0 g h x` is nondegenerate on `polarSpacetimeDomain κ`. -/
theorem polarAnsatzRicci_neg_branch_nondegenerate {c₀ κ : ℝ} (hc₀ : c₀ < 0) (hκ : κ ≠ 0)
    (t₀ : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ polarSpacetimeDomain κ)
    (hcos : Real.cos (Real.sqrt (-c₀) * (x 0 - t₀)) ≠ 0) {v : Fin 4 → ℝ} :
    let w := Real.sqrt (-c₀)
    let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
    (∀ μ : Fin 4, ∑ ν : Fin 4, polarAnsatzRicci κ 0 g h x μ ν * v ν = 0) → v = 0 := by
  intro w g h hv
  have hα_ne : -(3 * c₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc₀.ne)
  have hβ_ne : 3 * κ * Real.cos (w * (x 0 - t₀)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero 2 hcos)
  have heq : ∀ μ ν, polarAnsatzRicci κ 0 g h x μ ν = polarIsoTensor (fun _ ↦ -(3 * c₀))
      (fun s ↦ 3 * κ * Real.cos (w * (s - t₀)) ^ 2) κ x μ ν :=
    polarAnsatzRicci_neg_branch_eq hc₀ κ t₀ hx hcos
  have hv0 : v 0 = 0 := by
    have h0 := hv 0; rw [Fin.sum_univ_succ] at h0
    simp_rw [heq, polarIsoTensor_zero_zero, polarIsoTensor_zero_succ, zero_mul,
      Finset.sum_const_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hα_ne
  have hsp : (fun i : Fin 3 ↦ v i.succ) = 0 := by
    by_contra hne
    refine (polarSpatialMetric_posDef ((mem_polarSpatialDomain_iff κ (Fin.tail x)).mpr
      ((mem_polarSpacetimeDomain_iff κ x).mp hx)) hne).ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi := hv i.succ; rw [Fin.sum_univ_succ] at hi
    simp_rw [heq, polarIsoTensor_succ_zero, zero_mul, zero_add, polarIsoTensor_succ_succ] at hi
    have hi' : ∑ j : Fin 3, polarSpatialMetric κ (Fin.tail x) i j * v j.succ = 0 :=
      eq_zero_of_ne_zero_of_mul_left_eq_zero hβ_ne
        (by rw [Finset.mul_sum]; simpa [mul_assoc] using hi)
    have hmul := congrArg (v i.succ * ·) hi'
    rw [mul_zero, Finset.mul_sum] at hmul; simpa [mul_assoc] using hmul
  ext μ; cases μ using Fin.cases with | zero => exact hv0 | succ i => exact congrFun hsp i

/-- **Metric compatibility in `PolarChart` (`aff_inflation.tex:380`)**:
when `c₀ < 0` and `cos(√(-c₀) (x 0 - t₀)) ≠ 0`, `polarAnsatzRicci κ 0 g h` is parallel
with respect to `polarAnsatzConn κ 0 g h` at `x ∈ polarSpacetimeDomain κ`. -/
theorem polarAnsatzRicci_neg_branch_parallel {c₀ : ℝ} (hc₀ : c₀ < 0) (κ t₀ : ℝ)
    {x : Fin 4 → ℝ} (hx : x ∈ polarSpacetimeDomain κ)
    (hcos : Real.cos (Real.sqrt (-c₀) * (x 0 - t₀)) ≠ 0) :
    let w := Real.sqrt (-c₀)
    let g : ℝ → ℝ := fun s ↦ κ * Real.sin (2 * w * (s - t₀)) / (2 * w)
    let h : ℝ → ℝ := fun s ↦ -w * Real.tan (w * (s - t₀))
    ∀ lam μ ν : Fin 4,
      coordCovDeriv2 (polarAnsatzConn κ 0 g h) (polarAnsatzRicci κ 0 g h) x lam μ ν = 0 := by
  intro w g h lam μ ν; obtain ⟨_, hdβ, hpt⟩ := neg_sol_derivs hc₀ κ t₀
  have hopen : IsOpen (polarSpacetimeDomain κ) := by
    rw [show polarSpacetimeDomain κ = {y : Fin 4 → ℝ | 0 < y 1} ∩ ({y : Fin 4 → ℝ |
        0 < 1 - κ * y 1 ^ 2} ∩ {y : Fin 4 → ℝ | Real.sin (y 2) ≠ 0}) from Set.ext fun _ ↦ by simp]
    exact (isOpen_lt continuous_const (continuous_apply 1)).inter ((isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.mul ((continuous_apply 1).pow 2)))).inter
      (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const))
  have hcos_ev : ∀ᶠ y : Fin 4 → ℝ in 𝓝 x, Real.cos (w * (y 0 - t₀)) ≠ 0 :=
    (Real.continuous_cos.comp (continuous_const.mul
      ((continuous_apply 0).sub continuous_const))).continuousAt.eventually_ne hcos
  have hev (a b : Fin 4) : (fun y ↦ polarAnsatzRicci κ 0 g h y a b) =ᶠ[𝓝 x] fun y ↦
      polarIsoTensor (fun _ ↦ -(3 * c₀))
        (fun s ↦ 3 * κ * Real.cos (w * (s - t₀)) ^ 2) κ y a b := by
    filter_upwards [hopen.mem_nhds hx, hcos_ev] with y hy hyc
    exact polarAnsatzRicci_neg_branch_eq hc₀ κ t₀ hy hyc a b
  rw [coordCovDeriv2_def, coordDeriv_def, (hev μ ν).fderiv_eq, ← coordDeriv_def]
  simp_rw [fun sig ↦ (hev sig ν).eq_of_nhds, fun sig ↦ (hev μ sig).eq_of_nhds]
  rw [← coordCovDeriv2_def]; refine (polarIsoTensor_parallel_iff hx (hasDerivAt_const (x 0)
    (-(3 * c₀))) (hdβ (x 0))).mpr ⟨rfl, ?_, (hpt (x 0) hcos).2.2.2.2⟩ lam μ ν
  have htmp := (hpt (x 0) hcos).2.2.2.1; rwa [(hdβ (x 0)).deriv] at htmp

/-- Concrete coordinate witness (`κ = 1, c₀ = -1, t₀ = 0`) at `(0, 1/2, π/2, 0)`
(`polarSpacetimeWitness`): `polarAnsatzRicci` is symmetric, nondegenerate, and parallel. -/
theorem polarAnsatzRicci_neg_branch_witness :
    let g : ℝ → ℝ := fun s ↦ Real.sin (2 * s) / 2
    let h : ℝ → ℝ := fun s ↦ -Real.tan s
    let x : Fin 4 → ℝ := ![0, 1 / 2, Real.pi / 2, 0]
    (∀ μ ν, polarAnsatzRicci 1 0 g h x μ ν =
      polarIsoTensor (fun _ ↦ 3) (fun s ↦ 3 * Real.cos s ^ 2) 1 x μ ν) ∧
    (∀ μ ν, polarAnsatzRicci 1 0 g h x μ ν = polarAnsatzRicci 1 0 g h x ν μ) ∧
    (∀ v : Fin 4 → ℝ, (∀ μ : Fin 4, ∑ ν : Fin 4, polarAnsatzRicci 1 0 g h x μ ν * v ν = 0) →
      v = 0) ∧
    (∀ lam μ ν : Fin 4,
      coordCovDeriv2 (polarAnsatzConn 1 0 g h) (polarAnsatzRicci 1 0 g h) x lam μ ν = 0) := by
  intro g h x
  have hx : x ∈ polarSpacetimeDomain 1 := (mem_polarSpacetimeDomain_iff 1 x).mpr
    ⟨by norm_num [x], by norm_num [x], by simp [x, Real.sin_pi_div_two]⟩
  have hcos : Real.cos (Real.sqrt (-(-1 : ℝ)) * (x 0 - 0)) ≠ 0 := by simp [x]
  have hg_eq : g = fun s ↦ 1 * Real.sin (2 * Real.sqrt (-(-1 : ℝ)) * (s - 0)) /
      (2 * Real.sqrt (-(-1 : ℝ))) := funext fun s ↦ by simp [g]
  have hh_eq : h = fun s ↦ -Real.sqrt (-(-1 : ℝ)) *
      Real.tan (Real.sqrt (-(-1 : ℝ)) * (s - 0)) := funext fun s ↦ by simp [h]
  refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun v hv ↦ ?_, fun lam μ ν ↦ ?_⟩ <;> rw [hg_eq, hh_eq] at *
  · simpa [Real.sqrt_one] using polarAnsatzRicci_neg_branch_eq (by norm_num) 1 0 hx hcos μ ν
  · exact polarAnsatzRicci_neg_branch_symm (by norm_num) 1 0 hx hcos μ ν
  · exact polarAnsatzRicci_neg_branch_nondegenerate (by norm_num) one_ne_zero 0 hx hcos hv
  · exact polarAnsatzRicci_neg_branch_parallel (by norm_num) 1 0 hx hcos lam μ ν

/-- **Global `ℝ × S` local-neighborhood emergent Ricci compatibility (`aff_inflation.tex:380`)**:
for `c₀ < 0`, `κ ≠ 0`, `cos(√(-c₀)(t - t₀)) ≠ 0`, and smooth `g, h` matching the `c₀ < 0` branch
on `𝓝 t`, `Ric(t, y)` agrees with `-(3 c₀) dt² + 3 κ cos²(√(-c₀)(t - t₀)) g_Σ`, is symmetric,
nondegenerate, and has zero covariant derivative at `(t, y)`. -/
theorem cosmologicalConn_ricciTensor_neg_branch_compat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : S ↦ TangentSpace I y)]
    {c₀ κ : ℝ} (hc₀ : c₀ < 0) (hκ : κ ≠ 0) (t₀ t : ℝ)
    (hcos : Real.cos (Real.sqrt (-c₀) * (t - t₀)) ≠ 0)
    (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ (y : S) (u v : TangentSpace I y),
      (leviCivitaConnection I S).ricciTensor y u v = 2 * κ * inner ℝ u v)
    {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg_loc : g =ᶠ[𝓝 t] fun s ↦ κ * Real.sin (2 * Real.sqrt (-c₀) * (s - t₀)) /
      (2 * Real.sqrt (-c₀)))
    (hh_loc : h =ᶠ[𝓝 t] fun s ↦ -Real.sqrt (-c₀) * Real.tan (Real.sqrt (-c₀) * (s - t₀)))
    (y : S) :
    let _ := contMDiffCovariantDerivative_cosmologicalConn (I := I) (S := S)
      (f := 0) contDiff_const hg hh
    let R : (q : ℝ × S) → TangentSpace (𝓘(ℝ).prod I) q →L[ℝ]
        TangentSpace (𝓘(ℝ).prod I) q →L[ℝ] ℝ :=
      fun q ↦ ((cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor
        q).toContinuousBilinearMap
    (∀ u v, (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y) u v =
      isoHomogBilin (I := I) (fun _ ↦ -(3 * c₀))
        (fun s ↦ 3 * κ * Real.cos (Real.sqrt (-c₀) * (s - t₀)) ^ 2) (t, y) u v) ∧
    (∀ u v, (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y) u v =
      (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y) v u) ∧
    (∀ u, (∀ v, (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y) u v = 0) →
      u = 0) ∧
    (cosmologicalConn (I := I) (S := S) 0 g h).derivBilinearTensor R (t, y) = 0 := by
  intro _ R; let w := Real.sqrt (-c₀); let α : ℝ → ℝ := fun s ↦ -3 * (deriv h s + h s ^ 2)
  let β : ℝ → ℝ := fun s ↦ deriv g s + g s * h s + 2 * κ
  let β₀ : ℝ → ℝ := fun s ↦ 3 * κ * Real.cos (w * (s - t₀)) ^ 2
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul ((hh.deriv' (n := ∞)).add (hh.pow 2))
  have hβ : ContDiff ℝ ∞ β := ((hg.deriv' (n := ∞)).add (hg.mul hh)).add contDiff_const
  obtain ⟨_, _, hpt⟩ := neg_sol_derivs hc₀ κ t₀
  have hcos_ev : ∀ᶠ s in 𝓝 t, Real.cos (w * (s - t₀)) ≠ 0 := (Real.continuous_cos.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.eventually_ne hcos
  have hα_ev : α =ᶠ[𝓝 t] fun _ ↦ -(3 * c₀) := (hcos_ev.and (hh_loc.and hh_loc.deriv)).mono
    fun s ⟨hcs, hhs, hdhs⟩ ↦ by dsimp only [α]; rw [hdhs, hhs, (hpt s hcs).2.1]; ring
  have hβ_ev : β =ᶠ[𝓝 t] β₀ := (hcos_ev.and (hg_loc.and (hh_loc.and hg_loc.deriv))).mono
    fun s ⟨hcs, hgs, hhs, hdgs⟩ ↦ by
      dsimp only [β, β₀]; rw [hdgs, hgs, hhs]; exact (hpt s hcs).2.2.1
  have heq : ∀ u v, (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y) u v =
      isoHomogBilin (I := I) (fun _ ↦ -(3 * c₀)) β₀ (t, y) u v := fun u v ↦ by
    rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic, isoHomogBilin_apply]
    change α t * _ + β t * _ = _; rw [hα_ev.eq_of_nhds, hβ_ev.eq_of_nhds]
  have hR_eq : R = isoHomogBilin (I := I) α β := funext fun q ↦ by
    ext u v; exact (ricciTensor_cosmologicalConn_apply hg hh hdim hRic q u v).trans
      (isoHomogBilin_apply α β q u v).symm
  refine ⟨heq, fun u v ↦ by rw [heq u v, heq v u, isoHomogBilin_comm], fun u hu ↦ ?_, ?_⟩
  · have hu1 := hu ((tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceProdEquiv (t, y) u).1, 0))
    have hu2 := hu ((tangentSpaceProdEquiv (t, y)).symm (0, (tangentSpaceProdEquiv (t, y) u).2))
    rw [heq, isoHomogBilin_apply] at hu1 hu2
    simp only [ContinuousLinearEquiv.apply_symm_apply, inner_zero_right, mul_zero, add_zero,
      map_zero, zero_add] at hu1 hu2
    refine (tangentSpaceProdEquiv (t, y)).injective (by
      rw [map_zero]; refine Prod.ext ?_ ?_
      · exact (tangentSpaceCastModel 𝓘(ℝ) t).injective (by
          rw [Prod.fst_zero, map_zero]; exact mul_self_eq_zero.mp
            (eq_zero_of_ne_zero_of_mul_left_eq_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num)
              hc₀.ne)) hu1))
      · exact inner_self_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero 2 hcos)) hu2))
  · ext v₁ v₂ v₃
    have hz1 : deriv β₀ t - 2 * (-w * Real.tan (w * (t - t₀))) * β₀ t = 0 := (hpt t hcos).2.2.2.1
    have hz2 : -w * Real.tan (w * (t - t₀)) * β₀ t +
        (κ * Real.sin (2 * w * (t - t₀)) / (2 * w)) * -(3 * c₀) = 0 := (hpt t hcos).2.2.2.2
    rw [hR_eq, derivBilinearTensor_cosmologicalConn_isoHomogBilin hα hβ (t, y) v₁ v₂ v₃,
      hα_ev.deriv_eq, deriv_const, hβ_ev.deriv_eq, hh_loc.eq_of_nhds, hg_loc.eq_of_nhds,
      hβ_ev.eq_of_nhds, hα_ev.eq_of_nhds, hz1, hz2]; simp

/-- Concrete global `ℝ × S³` (`κ = 1, c₀ = -1, t₀ = 0`) emergent Ricci witness at `t = 0` via a
smooth compactly supported cutoff of `-tan`. -/
theorem sphere3_neg_branch_emergent_witness :
    let S₃ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : IsManifold (𝓡 3) ∞ S₃ := IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun y : S₃ ↦ TangentSpace (𝓡 3) y) := IsContMDiffRiemannianBundle.of_le le_top
    ∃ (g h : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h),
      let _ := contMDiffCovariantDerivative_cosmologicalConn (I := 𝓡 3) (S := S₃)
        (f := 0) contDiff_const hg hh
      let R : (q : ℝ × S₃) → TangentSpace (𝓘(ℝ).prod (𝓡 3)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓡 3)) q →L[ℝ] ℝ :=
        fun q ↦ ((cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h).ricciTensor
          q).toContinuousBilinearMap
      (g =ᶠ[𝓝 0] fun s ↦ Real.sin (2 * s) / 2) ∧ (h =ᶠ[𝓝 0] fun s ↦ -Real.tan s) ∧
      ∀ y : S₃,
        (∀ u v, (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h).ricciTensor (0, y) u v =
          isoHomogBilin (I := 𝓡 3) (fun _ ↦ 3) (fun s ↦ 3 * Real.cos s ^ 2) (0, y) u v) ∧
        (∀ u, (∀ v, (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h).ricciTensor (0, y) u v = 0) →
          u = 0) ∧
        (cosmologicalConn (I := 𝓡 3) (S := S₃) 0 g h).derivBilinearTensor R (0, y) = 0 := by
  intro S₃ _ _ _; let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun s ↦ Real.sin (2 * s) / 2; let h : ℝ → ℝ := fun s ↦ b s * (-Real.tan s)
  have hg : ContDiff ℝ ∞ g := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : |x| < 1
    · exact b.contDiffAt.mul (Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (abs_lt.mp
        (lt_of_lt_of_le hx (by linarith [Real.two_le_pi])))).ne').neg
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (by linarith [not_lt.mp hx] : (1 / 2 : ℝ) < |x|)] with y hy
      simp [h, b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hy.le)]
  have hh_loc : h =ᶠ[𝓝 0] fun s ↦ -Real.tan s := b.eventuallyEq_one.mono fun s hs ↦ by simp [h, hs]
  refine ⟨g, h, hg, hh, Filter.Eventually.of_forall fun _ ↦ rfl, hh_loc, fun y ↦ ?_⟩
  have hc := cosmologicalConn_ricciTensor_neg_branch_compat (I := 𝓡 3) (S := S₃)
    (by norm_num : (-1 : ℝ) < 0) one_ne_zero 0 0 (by simp) sphere3_finrank sphere3_ricciTensor
    hg hh (by
      simp only [neg_neg, Real.sqrt_one, one_mul, mul_one, sub_zero]
      exact Filter.Eventually.of_forall fun _ ↦ rfl) (by simpa [Real.sqrt_one] using hh_loc) y
  exact ⟨fun u v ↦ by simpa [Real.sqrt_one] using hc.1 u v, hc.2.2.1, hc.2.2.2⟩

end EmergentMetricNeg

/-- **Erratum residual (`eq:affine-solution-parallel-ricci-g`, `aff_inflation.tex:373`)**:
for constant `h = h₀ ≠ 0`, `g(t) = g₀ exp(2 h₀ t) + κ / h₀` satisfies Eqs. (15)–(16)
but leaves residual `6 κ h₀` in Eq. (17) (`:351`). -/
theorem parallelRicciODEs_const_paper_residual (κ g₀ : ℝ) {h₀ : ℝ} (hh₀ : h₀ ≠ 0) (t : ℝ) :
    let g : ℝ → ℝ := fun s ↦ g₀ * Real.exp (2 * h₀ * s) + κ / h₀
    let h : ℝ → ℝ := fun _ ↦ h₀
    deriv (deriv h) t + 2 * h t * deriv h t = 0 ∧
      2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t = 0 ∧
      2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t -
        deriv (deriv g) t = 6 * κ * h₀ := by
  intro g h; have hdg : deriv g = fun s ↦ 2 * h₀ * g₀ * Real.exp (2 * h₀ * s) := funext fun s ↦ by
    rw [show g = fun r ↦ g₀ * Real.exp (2 * h₀ * r) + κ / h₀ from rfl, deriv_add_const,
      deriv_mul_exp]; ring
  rw [deriv_const, show deriv (deriv h) t = 0 by simp [h], hdg, deriv_mul_exp]; dsimp only [g, h]
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp [hh₀] <;> ring

/-- **Erratum disproof (`eq:affine-solution-parallel-ricci-g`, `aff_inflation.tex:373`)**:
when `κ ≠ 0` and `h₀ ≠ 0`, `g(t) = g₀ exp(2 h₀ t) + κ / h₀` fails `parallelRicciODEs`. -/
theorem not_parallelRicciODEs_const_paper_sol {κ h₀ : ℝ} (hκ : κ ≠ 0) (hh₀ : h₀ ≠ 0)
    (g₀ t : ℝ) :
    ¬ parallelRicciODEs κ (fun s ↦ g₀ * Real.exp (2 * h₀ * s) + κ / h₀) (fun _ ↦ h₀) t := by
  intro hsol; rw [parallelRicciODEs_iff] at hsol
  exact mul_ne_zero (mul_ne_zero (by norm_num) hκ) hh₀
    ((parallelRicciODEs_const_paper_residual κ g₀ hh₀ t).2.2.symm.trans hsol.2.2)

/-- Concrete erratum witness (`κ = 1, h₀ = 1, g₀ = 0, t = 0`) for `:373`. -/
theorem not_parallelRicciODEs_const_paper_witness :
    ¬ parallelRicciODEs 1 (fun s ↦ 0 * Real.exp (2 * 1 * s) + 1 / 1) (fun _ ↦ 1) 0 :=
  not_parallelRicciODEs_const_paper_sol one_ne_zero one_ne_zero 0 0

/-- Valid `κ = 0` constant-`h₀` parallel-Ricci solution: `g(t) = g₀ exp(2 h₀ t)`. -/
theorem parallelRicciODEs_const_kappa_zero (g₀ h₀ t : ℝ) :
    parallelRicciODEs 0 (fun s ↦ g₀ * Real.exp (2 * h₀ * s)) (fun _ ↦ h₀) t := by
  have hdg : deriv (fun s ↦ g₀ * Real.exp (2 * h₀ * s)) =
      fun s ↦ 2 * h₀ * g₀ * Real.exp (2 * h₀ * s) := funext fun s ↦ by
    rw [deriv_mul_exp]; ring
  rw [parallelRicciODEs_iff, deriv_const, show deriv (deriv fun _ : ℝ ↦ h₀) t = 0 by simp, hdg,
    deriv_mul_exp]; exact ⟨by ring, by ring, by ring⟩

/-- **Nonexistence of ANY constant-`h₀ ≠ 0` parallel-Ricci solution when `κ ≠ 0`**:
on any open set `s` containing `t`, Eqs. (16)–(17) force `6 κ h₀ = 0`. -/
theorem not_parallelRicciODEs_const_on {κ h₀ : ℝ} (hκ : κ ≠ 0) (hh₀ : h₀ ≠ 0)
    {s : Set ℝ} (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g s) (hsol : ∀ y ∈ s, parallelRicciODEs κ g (fun _ ↦ h₀) y) :
    False := by
  have hev : deriv g =ᶠ[𝓝 t] fun y ↦ 2 * h₀ * g y - 2 * κ := by
    filter_upwards [hs.mem_nhds ht] with y hy
    have h16 := ((parallelRicciODEs_iff κ g (fun _ ↦ h₀) y).mp (hsol y hy)).2.1
    rw [deriv_const] at h16; linarith [eq_zero_of_ne_zero_of_mul_left_eq_zero hh₀
      (by linarith : h₀ * (2 * h₀ * g y - 2 * κ - deriv g y) = 0)]
  have hd2g : deriv (deriv g) t = 2 * h₀ * deriv g t := hev.deriv_eq ▸ HasDerivAt.deriv (by
    convert (((hg t ht).differentiableAt (hs.mem_nhds ht)).hasDerivAt.const_mul
      (2 * h₀)).sub_const _)
  have h17t := ((parallelRicciODEs_iff κ g (fun _ ↦ h₀) t).mp (hsol t ht)).2.2
  rw [deriv_const, hd2g, hev.self_of_nhds] at h17t
  exact mul_ne_zero (mul_ne_zero (by norm_num) hκ) hh₀ (by linarith : 6 * κ * h₀ = 0)

/-- Global nonexistence of differentiable constant-`h₀ ≠ 0` parallel-Ricci solutions (`κ ≠ 0`). -/
theorem not_parallelRicciODEs_const {κ h₀ : ℝ} (hκ : κ ≠ 0) (hh₀ : h₀ ≠ 0)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ¬ ∀ t, parallelRicciODEs κ g (fun _ ↦ h₀) t := fun hsol ↦
  not_parallelRicciODEs_const_on hκ hh₀ isOpen_univ (Set.mem_univ 0) hg.differentiableOn
    fun y _ ↦ hsol y

/-- **Erratum residual (`c₀ = 0`, `eq:affine-solution-parallel-ricci-g`,
`aff_inflation.tex:375`)**: `-(g₀ - κ t (t - 2 t₀)) / (t - t₀)` fails Eqs. (16)–(17) with
residuals `-4 κ / (t - t₀)` and `8 κ / (t - t₀)`. -/
theorem parallelRicciODEs_zero_paper_residual (κ g₀ t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    let h : ℝ → ℝ := fun s ↦ 1 / (s - t₀)
    let g : ℝ → ℝ := fun s ↦ -(g₀ - κ * s * (s - 2 * t₀)) / (s - t₀)
    deriv (deriv h) t + 2 * h t * deriv h t = 0 ∧
      2 * g t * h t ^ 2 - 2 * κ * h t - h t * deriv g t + 3 * g t * deriv h t =
        -4 * κ / (t - t₀) ∧
      2 * g t * h t ^ 2 + 4 * κ * h t + h t * deriv g t - g t * deriv h t -
        deriv (deriv g) t = 8 * κ / (t - t₀) := by
  intro h g; have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  have hsub_ev : ∀ᶠ s in 𝓝 t, s ≠ t₀ := continuousAt_id.eventually_ne ht
  have hdh_ev : deriv h =ᶠ[𝓝 t] fun s ↦ -(1 / (s - t₀) ^ 2) :=
    hsub_ev.mono fun s hs ↦ (hasDerivAt_inv_sub t₀ hs).deriv
  have hdg_ev : deriv g =ᶠ[𝓝 t] fun s ↦ (g₀ + κ * t₀ ^ 2) / (s - t₀) ^ 2 + κ :=
    hsub_ev.mono fun s hs ↦ by
      rw [show g = fun r ↦ -(g₀ + (-1) * r * κ * (r - 2 * t₀)) / (r - t₀) from funext fun r ↦ by
        ring, (hasDerivAt_rat_sol κ g₀ t₀ (-1) hs).deriv]; ring
  have hp : HasDerivAt (fun s ↦ (s - t₀) ^ 2) (2 * (t - t₀) ^ 1 * 1) t :=
    ((hasDerivAt_id' t).sub_const t₀).pow 2
  have hd2h : deriv (deriv h) t = 2 / (t - t₀) ^ 3 := by
    rw [hdh_ev.deriv_eq, HasDerivAt.deriv (by
      convert (hp.fun_inv (pow_ne_zero 2 hsub)).fun_neg using 1; ext s; simp [one_div])]
    field_simp [hsub]
  have hd2g : deriv (deriv g) t = -(2 * (g₀ + κ * t₀ ^ 2) / (t - t₀) ^ 3) := by
    rw [hdg_ev.deriv_eq, HasDerivAt.deriv (by
      convert ((hp.fun_inv (pow_ne_zero 2 hsub)).const_mul (g₀ + κ * t₀ ^ 2)).add_const κ using 1
      ext s; ring)]; field_simp [hsub]
  rw [hdh_ev.self_of_nhds, hdg_ev.self_of_nhds, hd2h, hd2g]; dsimp only [g, h]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hsub] <;> ring

/-- **Erratum disproof (`c₀ = 0`, `aff_inflation.tex:375`)**: for `κ ≠ 0` and `t ≠ t₀`, the
source's `c₀ = 0` formula fails `parallelRicciODEs`. -/
theorem not_parallelRicciODEs_zero_paper_sol {κ : ℝ} (hκ : κ ≠ 0) (g₀ t₀ : ℝ)
    {t : ℝ} (ht : t ≠ t₀) :
    ¬ parallelRicciODEs κ (fun s ↦ -(g₀ - κ * s * (s - 2 * t₀)) / (s - t₀))
      (fun s ↦ 1 / (s - t₀)) t := by
  intro hsol; obtain ⟨_, h16, _⟩ := parallelRicciODEs_zero_paper_residual κ g₀ t₀ ht
  rw [parallelRicciODEs_iff] at hsol; exact mul_ne_zero (by norm_num) hκ
    ((div_eq_zero_iff.mp (h16.symm.trans hsol.2.1)).resolve_right (sub_ne_zero.mpr ht))

/-- **Sharp repair (`c₀ = 0`, `aff_inflation.tex:375`)**: `-(g₀ + κ t (t - 2 t₀)) / (t - t₀)`
with `h(t) = 1 / (t - t₀)` solves `parallelRicciODEs` for all `t ≠ t₀`. -/
theorem parallelRicciODEs_zero_repair (κ g₀ t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    parallelRicciODEs κ (fun s ↦ -(g₀ + κ * s * (s - 2 * t₀)) / (s - t₀))
      (fun s ↦ 1 / (s - t₀)) t :=
  parallelRicciODEs_of_vanishingRicciODEs (((hasDerivAt_rat_sol κ g₀ t₀ 1 ht).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring)).differentiableAt)
    (hasDerivAt_inv_sub t₀ ht).differentiableAt ((continuousAt_id.eventually_ne ht).mono fun _ hs ↦
      by simpa [mul_comm, mul_left_comm, mul_assoc] using vanishingRicciODEs_repair κ g₀ t₀ hs)

end ParallelRicci

end Papers.arxiv_2312_07312
