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

public import Papers.arxiv_2312_07312.CosmologicalAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic

/-!
# Vacuum Cosmological Solutions with Vanishing Ricci Tensor (`sec:vanishing-R`)

Formalization of Section 3.1.1 (`sec:vanishing-R`, `aff_inflation.tex:313-343`) of *Inflationary
scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`) under standard
Lean axioms: global product-manifold equivalence, explicit space-form witnesses, sign-error
disproof and sharp repair for `eq:affine-solution-ricci-0`, complete `C^1` classification, and
FRW reduction.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### Private Calculus & Geometric Helpers -/

private lemma exists_nonzero_spatial_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [Nonempty S]
    [RiemannianBundle (fun y : S ↦ TangentSpace I y)]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ (y : S) (e₂ : TangentSpace I y), inner ℝ e₂ e₂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty S›
  have hpos : 0 < Module.finrank ℝ (TangentSpace I y) := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (by rw [(tangentSpaceCastModel I y).toLinearEquiv.finrank_eq]; exact hdim)
  have _ : Nontrivial (TangentSpace I y) :=
    (Module.finrank_pos_iff (R := ℝ) (M := TangentSpace I y)).mp hpos
  obtain ⟨e₂, he₂⟩ := exists_ne (0 : TangentSpace I y)
  exact ⟨y, e₂, inner_self_ne_zero.mpr he₂⟩

private lemma contDiffAt_two_derivs {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) :
    HasDerivAt a (deriv a t) t ∧ HasDerivAt (deriv a) (deriv (deriv a) t) t ∧
      ContinuousAt a t := by
  have hd0 := ha.differentiableAt (by simp)
  have hd1 := (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ⟨hd0.hasDerivAt, hd1.hasDerivAt, hd0.continuousAt⟩

private lemma hasDerivAt_inv_sub (t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    HasDerivAt (fun s ↦ 1 / (s - t₀)) (-(1 / (t - t₀) ^ 2)) t := by
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_id' t).sub_const t₀) hsub
  convert hd using 1
  ring

private lemma hasDerivAt_rat_sol (κ g₀ t₀ c : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    HasDerivAt (fun s ↦ -(g₀ + c * s * κ * (s - 2 * t₀)) / (s - t₀))
      ((g₀ - c * κ * t₀ ^ 2) / (t - t₀) ^ 2 - c * κ) t := by
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  have hnum : HasDerivAt (fun s ↦ -(g₀ + c * s * κ * (s - 2 * t₀)))
      (-(c * κ * (2 * t - 2 * t₀))) t := by
    have hm := (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).sub_const (2 * t₀))
    convert ((hm.const_mul (c * κ)).const_add g₀).fun_neg using 1
    · ext s; ring
    · ring
  convert hnum.fun_div ((hasDerivAt_id' t).sub_const t₀) hsub using 1
  field_simp [hsub]; ring

/-! ### Vanishing Ricci Tensor (`sec:vanishing-R`, `aff_inflation.tex:313-343`) -/

section VanishingRicci

/-- Vacuum field equations for a vanishing Ricci tensor (`aff_inflation.tex:318`):
`h' + h² = 0` and `g' + g h + 2 κ = 0`. -/
def vanishingRicciODEs (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv h t + h t ^ 2 = 0 ∧ deriv g t + g t * h t + 2 * κ = 0

theorem vanishingRicciODEs_def :
    vanishingRicciODEs = fun κ g h t ↦
      deriv h t + h t ^ 2 = 0 ∧ deriv g t + g t * h t + 2 * κ = 0 := by rfl

@[simp, grind =]
theorem vanishingRicciODEs_iff (κ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    vanishingRicciODEs κ g h t ↔
      deriv h t + h t ^ 2 = 0 ∧ deriv g t + g t * h t + 2 * κ = 0 := by rfl

/-- **Global vanishing Ricci equivalence (`sec:vanishing-R`)**: on `ℝ × S` with `dim S = 3` and
`Ric^S = 2 κ g_S`, `(cosmologicalConn 0 g h).ricciTensor = 0` iff `vanishingRicciODEs κ g h t`
holds for all `t`. -/
theorem cosmologicalConn_ricciTensor_eq_zero_iff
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
    (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor = 0 ↔
      ∀ t, vanishingRicciODEs κ g h t := by
  intro _
  constructor
  · intro hzero t
    obtain ⟨y, e₂, he₂⟩ := exists_nonzero_spatial_tangent (I := I) (S := S)
      (by rw [hdim]; norm_num : 1 ≤ Module.finrank ℝ E)
    have htt : (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y)
        ((tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0))
        ((tangentSpaceProdEquiv (t, y)).symm ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1, 0)) = 0 := by
      rw [hzero]; rfl
    have hss : (cosmologicalConn (I := I) (S := S) 0 g h).ricciTensor (t, y)
        ((tangentSpaceProdEquiv (t, y)).symm (0, e₂))
        ((tangentSpaceProdEquiv (t, y)).symm (0, e₂)) = 0 := by
      rw [hzero]; rfl
    rw [ricciTensor_cosmologicalConn_time_time hg hh hdim hRic] at htt
    rw [ricciTensor_cosmologicalConn_space_space hg hh hdim hRic] at hss
    refine ⟨by linarith, eq_zero_of_ne_zero_of_mul_right_eq_zero he₂ hss⟩
  · intro hode; funext p; ext u v
    obtain ⟨h1, h2⟩ := hode p.1
    rw [ricciTensor_cosmologicalConn_apply hg hh hdim hRic, h1, h2]; simp

/-- Concrete pure-affine vanishing-Ricci witnesses on `ℝ × ℝ³` (`κ = 0`) and `ℝ × ℍ³`
(`κ = -1`). -/
theorem cosmologicalConn_ricciTensor_eq_zero_euclidean3_and_upperHalfSpace3 :
    (let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (EuclideanSpace ℝ (Fin 3)) (fun y : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (S := EuclideanSpace ℝ (Fin 3))
      (f := 0) (g := fun _ ↦ 0) (h := fun _ ↦ 0)
      contDiff_const contDiff_const contDiff_const
    (cosmologicalConn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (S := EuclideanSpace ℝ (Fin 3)) 0 (fun _ ↦ 0) (fun _ ↦ 0)).ricciTensor = 0) ∧
    (let _ : IsManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) := IsManifold.of_le (m := ∞) le_top
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
        (fun y : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
      IsContMDiffRiemannianBundle.of_le le_top
    let _ := contMDiffCovariantDerivative_cosmologicalConn
      (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (S := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
      (f := 0) (g := fun t ↦ 2 * t) (h := fun _ ↦ 0)
      contDiff_const (contDiff_const.mul contDiff_id) contDiff_const
    (cosmologicalConn (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)))
      (S := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))
      0 (fun t ↦ 2 * t) (fun _ ↦ 0)).ricciTensor = 0) := by
  refine ⟨?_, ?_⟩
  · intro _ _
    exact (cosmologicalConn_ricciTensor_eq_zero_iff contDiff_const contDiff_const
      euclidean3_finrank euclidean3_ricciTensor).mpr fun _ ↦ by simp
  · intro _ _ _
    have _ := upperHalfSpace3_nonempty
    refine (cosmologicalConn_ricciTensor_eq_zero_iff (contDiff_const.mul contDiff_id)
      contDiff_const upperHalfSpace3_finrank upperHalfSpace3_ricciTensor).mpr fun t ↦ ?_
    have hdg : deriv (fun x ↦ (2 : ℝ) * id x) t = 2 := by
      have hd : HasDerivAt (fun x ↦ (2 : ℝ) * id x) 2 t := by
        convert (hasDerivAt_id t).const_mul (2 : ℝ) using 1
        ring
      exact hd.deriv
    rw [vanishingRicciODEs_iff, deriv_const, hdg]
    exact ⟨by norm_num, by ring⟩

/-- **Erratum residual (`eq:affine-solution-ricci-0`, `aff_inflation.tex:322`)**:
the source's formula `g(t) = -(g₀ - t κ (t - 2 t₀)) / (t - t₀)` leaves residual `4 κ` in
`g' + g h + 2 κ` for every `t ≠ t₀`. -/
theorem vanishingRicciODEs_paper_sol_residual (κ g₀ t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    let h : ℝ → ℝ := fun s ↦ 1 / (s - t₀)
    let g : ℝ → ℝ := fun s ↦ -(g₀ - s * κ * (s - 2 * t₀)) / (s - t₀)
    deriv h t + h t ^ 2 = 0 ∧ deriv g t + g t * h t + 2 * κ = 4 * κ := by
  intro h g
  have hdh : deriv h t = -(1 / (t - t₀) ^ 2) := (hasDerivAt_inv_sub t₀ ht).deriv
  have hdg : deriv g t = (g₀ + κ * t₀ ^ 2) / (t - t₀) ^ 2 + κ := by
    have hfun : g = fun s ↦ -(g₀ + (-1) * s * κ * (s - 2 * t₀)) / (s - t₀) :=
      funext fun s ↦ by ring
    rw [hfun, (hasDerivAt_rat_sol κ g₀ t₀ (-1) ht).deriv]; ring
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  refine ⟨by dsimp only [h]; rw [hdh]; field_simp [hsub]; ring, ?_⟩
  dsimp only [g, h]; rw [hdg]; field_simp [hsub]; ring

/-- **Erratum disproof (`eq:affine-solution-ricci-0`, `aff_inflation.tex:322`)**:
for any `κ ≠ 0` and `t ≠ t₀`, the source's formula fails `vanishingRicciODEs`. -/
theorem not_vanishingRicciODEs_paper_sol {κ : ℝ} (hκ : κ ≠ 0) (g₀ t₀ : ℝ) {t : ℝ}
    (ht : t ≠ t₀) :
    ¬ vanishingRicciODEs κ (fun s ↦ -(g₀ - s * κ * (s - 2 * t₀)) / (s - t₀))
      (fun s ↦ 1 / (s - t₀)) t := by
  intro hsol
  obtain ⟨_, hres⟩ := vanishingRicciODEs_paper_sol_residual κ g₀ t₀ ht
  rw [vanishingRicciODEs_iff] at hsol
  exact hκ (by linarith [hres.symm.trans hsol.2])

/-- Concrete erratum witness (`κ = 1, g₀ = 0, t₀ = 0, t = 1`) for `eq:affine-solution-ricci-0`. -/
theorem not_vanishingRicciODEs_paper_sol_witness :
    ¬ vanishingRicciODEs 1 (fun s ↦ -(0 - s * 1 * (s - 2 * 0)) / (s - 0))
      (fun s ↦ 1 / (s - 0)) 1 :=
  not_vanishingRicciODEs_paper_sol one_ne_zero 0 0 one_ne_zero

/-- **Sharp repair (`eq:affine-solution-ricci-0`, `aff_inflation.tex:322`)**:
flipping the sign to `g(t) = -(g₀ + t κ (t - 2 t₀)) / (t - t₀)` solves `vanishingRicciODEs` for
all `t ≠ t₀`. -/
theorem vanishingRicciODEs_repair (κ g₀ t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    vanishingRicciODEs κ (fun s ↦ -(g₀ + s * κ * (s - 2 * t₀)) / (s - t₀))
      (fun s ↦ 1 / (s - t₀)) t := by
  rw [vanishingRicciODEs_iff]
  have hdh := (hasDerivAt_inv_sub t₀ ht).deriv
  have hdg : deriv (fun s ↦ -(g₀ + s * κ * (s - 2 * t₀)) / (s - t₀)) t =
      (g₀ - κ * t₀ ^ 2) / (t - t₀) ^ 2 - κ := by
    have hd : HasDerivAt (fun s ↦ -(g₀ + s * κ * (s - 2 * t₀)) / (s - t₀))
        ((g₀ - κ * t₀ ^ 2) / (t - t₀) ^ 2 - κ) t := by
      convert hasDerivAt_rat_sol κ g₀ t₀ 1 ht using 2 <;> ring
    exact hd.deriv
  have hsub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
  exact ⟨by rw [hdh]; field_simp [hsub]; ring, by rw [hdg]; field_simp [hsub]; ring⟩

/-- Degenerate `h = 0` branch of `vanishingRicciODEs`: `h(t) = 0`, `g(t) = g₀ - 2 κ t`. -/
theorem vanishingRicciODEs_zero_h (κ g₀ : ℝ) (t : ℝ) :
    vanishingRicciODEs κ (fun s ↦ g₀ - 2 * κ * s) (fun _ ↦ 0) t := by
  rw [vanishingRicciODEs_iff]
  have hdg : deriv (fun s ↦ g₀ - 2 * κ * s) t = -(2 * κ) := by
    have hd : HasDerivAt (fun s ↦ g₀ - 2 * κ * s) (-(2 * κ)) t := by
      convert ((hasDerivAt_id' t).const_mul (2 * κ)).const_sub g₀ using 1
      ring
    exact hd.deriv
  rw [deriv_const, hdg]
  exact ⟨by norm_num, by ring⟩

/-- **Complete classification on nonvanishing branch (`sec:vanishing-R`)**: on any connected open
interval `s ⊆ ℝ` where `h` never vanishes, every differentiable solution of `vanishingRicciODEs`
takes the exact repaired rational form avoiding some pole `t₀ ∉ s`. -/
theorem vanishingRicciODEs_classify_ne_zero {κ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {g h : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g s) (hh : DifferentiableOn ℝ h s)
    (hh_ne : ∀ t ∈ s, h t ≠ 0) (hsol : ∀ t ∈ s, vanishingRicciODEs κ g h t) :
    ∃ t₀ g₀ : ℝ, (∀ t ∈ s, t ≠ t₀) ∧
      ∀ t ∈ s, h t = 1 / (t - t₀) ∧ g t = -(g₀ + t * κ * (t - 2 * t₀)) / (t - t₀) := by
  let φ : ℝ → ℝ := fun t ↦ (h t)⁻¹ - t
  have hφ_diff : DifferentiableOn ℝ φ s := fun t ht ↦
    ((hh t ht).fun_inv (hh_ne t ht)).fun_sub differentiableAt_id.differentiableWithinAt
  have hφ_deriv : s.EqOn (deriv φ) 0 := fun t ht ↦ by
    have hd := ((hh t ht).differentiableAt (hs_open.mem_nhds ht)).hasDerivAt.fun_inv (hh_ne t ht)
    have hode := ((vanishingRicciODEs_iff κ g h t).mp (hsol t ht)).1
    change deriv (fun r ↦ (h r)⁻¹ - r) t = 0
    rw [(hd.fun_sub (hasDerivAt_id' t)).deriv]; field_simp [hh_ne t ht]; linarith
  obtain ⟨c, hc⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn hφ_diff hφ_deriv
  let t₀ : ℝ := -c
  have h_eq : ∀ t ∈ s, t ≠ t₀ ∧ h t = 1 / (t - t₀) := fun t ht ↦ by
    have hinv : (h t)⁻¹ = t - t₀ := by dsimp only [t₀]; linarith [hc t ht]
    have hsub : t - t₀ ≠ 0 := by rw [← hinv]; exact inv_ne_zero (hh_ne t ht)
    exact ⟨sub_ne_zero.mp hsub, by rw [one_div, ← hinv, inv_inv]⟩
  let ψ : ℝ → ℝ := fun t ↦ (t - t₀) * g t + κ * t * (t - 2 * t₀)
  have hψ_diff : DifferentiableOn ℝ ψ s := fun t ht ↦
    ((differentiableAt_id.sub_const t₀).differentiableWithinAt.fun_mul (hg t ht)).fun_add
      ((differentiableAt_id.const_mul κ).fun_mul
        (differentiableAt_id.sub_const (2 * t₀))).differentiableWithinAt
  have hψ_deriv : s.EqOn (deriv ψ) 0 := fun t ht ↦ by
    have hgt := (hg t ht).differentiableAt (hs_open.mem_nhds ht)
    have hd : HasDerivAt ψ
        (1 * g t + (t - t₀) * deriv g t + (κ * (t - 2 * t₀) + κ * t * 1)) t := by
      have hm1 := ((hasDerivAt_id' t).sub_const t₀).fun_mul hgt.hasDerivAt
      have hm2 := ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).sub_const (2 * t₀))).const_mul κ
      convert hm1.fun_add hm2 using 1
      · ext r; ring
      · ring
    have hode := ((vanishingRicciODEs_iff κ g h t).mp (hsol t ht)).2
    obtain ⟨htne, hht⟩ := h_eq t ht
    rw [hht] at hode
    have hcalc : (t - t₀) * (deriv g t + g t * (1 / (t - t₀)) + 2 * κ) =
        1 * g t + (t - t₀) * deriv g t + (κ * (t - 2 * t₀) + κ * t * 1) := by
      field_simp [sub_ne_zero.mpr htne]; ring
    change deriv ψ t = 0
    rw [hd.deriv, ← hcalc, hode, mul_zero]
  obtain ⟨d, hd⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn hψ_diff hψ_deriv
  refine ⟨t₀, -d, fun t ht ↦ (h_eq t ht).1, fun t ht ↦ ⟨(h_eq t ht).2, ?_⟩⟩
  rw [eq_div_iff (sub_ne_zero.mpr (h_eq t ht).1)]; linarith [hd t ht]

private lemma vanishingRicciODEs_limit_contra {κ a b c : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) {g h : ℝ → ℝ} (hg : DifferentiableOn ℝ g s)
    (hh : DifferentiableOn ℝ h s) (hsol : ∀ t ∈ s, vanishingRicciODEs κ g h t)
    (hsub : Set.Ioo a b ⊆ s) (hne : ∀ x ∈ Set.Ioo a b, h x ≠ 0)
    (hc_mem : c ∈ s) (hzc : h c = 0) {fl : Filter ℝ} [fl.NeBot]
    (hle : fl ≤ 𝓝 c) (hmem : Set.Ioo a b ∈ fl) : False := by
  obtain ⟨t₀, _, htne, hform⟩ := vanishingRicciODEs_classify_ne_zero isOpen_Ioo
    isPreconnected_Ioo (hg.mono hsub) (hh.mono hsub) hne (fun x hx ↦ hsol x (hsub hx))
  have hcc : ContinuousAt h c := (hh c hc_mem).continuousWithinAt.continuousAt
    (hs_open.mem_nhds hc_mem)
  have ht1 : Filter.Tendsto (fun x ↦ (x - t₀) * h x) fl (𝓝 ((c - t₀) * h c)) :=
    ((continuousAt_id.sub continuousAt_const).mul hcc).tendsto.mono_left hle
  have ht2 : Filter.Tendsto (fun x ↦ (x - t₀) * h x) fl (𝓝 1) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hmem] with x hx
    rw [(hform x hx).1]; field_simp [sub_ne_zero.mpr (htne x hx)]
  have heq1 := tendsto_nhds_unique ht1 ht2
  rw [hzc, mul_zero] at heq1; norm_num at heq1

/-- **Complete classification (`sec:vanishing-R`)**: on any connected open interval `s ⊆ ℝ`,
every differentiable solution of `vanishingRicciODEs` either has `h = 0` (`g = g₀ - 2 κ t`) or
never vanishes (`h = 1 / (t - t₀)`, `g = -(g₀ + t κ (t - 2 t₀)) / (t - t₀)`). -/
theorem vanishingRicciODEs_classify {κ : ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {g h : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g s) (hh : DifferentiableOn ℝ h s)
    (hsol : ∀ t ∈ s, vanishingRicciODEs κ g h t) :
    (∃ g₀ : ℝ, ∀ t ∈ s, h t = 0 ∧ g t = g₀ - 2 * κ * t) ∨
      (∃ t₀ g₀ : ℝ, (∀ t ∈ s, t ≠ t₀) ∧
        ∀ t ∈ s, h t = 1 / (t - t₀) ∧ g t = -(g₀ + t * κ * (t - 2 * t₀)) / (t - t₀)) := by
  by_cases hzero : ∀ t ∈ s, h t = 0
  · left
    let ψ : ℝ → ℝ := fun t ↦ g t + 2 * κ * t
    have hψ_diff : DifferentiableOn ℝ ψ s := fun t ht ↦
      (hg t ht).fun_add (differentiableAt_id.const_mul (2 * κ)).differentiableWithinAt
    have hψ_deriv : s.EqOn (deriv ψ) 0 := fun t ht ↦ by
      have hd : HasDerivAt ψ (deriv g t + 2 * κ) t := by
        convert (hg t ht).differentiableAt (hs_open.mem_nhds ht) |>.hasDerivAt.fun_add
          ((hasDerivAt_id' t).const_mul (2 * κ)) using 1
        ring
      have hode := ((vanishingRicciODEs_iff κ g h t).mp (hsol t ht)).2
      rw [hzero t ht, mul_zero, add_zero] at hode
      change deriv ψ t = 0; linarith [hd.deriv, hode]
    obtain ⟨g₀, hg₀⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn hψ_diff hψ_deriv
    exact ⟨g₀, fun t ht ↦ ⟨hzero t ht, by linarith [hg₀ t ht]⟩⟩
  · push Not at hzero; obtain ⟨t₁, ht₁, hne₁⟩ := hzero
    by_cases hne_all : ∀ t ∈ s, h t ≠ 0
    · exact Or.inr (vanishingRicciODEs_classify_ne_zero hs_open hs_conn hg hh hne_all hsol)
    · exfalso; push Not at hne_all; obtain ⟨t₂, ht₂, hz₂⟩ := hne_all
      rcases lt_or_gt_of_ne (fun (heq : t₁ = t₂) ↦ hne₁ (heq ▸ hz₂)) with hlt | hlt
      · let Z := {t ∈ Set.Icc t₁ t₂ | h t = 0}
        have hIcc : Set.Icc t₁ t₂ ⊆ s := hs_conn.convex.ordConnected.out ht₁ ht₂
        have hcZ := ((hh.continuousOn.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_singleton).csInf_mem ⟨t₂, ⟨hlt.le, le_rfl⟩, hz₂⟩ ⟨t₁, fun _ hx ↦ hx.1.1⟩
        have hc_lt : t₁ < sInf Z := lt_of_le_of_ne hcZ.1.1 (fun heq ↦ hne₁ (heq ▸ hcZ.2))
        exact vanishingRicciODEs_limit_contra hs_open hg hh hsol
          (fun x hx ↦ hIcc ⟨hx.1.le, hx.2.le.trans hcZ.1.2⟩)
          (fun x hx hzx ↦ not_le_of_gt hx.2
            (csInf_le ⟨t₁, fun _ hy ↦ hy.1.1⟩ ⟨⟨hx.1.le, hx.2.le.trans hcZ.1.2⟩, hzx⟩))
          (hIcc hcZ.1) hcZ.2 nhdsWithin_le_nhds (Ioo_mem_nhdsLT hc_lt)
      · let Z := {t ∈ Set.Icc t₂ t₁ | h t = 0}
        have hIcc : Set.Icc t₂ t₁ ⊆ s := hs_conn.convex.ordConnected.out ht₂ ht₁
        have hcZ := ((hh.continuousOn.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc
          isClosed_singleton).csSup_mem ⟨t₂, ⟨le_rfl, hlt.le⟩, hz₂⟩ ⟨t₁, fun _ hx ↦ hx.1.2⟩
        have hc_lt : sSup Z < t₁ := lt_of_le_of_ne hcZ.1.2 (fun heq ↦ hne₁ (heq.symm ▸ hcZ.2))
        exact vanishingRicciODEs_limit_contra hs_open hg hh hsol
          (fun x hx ↦ hIcc ⟨hcZ.1.1.trans hx.1.le, hx.2.le⟩)
          (fun x hx hzx ↦ not_le_of_gt hx.1
            (le_csSup ⟨t₁, fun _ hy ↦ hy.1.2⟩ ⟨⟨hcZ.1.1.trans hx.1.le, hx.2.le⟩, hzx⟩))
          (hIcc hcZ.1) hcZ.2 nhdsWithin_le_nhds (Ioo_mem_nhdsGT hc_lt)

/-- FRW vanishing-Ricci ODEs (`aff_inflation.tex:329`):
`a'' = 0` and `a a'' + 2 (κ + a'²) = 0`. -/
def frwVanishingRicciODEs (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv a) t = 0 ∧ a t * deriv (deriv a) t + 2 * (κ + deriv a t ^ 2) = 0

theorem frwVanishingRicciODEs_def :
    frwVanishingRicciODEs = fun κ a t ↦
      deriv (deriv a) t = 0 ∧ a t * deriv (deriv a) t + 2 * (κ + deriv a t ^ 2) = 0 := by rfl

@[simp, grind =]
theorem frwVanishingRicciODEs_iff (κ : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    frwVanishingRicciODEs κ a t ↔
      deriv (deriv a) t = 0 ∧ a t * deriv (deriv a) t + 2 * (κ + deriv a t ^ 2) = 0 := by rfl

/-- **FRW vanishing-Ricci reduction (`aff_inflation.tex:326-330`)**:
under `h = a' / a` and `g = a a'` (`a` `C^2` at `t` with `a t ≠ 0`), `vanishingRicciODEs` holds
iff `frwVanishingRicciODEs` holds. -/
theorem vanishingRicciODEs_frw_iff {κ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (ha_ne : a t ≠ 0) :
    vanishingRicciODEs κ (fun s ↦ a s * deriv a s) (fun s ↦ deriv a s / a s) t ↔
      frwVanishingRicciODEs κ a t := by
  obtain ⟨h0, h1, _⟩ := contDiffAt_two_derivs ha
  rw [vanishingRicciODEs_iff, frwVanishingRicciODEs_iff, (h1.fun_div h0 ha_ne).deriv,
    (h0.fun_mul h1).deriv]
  have heq1 : (deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2 +
      (deriv a t / a t) ^ 2 = deriv (deriv a) t / a t := by field_simp [ha_ne]; ring
  have heq2 : deriv a t * deriv a t + a t * deriv (deriv a) t +
      a t * deriv a t * (deriv a t / a t) + 2 * κ =
      a t * deriv (deriv a) t + 2 * (κ + deriv a t ^ 2) := by field_simp [ha_ne]; ring
  rw [heq1, heq2, div_eq_zero_iff, or_iff_left ha_ne]

/-- **FRW linear solution for `κ ≤ 0` (`aff_inflation.tex:333-337`)**:
`a(t) = t √(-κ) + a₀` solves `frwVanishingRicciODEs` and yields the exact `h` and `g`. -/
theorem frwVanishingRicciODEs_linear_sol {κ : ℝ} (hκ : κ ≤ 0) (a₀ t : ℝ) :
    let a : ℝ → ℝ := fun s ↦ s * Real.sqrt (-κ) + a₀
    frwVanishingRicciODEs κ a t ∧
      (a t ≠ 0 → deriv a t / a t = Real.sqrt (-κ) / (t * Real.sqrt (-κ) + a₀) ∧
        a t * deriv a t = Real.sqrt (-κ) * (t * Real.sqrt (-κ) + a₀)) := by
  intro a
  have hda : deriv a = fun _ ↦ Real.sqrt (-κ) := funext fun s ↦
    HasDerivAt.deriv (by
      convert (((hasDerivAt_id' s).mul_const (Real.sqrt (-κ))).add_const a₀) using 1
      ring)
  have hd2 : deriv (deriv a) t = 0 := by rw [hda, deriv_const]
  have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt (neg_nonneg.mpr hκ)
  refine ⟨⟨hd2, ?_⟩, fun _ ↦ ⟨by rw [hda], by rw [hda]; dsimp only [a]; ring⟩⟩
  rw [hd2, hda, mul_zero, zero_add, hsq]; ring

/-- **Nonexistence of FRW vanishing-Ricci geometry for `κ > 0` (`aff_inflation.tex:339-342`)**. -/
theorem not_frwVanishingRicciODEs_of_pos {κ : ℝ} (hκ : 0 < κ) (a : ℝ → ℝ) (t : ℝ) :
    ¬ frwVanishingRicciODEs κ a t := by
  rintro ⟨h1, h2⟩; rw [h1, mul_zero, zero_add] at h2; nlinarith [sq_nonneg (deriv a t)]

theorem not_vanishingRicciODEs_frw_of_pos {κ : ℝ} (hκ : 0 < κ) {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (ha_ne : a t ≠ 0) :
    ¬ vanishingRicciODEs κ (fun s ↦ a s * deriv a s) (fun s ↦ deriv a s / a s) t := by
  rw [vanishingRicciODEs_frw_iff ha ha_ne]; exact not_frwVanishingRicciODEs_of_pos hκ a t

end VanishingRicci

end Papers.arxiv_2312_07312
