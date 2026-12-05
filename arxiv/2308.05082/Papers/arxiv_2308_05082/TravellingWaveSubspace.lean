module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.BanachPalais
public import Papers.arxiv_2308_05082.TorusTranslations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Travelling-Wave and Standing-Wave Actions and Fixed Subspaces on `TorusC1`

This module constructs the travelling-wave (`c ≠ 0`) and standing-wave (`c = 0`) isometric
circle actions `torusShiftAction` and `standingWaveShiftAction` on `TorusC1`, together with the
embeddings `travellingWaveOfCircle` / `standingWaveOfCircle` and linear identifications of the
symmetric subspaces `Σ` with `CircleC1 b E` (`SymmetricCriticality.tex` Section 5 and
`Appendix.tex` `\label{sec:ProofPalaisTW}`).

## Main declarations

- `Papers.arxiv_2308_05082.torusShiftAction`,
  `Papers.arxiv_2308_05082.standingWaveShiftAction`: strongly continuous periodic shift actions
  on `TorusC1`.
- `Papers.arxiv_2308_05082.travellingWaveOfCircle`,
  `Papers.arxiv_2308_05082.travellingWaveSubspaceEquivCircle`: travelling-wave profile embedding
  and linear equivalence between `CircleC1 b E` and `(torusShiftAction c b).fixedSubspace`.
- `Papers.arxiv_2308_05082.standingWaveOfCircle`,
  `Papers.arxiv_2308_05082.standingWaveSubspaceEquivCircle`: standing-wave profile embedding
  and linear equivalence between `CircleC1 b E` and `(standingWaveShiftAction b).fixedSubspace`.

## Source correspondence

* `SymmetricCriticality.tex`: `prop:PalaisTW` (lines 20–32) and `rem:PSCStandingTW`
  (lines 34–36).
* `Appendix.tex`: `sec:ProofPalaisTW` (lines 279–330).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2308_05082

/-! ### Travelling-Wave and Standing-Wave Actions on `TorusC1` -/

section TravellingWaveAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For nonzero wave speed `c ≠ 0` and spatial period `b > 0` (`0 < |b / c|`, `0 < b`), the
positive temporal period `T₀ = |b / c|` satisfies `c * T₀ = ±b`, so the shift
`(t, x) ↦ (t + s, x + c s)` defines a `T₀`-periodic strongly continuous circle isometric action
on `TorusC1 |b / c| b E`. -/
noncomputable def torusShiftAction (c b : ℝ) [Fact (0 < |b / c|)] [Fact (0 < b)] :
    CircleIsometricAction (TorusC1 |b / c| b E) where
  period := |b / c|
  period_pos := Fact.out
  act s := TorusC1.translateLIE s (c * s)
  act_zero u := by ext ⟨t, x⟩; simp
  act_add s₁ s₂ u := by
    ext ⟨t, x⟩
    simp only [TorusC1.translateLIE_apply]
    congr 1; ring_nf
  act_periodic s u := by
    have hc : c ≠ 0 := (div_ne_zero_iff.mp (abs_pos.mp (Fact.out : 0 < |b / c|))).2
    have hb : 0 < b := Fact.out
    ext ⟨t, x⟩
    simp only [TorusC1.translateLIE_apply]
    have h1 : t + (s + |b / c|) = t + s + |b / c| := by ring
    rw [h1, u.periodic_fst_apply]
    by_cases hcp : 0 < c
    · have habs : |b / c| = b / c := abs_of_pos (div_pos hb hcp)
      have h2 : x + c * (s + |b / c|) = x + c * s + b := by
        rw [habs]; field_simp [hc]; ring
      rw [h2, u.periodic_snd_apply]
    · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
      have habs : |b / c| = -(b / c) := abs_of_neg (div_neg_of_pos_of_neg hb hcn)
      have h2 : x + c * (s + |b / c|) + b = x + c * s := by
        rw [habs]; field_simp [hc]; ring
      rw [← h2, u.periodic_snd_apply]
  continuous_orbit u := TorusC1.continuous_translateLIE_orbit c u

@[simp]
theorem torusShiftAction_period (c b : ℝ) [Fact (0 < |b / c|)] [Fact (0 < b)] :
    (torusShiftAction (E := E) c b).period = |b / c| := rfl

@[simp]
theorem torusShiftAction_act (c b : ℝ) [Fact (0 < |b / c|)] [Fact (0 < b)] (s : ℝ) :
    (torusShiftAction (E := E) c b).act s = TorusC1.translateLIE s (c * s) := rfl

/-- Standing-wave time-shift action (`c = 0`, `T₀ = 1`) on `TorusC1 1 b E`. -/
noncomputable def standingWaveShiftAction (b : ℝ) [Fact (0 < b)] :
    CircleIsometricAction (TorusC1 1 b E) where
  period := 1
  period_pos := zero_lt_one
  act s := TorusC1.translateLIE s 0
  act_zero u := by ext ⟨t, x⟩; simp
  act_add s₁ s₂ u := by
    ext ⟨t, x⟩
    simp only [TorusC1.translateLIE_apply]
    congr 1; ring_nf
  act_periodic s u := by
    ext ⟨t, x⟩
    simp only [TorusC1.translateLIE_apply]
    have h1 : t + (s + 1) = t + s + 1 := by ring
    rw [h1, u.periodic_fst_apply]
  continuous_orbit u := by
    simpa using TorusC1.continuous_translateLIE_orbit (T₀ := 1) (b := b) 0 u

@[simp]
theorem standingWaveShiftAction_period (b : ℝ) [Fact (0 < b)] :
    (standingWaveShiftAction (E := E) b).period = 1 := rfl

@[simp]
theorem standingWaveShiftAction_act (b : ℝ) [Fact (0 < b)] (s : ℝ) :
    (standingWaveShiftAction (E := E) b).act s = TorusC1.translateLIE s 0 := rfl

/-- Embed a `b`-periodic profile `f : CircleC1 b E` as a travelling wave
`u(t, x) = f(x - c t)` in `TorusC1 |b / c| b E`. -/
noncomputable def travellingWaveOfCircle (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (f : CircleC1 b E) : TorusC1 |b / c| b E where
  toFun p := f (p.2 - c * p.1)
  contDiff := f.contDiff.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  periodic_fst t x := by
    by_cases hcp : 0 < c
    · have habs : |b / c| = b / c := abs_of_pos (div_pos hb hcp)
      have h : x - c * (t + |b / c|) + b = x - c * t := by
        rw [habs]; field_simp [hc]; ring
      rw [← h, f.periodic_apply]
    · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
      have habs : |b / c| = -(b / c) := abs_of_neg (div_neg_of_pos_of_neg hb hcn)
      have h : x - c * (t + |b / c|) = x - c * t + b := by
        rw [habs]; field_simp [hc]; ring
      rw [h, f.periodic_apply]
  periodic_snd t x := by
    have h : x + b - c * t = (x - c * t) + b := by ring
    rw [h, f.periodic_apply]

@[simp]
theorem travellingWaveOfCircle_apply (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (f : CircleC1 b E) (t x : ℝ) :
    travellingWaveOfCircle c b hc hb f (t, x) = f (x - c * t) := rfl

/-- Every embedded travelling wave `travellingWaveOfCircle c b hc hb f` lies in the fixed-point
subspace of `torusShiftAction c b`. -/
theorem travellingWaveOfCircle_mem_fixedSubspace (c b : ℝ) {hc : c ≠ 0} {hb : 0 < b}
    [Fact (0 < |b / c|)] [Fact (0 < b)] (f : CircleC1 b E) :
    travellingWaveOfCircle c b hc hb f ∈ (torusShiftAction c b).fixedSubspace := by
  intro s
  ext ⟨t, x⟩
  change f (x + c * s - c * (t + s)) = f (x - c * t)
  congr 1; ring

/-- Partial time derivative of `travellingWaveOfCircle c b hc hb f`:
`∂_t u(t, x) = -c • f'(x - c t)`. -/
theorem travellingWaveOfCircle_dt (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (f : CircleC1 b E) (t x : ℝ) :
    (travellingWaveOfCircle c b hc hb f).dt (t, x) = (-c) • deriv (f : ℝ → E) (x - c * t) := by
  rw [TorusC1.dt_eq_deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
  have hf : HasDerivAt (f : ℝ → E) (deriv (f : ℝ → E) (x - c * t)) (x - c * t) :=
    (f.differentiable (x - c * t)).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x - c * s))
      ((-c) • deriv (f : ℝ → E) (x - c * t)) t := by
    change HasDerivAt (⇑f ∘ fun s : ℝ ↦ x - c * s) ((-c) • deriv (f : ℝ → E) (x - c * t)) t
    simpa [neg_smul] using hf.scomp t hlin
  exact hcomp.deriv

/-- Partial spatial derivative of `travellingWaveOfCircle c b hc hb f`:
`∂_x u(t, x) = f'(x - c t)`. -/
theorem travellingWaveOfCircle_dx (c b : ℝ) (hc : c ≠ 0) (hb : 0 < b)
    (f : CircleC1 b E) (t x : ℝ) :
    (travellingWaveOfCircle c b hc hb f).dx (t, x) = deriv (f : ℝ → E) (x - c * t) := by
  rw [TorusC1.dx_eq_deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t))
  have hf : HasDerivAt (f : ℝ → E) (deriv (f : ℝ → E) (x - c * t)) (x - c * t) :=
    (f.differentiable (x - c * t)).hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ ↦ f (y - c * t)) (deriv (f : ℝ → E) (x - c * t)) x := by
    change HasDerivAt (⇑f ∘ fun y : ℝ ↦ y - c * t) (deriv (f : ℝ → E) (x - c * t)) x
    simpa using hf.scomp x hlin
  exact hcomp.deriv

/-- Linear equivalence identifying the travelling-wave fixed subspace `Σ` with `CircleC1 b E`
via `f ↦ ((t, x) ↦ f(x - c t))` and `u ↦ (ξ ↦ u(0, ξ))`. -/
noncomputable def travellingWaveSubspaceEquivCircle (c b : ℝ)
    [Fact (0 < |b / c|)] [Fact (0 < b)] :
    CircleC1 b E ≃ₗ[ℝ] (torusShiftAction (E := E) c b).fixedSubspace where
  toFun f := ⟨travellingWaveOfCircle c b
      (div_ne_zero_iff.mp (abs_pos.mp (Fact.out : 0 < |b / c|))).2 Fact.out f,
    travellingWaveOfCircle_mem_fixedSubspace c b f⟩
  invFun u :=
    { toFun := fun ξ ↦ u.1 (0, ξ)
      contDiff := u.1.contDiff.comp (contDiff_const.prodMk contDiff_id)
      periodic := fun ξ ↦ u.1.periodic_snd 0 ξ }
  left_inv f := by ext ξ; change f (ξ - c * 0) = f ξ; simp
  right_inv u := by
    ext ⟨t, x⟩
    change u.1 (0, x - c * t) = u.1 (t, x)
    have hinv := congrArg (fun w : TorusC1 |b / c| b E ↦ w (0, x - c * t)) (u.2 t)
    change u.1 (0 + t, x - c * t + c * t) = u.1 (0, x - c * t) at hinv
    have harg : (0 + t, x - c * t + c * t) = (t, x) := Prod.ext (by ring) (by ring)
    rw [harg] at hinv
    exact hinv.symm
  map_add' _ _ := by ext ⟨t, x⟩; rfl
  map_smul' _ _ := by ext ⟨t, x⟩; rfl

@[simp]
theorem travellingWaveSubspaceEquivCircle_apply (c b : ℝ) {hc : c ≠ 0} {hb : 0 < b}
    [Fact (0 < |b / c|)] [Fact (0 < b)] (f : CircleC1 b E) :
    ((travellingWaveSubspaceEquivCircle c b f :
      (torusShiftAction (E := E) c b).fixedSubspace) : TorusC1 |b / c| b E) =
      travellingWaveOfCircle c b hc hb f := rfl

@[simp]
theorem travellingWaveSubspaceEquivCircle_symm_apply (c b : ℝ)
    [Fact (0 < |b / c|)] [Fact (0 < b)]
    (u : (torusShiftAction (E := E) c b).fixedSubspace) (ξ : ℝ) :
    (travellingWaveSubspaceEquivCircle c b).symm u ξ = u.1 (0, ξ) := rfl

/-- Embed a `b`-periodic profile `f : CircleC1 b E` as a standing wave `u(t, x) = f(x)` in
`TorusC1 1 b E`. -/
def standingWaveOfCircle (b : ℝ) (f : CircleC1 b E) : TorusC1 1 b E where
  toFun p := f p.2
  contDiff := f.contDiff.comp contDiff_snd
  periodic_fst _ _ := rfl
  periodic_snd _ x := f.periodic x

@[simp]
theorem standingWaveOfCircle_apply (b : ℝ) (f : CircleC1 b E) (t x : ℝ) :
    standingWaveOfCircle b f (t, x) = f x := rfl

/-- Every embedded standing wave `standingWaveOfCircle b f` lies in the fixed-point subspace of
`standingWaveShiftAction b`. -/
theorem standingWaveOfCircle_mem_fixedSubspace (b : ℝ) [Fact (0 < b)]
    (f : CircleC1 b E) :
    standingWaveOfCircle b f ∈ (standingWaveShiftAction (E := E) b).fixedSubspace := by
  intro s
  ext ⟨t, x⟩
  change f (x + 0) = f x
  simp

/-- Partial time derivative of `standingWaveOfCircle b f` vanishes identically. -/
theorem standingWaveOfCircle_dt (b : ℝ) (f : CircleC1 b E) (t x : ℝ) :
    (standingWaveOfCircle b f).dt (t, x) = 0 := by
  rw [TorusC1.dt_eq_deriv]
  exact deriv_const t (f x)

/-- Partial spatial derivative of `standingWaveOfCircle b f` equals `f'(x)`. -/
theorem standingWaveOfCircle_dx (b : ℝ) (f : CircleC1 b E) (t x : ℝ) :
    (standingWaveOfCircle b f).dx (t, x) = deriv (f : ℝ → E) x := by
  rw [TorusC1.dx_eq_deriv]
  rfl

/-- Linear equivalence identifying the standing-wave fixed subspace `Σ` with `CircleC1 b E`. -/
noncomputable def standingWaveSubspaceEquivCircle (b : ℝ) [Fact (0 < b)] :
    CircleC1 b E ≃ₗ[ℝ] (standingWaveShiftAction (E := E) b).fixedSubspace where
  toFun f := ⟨standingWaveOfCircle b f, standingWaveOfCircle_mem_fixedSubspace b f⟩
  invFun u :=
    { toFun := fun ξ ↦ u.1 (0, ξ)
      contDiff := u.1.contDiff.comp (contDiff_const.prodMk contDiff_id)
      periodic := fun ξ ↦ u.1.periodic_snd 0 ξ }
  left_inv f := by ext ξ; rfl
  right_inv u := by
    ext ⟨t, x⟩
    change u.1 (0, x) = u.1 (t, x)
    have hinv := congrArg (fun w : TorusC1 1 b E ↦ w (0, x)) (u.2 t)
    change u.1 (0 + t, x + 0) = u.1 (0, x) at hinv
    have harg : (0 + t, x + 0) = (t, x) := Prod.ext (by ring) (by ring)
    rw [harg] at hinv
    exact hinv.symm
  map_add' _ _ := by ext ⟨t, x⟩; rfl
  map_smul' _ _ := by ext ⟨t, x⟩; rfl

@[simp]
theorem standingWaveSubspaceEquivCircle_apply (b : ℝ) [Fact (0 < b)] (f : CircleC1 b E) :
    ((standingWaveSubspaceEquivCircle b f :
      (standingWaveShiftAction (E := E) b).fixedSubspace) : TorusC1 1 b E) =
      standingWaveOfCircle b f := rfl

@[simp]
theorem standingWaveSubspaceEquivCircle_symm_apply (b : ℝ) [Fact (0 < b)]
    (u : (standingWaveShiftAction (E := E) b).fixedSubspace) (ξ : ℝ) :
    (standingWaveSubspaceEquivCircle b).symm u ξ = u.1 (0, ξ) := rfl

end TravellingWaveAction

end Papers.arxiv_2308_05082
