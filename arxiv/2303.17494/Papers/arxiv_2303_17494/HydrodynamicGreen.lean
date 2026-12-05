module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_17494.Defs

import PaperLib.Analysis.Fourier.TwistedLattice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hydrodynamic Scaling, GHD Transport, and Hydrodynamic Green's Function

Formalizes Sections 5.1–5.3 (and introductory transport equations of Section 1) of Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v1`, under standard Lean axioms:

1. **Hydrodynamic scaling and GHD transport** (§1 & §5.1–§5.2): rescaled coordinates, scaling
   predicates `IsHydrodynamicLimit` and `IsSmoothHydrodynamicLimit` with Euler-scale and short-time
   semiclassical witnesses, and transport PDEs `SatisfiesFreeGHD`, `ghdFreeSolution`, and
   `SatisfiesPotentialGHD`.
2. **Modulo-`n` delta and discrete derivative algebra** (§5.3 & §5.4.1): residue sums, norm-squared
   identities, and signed product formula for `tildeDelta` and `discreteDeriv`.
3. **Hydrodynamic limit of the Green's function (Lemma 3)**: residue decomposition `K = ⊔ K_q`,
   continuity and unit bound of `freeGreen`, uniform `O(κ √t)` diagonal error bound, non-resonant
   off-diagonal error bound away from `2 t κ α, 2 t κ β ∈ ℤ`, and integer-resonance counterexample.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`): `\label{ghdlike}` (L188–L192),
`\label{hydro}` (L738–L754), `\label{smooth}` (L760), L764, `\label{ghdeq}` (L772–L780),
`\label{hydrodynamicG}` (Lemma 3, L788–L883), `\label{gequal}` (L800), `\label{derivdetal}`
(L804–L808), `\label{kbarq}` (L819), `\label{sum1}` (L831), `\label{decompo}` (L834),
`\label{sum2}` (L865), and L914.

## Formalization Notes

In Lemma 3 (`\label{hydrodynamicG}`, L791–L796), the off-diagonal (`α ≠ β`) remainder bound
`O(κ^2 √τ / |α - β|)` requires `2 t κ α` and `2 t κ β` to stay bounded away from `ℤ`; at integer
resonances `G_t^{hydro}` jumps by `2 κ / |α - β|` while `G_t` is continuous
(`README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### 1. Hydrodynamic Scaling and GHD Transport Equations (§1 & §5.1–§5.2) -/

/-- Physical time `t = τ * T` from time scale `τ` and rescaled time `T`. -/
def rescaledTime (τ T : ℝ) : ℝ := τ * T
theorem rescaledTime_def (τ T : ℝ) : rescaledTime τ T = τ * T := by rfl
@[simp, grind =] theorem rescaledTime_apply (τ T : ℝ) : rescaledTime τ T = τ * T := by rfl

/-- Rescaled macroscopic coordinate `X = x / (τ * Λ)`. -/
def rescaledPos (τ Λ x : ℝ) : ℝ := x / (τ * Λ)
theorem rescaledPos_def (τ Λ x : ℝ) : rescaledPos τ Λ x = x / (τ * Λ) := by rfl
@[simp, grind =] theorem rescaledPos_apply (τ Λ x : ℝ) : rescaledPos τ Λ x = x / (τ * Λ) := by rfl

/-- Zero-based box floor `⌊x * κ⌋` (`κ = n / L`) locating a microscopic point `x ∈ [0, L]`. -/
def positionBoxFloor (L : ℝ) (n : ℕ) (x : ℝ) : ℤ := ⌊x * boxSpacing L n⌋
theorem positionBoxFloor_def (L : ℝ) (n : ℕ) (x : ℝ) :
    positionBoxFloor L n x = ⌊x * boxSpacing L n⌋ := by rfl
@[simp, grind =] theorem positionBoxFloor_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    positionBoxFloor L n x = ⌊x * boxSpacing L n⌋ := by rfl

/-- Every point `x` in the open spatial interval of box `b : Fin n` has `⌊x * κ⌋ = b.val`. -/
theorem positionBoxFloor_eq_of_mem_boxIoo {L : ℝ} (hL : 0 < L) {n : ℕ} {b : Fin n} {x : ℝ}
    (hx : x ∈ boxIoo L b) : positionBoxFloor L n x = b.val := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact b.elim0)
  rw [mem_boxIoo_iff] at hx
  rw [positionBoxFloor_apply, boxSpacing_apply, Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · have h1 : (b.val : ℝ) = ((b.val : ℝ) * L / (n : ℝ)) * ((n : ℝ) / L) := by
      field_simp [hL.ne', hn.ne']
    exact h1 ▸ mul_le_mul_of_nonneg_right hx.1.le (by positivity)
  · have h2 : (b.val : ℝ) + 1 = (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)) * ((n : ℝ) / L) := by
      push_cast; field_simp [hL.ne', hn.ne']
    exact h2 ▸ mul_lt_mul_of_pos_right hx.2 (by positivity)

/-- Hydrodynamic scaling regime along `l`: `(i) τ κ^2 → 0` and `(ii) τ Λ^2 → ∞`. -/
def IsHydrodynamicLimit {ι : Type*} (l : Filter ι) (τ κ Λ : ι → ℝ) : Prop :=
  Filter.Tendsto (fun i ↦ τ i * (κ i) ^ 2) l (nhds 0) ∧
    Filter.Tendsto (fun i ↦ τ i * (Λ i) ^ 2) l Filter.atTop
theorem isHydrodynamicLimit_def {ι : Type*} (l : Filter ι) (τ κ Λ : ι → ℝ) :
    IsHydrodynamicLimit l τ κ Λ = (Filter.Tendsto (fun i ↦ τ i * (κ i) ^ 2) l (nhds 0) ∧
      Filter.Tendsto (fun i ↦ τ i * (Λ i) ^ 2) l Filter.atTop) := by rfl
@[simp, grind =] theorem isHydrodynamicLimit_iff {ι : Type*} {l : Filter ι} {τ κ Λ : ι → ℝ} :
    IsHydrodynamicLimit l τ κ Λ ↔ Filter.Tendsto (fun i ↦ τ i * (κ i) ^ 2) l (nhds 0) ∧
      Filter.Tendsto (fun i ↦ τ i * (Λ i) ^ 2) l Filter.atTop := Iff.rfl

/-- Smooth hydrodynamic scaling regime: `IsHydrodynamicLimit` together with `τ κ Λ → ∞`. -/
def IsSmoothHydrodynamicLimit {ι : Type*} (l : Filter ι) (τ κ Λ : ι → ℝ) : Prop :=
  IsHydrodynamicLimit l τ κ Λ ∧ Filter.Tendsto (fun i ↦ τ i * κ i * Λ i) l Filter.atTop
theorem isSmoothHydrodynamicLimit_def {ι : Type*} (l : Filter ι) (τ κ Λ : ι → ℝ) :
    IsSmoothHydrodynamicLimit l τ κ Λ = (IsHydrodynamicLimit l τ κ Λ ∧
      Filter.Tendsto (fun i ↦ τ i * κ i * Λ i) l Filter.atTop) := by rfl
@[simp, grind =] theorem isSmoothHydrodynamicLimit_iff {ι : Type*} {l : Filter ι} {τ κ Λ : ι → ℝ} :
    IsSmoothHydrodynamicLimit l τ κ Λ ↔
      IsHydrodynamicLimit l τ κ Λ ∧ Filter.Tendsto (fun i ↦ τ i * κ i * Λ i) l Filter.atTop :=
  Iff.rfl

private lemma tendsto_add_const_atTop (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + c) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma tendsto_add_const_pow_atTop (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + c) ^ k) Filter.atTop Filter.atTop :=
  (tendsto_pow_atTop hk).comp (tendsto_add_const_atTop c)

/-- Non-vacuity witness for the **Euler-scale** smooth hydrodynamic regime: `τ → ∞`, `Λ = 1`, and
`κ = boxSpacing L n → 0`, with `κ ≤ Λ`, `τ κ^2 → 0`, `τ Λ^2 → ∞`, and `τ κ Λ → ∞`. -/
theorem exists_eulerScale_smoothHydrodynamicLimit :
    ∃ (L : ℕ → ℝ) (n : ℕ → ℕ) (τ Λ : ℕ → ℝ),
      (∀ m, 0 < L m ∧ 0 < n m ∧ boxSpacing (L m) (n m) ≤ Λ m ∧ Λ m = 1) ∧
      Filter.Tendsto τ Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ boxSpacing (L m) (n m)) Filter.atTop (nhds 0) ∧
      IsSmoothHydrodynamicLimit Filter.atTop τ (fun m ↦ boxSpacing (L m) (n m)) Λ := by
  have hp1 := tendsto_add_const_atTop 1
  have hp2 := tendsto_add_const_pow_atTop 1 (by norm_num : 2 ≠ 0)
  have hp3 := tendsto_add_const_pow_atTop 1 (by norm_num : 3 ≠ 0)
  have hp4 := tendsto_add_const_pow_atTop 1 (by norm_num : 4 ≠ 0)
  refine ⟨fun m ↦ ((m : ℝ) + 1) ^ 4, fun m ↦ m + 1, fun m ↦ ((m : ℝ) + 1) ^ 4, fun _ ↦ 1,
    fun m ↦ ⟨by positivity, Nat.succ_pos m, ?_, rfl⟩, hp4, ?_, ⟨⟨?_, by simpa using hp4⟩, ?_⟩⟩
  · rw [boxSpacing_apply, Nat.cast_add, Nat.cast_one, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
  · refine (tendsto_inv_atTop_zero.comp hp3).congr fun m ↦ ?_
    dsimp [Function.comp_def]; rw [boxSpacing_apply, Nat.cast_add, Nat.cast_one]; field_simp
  · refine (tendsto_inv_atTop_zero.comp hp2).congr fun m ↦ ?_
    dsimp [Function.comp_def]; rw [boxSpacing_apply, Nat.cast_add, Nat.cast_one]; field_simp
  · refine hp1.congr fun m ↦ ?_
    dsimp only; rw [boxSpacing_apply, Nat.cast_add, Nat.cast_one]; field_simp

/-- Non-vacuity witness for the **short-time, high-momentum semiclassical** smooth hydrodynamic
regime: `τ → 0`, `Λ → ∞` with `τ * Λ = 1`, and `κ = boxSpacing L n → ∞`. -/
theorem exists_shortTime_smoothHydrodynamicLimit :
    ∃ (L : ℕ → ℝ) (n : ℕ → ℕ) (τ Λ : ℕ → ℝ),
      (∀ m, 0 < L m ∧ 0 < n m ∧ boxSpacing (L m) (n m) ≤ Λ m ∧ τ m * Λ m = 1) ∧
      Filter.Tendsto τ Filter.atTop (nhds 0) ∧
      Filter.Tendsto Λ Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ boxSpacing (L m) (n m)) Filter.atTop Filter.atTop ∧
      IsSmoothHydrodynamicLimit Filter.atTop τ (fun m ↦ boxSpacing (L m) (n m)) Λ := by
  have hp1 := tendsto_add_const_atTop 1
  have hp3 := tendsto_add_const_pow_atTop 1 (by norm_num : 3 ≠ 0)
  refine ⟨fun _ ↦ 1, fun m ↦ m + 1, fun m ↦ (((m : ℝ) + 1) ^ 3)⁻¹, fun m ↦ ((m : ℝ) + 1) ^ 3,
    fun m ↦ ⟨one_pos, Nat.succ_pos m, ?_, inv_mul_cancel₀ (by positivity)⟩,
    tendsto_inv_atTop_zero.comp hp3, hp3, hp1.congr fun m ↦ by simp [boxSpacing_apply],
    ⟨⟨?_, hp3.congr fun m ↦ by dsimp only; field_simp⟩, ?_⟩⟩
  · rw [boxSpacing_apply, div_one, Nat.cast_add, Nat.cast_one]
    exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
  · refine (tendsto_inv_atTop_zero.comp hp1).congr fun m ↦ ?_
    dsimp [Function.comp_def]; rw [boxSpacing_apply, div_one, Nat.cast_add, Nat.cast_one]
    field_simp
  · refine hp1.congr fun m ↦ ?_
    dsimp only; rw [boxSpacing_apply, div_one, Nat.cast_add, Nat.cast_one]; field_simp

/-- Free GHD continuity equation `∂_T ρ + 2 λ ∂_X ρ = 0` for a root density `ρ X T lam`. -/
def SatisfiesFreeGHD (ρ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X T lam : ℝ, deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X = 0
theorem satisfiesFreeGHD_def (ρ : ℝ → ℝ → ℝ → ℝ) : SatisfiesFreeGHD ρ =
    (∀ X T lam : ℝ, deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X = 0) :=
  by rfl
@[simp, grind =] theorem satisfiesFreeGHD_iff {ρ : ℝ → ℝ → ℝ → ℝ} : SatisfiesFreeGHD ρ ↔
    ∀ X T lam : ℝ, deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X = 0 :=
  Iff.rfl

/-- Ballistic GHD solution `ρ_{X,T}(λ) = ρ₀(X - 2 λ T, λ)`. -/
def ghdFreeSolution (ρ₀ : ℝ → ℝ → ℝ) (X T lam : ℝ) : ℝ := ρ₀ (X - 2 * lam * T) lam
theorem ghdFreeSolution_def (ρ₀ : ℝ → ℝ → ℝ) (X T lam : ℝ) :
    ghdFreeSolution ρ₀ X T lam = ρ₀ (X - 2 * lam * T) lam := by rfl
@[simp, grind =] theorem ghdFreeSolution_apply (ρ₀ : ℝ → ℝ → ℝ) (X T lam : ℝ) :
    ghdFreeSolution ρ₀ X T lam = ρ₀ (X - 2 * lam * T) lam := by rfl
theorem ghdFreeSolution_zero (ρ₀ : ℝ → ℝ → ℝ) (X lam : ℝ) :
    ghdFreeSolution ρ₀ X 0 lam = ρ₀ X lam := by simp [ghdFreeSolution_apply]

/-- For every spatially differentiable initial profile `ρ₀`, `ghdFreeSolution ρ₀` solves
`SatisfiesFreeGHD`. -/
theorem satisfiesFreeGHD_ghdFreeSolution {ρ₀ : ℝ → ℝ → ℝ}
    (hρ₀ : ∀ lam : ℝ, Differentiable ℝ (fun X ↦ ρ₀ X lam)) :
    SatisfiesFreeGHD (ghdFreeSolution ρ₀) := by
  intro X T lam
  let g : ℝ → ℝ := fun y ↦ ρ₀ y lam
  have hg := (hρ₀ lam (X - 2 * lam * T)).hasDerivAt
  have hTi : HasDerivAt (fun T' : ℝ ↦ X - 2 * lam * T') (-(2 * lam)) T := by
    simpa using ((hasDerivAt_id T).const_mul (2 * lam)).const_sub X
  have hT : deriv (fun T' ↦ ghdFreeSolution ρ₀ X T' lam) T =
      deriv g (X - 2 * lam * T) * (-(2 * lam)) := by
    simpa [Function.comp_def, g, ghdFreeSolution_apply] using (hg.comp T hTi).deriv
  have hX : deriv (fun X' ↦ ghdFreeSolution ρ₀ X' T lam) X = deriv g (X - 2 * lam * T) * 1 := by
    simpa [Function.comp_def, g, ghdFreeSolution_apply] using
      (hg.comp X ((hasDerivAt_id X).sub_const (2 * lam * T))).deriv
  rw [hT, hX]; ring

/-- Inhomogeneous GHD equation `∂_T ρ + 2 λ ∂_X ρ = ∂_X V(X) ∂_λ ρ` in an external potential `V`. -/
def SatisfiesPotentialGHD (V : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ X T lam : ℝ, deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X =
    deriv V X * deriv (fun lam' ↦ ρ X T lam') lam
theorem satisfiesPotentialGHD_def (V : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) : SatisfiesPotentialGHD V ρ =
    (∀ X T lam : ℝ, deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X =
      deriv V X * deriv (fun lam' ↦ ρ X T lam') lam) := by rfl
@[simp, grind =] theorem satisfiesPotentialGHD_iff {V : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ → ℝ} :
    SatisfiesPotentialGHD V ρ ↔ ∀ X T lam : ℝ,
      deriv (fun T' ↦ ρ X T' lam) T + 2 * lam * deriv (fun X' ↦ ρ X' T lam) X =
        deriv V X * deriv (fun lam' ↦ ρ X T lam') lam := Iff.rfl

/-- For a constant potential `V(X) = c`, `SatisfiesPotentialGHD` reduces to `SatisfiesFreeGHD`. -/
theorem satisfiesPotentialGHD_const (c : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesPotentialGHD (fun _ ↦ c) ρ ↔ SatisfiesFreeGHD ρ := by
  simp [SatisfiesPotentialGHD, SatisfiesFreeGHD]

/-- Every stationary energy profile `ρ_{X,T}(λ) = f(λ^2 + V(X))` solves `SatisfiesPotentialGHD V`
for differentiable `V` and `f`. -/
theorem satisfiesPotentialGHD_stationary_energy {V f : ℝ → ℝ}
    (hV : Differentiable ℝ V) (hf : Differentiable ℝ f) :
    SatisfiesPotentialGHD V (fun X _ lam ↦ f (lam ^ 2 + V X)) := by
  intro X T lam
  have hfa := (hf (lam ^ 2 + V X)).hasDerivAt
  have hT : deriv (fun _ : ℝ ↦ f (lam ^ 2 + V X)) T = 0 := deriv_const T _
  have hX : deriv (fun X' ↦ f (lam ^ 2 + V X')) X = deriv f (lam ^ 2 + V X) * deriv V X := by
    simpa [Function.comp_def] using (hfa.comp X ((hV X).hasDerivAt.const_add (lam ^ 2))).deriv
  have hlam : deriv (fun lam' ↦ f (lam' ^ 2 + V X)) lam = deriv f (lam ^ 2 + V X) * (2 * lam) := by
    have hli : HasDerivAt (fun lam' : ℝ ↦ lam' ^ 2 + V X) (2 * lam) lam :=
      ((hasDerivAt_pow 2 lam).congr_deriv (by ring)).add_const (V X)
    simpa [Function.comp_def] using (hfa.comp lam hli).deriv
  rw [hT, hX, hlam]; ring

/-! ### 2. Signed Modulo-`n` Delta and Discrete Derivative Algebra (§5.3 & §5.4.1) -/

/-- Finite residue-sum representation `(1 / n) * ∑_{q : Fin n} exp(2π i (q + 1/2) j / n) = δ̃_j`. -/
theorem sum_exp_residue_eq_tildeDelta {n : ℕ} (hn : 0 < n) (j : ℤ) :
    (1 / (n : ℂ)) * ∑ q : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (((q.val : ℝ) + 1 / 2) * (j : ℝ) / (n : ℝ))) =
        tildeDelta n j := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hdvd : (n : ℤ) ∣ j
  · rcases hdvd with ⟨k, rfl⟩
    rw [tildeDelta_of_dvd hn.ne' k]
    have hterm : ∀ q : Fin n, Complex.exp (2 * Real.pi * Complex.I *
        (((q.val : ℝ) + 1 / 2) * (((n : ℤ) * k : ℤ) : ℝ) / (n : ℝ))) = (-1 : ℂ) ^ k := fun q ↦ by
      have hpow : (-1 : ℂ) ^ k =
          Complex.exp ((((q.val : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) *
            Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) := by
        rw [Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [hpow, ← Complex.exp_add]; congr 1; push_cast; field_simp [hnC]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hnC]
  · rw [tildeDelta_of_not_dvd hdvd]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (n : ℂ)))
    let c : ℂ := Complex.exp (Real.pi * Complex.I * ((j : ℂ) / (n : ℂ)))
    let g : ℕ → ℂ := fun m ↦
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) + 1 / 2) * (j : ℝ) / (n : ℝ)))
    have hrewrite : (∑ q : Fin n, g q.val) = c * ∑ m ∈ Finset.range n, ζ ^ m := by
      rw [Fin.sum_univ_eq_sum_range g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [g, c, ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; field_simp [hnC]
      ring
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨m, hm⟩
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      field_simp [hpiC, Complex.I_ne_zero, hnC] at hm'
      exact hdvd ⟨m, by exact_mod_cast (by linear_combination hm' : (j : ℂ) = (n : ℂ) * (m : ℂ))⟩
    have hζ_pow : ζ ^ n = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * Complex.I *
        ((j : ℂ) / (n : ℂ))) = (j : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I j
    have hsum0 : ∑ m ∈ Finset.range n, ζ ^ m = 0 := by
      have hmul := geom_sum_mul ζ n; rw [hζ_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
    change (1 / (n : ℂ)) * ∑ q : Fin n, g q.val = 0
    rw [hrewrite, hsum0, mul_zero, mul_zero]

/-- Finite residue-sum representation of `discreteDeriv n i j`. -/
theorem sum_exp_residue_sub_eq_discreteDeriv {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    (1 / (n : ℂ)) * ∑ q : Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        (((q.val : ℝ) + 1 / 2) * ((i - j : ℤ) : ℝ) / (n : ℝ))) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (((q.val : ℝ) + 1 / 2) / (n : ℝ)))) =
      discreteDeriv n i j := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ q : Fin n,
      Complex.exp (2 * Real.pi * Complex.I *
        (((q.val : ℝ) + 1 / 2) * ((i - j : ℤ) : ℝ) / (n : ℝ))) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (((q.val : ℝ) + 1 / 2) / (n : ℝ)))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((q.val : ℝ) + 1 / 2) * ((i - j : ℤ) : ℝ) / (n : ℝ))) -
      Complex.exp (2 * Real.pi * Complex.I *
        (((q.val : ℝ) + 1 / 2) * ((i - j - 1 : ℤ) : ℝ) / (n : ℝ))) := fun q ↦ by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; field_simp [hnC]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
  rw [sum_exp_residue_eq_tildeDelta hn (i - j), sum_exp_residue_eq_tildeDelta hn (i - j - 1),
    discreteDeriv_apply]

/-- Norm of `tildeDelta n j` for `0 < n`. -/
theorem norm_tildeDelta {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ‖tildeDelta n j‖ = if (n : ℤ) ∣ j then 1 else 0 := by
  rw [tildeDelta_def]; split_ifs with hdvd hn0
  · exact absurd hn0 hn.ne'
  · rw [norm_zpow, norm_neg, norm_one, one_zpow]
  · exact norm_zero

/-- Norm-squared of `tildeDelta n j` for `0 < n`. -/
theorem norm_tildeDelta_sq {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ‖tildeDelta n j‖ ^ 2 = if (n : ℤ) ∣ j then 1 else 0 := by
  rw [norm_tildeDelta hn]; split_ifs <;> norm_num

private lemma not_dvd_sub_one_of_dvd {n : ℕ} (hn : 2 ≤ n) {m : ℤ} (h : (n : ℤ) ∣ m) :
    ¬ ((n : ℤ) ∣ (m - 1)) := fun h1 ↦ by
  have := Int.le_of_dvd one_pos (by simpa using dvd_sub h h1 : (n : ℤ) ∣ 1); omega

/-- Norm-squared of `discreteDeriv n i j` for `2 ≤ n`. -/
theorem norm_discreteDeriv_sq {n : ℕ} (hn : 2 ≤ n) (i j : ℤ) :
    ‖discreteDeriv n i j‖ ^ 2 =
      (if (n : ℤ) ∣ (i - j) then 1 else 0) + (if (n : ℤ) ∣ (i - j - 1) then 1 else 0) := by
  have hn0 : 0 < n := by omega
  rw [discreteDeriv_apply]
  by_cases h1 : (n : ℤ) ∣ (i - j)
  · have h2 := not_dvd_sub_one_of_dvd hn h1
    rw [tildeDelta_of_not_dvd h2, sub_zero, norm_tildeDelta_sq hn0]; simp [h1, h2]
  · rw [tildeDelta_of_not_dvd h1, zero_sub, norm_neg, norm_tildeDelta_sq hn0]; simp [h1]

/-- Signed product identity for `tildeDelta n (j - ⌊x + 1/2⌋) * discreteDeriv n j ⌊x⌋` (`2 ≤ n`). -/
theorem tildeDelta_mul_discreteDeriv {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (x : ℝ) :
    tildeDelta n (j - ⌊x + 1 / 2⌋) * discreteDeriv n j ⌊x⌋ =
      if (n : ℤ) ∣ (j - ⌊x + 1 / 2⌋) then
        (if x - (⌊x + 1 / 2⌋ : ℝ) = 0 then (1 : ℂ) else (Real.sign (x - ⌊x + 1 / 2⌋) : ℂ))
      else 0 := by
  have hn0 : n ≠ 0 := by omega
  set k : ℤ := ⌊x⌋
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  have hx_lt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hsq : ∀ m : ℤ, (n : ℤ) ∣ m → tildeDelta n m * tildeDelta n m = 1 := by
    rintro _ ⟨q, rfl⟩
    rw [tildeDelta_of_dvd hn0 q, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rcases lt_or_ge (x - (k : ℝ)) (1 / 2) with hlt | hge
  · rw [show ⌊x + 1 / 2⌋ = k from Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩,
      discreteDeriv_apply]
    by_cases hdvd : (n : ℤ) ∣ (j - k)
    · rw [tildeDelta_of_not_dvd (not_dvd_sub_one_of_dvd hn hdvd), sub_zero, hsq _ hdvd]
      by_cases hx0 : x - (k : ℝ) = 0
      · simp [hdvd, hx0]
      · simp [hdvd, hx0, Real.sign_of_pos (lt_of_le_of_ne (by linarith) (Ne.symm hx0))]
    · rw [tildeDelta_of_not_dvd hdvd, zero_mul]; simp [hdvd]
  · have hfl : ⌊x + 1 / 2⌋ = k + 1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [hfl, show j - (k + 1) = j - k - 1 by omega, discreteDeriv_apply]
    by_cases hdvd : (n : ℤ) ∣ (j - k - 1)
    · have hnd : ¬ ((n : ℤ) ∣ (j - k)) := fun h ↦ not_dvd_sub_one_of_dvd hn h hdvd
      have hneg : x - ((k : ℝ) + 1) < 0 := by linarith
      rw [tildeDelta_of_not_dvd hnd, zero_sub, mul_neg, hsq _ hdvd, Int.cast_add, Int.cast_one]
      simp [hdvd, hneg.ne, Real.sign_of_neg hneg]
    · rw [tildeDelta_of_not_dvd hdvd, zero_mul]; simp [hdvd]

/-- Specialization of `tildeDelta_mul_discreteDeriv` to non-integer shifts `x ∉ ℤ`. -/
theorem tildeDelta_mul_discreteDeriv_of_not_int {n : ℕ} (hn : 2 ≤ n) (j : ℤ) {x : ℝ}
    (hx : ∀ k : ℤ, x ≠ k) :
    tildeDelta n (j - ⌊x + 1 / 2⌋) * discreteDeriv n j ⌊x⌋ =
      if (n : ℤ) ∣ (j - ⌊x + 1 / 2⌋) then (Real.sign (x - ⌊x + 1 / 2⌋) : ℂ) else 0 := by
  rw [tildeDelta_mul_discreteDeriv hn j x]
  split_ifs with h1 h2
  · exact absurd (sub_eq_zero.mp h2) (hx _)
  · rfl
  · rfl

/-! ### 3. Residue Decomposition, Continuity, and Diagonal Lemma 3 (§5.3) -/

/-- Ring momentum `2π (n k + q + 1/2) / L` in residue class `q : Fin n` (`K_q`). -/
def residueMomentum (L : ℝ) {n : ℕ} (q : Fin n) (k : ℤ) : ℝ :=
  2 * Real.pi * ((n : ℝ) * (k : ℝ) + (q.val : ℝ) + 1 / 2) / L
theorem residueMomentum_def (L : ℝ) {n : ℕ} (q : Fin n) (k : ℤ) :
    residueMomentum L q k = 2 * Real.pi * ((n : ℝ) * (k : ℝ) + (q.val : ℝ) + 1 / 2) / L := by rfl
@[simp, grind =] theorem residueMomentum_apply (L : ℝ) {n : ℕ} (q : Fin n) (k : ℤ) :
    residueMomentum L q k = 2 * Real.pi * ((n : ℝ) * (k : ℝ) + (q.val : ℝ) + 1 / 2) / L := by rfl

theorem residueMomentum_eq_ringMomentum (L : ℝ) {n : ℕ} (q : Fin n) (k : ℤ) :
    residueMomentum L q k = ringMomentum L ((n : ℤ) * k + q.val) := by
  rw [residueMomentum_apply, ringMomentum_apply]; push_cast; ring

private def residueEquiv {n : ℕ} (hn : 0 < n) : Fin n × ℤ ≃ ℤ where
  toFun p := (n : ℤ) * p.2 + p.1.val
  invFun m := (⟨(m % (n : ℤ)).toNat, by
    have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn
    have := Int.emod_nonneg m hnZ.ne'; have := Int.emod_lt_of_pos m hnZ; omega⟩, m / (n : ℤ))
  left_inv := fun ⟨q, k⟩ ↦ by
    have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn
    have hmod : ((n : ℤ) * k + q.val) % (n : ℤ) = q.val := by
      rw [Int.add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg q.val) (Nat.cast_lt.mpr q.isLt)]
    have hdiv : ((n : ℤ) * k + q.val) / (n : ℤ) = k := by
      rw [Int.add_comm, Int.add_mul_ediv_left _ _ hnZ.ne',
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg q.val) (Nat.cast_lt.mpr q.isLt), zero_add]
    ext <;> simp [hmod, hdiv]
  right_inv m := by
    have hnZ : (0 : ℤ) < n := Nat.cast_pos.mpr hn
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg m hnZ.ne'), Int.mul_ediv_add_emod]

private lemma residueTheta_mem_Ioo {n : ℕ} (q : Fin n) :
    (((q.val : ℝ) + 1 / 2) / (n : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ by subst h; exact q.elim0)
  have hq : (q.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt q.isLt
  exact ⟨by positivity, (div_lt_one hn).mpr (by linarith)⟩

private lemma exp_I_sub_exp_neg_I (u : ℝ) :
    Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (-Complex.I * (u : ℂ)) =
      2 * Complex.I * (Real.sin u : ℂ) := by
  rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
    show -Complex.I * (u : ℂ) = (-(u : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

private lemma one_sub_exp_neg_mul_one_sub_exp (θ : ℝ) :
    (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      ((4 * Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) := by
  set x : ℝ := 2 * Real.pi * θ
  rw [show -2 * Real.pi * Complex.I * (θ : ℂ) = (-(x : ℂ)) * Complex.I by
        dsimp [x]; push_cast; ring,
    show 2 * Real.pi * Complex.I * (θ : ℂ) = (x : ℂ) * Complex.I by dsimp [x]; push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have htrig : (1 - Real.cos x) ^ 2 + Real.sin x ^ 2 = 4 * Real.sin (Real.pi * θ) ^ 2 := by
    have h2 : x = 2 * (Real.pi * θ) := by dsimp [x]; ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  rw [← htrig]
  calc (1 - ((Real.cos x : ℂ) + -((Real.sin x : ℂ)) * Complex.I)) *
        (1 - ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I))
      = (((1 - Real.cos x : ℝ) : ℂ)) ^ 2 - ((Real.sin x : ℂ) ^ 2 * Complex.I ^ 2) := by
          push_cast; ring
    _ = (((1 - Real.cos x) ^ 2 + Real.sin x ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring

private lemma norm_exp_of_conj_neg {z : ℂ} (hz : starRingEnd ℂ z = -z) : ‖Complex.exp z‖ = 1 := by
  have hsq : ‖Complex.exp z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, Complex.ofReal_one, ← Complex.mul_conj,
      ← Complex.exp_conj, hz, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (Complex.exp z)])

private lemma norm_exp_sub_one_of_conj_neg {z : ℂ} (hz : starRingEnd ℂ z = -z) :
    ‖Complex.exp z - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans_eq (by rw [norm_exp_of_conj_neg hz, norm_one]; norm_num)

private lemma tendsto_sum_Icc_tsum {α : Type*} [NormedAddCommGroup α]
    {f : ℤ → α} (hf : Summable f) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m)
      Filter.atTop (nhds (∑' m : ℤ, f m)) := by
  refine hf.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun M hM m hm ↦ ?_⟩)
  have hle : m.natAbs ≤ M := le_trans (Finset.le_sup hm) hM
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma norm_tsum_le_of_sum_Icc_le {f : ℤ → ℂ} (hf : Summable f) {B : ℝ}
    (hB : ∀ M : ℕ, ‖∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m‖ ≤ B) : ‖∑' m : ℤ, f m‖ ≤ B :=
  le_of_tendsto (tendsto_sum_Icc_tsum hf).norm (Filter.Eventually.of_forall hB)

private def residuePrefactor (L : ℝ) {n : ℕ} (q : Fin n) (u w : WaveletMode n) : ℂ :=
  (((n : ℝ) / L ^ 2 *
      (4 * Real.sin (Real.pi * (((q.val : ℝ) + 1 / 2) / (n : ℝ))) ^ 2) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((q.val : ℝ) + 1 / 2) * (((boxIndex u : ℤ) - (boxIndex w : ℤ) : ℤ) : ℝ) / (n : ℝ)))

private lemma norm_residuePrefactor_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (q : Fin n) (u w : WaveletMode n) :
    ‖residuePrefactor L q u w‖ ≤ 4 * boxSpacing L n ^ 2 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [residuePrefactor, norm_mul, norm_exp_of_conj_neg (by
      simp only [map_mul, map_div₀, map_add, map_one, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal]
      ring),
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), boxSpacing_apply]
  refine (show _ ≤ (n : ℝ) / L ^ 2 * (4 * 1) by gcongr; exact Real.sin_sq_le_one _).trans_eq ?_
  field_simp [hL.ne', hnR.ne']

private lemma star_overlapKernel_mul_overlapKernel {L : ℝ} (hL : 0 < L) {n : ℕ}
    (q : Fin n) (k : ℤ) (u w : WaveletMode n) :
    starRingEnd ℂ (overlapKernel L (residueMomentum L q k) u) *
        overlapKernel L (residueMomentum L q k) w =
      residuePrefactor L q u w /
        (((modeMomentum L u - residueMomentum L q k : ℝ) : ℂ) *
          ((modeMomentum L w - residueMomentum L q k : ℝ) : ℂ)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ by subst h; exact q.elim0
  set lam : ℝ := residueMomentum L q k
  set θ : ℝ := ((q.val : ℝ) + 1 / 2) / (n : ℝ)
  have hLlam : L * lam / (n : ℝ) = 2 * Real.pi * ((k : ℝ) + θ) := by
    dsimp [lam, θ]; rw [residueMomentum_apply]; field_simp [hL.ne', hnR]; ring
  have hexp1 : Complex.exp (Complex.I * (L : ℂ) * (lam : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
    have hc := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hLlam
    have harg : Complex.I * (L : ℂ) * (lam : ℂ) / (n : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (θ : ℂ) := by
      push_cast at hc ⊢; linear_combination hc
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hexp1_conj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  set eu := starRingEnd ℂ (Complex.exp (-Complex.I * (L : ℂ) * ((boxIndex u : ℝ) / (n : ℂ)) * lam))
  set ew := Complex.exp (-Complex.I * (L : ℂ) * ((boxIndex w : ℝ) / (n : ℂ)) * lam)
  have hbox : eu * ew = Complex.exp (2 * Real.pi * Complex.I *
      (((q.val : ℝ) + 1 / 2) * (((boxIndex u : ℤ) - (boxIndex w : ℤ) : ℤ) : ℝ) / (n : ℝ))) := by
    have heu : eu = Complex.exp (Complex.I * (L : ℂ) * ((boxIndex u : ℝ) / (n : ℂ)) * lam) := by
      dsimp [eu]; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, map_div₀, map_natCast, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [heu]; dsimp [ew]; rw [← Complex.exp_add]
    set d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
    have harg : (L : ℂ) * (lam : ℂ) / (n : ℂ) = 2 * Real.pi * ((k : ℂ) + (θ : ℂ)) := by
      exact_mod_cast hLlam
    have h1 : Complex.I * (L : ℂ) * ((boxIndex u : ℂ) / (n : ℂ)) * (lam : ℂ) +
        -Complex.I * (L : ℂ) * ((boxIndex w : ℂ) / (n : ℂ)) * (lam : ℂ) =
        2 * Real.pi * Complex.I *
          ((((q.val : ℝ) + 1 / 2) * (d : ℝ) / (n : ℝ) : ℝ) : ℂ) +
        (d * k : ℤ) * (2 * Real.pi * Complex.I) := by
      have hsub : Complex.I * (L : ℂ) * ((boxIndex u : ℂ) / (n : ℂ)) * (lam : ℂ) +
          -Complex.I * (L : ℂ) * ((boxIndex w : ℂ) / (n : ℂ)) * (lam : ℂ) =
          Complex.I * (d : ℂ) * ((L : ℂ) * (lam : ℂ) / (n : ℂ)) := by
        dsimp [d]; push_cast; ring
      rw [hsub, harg]; dsimp [θ]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; push_cast; rfl
  have hpre : (-Complex.I * (Real.sqrt n : ℂ) / (L : ℂ)) *
      (Complex.I * (Real.sqrt n : ℂ) / (L : ℂ)) = (n : ℂ) / (L : ℂ) ^ 2 := by
    have hsqrt : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = (n : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
    linear_combination -((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) / (L : ℂ) ^ 2) * Complex.I_sq +
      hsqrt / (L : ℂ) ^ 2
  have hm_eq := residueMomentum_eq_ringMomentum L q k
  have hlu : (lam : ℂ) - (modeMomentum L u : ℂ) ≠ 0 := by
    have hne : lam ≠ modeMomentum L u := by
      dsimp [lam]; rw [hm_eq, modeMomentum_apply]
      exact ringMomentum_ne_boxMomentum hL.ne' n _ _
    exact sub_ne_zero.mpr (mod_cast hne)
  have hlw : (lam : ℂ) - (modeMomentum L w : ℂ) ≠ 0 := by
    have hne : lam ≠ modeMomentum L w := by
      dsimp [lam]; rw [hm_eq, modeMomentum_apply]
      exact ringMomentum_ne_boxMomentum hL.ne' n _ _
    exact sub_ne_zero.mpr (mod_cast hne)
  have hmul : (((modeMomentum L u - lam : ℝ) : ℂ) * ((modeMomentum L w - lam : ℝ) : ℂ)) =
      ((lam : ℂ) - (modeMomentum L u : ℂ)) * ((lam : ℂ) - (modeMomentum L w : ℂ)) := by
    push_cast; ring
  rw [overlapKernel_apply, overlapKernel_apply, hexp1, map_mul, map_mul, map_div₀, map_div₀,
    map_mul, map_sub, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal, hexp1_conj, hmul]
  change ((-Complex.I * (Real.sqrt n : ℂ) / (L : ℂ)) *
      ((1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ))) / ((lam : ℂ) - modeMomentum L u)) *
      eu) * ((Complex.I * (Real.sqrt n : ℂ) / (L : ℂ)) *
      ((1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) / ((lam : ℂ) - modeMomentum L w)) *
      ew) = _
  have hpref_eq : residuePrefactor L q u w =
      ((n : ℂ) / (L : ℂ) ^ 2) * ((4 * Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) * (eu * ew) := by
    rw [residuePrefactor, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow, hbox]; rfl
  rw [hpref_eq, ← hpre, ← one_sub_exp_neg_mul_one_sub_exp θ]
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp [hLC, hlu, hlw]

private lemma summable_overlapKernel_norm_sq {L : ℝ} (hL : L ≠ 0) {n : ℕ} (u : WaveletMode n) :
    Summable (fun m : ℤ ↦ ‖overlapKernel L (ringMomentum L m) u‖ ^ 2) := by
  let c : ℝ := (n : ℝ) / Real.pi ^ 2
  have hbase : Summable (fun k : ℤ ↦ (1 : ℝ) / ((k : ℝ) + 1 / 2) ^ 2) := by
    refine ((TwistedLattice.summable_exp_mul_div_add_sq (θ := 1 / 2)
      (by norm_num) (by norm_num) 0).norm).congr fun k ↦ ?_
    have hk : ((k : ℂ) + ((1 / 2 : ℝ) : ℂ)) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, norm_div, norm_one, norm_pow,
      hk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hshift := ((Equiv.subRight ((n : ℤ) * u.freq)).summable_iff.mpr hbase).mul_left c
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hshift
  rw [overlapKernel_apply]
  have hexp_num : ‖1 - Complex.exp (Complex.I * (L : ℂ) * (ringMomentum L m : ℂ) / (n : ℂ))‖ ≤
      2 := by
    rw [norm_sub_rev]
    exact norm_exp_sub_one_of_conj_neg (by
      simp only [map_mul, map_div₀, map_natCast, Complex.conj_I, Complex.conj_ofReal]; ring)
  set r : ℝ := ((m - (n : ℤ) * u.freq : ℤ) : ℝ) + 1 / 2
  have hdiff : ringMomentum L m - modeMomentum L u = 2 * Real.pi / L * r := by
    dsimp [r]; rw [ringMomentum_apply, modeMomentum_apply, boxMomentum_apply]; push_cast; ring
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have hz : (2 * (m - (n : ℤ) * u.freq) + 1 : ℤ) = 0 := by
      exact_mod_cast (by dsimp [r] at h0; push_cast at h0 ⊢; linarith :
        ((2 * (m - (n : ℤ) * u.freq) + 1 : ℤ) : ℝ) = 0)
    omega
  rw [norm_mul, norm_mul, norm_exp_of_conj_neg (by
      simp only [map_neg, map_mul, map_div₀, map_natCast, Complex.conj_I, Complex.conj_ofReal]
      ring), mul_one, norm_div, norm_div, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg n), Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hdiff, abs_mul,
    abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine (pow_le_pow_left₀ (by positivity)
    (show Real.sqrt n / |L| * (_ / (2 * Real.pi / |L| * |r|)) ≤
      Real.sqrt n / |L| * (2 / (2 * Real.pi / |L| * |r|)) by gcongr) 2).trans_eq ?_
  have habsL : |L| ≠ 0 := abs_ne_zero.mpr hL
  have hr_eq : ((Equiv.subRight ((n : ℤ) * u.freq)) m : ℝ) + 1 / 2 = r := by
    change ((m - (n : ℤ) * u.freq : ℤ) : ℝ) + 1 / 2 = r; rfl
  dsimp [c, Function.comp_def]; rw [hr_eq]
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs, mul_pow, div_pow,
    sq_abs]
  field_simp [habsL, Real.pi_ne_zero, hr_ne]
  rw [sq_abs]

private lemma norm_freeGreenTerm_le {L : ℝ} (t : ℝ) {n : ℕ} (u w : WaveletMode n) (m : ℤ) :
    ‖starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
        overlapKernel L (ringMomentum L m) w *
        Complex.exp (-Complex.I * t * (ringMomentum L m : ℂ) ^ 2)‖ ≤
      (‖overlapKernel L (ringMomentum L m) u‖ ^ 2 +
        ‖overlapKernel L (ringMomentum L m) w‖ ^ 2) / 2 := by
  rw [norm_mul, norm_exp_of_conj_neg (by
      simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring),
    mul_one, norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖overlapKernel L (ringMomentum L m) u‖ -
    ‖overlapKernel L (ringMomentum L m) w‖)]

/-- The time-dependent free Green's function `t ↦ freeGreen L t u w` is continuous on all of `ℝ`. -/
theorem continuous_freeGreen (L : ℝ) {n : ℕ} (u w : WaveletMode n) :
    Continuous (fun t : ℝ ↦ freeGreen L t u w) := by
  by_cases hL : L = 0
  · subst hL
    have hzero : (fun t : ℝ ↦ freeGreen 0 t u w) = fun _ ↦ 0 := by
      ext t; rw [freeGreen_def]; simp [overlapKernel_apply]
    rw [hzero]; exact continuous_const
  · simp_rw [freeGreen_def]
    exact continuous_tsum (fun m ↦ by fun_prop)
      (((summable_overlapKernel_norm_sq hL u).add
        (summable_overlapKernel_norm_sq hL w)).div_const 2)
      fun m t ↦ norm_freeGreenTerm_le t u w m

/-- Residue-class decomposition of `freeGreen L t u w` over `K = ⊔_{q : Fin n} K_q`. -/
theorem freeGreen_eq_sum_residue {L : ℝ} (hL : 0 < L) {n : ℕ} (t : ℝ) (u w : WaveletMode n) :
    freeGreen L t u w = ∑ q : Fin n,
      (((n : ℝ) / L ^ 2 *
          (4 * Real.sin (Real.pi * (((q.val : ℝ) + 1 / 2) / (n : ℝ))) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((q.val : ℝ) + 1 / 2) * (((boxIndex u : ℤ) - (boxIndex w : ℤ) : ℤ) : ℝ) / (n : ℝ))) *
        ∑' k : ℤ, Complex.exp (-Complex.I * t * (residueMomentum L q k : ℂ) ^ 2) /
          (((modeMomentum L u - residueMomentum L q k : ℝ) : ℂ) *
            ((modeMomentum L w - residueMomentum L q k : ℝ) : ℂ)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact u.box.elim0
  let F : ℤ → ℂ := fun m ↦ starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
    overlapKernel L (ringMomentum L m) w * Complex.exp (-Complex.I * t * (ringMomentum L m : ℂ) ^ 2)
  have hF_summ : Summable F := Summable.of_norm_bounded
    (((summable_overlapKernel_norm_sq hL.ne' u).add
      (summable_overlapKernel_norm_sq hL.ne' w)).div_const 2) (norm_freeGreenTerm_le t u w)
  have hpair : Summable (fun c : Fin n × ℤ ↦ F (residueEquiv hn c)) :=
    (residueEquiv hn).summable_iff.mpr hF_summ
  rw [freeGreen_def, ← (residueEquiv hn).tsum_eq F,
    hpair.tsum_prod' fun q ↦ hpair.comp_injective (Prod.mk_right_injective q), tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  change F ((n : ℤ) * k + q.val) = _; dsimp [F]
  rw [← residueMomentum_eq_ringMomentum L q k, star_overlapKernel_mul_overlapKernel hL q k u w,
    residuePrefactor]; push_cast; ring

private lemma spline_neg_eq {n : ℕ} (d : ℤ) (y : ℝ) :
    tildeDelta n (d + ⌊-y + 1 / 2⌋) + (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
        (tildeDelta n (d + ⌊-y⌋) - tildeDelta n (d + ⌊-y⌋ + 1)) =
      tildeDelta n (d - ⌊y + 1 / 2⌋) -
        (((y - (⌊y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) * discreteDeriv n d ⌊y⌋ := by
  set k : ℤ := ⌊y⌋
  have hk1 : (k : ℝ) ≤ y := Int.floor_le y
  have hk2 : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
  rw [discreteDeriv_apply]
  rcases eq_or_lt_of_le hk1 with hyk | hk_lt
  · rw [← hyk, show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
      show ⌊((-k : ℤ) : ℝ) + 1 / 2⌋ = -k from
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show ⌊(k : ℝ) + 1 / 2⌋ = k from Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩,
      show d + -k = d - k by omega]
    push_cast; ring
  · rw [show ⌊-y⌋ = -k - 1 from
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show d + (-k - 1) + 1 = d - k by omega, show d + (-k - 1) = d - k - 1 by omega]
    rcases lt_trichotomy (y - (k : ℝ)) (1 / 2) with hlt | heq | hgt
    · rw [show ⌊-y + 1 / 2⌋ = -k from
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show ⌊y + 1 / 2⌋ = k from Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩,
        show d + -k = d - k by omega]; push_cast; ring
    · rw [show ⌊-y + 1 / 2⌋ = -k from
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show ⌊y + 1 / 2⌋ = k + 1 from
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show y = (k : ℝ) + 1 / 2 by linarith, show d + -k = d - k by omega,
        show d - (k + 1) = d - k - 1 by omega]; push_cast; ring
    · rw [show ⌊-y + 1 / 2⌋ = -k - 1 from
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show ⌊y + 1 / 2⌋ = k + 1 from
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
        show d + (-k - 1) = d - k - 1 by omega, show d - (k + 1) = d - k - 1 by omega]
      push_cast; ring

private def diagRemSummand (L t : ℝ) {n : ℕ} (q : Fin n) (u : WaveletMode n) (m : ℤ) : ℂ :=
  let μ : ℝ := 2 * Real.pi * boxSpacing L n * ((m : ℝ) + ((q.val : ℝ) + 1 / 2) / (n : ℝ))
  (Complex.exp (-Complex.I * t * (μ : ℂ) ^ 2) - 1) *
    Complex.exp (-2 * Complex.I * t * (modeMomentum L u : ℂ) * (μ : ℂ)) / (μ : ℂ) ^ 2

private lemma summable_diagRemSummand (L t : ℝ) {n : ℕ}
    (q : Fin n) (u : WaveletMode n) : Summable (diagRemSummand L t q u) := by
  set θ : ℝ := ((q.val : ℝ) + 1 / 2) / (n : ℝ)
  set κ : ℝ := boxSpacing L n
  have hθ := residueTheta_mem_Ioo q
  have hbase : Summable (fun m : ℤ ↦ (1 : ℝ) / ((m : ℝ) + θ) ^ 2) := by
    refine ((TwistedLattice.summable_exp_mul_div_add_sq hθ.1 hθ.2 0).norm).congr fun m ↦ ?_
    have hm : ((m : ℂ) + (θ : ℂ)) = (((m : ℝ) + θ : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, norm_div, norm_one, norm_pow,
      hm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine Summable.of_norm_bounded (hbase.mul_left (2 / (2 * Real.pi * κ) ^ 2)) fun m ↦ ?_
  dsimp [diagRemSummand]; set μ : ℝ := 2 * Real.pi * κ * ((m : ℝ) + θ)
  have he1 : ‖Complex.exp (-Complex.I * t * (μ : ℂ) ^ 2) - 1‖ ≤ 2 :=
    norm_exp_sub_one_of_conj_neg (by
      simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring)
  rw [norm_div, norm_mul, norm_exp_of_conj_neg (by
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring),
    mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show μ ^ 2 = (2 * Real.pi * κ) ^ 2 * ((m : ℝ) + θ) ^ 2 by dsimp [μ]; ring]
  exact (show _ / _ ≤ 2 / ((2 * Real.pi * κ) ^ 2 * ((m : ℝ) + θ) ^ 2) by gcongr).trans_eq
    (div_mul_eq_div_mul_one_div _ _ _)

private lemma freeGreen_sub_hydroGreen_of_freq_eq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (t : ℝ) {u w : WaveletMode n} (hfreq : u.freq = w.freq) :
    freeGreen L t u w - hydroGreen L t u w = ∑ q : Fin n,
      residuePrefactor L q u w * Complex.exp (-Complex.I * t * (modeMomentum L u : ℂ) ^ 2) *
        ∑' m : ℤ, diagRemSummand L t q u m := by
  set κ : ℝ := boxSpacing L n
  set α : ℝ := modeMomentum L u
  set d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
  set y : ℝ := 2 * t * κ * α
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hαβ : modeMomentum L w = α := by
    dsimp [α]; rw [modeMomentum_apply, modeMomentum_apply, hfreq]
  have hκL : (n : ℝ) / L ^ 2 = κ ^ 2 / (n : ℝ) := by
    dsimp [κ]; rw [boxSpacing_apply]; field_simp [hL.ne', hnR.ne']
  let eqExp : Fin n → ℤ → ℂ := fun q j ↦
    Complex.exp (2 * Real.pi * Complex.I * (((q.val : ℝ) + 1 / 2) * (j : ℝ) / (n : ℝ)))
  have hsum_eqExp : ∀ j : ℤ, ∑ q : Fin n, eqExp q j = (n : ℂ) * tildeDelta n j := fun j ↦ by
    rw [← sum_exp_residue_eq_tildeDelta hn j]; dsimp [eqExp]
    rw [← mul_assoc, mul_one_div_cancel hnC, one_mul]
  let lead : Fin n → ℂ := fun q ↦
    Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * (1 / (n : ℂ)) *
      (eqExp q (d + ⌊-y + 1 / 2⌋) +
        (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) * (eqExp q (d + ⌊-y⌋) - eqExp q (d + ⌊-y⌋ + 1)))
  have hlead : ∑ q : Fin n, lead q = hydroGreen L t u w := by
    have hsum : ∑ q : Fin n, lead q = Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
        (tildeDelta n (d + ⌊-y + 1 / 2⌋) + (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
          (tildeDelta n (d + ⌊-y⌋) - tildeDelta n (d + ⌊-y⌋ + 1))) := by
      simp only [lead, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hsum_eqExp]; field_simp [hnC]
    rw [hsum, spline_neg_eq d y, hydroGreen_of_freq_eq L t hfreq]
  rw [freeGreen_eq_sum_residue hL t u w, ← hlead, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [residuePrefactor, hαβ, hκL]
  set θ : ℝ := ((q.val : ℝ) + 1 / 2) / (n : ℝ)
  set s : ℝ := Real.sin (Real.pi * θ)
  set x0 : ℝ := -4 * Real.pi * t * κ * α
  have hθ : 0 < θ ∧ θ < 1 := residueTheta_mem_Ioo q
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right hpi hθ.2)).ne'
  let μ : ℤ → ℝ := fun m ↦ 2 * Real.pi * κ * ((m : ℝ) + θ)
  have hshift : (∑' k : ℤ, Complex.exp (-Complex.I * t * (residueMomentum L q k : ℂ) ^ 2) /
      (((α - residueMomentum L q k : ℝ) : ℂ) * ((α - residueMomentum L q k : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * ((1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2) *
        (∑' m : ℤ, Complex.exp (Complex.I * (x0 : ℂ) * ((m : ℂ) + (θ : ℂ))) /
          ((m : ℂ) + (θ : ℂ)) ^ 2) + ∑' m : ℤ, diagRemSummand L t q u m) := by
    have hs1 : Summable (fun m : ℤ ↦ 1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2 *
        (Complex.exp (Complex.I * (x0 : ℂ) * ((m : ℂ) + (θ : ℂ))) / ((m : ℂ) + (θ : ℂ)) ^ 2)) :=
      (TwistedLattice.summable_exp_mul_div_add_sq (θ := θ) hθ.1 hθ.2 x0).mul_left _
    have hs2 := summable_diagRemSummand L t q u
    rw [← (Equiv.addRight u.freq).tsum_eq, ← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hres : residueMomentum L q (m + u.freq) = α + μ m := by
      dsimp [α, μ, κ, θ]; rw [modeMomentum_apply, boxMomentum_apply, boxSpacing_apply,
        residueMomentum_apply]; push_cast; field_simp [hL.ne', hnR.ne']; ring
    have hmθ : ((m : ℂ) + (θ : ℂ)) ≠ 0 := fun h0 ↦ by
      have hre : (m : ℝ) + θ = 0 := by simpa using congrArg Complex.re h0
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hθ.2] : (-1 : ℝ) < m)
      have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by omega)
      linarith [hθ.1]
    have hc0 : ((2 * Real.pi * κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hexp_sq : Complex.exp (-Complex.I * t * (((α + μ m : ℝ) : ℂ)) ^ 2) =
        Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
          (Complex.exp (Complex.I * (x0 : ℂ) * ((m : ℂ) + (θ : ℂ))) +
            (Complex.exp (-Complex.I * t * (μ m : ℂ) ^ 2) - 1) *
              Complex.exp (-2 * Complex.I * t * (α : ℂ) * (μ m : ℂ))) := by
      rw [show Complex.I * (x0 : ℂ) * ((m : ℂ) + (θ : ℂ)) =
        -2 * Complex.I * t * (α : ℂ) * (μ m : ℂ) by dsimp [x0, μ]; push_cast; ring]
      trans Complex.exp (-Complex.I * t * (α : ℂ) ^ 2 +
          -2 * Complex.I * t * (α : ℂ) * (μ m : ℂ) + -Complex.I * t * (μ m : ℂ) ^ 2)
      · congr 1; push_cast; ring
      · rw [Complex.exp_add, Complex.exp_add]; ring
    change Complex.exp (-Complex.I * t * (residueMomentum L q (m + u.freq) : ℂ) ^ 2) /
        (((α - residueMomentum L q (m + u.freq) : ℝ) : ℂ) *
          ((α - residueMomentum L q (m + u.freq) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
        (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2 *
          (Complex.exp (Complex.I * (x0 : ℂ) * ((m : ℂ) + (θ : ℂ))) / ((m : ℂ) + (θ : ℂ)) ^ 2) +
          (Complex.exp (-Complex.I * t * (μ m : ℂ) ^ 2) - 1) *
            Complex.exp (-2 * Complex.I * t * (α : ℂ) * (μ m : ℂ)) / (μ m : ℂ) ^ 2)
    rw [hres, hexp_sq, show (((α - (α + μ m) : ℝ) : ℂ) * ((α - (α + μ m) : ℝ) : ℂ)) =
        (μ m : ℂ) ^ 2 by push_cast; ring, mul_div_assoc, add_div,
      show (μ m : ℂ) ^ 2 = ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2 * ((m : ℂ) + (θ : ℂ)) ^ 2 by
        dsimp [μ]; push_cast; ring]
    field_simp [hc0, hmθ]
  rw [hshift, TwistedLattice.tsum_exp_mul_div_add_sq (θ := θ) hθ.1 hθ.2 x0,
    show x0 / (2 * Real.pi) = -y by dsimp [x0, y]; field_simp [hpi.ne']; ring,
    show (x0 : ℂ) - 2 * Real.pi * (⌊-y + 1 / 2⌋ : ℂ) =
      -2 * Real.pi * (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) by dsimp [x0, y]; push_cast; ring,
    show Real.sin (Real.pi * θ) = s by rfl]
  have hsin_exp : -2 * Complex.I * (s : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((⌊-y⌋ : ℂ) + 1 / 2)) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (⌊-y⌋ : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (((⌊-y⌋ + 1 : ℤ) : ℂ))) := by
    have hmul : -(Complex.exp (Complex.I * ((Real.pi * θ : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((Real.pi * θ : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((⌊-y⌋ : ℂ) + 1 / 2)) =
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (⌊-y⌋ : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (((⌊-y⌋ + 1 : ℤ) : ℂ))) := by
      rw [neg_sub, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> · congr 1; push_cast; ring
    rw [exp_I_sub_exp_neg_I] at hmul; dsimp [s]; linear_combination hmul
  have hexp_add_int : ∀ a b : ℤ,
      eqExp q a * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (b : ℂ)) = eqExp q (a + b) := by
    intro a b; dsimp [eqExp, θ]; rw [← Complex.exp_add]; congr 1
    push_cast; field_simp [hnC]
  set pref : ℂ := (((κ ^ 2 / (n : ℝ) * (4 * s ^ 2) : ℝ) : ℂ))
  have h1 : pref * (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2) * ((Real.pi : ℂ) / (s : ℂ)) ^ 2 =
      1 / (n : ℂ) := by
    dsimp [pref]; push_cast
    field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hpi.ne', Complex.ofReal_ne_zero.mpr hκ.ne', hnC]
    ring
  have h2 : pref * (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2) *
      (Complex.I * (Real.pi : ℂ) / (s : ℂ) * (-2 * (Real.pi : ℂ))) =
      (1 / (n : ℂ)) * (-2 * Complex.I * (s : ℂ)) := by
    dsimp [pref]; push_cast
    field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hpi.ne', Complex.ofReal_ne_zero.mpr hκ.ne', hnC]
    ring
  change pref * eqExp q d * _ - lead q =
    pref * eqExp q d * Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * _
  suffices hlead_eq : pref * eqExp q d * (Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
      (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2 *
        (((Real.pi : ℂ) / (s : ℂ)) ^ 2 *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (⌊-y + 1 / 2⌋ : ℂ)) +
          Complex.I * (Real.pi : ℂ) / (s : ℂ) *
            (-2 * Real.pi * (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((⌊-y⌋ : ℂ) + 1 / 2))))) = lead q by
    linear_combination hlead_eq
  dsimp [lead]
  trans Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
      ((pref * (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2) * ((Real.pi : ℂ) / (s : ℂ)) ^ 2) *
        (eqExp q d * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (⌊-y + 1 / 2⌋ : ℂ))) +
        (pref * (1 / ((2 * Real.pi * κ : ℝ) : ℂ) ^ 2) *
          (Complex.I * (Real.pi : ℂ) / (s : ℂ) * (-2 * (Real.pi : ℂ)))) *
        (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) * eqExp q d *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((⌊-y⌋ : ℂ) + 1 / 2)))
  · ring
  · rw [h1, h2, hexp_add_int d ⌊-y + 1 / 2⌋]
    trans Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * (1 / (n : ℂ)) *
        (eqExp q (d + ⌊-y + 1 / 2⌋) + (((y + (⌊-y + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
          (eqExp q d * (-2 * Complex.I * (s : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((⌊-y⌋ : ℂ) + 1 / 2)))))
    · ring
    · rw [hsin_exp, mul_sub, hexp_add_int d ⌊-y⌋, hexp_add_int d (⌊-y⌋ + 1),
        show d + (⌊-y⌋ + 1) = d + ⌊-y⌋ + 1 by omega]

/-- Unit `ℓ²` norm of `m ↦ overlapKernel L (ringMomentum L m) u` for `0 < L`. -/
theorem tsum_overlapKernel_norm_sq {L : ℝ} (hL : 0 < L) {n : ℕ} (u : WaveletMode n) :
    ∑' m : ℤ, ‖overlapKernel L (ringMomentum L m) u‖ ^ 2 = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact u.box.elim0
  have hsub := freeGreen_sub_hydroGreen_of_freq_eq hL hn 0 (rfl : u.freq = u.freq)
  have hrem0 : ∀ q : Fin n, (∑' m : ℤ, diagRemSummand L 0 q u m) = 0 := fun q ↦ by
    convert tsum_zero with m; simp [diagRemSummand]
  simp_rw [hrem0, mul_zero, Finset.sum_const_zero] at hsub
  have hfg0 : freeGreen L 0 u u = hydroGreen L 0 u u := sub_eq_zero.mp hsub
  have hhg0 : hydroGreen L 0 u u = 1 := by
    have hfl : (⌊(2⁻¹ : ℝ)⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hydroGreen_of_freq_eq L 0 rfl]; simp [hfl]
  have hlhs : freeGreen L 0 u u =
      ((∑' m : ℤ, ‖overlapKernel L (ringMomentum L m) u‖ ^ 2 : ℝ) : ℂ) := by
    rw [freeGreen_def, Complex.ofReal_tsum]; refine tsum_congr fun m ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs, hhg0] at hfg0
  exact Complex.ofReal_injective (by simpa using hfg0)

private lemma norm_freeGreen_le_one_aux {L : ℝ} (hL : 0 < L) {n : ℕ} (t : ℝ) (u w : WaveletMode n) :
    ‖freeGreen L t u w‖ ≤ 1 := by
  have hsu := summable_overlapKernel_norm_sq hL.ne' u
  have hsw := summable_overlapKernel_norm_sq hL.ne' w
  have hdom := (hsu.add hsw).div_const 2
  have hs := Summable.of_norm_bounded hdom (norm_freeGreenTerm_le t u w)
  rw [freeGreen_def]
  refine ((norm_tsum_le_tsum_norm hs.norm).trans
    (Summable.tsum_le_tsum (norm_freeGreenTerm_le t u w) hs.norm hdom)).trans_eq ?_
  rw [tsum_div_const, hsu.tsum_add hsw, tsum_overlapKernel_norm_sq hL u,
    tsum_overlapKernel_norm_sq hL w]; norm_num

private lemma sum_Icc_inv_sq_tail_le (N M : ℕ) :
    (∑ k ∈ Finset.Icc (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 / ((N : ℝ) + 1) := by
  have htel : ∀ K : ℕ, (∑ j ∈ Finset.range K,
      ((1 : ℝ) / ((N : ℝ) + (j : ℝ) + 1 / 2) - 1 / ((N : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 / 2))) =
      1 / ((N : ℝ) + 1 / 2) - 1 / ((N : ℝ) + (K : ℝ) + 1 / 2) := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rcases lt_or_ge M (N + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hbij : (∑ k ∈ Finset.Icc (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2) =
        ∑ j ∈ Finset.range (M - N), (1 : ℝ) / ((N + 1 + j : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - (N + 1)) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun j hj ↦ ⟨N + 1 + j, ?_, by omega⟩) fun k hk ↦ ?_
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hk; congr 2; exact_mod_cast (show k = N + 1 + (k - (N + 1)) by omega)
    rw [hbij]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((htel (M - N)).le.trans ?_)
    · have ha : (0 : ℝ) < (N : ℝ) + (j : ℝ) + 1 / 2 := by positivity
      rw [show (1 : ℝ) / ((N : ℝ) + (j : ℝ) + 1 / 2) -
          1 / ((N : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 / 2) =
          1 / (((N : ℝ) + (j : ℝ) + 1 / 2) * ((N : ℝ) + (j : ℝ) + 3 / 2)) by
            push_cast; field_simp [ha.ne']; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    · have h1 : (1 : ℝ) / ((N : ℝ) + 1 / 2) ≤ 2 / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
      linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + ((M - N : ℕ) : ℝ) + 1 / 2) by positivity]

/-- **Lemma 3 (diagonal case `u.freq = w.freq`, `α = β`)**: explicit uniform hydrodynamic error
bound `‖freeGreen L t u w - hydroGreen L t u w‖ ≤ 18 * boxSpacing L n * √t` for all `0 < L`,
`0 < n`, and `0 ≤ t`. -/
theorem norm_freeGreen_sub_hydroGreen_of_freq_eq_le {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) {u w : WaveletMode n} (hfreq : u.freq = w.freq) :
    ‖freeGreen L t u w - hydroGreen L t u w‖ ≤ 18 * boxSpacing L n * Real.sqrt t := by
  set κ : ℝ := boxSpacing L n
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.sqrt_zero, mul_zero, freeGreen_sub_hydroGreen_of_freq_eq hL hn 0 hfreq]
    have h0 : ∀ q : Fin n, (∑' m : ℤ, diagRemSummand L 0 q u m) = 0 := fun q ↦ by
      convert tsum_zero with m; simp [diagRemSummand]
    simp [h0]
  · rcases le_or_gt 1 (κ * Real.sqrt t) with hbig | hsmall
    · have hhg : ‖hydroGreen L t u w‖ ≤ 2 := by
        rw [hydroGreen_of_freq_eq L t hfreq]
        set y : ℝ := 2 * t * κ * modeMomentum L u
        set d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
        have hy : |y - (⌊y + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr
          ⟨by linarith [Int.floor_le (y + 1 / 2)], by linarith [Int.lt_floor_add_one (y + 1 / 2)]⟩
        have htd : ∀ j : ℤ, ‖tildeDelta n j‖ ≤ 1 := fun j ↦ by
          rw [norm_tildeDelta hn]; split_ifs <;> norm_num
        rw [norm_mul, norm_exp_of_conj_neg (by
            simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring),
          one_mul, discreteDeriv_apply]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hd2 := (norm_sub_le (tildeDelta n (d - ⌊y⌋)) (tildeDelta n (d - ⌊y⌋ - 1))).trans
          (by linarith [htd (d - ⌊y⌋), htd (d - ⌊y⌋ - 1)] : _ ≤ (2 : ℝ))
        nlinarith [htd (d - ⌊y + 1 / 2⌋), abs_nonneg (y - (⌊y + 1 / 2⌋ : ℝ))]
      calc ‖freeGreen L t u w - hydroGreen L t u w‖
        ≤ 1 + 2 := (norm_sub_le _ _).trans (add_le_add (norm_freeGreen_le_one_aux hL t u w) hhg)
        _ ≤ 18 * κ * Real.sqrt t := by linarith
    · rw [freeGreen_sub_hydroGreen_of_freq_eq hL hn t hfreq]
      have hq_bound : ∀ q : Fin n,
          ‖residuePrefactor L q u w * Complex.exp (-Complex.I * t * (modeMomentum L u : ℂ) ^ 2) *
              ∑' m : ℤ, diagRemSummand L t q u m‖ ≤ (18 / (n : ℝ)) * κ * Real.sqrt t := by
        intro q
        set θ : ℝ := ((q.val : ℝ) + 1 / 2) / (n : ℝ)
        have hθ := residueTheta_mem_Ioo q
        let N0 : ℕ := ⌊1 / (2 * Real.pi * κ * Real.sqrt t)⌋₊
        have hN0_lt : 1 / (2 * Real.pi * κ * Real.sqrt t) < (N0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hN0_le : (N0 : ℝ) ≤ 1 / (2 * Real.pi * κ * Real.sqrt t) :=
          Nat.floor_le (by positivity)
        let cTail : ℝ := 2 / (2 * Real.pi * κ) ^ 2
        have hcTail_pos : 0 < cTail := by dsimp [cTail]; positivity
        have htsum : ‖∑' m : ℤ, diagRemSummand L t q u m‖ ≤
            (2 * (N0 : ℝ) + 2) * t + 2 * (cTail * (2 / ((N0 : ℝ) + 1))) := by
          refine norm_tsum_le_of_sum_Icc_le (summable_diagRemSummand L t q u) fun M ↦ ?_
          let μ : ℤ → ℝ := fun m ↦ 2 * Real.pi * κ * ((m : ℝ) + θ)
          let gPos : ℤ → ℝ := fun m ↦ if (N0 : ℤ) + 1 ≤ m then cTail * (1 / (m : ℝ) ^ 2) else 0
          let gNeg : ℤ → ℝ := fun m ↦
            if m ≤ -((N0 : ℤ) + 2) then cTail * (1 / ((-m - 1 : ℤ) : ℝ) ^ 2) else 0
          have hterm : ∀ m : ℤ, ‖diagRemSummand L t q u m‖ ≤
              (if m ∈ Finset.Icc (-((N0 : ℤ) + 1)) (N0 : ℤ) then t else 0) + gPos m + gNeg m := by
            intro m
            change ‖(Complex.exp (-Complex.I * t * (μ m : ℂ) ^ 2) - 1) *
              Complex.exp (-2 * Complex.I * t * (modeMomentum L u : ℂ) * (μ m : ℂ)) /
              (μ m : ℂ) ^ 2‖ ≤ _
            have hμ_ne : μ m ≠ 0 := by
              dsimp [μ]; refine mul_ne_zero (by positivity) fun h0 ↦ ?_
              have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hθ.2] : (-1 : ℝ) < m)
              have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by omega)
              linarith [hθ.1]
            rw [norm_div, norm_mul, norm_exp_of_conj_neg (by
                simp only [map_neg, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring),
              mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have hgP0 : 0 ≤ gPos m := by dsimp [gPos]; split_ifs <;> positivity
            have hgN0 : 0 ≤ gNeg m := by dsimp [gNeg]; split_ifs <;> positivity
            by_cases hmid : m ∈ Finset.Icc (-((N0 : ℤ) + 1)) (N0 : ℤ)
            · have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * (μ m) ^ 2))
              rw [show Complex.I * ((-(t * (μ m) ^ 2) : ℝ) : ℂ) =
                -Complex.I * t * (μ m : ℂ) ^ 2 by push_cast; ring,
                Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
              have hlin := (div_le_iff₀ (sq_pos_of_ne_zero hμ_ne)).mpr h1
              simp only [hmid, ↓reduceIte]; linarith
            · have he_two : ‖Complex.exp (-Complex.I * t * (μ m : ℂ) ^ 2) - 1‖ ≤ 2 :=
                norm_exp_sub_one_of_conj_neg (by
                  simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring)
              simp only [hmid, ↓reduceIte, zero_add]; rw [Finset.mem_Icc] at hmid
              rcases lt_or_ge m (-((N0 : ℤ) + 1)) with hlt | hge
              · have hm_le : m ≤ -((N0 : ℤ) + 2) := by omega
                have hk_pos : (1 : ℝ) ≤ ((-m - 1 : ℤ) : ℝ) := by
                  exact_mod_cast (by omega : 1 ≤ -m - 1)
                have hμ_ge : 2 * Real.pi * κ * ((-m - 1 : ℤ) : ℝ) ≤ |μ m| := by
                  dsimp [μ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * κ)]
                  have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
                  rw [abs_of_neg (by linarith [hθ.2])]
                  exact mul_le_mul_of_nonneg_left (by push_cast; linarith [hθ.2]) (by positivity)
                have hsq := pow_le_pow_left₀ (by positivity) hμ_ge 2; rw [sq_abs] at hsq
                have hle_t := (div_le_div_of_nonneg_right he_two (sq_nonneg _)).trans
                  ((div_le_div_of_nonneg_left zero_le_two (by positivity) hsq).trans_eq
                    (by dsimp [cTail]; ring : _ = cTail * (1 / ((-m - 1 : ℤ) : ℝ) ^ 2)))
                have hgN : gNeg m = cTail * (1 / ((-m - 1 : ℤ) : ℝ) ^ 2) :=
                  ite_eq_left_iff.mpr fun h ↦ absurd hm_le h
                linarith
              · have hm_ge : (N0 : ℤ) + 1 ≤ m := by omega
                have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
                have hμ_ge : 2 * Real.pi * κ * (m : ℝ) ≤ |μ m| := by
                  dsimp [μ]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * κ),
                    abs_of_pos (by linarith [hθ.1])]
                  exact mul_le_mul_of_nonneg_left (by linarith [hθ.1]) (by positivity)
                have hsq := pow_le_pow_left₀ (by positivity) hμ_ge 2; rw [sq_abs] at hsq
                have hle_t := (div_le_div_of_nonneg_right he_two (sq_nonneg _)).trans
                  ((div_le_div_of_nonneg_left zero_le_two (by positivity) hsq).trans_eq
                    (by dsimp [cTail]; ring : _ = cTail * (1 / (m : ℝ) ^ 2)))
                have hgP : gPos m = cTail * (1 / (m : ℝ) ^ 2) :=
                  ite_eq_left_iff.mpr fun h ↦ absurd hm_ge h
                linarith
          have hs_mid : (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
              if m ∈ Finset.Icc (-((N0 : ℤ) + 1)) (N0 : ℤ) then t else 0) ≤
              (2 * (N0 : ℝ) + 2) * t := by
            rw [Finset.sum_ite_mem]
            refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ ht_pos.le).trans_eq ?_
            rw [Finset.sum_const, Int.card_Icc,
              show ((N0 : ℤ) + 1 - -((N0 : ℤ) + 1)).toNat = 2 * N0 + 2 by omega, nsmul_eq_mul]
            push_cast; ring
          have hs_pos : (∑ m ∈ Finset.Icc (-(M : ℤ)) M, gPos m) ≤
              cTail * (2 / ((N0 : ℝ) + 1)) := by
            dsimp [gPos]; rw [← Finset.sum_filter]
            have hsub : ((Finset.Icc (-(M : ℤ)) M).filter fun m : ℤ ↦ (N0 : ℤ) + 1 ≤ m) ⊆
                (Finset.Icc (N0 + 1) M).image Nat.cast := fun m hm ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_image]
              exact ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Int.toNat_of_nonneg (by omega)⟩
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
            rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
            simp only [Int.cast_natCast, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le N0 M) hcTail_pos.le
          have hs_neg : (∑ m ∈ Finset.Icc (-(M : ℤ)) M, gNeg m) ≤
              cTail * (2 / ((N0 : ℝ) + 1)) := by
            dsimp [gNeg]; rw [← Finset.sum_filter]
            have hsub : ((Finset.Icc (-(M : ℤ)) M).filter fun m : ℤ ↦ m ≤ -((N0 : ℤ) + 2)) ⊆
                (Finset.Icc (N0 + 1) M).image (fun k : ℕ ↦ -(k : ℤ) - 1) := fun m hm ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_image]
              refine ⟨(-m - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
              have hcast : (((-m - 1).toNat : ℕ) : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
              omega
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
            rw [Finset.sum_image fun a _ b _ h ↦ by omega]
            have heq : ∀ k ∈ Finset.Icc (N0 + 1) M,
                cTail * (1 / ((-(-(k : ℤ) - 1) - 1 : ℤ) : ℝ) ^ 2) = cTail * (1 / (k : ℝ) ^ 2) :=
              fun k _ ↦ by rw [show -(-(k : ℤ) - 1) - 1 = (k : ℤ) by omega, Int.cast_natCast]
            rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le N0 M) hcTail_pos.le
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ hterm m).trans ?_)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith
        have hpre : ‖residuePrefactor L q u w *
            Complex.exp (-Complex.I * t * (modeMomentum L u : ℂ) ^ 2)‖ ≤ 4 * κ ^ 2 / (n : ℝ) := by
          rw [norm_mul, norm_exp_of_conj_neg (by
              simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring),
            mul_one]
          exact norm_residuePrefactor_le hL hn q u w
        rw [norm_mul]
        refine (mul_le_mul hpre htsum (norm_nonneg _) (by positivity)).trans ?_
        have hpi : 0 < Real.pi := Real.pi_pos
        have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        have hN1 : 2 * (N0 : ℝ) * t ≤ 1 / (Real.pi * κ) * Real.sqrt t :=
          (show 2 * (N0 : ℝ) * t ≤ 2 * (1 / (2 * Real.pi * κ * Real.sqrt t)) * t by gcongr).trans_eq
            (by field_simp [hpi.ne', hκ.ne', (Real.sqrt_pos.mpr ht_pos).ne']; nlinarith [hsqt])
        have hN2 : 2 / ((N0 : ℝ) + 1) ≤ 4 * Real.pi * κ * Real.sqrt t :=
          (div_le_div_of_nonneg_left zero_le_two (by positivity) hN0_lt.le).trans_eq
            (by field_simp [hpi.ne', hκ.ne', (Real.sqrt_pos.mpr ht_pos).ne']; ring)
        have hκ2t : κ ^ 2 * t ≤ κ * Real.sqrt t := by
          have := mul_le_mul_of_nonneg_left hsmall.le (by positivity : 0 ≤ κ * Real.sqrt t)
          nlinarith [hsqt]
        have h1 : (4 * κ ^ 2 / (n : ℝ)) * (2 * (N0 : ℝ) * t) ≤
            (4 / (Real.pi * (n : ℝ))) * (κ * Real.sqrt t) :=
          (mul_le_mul_of_nonneg_left hN1 (by positivity)).trans_eq
            (by field_simp [hpi.ne', hnR.ne', hκ.ne'])
        have h2 : (4 * κ ^ 2 / (n : ℝ)) * (2 * t) ≤ (8 / (n : ℝ)) * (κ * Real.sqrt t) := by
          rw [show (4 * κ ^ 2 / (n : ℝ)) * (2 * t) = (8 / (n : ℝ)) * (κ ^ 2 * t) by ring]
          exact mul_le_mul_of_nonneg_left hκ2t (by positivity)
        have h3 : (4 * κ ^ 2 / (n : ℝ)) * (2 * (cTail * (2 / ((N0 : ℝ) + 1)))) ≤
            (16 / (Real.pi * (n : ℝ))) * (κ * Real.sqrt t) := by
          dsimp [cTail]
          exact (show _ ≤ (4 * κ ^ 2 / (n : ℝ)) *
            (2 * (2 / (2 * Real.pi * κ) ^ 2 * (4 * Real.pi * κ * Real.sqrt t))) by gcongr).trans_eq
            (by field_simp [hpi.ne', hnR.ne', hκ.ne']; ring)
        have h18 : 4 / (Real.pi * (n : ℝ)) + 8 / (n : ℝ) + 16 / (Real.pi * (n : ℝ)) ≤
            18 / (n : ℝ) := by
          rw [show 4 / (Real.pi * (n : ℝ)) + 8 / (n : ℝ) + 16 / (Real.pi * (n : ℝ)) =
            (20 / Real.pi + 8) / (n : ℝ) by field_simp [hpi.ne', hnR.ne']; ring]
          gcongr
          linarith [(div_le_iff₀ hpi).mpr (by linarith [Real.two_le_pi] : 20 ≤ 10 * Real.pi)]
        calc (4 * κ ^ 2 / (n : ℝ)) * ((2 * (N0 : ℝ) + 2) * t + 2 * (cTail * (2 / ((N0 : ℝ) + 1))))
          ≤ (4 / (Real.pi * (n : ℝ)) + 8 / (n : ℝ) + 16 / (Real.pi * (n : ℝ))) *
              (κ * Real.sqrt t) := by linarith
          _ ≤ (18 / (n : ℝ)) * κ * Real.sqrt t :=
              (mul_le_mul_of_nonneg_right h18 (by positivity)).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ hq_bound q).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hnR.ne']

/-- Uniform existential form of the diagonal (`u.freq = w.freq`) Lemma 3 error bound. -/
theorem exists_hydroGreen_diag_bound :
    ∃ C > 0, ∀ (L : ℝ) (n : ℕ) (t : ℝ) (u w : WaveletMode n),
      0 < L → 0 < n → 0 ≤ t → u.freq = w.freq →
        ‖freeGreen L t u w - hydroGreen L t u w‖ ≤ C * boxSpacing L n * Real.sqrt t :=
  ⟨18, by norm_num, fun _ _ _ _ _ hL hn ht hfreq ↦
    norm_freeGreen_sub_hydroGreen_of_freq_eq_le hL hn ht hfreq⟩

/-! ### 4. Integer-Resonance Jump Counterexample for Off-Diagonal Lemma 3 (§5.3) -/

/-- At an integer resonance `t_k = k / (2 * κ * α)` with `k = n * r + 1` (`3 ≤ n`), the
off-diagonal kernel `t ↦ hydroGreen L t u w` (`b(u) - b(w) = 1`, `w.freq = 0 < u.freq`) has a
left-hand limit that differs from `hydroGreen L t_k u w` by norm `2 * κ / |α - β|`. -/
theorem tendsto_hydroGreen_nhdsWithin_Iio_resonance {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 3 ≤ n)
    (r : ℕ) {m_u : ℤ} (hmu : 0 < m_u) :
    let u : WaveletMode n := ⟨⟨1, by omega⟩, m_u⟩
    let w : WaveletMode n := ⟨⟨0, by omega⟩, 0⟩
    let κ : ℝ := boxSpacing L n
    let α : ℝ := modeMomentum L u
    let β : ℝ := modeMomentum L w
    let k : ℤ := (n : ℤ) * (r : ℤ) + 1
    let t_k : ℝ := (k : ℝ) / (2 * κ * α)
    ∃ g_left : ℂ,
      Filter.Tendsto (fun t ↦ hydroGreen L t u w) (nhdsWithin t_k (Set.Iio t_k)) (nhds g_left) ∧
      ‖hydroGreen L t_k u w - g_left‖ = 2 * κ / |α - β| := by
  intro u w κ α β k t_k
  have hnR : (0 : ℝ) < n := by positivity
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hmuR : (0 : ℝ) < m_u := Int.cast_pos.mpr hmu
  have hα : 0 < α := by dsimp [α, u]; rw [modeMomentum_apply, boxMomentum_apply]; positivity
  have hβ : β = 0 := by dsimp [β, w]; rw [modeMomentum_apply, boxMomentum_apply]; simp
  have hne : u.freq ≠ w.freq := by dsimp [u, w]; omega
  have hd : (boxIndex u : ℤ) - (boxIndex w : ℤ) = 1 := by simp [u, w, boxIndex_apply]
  have hn0 : n ≠ 0 := by omega
  have hpow_neg : (-1 : ℂ) ^ (-(r : ℤ)) = (-1 : ℂ) ^ (r : ℤ) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have hd_tk : discreteDeriv n 1 k = (-1 : ℂ) ^ (r : ℤ) := by
    rw [discreteDeriv_apply, show (1 : ℤ) - k = (n : ℤ) * (-(r : ℤ)) by dsimp [k]; ring,
      tildeDelta_of_dvd hn0 (-(r : ℤ)),
      tildeDelta_of_not_dvd (not_dvd_sub_one_of_dvd (by omega) ⟨-(r : ℤ), rfl⟩), sub_zero,
      hpow_neg]
  have hd_km1 : discreteDeriv n 1 (k - 1) = -((-1 : ℂ) ^ (r : ℤ)) := by
    have hnd : ¬ ((n : ℤ) ∣ (1 - (k - 1))) := fun hdvd ↦ by
      have h1 : (n : ℤ) ∣ 1 := by simpa [k] using dvd_add hdvd (dvd_mul_right (n : ℤ) (r : ℤ))
      have := Int.le_of_dvd one_pos h1; omega
    rw [discreteDeriv_apply, tildeDelta_of_not_dvd hnd,
      show (1 : ℤ) - (k - 1) - 1 = (n : ℤ) * (-(r : ℤ)) by dsimp [k]; ring,
      tildeDelta_of_dvd hn0 (-(r : ℤ)), hpow_neg, zero_sub]
  let g_cont : ℝ → ℂ := fun t ↦ ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
    (Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * (-((-1 : ℂ) ^ (r : ℤ))) -
      Complex.exp (-Complex.I * t * (β : ℂ) ^ 2) * discreteDeriv n 1 0)
  refine ⟨g_cont t_k, ?_, ?_⟩
  · have hcont : Continuous g_cont := by dsimp [g_cont]; fun_prop
    refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hmem : Set.Ioo (t_k - 1 / (2 * κ * α)) t_k ∈ nhdsWithin t_k (Set.Iio t_k) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (t_k - 1 / (2 * κ * α)), isOpen_Ioi,
        by simp only [Set.mem_Ioi]; linarith [show 0 < 1 / (2 * κ * α) by positivity],
        fun _ ht ↦ ⟨ht.1, ht.2⟩⟩
    filter_upwards [hmem] with t ht
    have hfl : ⌊2 * t * κ * α⌋ = k - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, show (k : ℝ) - 1 + 1 = (k : ℝ) by ring]
      have htk_eq : 2 * t_k * κ * α = (k : ℝ) := by dsimp [t_k]; field_simp [hκ.ne', hα.ne']
      have hstep : 2 * (1 / (2 * κ * α)) * κ * α = 1 := by field_simp [hκ.ne', hα.ne']
      exact ⟨by nlinarith [mul_lt_mul_of_pos_right ht.1 (by positivity : 0 < 2 * κ * α)],
        by nlinarith [mul_lt_mul_of_pos_right ht.2 (by positivity : 0 < 2 * κ * α)]⟩
    have hflβ : ⌊2 * t * κ * β⌋ = 0 := by rw [hβ]; simp
    symm; rw [hydroGreen_of_freq_ne L t hne]
    change ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
      (Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
          discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ)) ⌊2 * t * κ * α⌋ -
        Complex.exp (-Complex.I * t * (β : ℂ) ^ 2) *
          discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ)) ⌊2 * t * κ * β⌋) = g_cont t
    rw [hd, hfl, hflβ, hd_km1]
  · rw [hydroGreen_of_freq_ne L t_k hne]
    have hfl_tk : ⌊2 * t_k * κ * α⌋ = k := by
      rw [show 2 * t_k * κ * α = (k : ℝ) by dsimp [t_k]; field_simp [hκ.ne', hα.ne'],
        Int.floor_intCast]
    have hflβ_tk : ⌊2 * t_k * κ * β⌋ = 0 := by rw [hβ]; simp
    change ‖((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
      (Complex.exp (-Complex.I * t_k * (α : ℂ) ^ 2) *
          discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ)) ⌊2 * t_k * κ * α⌋ -
        Complex.exp (-Complex.I * t_k * (β : ℂ) ^ 2) *
          discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ)) ⌊2 * t_k * κ * β⌋) -
      g_cont t_k‖ = _
    rw [hd, hfl_tk, hflβ_tk, hd_tk]; dsimp [g_cont]
    rw [show ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
        (Complex.exp (-Complex.I * t_k * (α : ℂ) ^ 2) * (-1 : ℂ) ^ (r : ℤ) -
          Complex.exp (-Complex.I * t_k * (β : ℂ) ^ 2) * discreteDeriv n 1 0) -
        ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
        (Complex.exp (-Complex.I * t_k * (α : ℂ) ^ 2) * -((-1 : ℂ) ^ (r : ℤ)) -
          Complex.exp (-Complex.I * t_k * (β : ℂ) ^ 2) * discreteDeriv n 1 0) =
      ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * t_k * (α : ℂ) ^ 2) * (2 : ℂ) * (-1 : ℂ) ^ (r : ℤ) by ring]
    rw [norm_mul, norm_mul, norm_mul, norm_exp_of_conj_neg (by
        simp only [map_neg, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring),
      mul_one, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, Complex.norm_ofNat, norm_div,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      Complex.norm_real, Real.norm_eq_abs]
    ring

private lemma exists_norm_sub_ge_near_resonance {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 3 ≤ n)
    (r : ℕ) {m_u : ℤ} (hmu : 0 < m_u) {ε : ℝ} (hε : 0 < ε) :
    let u : WaveletMode n := ⟨⟨1, by omega⟩, m_u⟩
    let w : WaveletMode n := ⟨⟨0, by omega⟩, 0⟩
    let κ : ℝ := boxSpacing L n
    let α : ℝ := modeMomentum L u
    let β : ℝ := modeMomentum L w
    let t_k : ℝ := (((n : ℤ) * (r : ℤ) + 1 : ℤ) : ℝ) / (2 * κ * α)
    ∃ t ∈ Set.Ioc (t_k - ε) t_k,
      κ / (2 * |α - β|) ≤ ‖freeGreen L t u w - hydroGreen L t u w‖ := by
  intro u w κ α β t_k
  have hκ : 0 < κ := by dsimp [κ]; rw [boxSpacing_apply]; positivity
  have hmuR : (0 : ℝ) < m_u := Int.cast_pos.mpr hmu
  have hα : 0 < α := by dsimp [α, u]; rw [modeMomentum_apply, boxMomentum_apply]; positivity
  have hβ : β = 0 := by dsimp [β, w]; rw [modeMomentum_apply, boxMomentum_apply]; simp
  have hab : 0 < |α - β| := abs_pos.mpr (by linarith)
  set J : ℝ := κ / |α - β|
  have hJ2 : J / 2 = κ / (2 * |α - β|) := by dsimp [J]; ring
  by_cases htk : J / 2 ≤ ‖freeGreen L t_k u w - hydroGreen L t_k u w‖
  · exact ⟨t_k, ⟨by linarith, le_rfl⟩, hJ2 ▸ htk⟩
  · have htk' : ‖freeGreen L t_k u w - hydroGreen L t_k u w‖ < J / 2 := lt_of_not_ge htk
    rcases tendsto_hydroGreen_nhdsWithin_Iio_resonance hL hn r hmu with ⟨g_left, hg_tend, hg_jump⟩
    have hfg_tend := ((continuous_freeGreen L u w).continuousAt (x := t_k)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio t_k))
    have hev1 := (tendsto_iff_norm_sub_tendsto_zero.mp hfg_tend).eventually
      (gt_mem_nhds (show 0 < J / 2 by positivity))
    have hev2 := (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).eventually
      (gt_mem_nhds (show 0 < J / 2 by positivity))
    have hev3 : ∀ᶠ t in nhdsWithin t_k (Set.Iio t_k), t ∈ Set.Ioo (t_k - ε) t_k :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (t_k - ε), isOpen_Ioi, by simp [hε], fun _ ht ↦ ⟨ht.1, ht.2⟩⟩
    have hne_bot : (nhdsWithin t_k (Set.Iio t_k)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact le_rfl)
    rcases (hev1.and (hev2.and hev3)).exists with ⟨t, ht1, ht2, ht3⟩
    refine ⟨t, ⟨ht3.1, ht3.2.le⟩, ?_⟩
    change ‖hydroGreen L t u w - g_left‖ < J / 2 at ht2
    have ha1 := norm_add_le
      (-(freeGreen L t_k u w - hydroGreen L t_k u w) +
        -(freeGreen L t u w - freeGreen L t_k u w) +
        (freeGreen L t u w - hydroGreen L t u w))
      (hydroGreen L t u w - g_left)
    have ha2 := norm_add_le
      (-(freeGreen L t_k u w - hydroGreen L t_k u w) +
        -(freeGreen L t u w - freeGreen L t_k u w))
      (freeGreen L t u w - hydroGreen L t u w)
    have ha3 := norm_add_le
      (-(freeGreen L t_k u w - hydroGreen L t_k u w))
      (-(freeGreen L t u w - freeGreen L t_k u w))
    rw [norm_neg, norm_neg] at ha3
    rw [show -(freeGreen L t_k u w - hydroGreen L t_k u w) +
      -(freeGreen L t u w - freeGreen L t_k u w) + (freeGreen L t u w - hydroGreen L t u w) +
      (hydroGreen L t u w - g_left) = hydroGreen L t_k u w - g_left by abel] at ha1
    have hjump' : ‖hydroGreen L t_k u w - g_left‖ = 2 * J := by
      change ‖hydroGreen L t_k u w - g_left‖ = 2 * κ / |α - β| at hg_jump
      rw [hg_jump]; dsimp [J]; ring
    linarith

/-- **Counterexample to unconditional off-diagonal Lemma 3**: there exists a concrete Euler-scale
sequence `(L_m, n_m, τ_m, Λ_m, t_m, u_m, w_m)` satisfying all standing smooth hydrodynamic
hypotheses (`0 < L_m`, `3 ≤ n_m`, `κ_m ≤ Λ_m`, `|α_m| = Λ_m`, `β_m = 0`, `t_m / τ_m → 1`, and
`IsSmoothHydrodynamicLimit`) along which `‖freeGreen - hydroGreen‖ / (κ_m^2 √τ_m / |α_m - β_m|)`
diverges to `+∞`. -/
theorem exists_smoothHydrodynamicLimit_resonance_counterexample :
    ∃ (L : ℕ → ℝ) (n : ℕ → ℕ) (τ Λ t : ℕ → ℝ)
      (u w : (m : ℕ) → WaveletMode (n m)),
      (∀ m, 0 < L m ∧ 3 ≤ n m ∧ 0 < τ m ∧ 0 < t m ∧ (u m).freq ≠ (w m).freq ∧
        |modeMomentum (L m) (u m)| = Λ m ∧ modeMomentum (L m) (w m) = 0 ∧
        boxSpacing (L m) (n m) ≤ Λ m) ∧
      IsSmoothHydrodynamicLimit Filter.atTop τ (fun m ↦ boxSpacing (L m) (n m)) Λ ∧
      Filter.Tendsto (fun m ↦ t m / τ m) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m ↦
          ‖freeGreen (L m) (t m) (u m) (w m) - hydroGreen (L m) (t m) (u m) (w m)‖ /
            (boxSpacing (L m) (n m) ^ 2 * Real.sqrt (τ m) /
              |modeMomentum (L m) (u m) - modeMomentum (L m) (w m)|))
        Filter.atTop Filter.atTop := by
  let n : ℕ → ℕ := fun m ↦ m + 3
  let L : ℕ → ℝ := fun m ↦ ((m : ℝ) + 3) ^ 4
  let u : (m : ℕ) → WaveletMode (n m) := fun m ↦ ⟨⟨1, by dsimp [n]; omega⟩, ((m : ℤ) + 3) ^ 3⟩
  let w : (m : ℕ) → WaveletMode (n m) := fun m ↦ ⟨⟨0, by dsimp [n]; omega⟩, 0⟩
  let Λ : ℕ → ℝ := fun _ ↦ 2 * Real.pi
  let km : ℕ → ℤ := fun m ↦ (n m : ℤ) * ((m + 1 : ℕ) : ℤ) + 1
  let τ : ℕ → ℝ := fun m ↦
    (km m : ℝ) / (2 * boxSpacing (L m) (n m) * modeMomentum (L m) (u m))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hκ_eq : ∀ m, boxSpacing (L m) (n m) = (((m : ℝ) + 3) ^ 3)⁻¹ := fun m ↦ by
    dsimp [L, n]; rw [boxSpacing_apply]; push_cast
    have hm : (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hm]
  have hα_eq : ∀ m, modeMomentum (L m) (u m) = 2 * Real.pi := fun m ↦ by
    dsimp [L, n, u]; rw [modeMomentum_apply, boxMomentum_apply]; push_cast
    have hm : (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hm]
  have hβ_eq : ∀ m, modeMomentum (L m) (w m) = 0 := fun m ↦ by
    dsimp [L, n, w]; rw [modeMomentum_apply, boxMomentum_apply]; simp
  have hkm_eq : ∀ m, (km m : ℝ) = ((m : ℝ) + 3) * ((m : ℝ) + 1) + 1 := fun m ↦ by
    dsimp [km, n]; push_cast; ring
  have hτ_pos : ∀ m, 0 < τ m := fun m ↦ by
    dsimp [τ]; rw [hkm_eq m, hκ_eq m, hα_eq m]; positivity
  have hex_t : ∀ m, ∃ tm ∈ Set.Ioc (τ m - τ m / ((m : ℝ) + 2)) (τ m),
      boxSpacing (L m) (n m) / (2 * |modeMomentum (L m) (u m) - modeMomentum (L m) (w m)|) ≤
        ‖freeGreen (L m) tm (u m) (w m) - hydroGreen (L m) tm (u m) (w m)‖ := fun m ↦
    exists_norm_sub_ge_near_resonance (by dsimp [L]; positivity) (by dsimp [n]; omega) (m + 1)
      (by positivity) (div_pos (hτ_pos m) (by positivity))
  let t : ℕ → ℝ := fun m ↦ Classical.choose (hex_t m)
  have ht_spec := fun m ↦ Classical.choose_spec (hex_t m)
  have hτκ2_tend : Filter.Tendsto (fun m ↦ τ m * boxSpacing (L m) (n m) ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun m ↦ by have := hτ_pos m; positivity) (fun m ↦ ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_add_const_atTop 3))
    dsimp [Function.comp_def, τ]; rw [hkm_eq m, hκ_eq m, hα_eq m]
    have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hle : ((m : ℝ) + 3) * ((m : ℝ) + 1) + 1 ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith
    calc (((m : ℝ) + 3) * ((m : ℝ) + 1) + 1) /
          (2 * (((m : ℝ) + 3) ^ 3)⁻¹ * (2 * Real.pi)) * ((((m : ℝ) + 3) ^ 3)⁻¹) ^ 2
      ≤ ((m : ℝ) + 3) ^ 2 /
          (2 * (((m : ℝ) + 3) ^ 3)⁻¹ * (2 * Real.pi)) * ((((m : ℝ) + 3) ^ 3)⁻¹) ^ 2 := by gcongr
      _ = (4 * Real.pi * ((m : ℝ) + 3))⁻¹ := by field_simp [hm.ne', hpi.ne']; ring
      _ ≤ ((m : ℝ) + 3)⁻¹ := inv_anti₀ hm (by nlinarith [Real.two_le_pi, hm])
  refine ⟨L, n, τ, Λ, t, u, w, fun m ↦ ?_, ⟨⟨hτκ2_tend, ?_⟩, ?_⟩, ?_, ?_⟩
  · have htm_pos : 0 < t m := by
      have hdiv := div_lt_self (hτ_pos m) (by linarith [Nat.cast_nonneg (α := ℝ) m] :
        (1 : ℝ) < (m : ℝ) + 2)
      linarith [(ht_spec m).1.1]
    refine ⟨by dsimp [L]; positivity, by dsimp [n]; omega, hτ_pos m, htm_pos, ?_, ?_, hβ_eq m, ?_⟩
    · dsimp [u, w]; have : (0 : ℤ) < ((m : ℤ) + 3) ^ 3 := by positivity
      omega
    · rw [hα_eq m, abs_of_pos (by positivity)]
    · rw [hκ_eq m]; dsimp [Λ]
      have h1 : (((m : ℝ) + 3) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      linarith [Real.two_le_pi]
  · refine Filter.tendsto_atTop_mono (f := fun m : ℕ ↦ (m : ℝ) + 3) (fun m ↦ ?_)
      (tendsto_add_const_atTop 3)
    dsimp [τ, Λ]; rw [hkm_eq m, hκ_eq m, hα_eq m]
    have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 3) * ((m : ℝ) + 1) + 1 := by nlinarith
    calc (m : ℝ) + 3 ≤ ((m : ℝ) + 3) ^ 3 * Real.pi := by
          have : (1 : ℝ) ≤ ((m : ℝ) + 3) ^ 2 * Real.pi := by nlinarith [Real.two_le_pi, hm]
          nlinarith
      _ = 1 / (2 * (((m : ℝ) + 3) ^ 3)⁻¹ * (2 * Real.pi)) * (2 * Real.pi) ^ 2 := by
          field_simp [hm.ne', hpi.ne']
      _ ≤ _ := by gcongr
  · refine Filter.tendsto_atTop_mono (f := fun m : ℕ ↦ ((m : ℝ) + 1) / 2) (fun m ↦ ?_)
      ((tendsto_add_const_atTop 1).atTop_div_const two_pos)
    dsimp [τ, Λ]; rw [hkm_eq m, hκ_eq m, hα_eq m]
    have hm : (0 : ℝ) < ((m : ℝ) + 3) ^ 3 := by positivity
    rw [show (((m : ℝ) + 3) * ((m : ℝ) + 1) + 1) / (2 * (((m : ℝ) + 3) ^ 3)⁻¹ * (2 * Real.pi)) *
        (((m : ℝ) + 3) ^ 3)⁻¹ * (2 * Real.pi) = (((m : ℝ) + 3) * ((m : ℝ) + 1) + 1) / 2 by
      field_simp [hm.ne', hpi.ne']]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have hsub : Filter.Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_add_const_atTop 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds (fun m ↦ ?_)
      (fun m ↦ (div_le_one (hτ_pos m)).mpr (ht_spec m).1.2)
    rw [le_div_iff₀ (hτ_pos m), sub_mul, one_mul, inv_mul_eq_div]
    exact (ht_spec m).1.1.le
  · have hsqrt_zero : Filter.Tendsto (fun m ↦ boxSpacing (L m) (n m) * Real.sqrt (τ m))
        Filter.atTop (nhds 0) := by
      have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hτκ2_tend
      rw [Real.sqrt_zero] at hsq
      refine hsq.congr fun m ↦ ?_
      dsimp [Function.comp_def]
      have hκp : 0 ≤ boxSpacing (L m) (n m) := by rw [hκ_eq m]; positivity
      rw [mul_comm (τ m), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκp]
    have hinv_top : Filter.Tendsto
        (fun m ↦ (2 * (boxSpacing (L m) (n m) * Real.sqrt (τ m)))⁻¹) Filter.atTop Filter.atTop := by
      refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hsqrt_zero.const_mul 2, Filter.Eventually.of_forall fun m ↦ ?_⟩)
      have hκp : 0 < boxSpacing (L m) (n m) := by rw [hκ_eq m]; positivity
      have := hτ_pos m; simp only [Set.mem_Ioi]; positivity
    refine Filter.tendsto_atTop_mono (fun m ↦ ?_) hinv_top
    have hab : 0 < |modeMomentum (L m) (u m) - modeMomentum (L m) (w m)| := by
      rw [hα_eq m, hβ_eq m, sub_zero, abs_of_pos (by positivity)]; positivity
    have hκp : 0 < boxSpacing (L m) (n m) := by rw [hκ_eq m]; positivity
    have hsq_pos : 0 < Real.sqrt (τ m) := Real.sqrt_pos.mpr (hτ_pos m)
    calc (2 * (boxSpacing (L m) (n m) * Real.sqrt (τ m)))⁻¹
      = (boxSpacing (L m) (n m) /
            (2 * |modeMomentum (L m) (u m) - modeMomentum (L m) (w m)|)) /
          (boxSpacing (L m) (n m) ^ 2 * Real.sqrt (τ m) /
            |modeMomentum (L m) (u m) - modeMomentum (L m) (w m)|) := by
          field_simp [hab.ne', hκp.ne', hsq_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (ht_spec m).2 (by positivity)

end Papers.arxiv_2303_17494

end
