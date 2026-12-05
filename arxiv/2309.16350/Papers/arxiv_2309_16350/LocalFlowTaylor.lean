module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350, https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalHolder
public import Mathlib.Data.Pi.Interval

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Flow Taylor Bounds and Remark 5.2 on Kolmogorov Groups

Local intrinsic derivatives (`XBiDeriv`, `iterYBDeriv`, `iterZBDeriv`, `partialVB`, `partialXB`,
`mixedDerivB`), Kolmogorov quasi-distance `quasiDistB`, local Taylor polynomial
`intrinsicTaylorPolyB`, Remark 5.2 monotonicity (`inLocalIntrinsicHolder_mono`,
`localInhomogeneousNorm_mono`), continuity on $\Omega$ for all $\alpha > 0$, linearity, and local
Taylor remainder bounds along $e^{\tau Y_B}$ from Section 5 of `arXiv:2309.16350v1` under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

/-! ### 1. Local Derivative Operators, Quasi-Distance, and Taylor Polynomials -/

section LocalOperatorsAndPoly

variable {d : ℕ}

/-- Velocity coordinate differentiability along $Z_{B, i} = Z_{B, e_i}$. -/
def ZBiDifferentiableAt (B : BlockDrift d) (i : Fin d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) : Prop :=
  ZBDifferentiableAt B (coordBasis i) u z

theorem zBiDifferentiableAt_def (B : BlockDrift d) (i : Fin d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    ZBiDifferentiableAt B i u z ↔
      DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0 := by
  rw [ZBiDifferentiableAt, zBDifferentiableAt_def]

/-- Spatial coordinate differentiability along $X_{B, i} = X_{B, e_i}$. -/
def XBiDifferentiableAt (B : BlockDrift d) (i : Fin d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) : Prop :=
  XBDifferentiableAt B (coordBasis i) u z

theorem xBiDifferentiableAt_def (B : BlockDrift d) (i : Fin d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    XBiDifferentiableAt B i u z ↔
      DifferentiableAt ℝ (fun τ : ℝ ↦ u (expXB B (coordBasis i) τ z)) 0 := by
  rw [XBiDifferentiableAt, xBDifferentiableAt_def]

/-- Spatial coordinate partial derivative $X_{B, i} u = \partial_{x_i} u$. -/
def XBiDeriv (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    KolmogorovGroup B.toCLM → ℝ := XBDeriv B (coordBasis i) u

theorem XBiDeriv_def (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    XBiDeriv B i u = XBDeriv B (coordBasis i) u := by rw [XBiDeriv]

@[simp] theorem XBiDeriv_apply (B : BlockDrift d) (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ)
    (z : KolmogorovGroup B.toCLM) : XBiDeriv B i u z = XBDeriv B (coordBasis i) u z := by
  rw [XBiDeriv]

theorem XBiDeriv_const (B : BlockDrift d) (i : Fin d) (c : ℝ) (z : KolmogorovGroup B.toCLM) :
    XBiDeriv B i (fun _ ↦ c) z = 0 := by rw [XBiDeriv_apply, XBDeriv_const]

theorem XBiDeriv_add {B : BlockDrift d} {i : Fin d}
    {u w : KolmogorovGroup B.toCLM → ℝ} {z : KolmogorovGroup B.toCLM}
    (hu : XBiDifferentiableAt B i u z) (hw : XBiDifferentiableAt B i w z) :
    XBiDeriv B i (u + w) z = XBiDeriv B i u z + XBiDeriv B i w z := XBDeriv_add hu hw

theorem XBiDeriv_smul (B : BlockDrift d) (i : Fin d) (c : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    XBiDeriv B i (c • u) z = c * XBiDeriv B i u z := XBDeriv_smul B (coordBasis i) c u z

/-- Iterated Kolmogorov drift derivative $Y_B^k u$. -/
def iterYBDeriv (B : BlockDrift d) (k : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    KolmogorovGroup B.toCLM → ℝ := (YBDeriv B)^[k] u

theorem iterYBDeriv_def (B : BlockDrift d) (k : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    iterYBDeriv B k u = (YBDeriv B)^[k] u := by rw [iterYBDeriv]

@[simp] theorem iterYBDeriv_apply (B : BlockDrift d) (k : ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    iterYBDeriv B k u z = (YBDeriv B)^[k] u z := by rw [iterYBDeriv]

theorem iterYBDeriv_zero (B : BlockDrift d) (u : KolmogorovGroup B.toCLM → ℝ) :
    iterYBDeriv B 0 u = u := by ext z; simp

theorem iterYBDeriv_succ (B : BlockDrift d) (j : ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    iterYBDeriv B (j + 1) u = YBDeriv B (iterYBDeriv B j u) := by
  ext z; rw [iterYBDeriv_apply, Function.iterate_succ_apply']; rfl

/-- Iterated directional velocity derivative $Z_{B, w}^k u$. -/
def iterZBDeriv (B : BlockDrift d) (w : VecSpace d) (k : ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) : KolmogorovGroup B.toCLM → ℝ := (ZBDeriv B w)^[k] u

theorem iterZBDeriv_def (B : BlockDrift d) (w : VecSpace d) (k : ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) : iterZBDeriv B w k u = (ZBDeriv B w)^[k] u := by
  rw [iterZBDeriv]

@[simp] theorem iterZBDeriv_apply (B : BlockDrift d) (w : VecSpace d) (k : ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    iterZBDeriv B w k u z = (ZBDeriv B w)^[k] u z := by rw [iterZBDeriv]

theorem iterZBDeriv_zero (B : BlockDrift d) (w : VecSpace d)
    (u : KolmogorovGroup B.toCLM → ℝ) : iterZBDeriv B w 0 u = u := by ext z; simp

theorem iterZBDeriv_succ (B : BlockDrift d) (w : VecSpace d) (j : ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    iterZBDeriv B w (j + 1) u = ZBDeriv B w (iterZBDeriv B w j u) := by
  ext z; rw [iterZBDeriv_apply, Function.iterate_succ_apply']; rfl

private lemma foldr_zero_idx_eq {G : Type*} (Op : Fin d → (G → ℝ) → G → ℝ) (u : G → ℝ) (z : G) :
    ∀ l : List (Fin d), l.foldr (fun m f ↦ (Op m)^[0] f) u z = u z
  | [] => rfl
  | _ :: l => foldr_zero_idx_eq Op u z l

/-- Multi-index velocity partial derivative $\partial_v^\beta u = Z_{B, 1}^{\beta_1}
\cdots Z_{B, d}^{\beta_d} u$. -/
def partialVB (B : BlockDrift d) (β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    KolmogorovGroup B.toCLM → ℝ := (List.finRange d).foldr (fun i f ↦ (ZBiDeriv B i)^[β i] f) u

theorem partialVB_def (B : BlockDrift d) (β : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    partialVB B β u = (List.finRange d).foldr (fun i f ↦ (ZBiDeriv B i)^[β i] f) u := by
  rw [partialVB]

@[simp] theorem partialVB_apply (B : BlockDrift d) (β : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    partialVB B β u z = (List.finRange d).foldr (fun i f ↦ (ZBiDeriv B i)^[β i] f) u z := by
  rw [partialVB]

theorem partialVB_zero_idx (B : BlockDrift d) (u : KolmogorovGroup B.toCLM → ℝ) :
    partialVB B 0 u = u := by
  ext z; rw [partialVB_apply]; exact foldr_zero_idx_eq (ZBiDeriv B) u z (List.finRange d)

/-- Multi-index spatial partial derivative $\partial_x^\gamma u = X_{B, 1}^{\gamma_1}
\cdots X_{B, d}^{\gamma_d} u$. -/
def partialXB (B : BlockDrift d) (γ : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    KolmogorovGroup B.toCLM → ℝ := (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u

theorem partialXB_def (B : BlockDrift d) (γ : Fin d → ℕ) (u : KolmogorovGroup B.toCLM → ℝ) :
    partialXB B γ u = (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u := by
  rw [partialXB]

@[simp] theorem partialXB_apply (B : BlockDrift d) (γ : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    partialXB B γ u z = (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u z := by
  rw [partialXB]

theorem partialXB_zero_idx (B : BlockDrift d) (u : KolmogorovGroup B.toCLM → ℝ) :
    partialXB B 0 u = u := by
  ext z; rw [partialXB_apply]; exact foldr_zero_idx_eq (XBiDeriv B) u z (List.finRange d)

/-- Mixed Kolmogorov intrinsic derivative $Y_B^k \partial_v^\beta \partial_x^\gamma u$. -/
def mixedDerivB (B : BlockDrift d) (k : ℕ) (γ β : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) : KolmogorovGroup B.toCLM → ℝ :=
  iterYBDeriv B k (partialVB B β (partialXB B γ u))

theorem mixedDerivB_def (B : BlockDrift d) (k : ℕ) (γ β : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    mixedDerivB B k γ β u = iterYBDeriv B k (partialVB B β (partialXB B γ u)) := by
  rw [mixedDerivB]

@[simp] theorem mixedDerivB_apply (B : BlockDrift d) (k : ℕ) (γ β : Fin d → ℕ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    mixedDerivB B k γ β u z = iterYBDeriv B k (partialVB B β (partialXB B γ u)) z := by
  rw [mixedDerivB]

/-- Left-invariant homogeneous quasi-distance $\|z_2^{-1} \circ z_1\|_\vartheta$ on
$\mathbb{K}_B$. -/
def quasiDistB (θ : ℝ) (B : BlockDrift d) (z₁ z₂ : KolmogorovGroup B.toCLM) : ℝ :=
  GalileanGroup.homNorm θ ⟨(z₂⁻¹ * z₁).t, (z₂⁻¹ * z₁).ξ.1, (z₂⁻¹ * z₁).ξ.2⟩

theorem quasiDistB_def (θ : ℝ) (B : BlockDrift d) (z₁ z₂ : KolmogorovGroup B.toCLM) :
    quasiDistB θ B z₁ z₂ =
      GalileanGroup.homNorm θ ⟨(z₂⁻¹ * z₁).t, (z₂⁻¹ * z₁).ξ.1, (z₂⁻¹ * z₁).ξ.2⟩ := by
  rw [quasiDistB]

theorem quasiDistB_nonneg (θ : ℝ) (B : BlockDrift d) (z₁ z₂ : KolmogorovGroup B.toCLM) :
    0 ≤ quasiDistB θ B z₁ z₂ := GalileanGroup.homNorm_nonneg θ _

theorem quasiDistB_eq_add (θ : ℝ) (B : BlockDrift d) (z₁ z₂ : KolmogorovGroup B.toCLM) :
    quasiDistB θ B z₁ z₂ =
      |(z₂⁻¹ * z₁).t| ^ (1 / θ) + ‖(z₂⁻¹ * z₁).ξ.1‖ ^ (1 / (θ + 1)) + ‖(z₂⁻¹ * z₁).ξ.2‖ := by
  rw [quasiDistB_def, GalileanGroup.homNorm_def]

theorem quasiDistB_self {θ : ℝ} (hθ : 0 < θ) (B : BlockDrift d) (z : KolmogorovGroup B.toCLM) :
    quasiDistB θ B z z = 0 := by
  rw [quasiDistB_eq_add, inv_mul_cancel]
  simp [Real.zero_rpow (inv_ne_zero hθ.ne'),
    Real.zero_rpow (inv_ne_zero (by linarith : θ + 1 ≠ 0))]

/-- Intrinsic Kolmogorov Taylor polynomial $T_\alpha u(z_0; z)$ (`eq:TAy_pol_non`). -/
def intrinsicTaylorPolyB (B : BlockDrift d) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z₀ z : KolmogorovGroup B.toCLM) : ℝ :=
  if 0 < θ ∧ 0 < α then
    ∑ k ∈ range (Nat.floor (α / θ) + 1),
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor (α / (1 + θ)) + 1)),
        ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor α + 1)),
          if homDeg θ k γ β < α then
            (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z₀⁻¹ * z).t ^ k *
              multiPow (z₀⁻¹ * z).ξ.1 γ * multiPow (z₀⁻¹ * z).ξ.2 β
          else 0
  else 0

theorem intrinsicTaylorPolyB_def (B : BlockDrift d) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) (z₀ z : KolmogorovGroup B.toCLM) :
    intrinsicTaylorPolyB B θ α u z₀ z =
      if 0 < θ ∧ 0 < α then
        ∑ k ∈ range (Nat.floor (α / θ) + 1),
          ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor (α / (1 + θ)) + 1)),
            ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor α + 1)),
              if homDeg θ k γ β < α then
                (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) * (z₀⁻¹ * z).t ^ k *
                  multiPow (z₀⁻¹ * z).ξ.1 γ * multiPow (z₀⁻¹ * z).ξ.2 β
              else 0
      else 0 := by rw [intrinsicTaylorPolyB]

end LocalOperatorsAndPoly

/-! ### 2. Structural Splitting, Congruence, and Zero Function -/

section LocalStructure

variable {d : ℕ}

private lemma ceil_sub_lt {m c α : ℝ} (hm : 0 < m) (hc : m ≤ c) (hα : c < α) :
    Nat.ceil ((α - c) / m) < Nat.ceil (α / m) := by
  have hx : 0 < (α - c) / m := div_pos (sub_pos.mpr hα) hm
  have h1 : 1 ≤ c / m := (one_le_div hm).mpr hc
  have hsub : (α - c) / m ≤ α / m - 1 := by rw [sub_div]; linarith
  by_contra hle; push Not at hle
  have := Nat.ceil_lt_add_one hx.le; have := Nat.le_ceil (α / m)
  have : (Nat.ceil (α / m) : ℝ) ≤ (Nat.ceil ((α - c) / m) : ℝ) := Nat.cast_le.mpr hle; linarith

private lemma local_split_induction (B : BlockDrift d) (θ : ℝ) (hθ0 : 0 < θ)
    (P : ℝ → (KolmogorovGroup B.toCLM → ℝ) → Prop)
    (hstep : ∀ α u, 0 < α → (θ < α → P (α - θ) (YBDeriv B u)) →
      (1 < α → ∀ i : Fin d, P (α - 1) (ZBiDeriv B i u)) → P α u) :
    ∀ α u, 0 < α → P α u := by
  suffices h : ∀ n α u, Nat.ceil (α / min 1 θ) ≤ n → 0 < α → P α u from fun α u ↦ h _ α u le_rfl
  intro n; induction n with
  | zero =>
    intro α u hn hα
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα (lt_min zero_lt_one hθ0))) hn)
      (Nat.lt_irrefl 0)
  | succ n ih =>
    intro α u hn hα
    have hm : 0 < min 1 θ := lt_min zero_lt_one hθ0
    have hle : ∀ {c : ℝ}, Nat.ceil ((α - c) / min 1 θ) < Nat.ceil (α / min 1 θ) →
        Nat.ceil ((α - c) / min 1 θ) ≤ n := fun hc ↦ Nat.le_of_lt_succ (lt_of_lt_of_le hc hn)
    exact hstep α u hα
      (fun hθ ↦ ih _ _ (hle (ceil_sub_lt hm (min_le_right 1 θ) hθ)) (sub_pos.mpr hθ))
      (fun h1 i ↦ ih _ _ (hle (ceil_sub_lt hm (min_le_left 1 θ) h1)) (sub_pos.mpr h1))

private lemma local_regimes {θ α : ℝ} :
    (α ≤ min 1 θ) ∨ (θ < 1 ∧ θ < α ∧ α ≤ 1) ∨ (1 < θ ∧ 1 < α ∧ α ≤ θ) ∨ (max 1 θ < α) := by
  by_cases h1 : α ≤ min 1 θ; · exact Or.inl h1
  by_cases h2 : α ≤ max 1 θ
  · by_cases hθ : θ < 1
    · exact Or.inr (Or.inl ⟨hθ, lt_of_not_ge (min_eq_right hθ.le ▸ h1), max_eq_left hθ.le ▸ h2⟩)
    · have hθgt : 1 < θ :=
        lt_of_le_of_ne (le_of_not_gt hθ) (by rintro rfl; simp at h1 h2; linarith)
      exact Or.inr (Or.inr (Or.inl ⟨hθgt, lt_of_not_ge (min_eq_left hθgt.le ▸ h1),
        max_eq_right hθgt.le ▸ h2⟩))
  · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h2)))

theorem inLocalIntrinsicHolder_iff_split (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (u : KolmogorovGroup B.toCLM → ℝ) :
    InLocalIntrinsicHolder B Ω θ α u ↔
      (if α ≤ θ then InLocalYHolder B Ω θ α u else
        (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
          InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u)) ∧
      (if α ≤ 1 then ∀ i : Fin d, InLocalZHolder B Ω i α u else
        (∀ i : Fin d, ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
          ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)) := by
  rcases local_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hαθ, hα1⟩ | ⟨hθ1, hα1, hαθ⟩ | hmax
  · rw [inLocalIntrinsicHolder_iff_le_min B Ω hθ hα h1]
    simp only [h1.trans (min_le_right 1 θ), h1.trans (min_le_left 1 θ), ↓reduceIte]
  · rw [inLocalIntrinsicHolder_iff_mid_lt B Ω hθ hθ1 hαθ hα1]
    simp only [not_le.mpr hαθ, hα1, ↓reduceIte]; tauto
  · rw [inLocalIntrinsicHolder_iff_mid_gt B Ω hθ1 hα1 hαθ]
    simp only [hαθ, not_le.mpr hα1, ↓reduceIte]
  · rw [inLocalIntrinsicHolder_iff_gt_max B Ω hθ hmax]
    simp only [not_le.mpr (lt_of_le_of_lt (le_max_right 1 θ) hmax),
      not_le.mpr (lt_of_le_of_lt (le_max_left 1 θ) hmax), ↓reduceIte]; tauto

theorem localIntrinsicHolderSeminorm_eq_split (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    localIntrinsicHolderSeminorm B Ω K θ α u =
      (if α ≤ θ then localYHolderSeminorm B Ω K θ α u
        else localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u)) +
      ∑ i : Fin d, if α ≤ 1 then localZHolderSeminorm B Ω K i α u
        else localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u) := by
  rcases local_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hαθ, hα1⟩ | ⟨hθ1, hα1, hαθ⟩ | hmax
  · rw [localIntrinsicHolderSeminorm_eq_le_min B Ω K hθ hα h1]
    simp only [h1.trans (min_le_right 1 θ), h1.trans (min_le_left 1 θ), ↓reduceIte]
  · rw [localIntrinsicHolderSeminorm_eq_mid_lt B Ω K hθ hθ1 hαθ hα1]
    simp only [not_le.mpr hαθ, hα1, ↓reduceIte]
  · rw [localIntrinsicHolderSeminorm_eq_mid_gt B Ω K hθ1 hα1 hαθ]
    simp only [hαθ, not_le.mpr hα1, ↓reduceIte]
  · rw [localIntrinsicHolderSeminorm_eq_gt_max B Ω K hθ hmax]
    simp only [not_le.mpr (lt_of_le_of_lt (le_max_right 1 θ) hmax),
      not_le.mpr (lt_of_le_of_lt (le_max_left 1 θ) hmax), ↓reduceIte]

theorem localInhomogeneousNorm_eq_split (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    localInhomogeneousNorm B Ω K θ α u =
      sSup ((fun z ↦ |u z|) '' K) +
        ((if α ≤ θ then localYHolderSeminorm B Ω K θ α u
          else localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u)) +
        ∑ i : Fin d, if α ≤ 1 then localZHolderSeminorm B Ω K i α u
          else localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u)) := by
  rcases local_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hαθ, hα1⟩ | ⟨hθ1, hα1, hαθ⟩ | hmax
  · rw [localInhomogeneousNorm_eq_le_min B Ω K hθ hα h1]
    simp only [h1.trans (min_le_right 1 θ), h1.trans (min_le_left 1 θ), ↓reduceIte]
  · rw [localInhomogeneousNorm_eq_mid_lt B Ω K hθ hθ1 hαθ hα1]
    simp only [not_le.mpr hαθ, hα1, ↓reduceIte]
  · rw [localInhomogeneousNorm_eq_mid_gt B Ω K hθ1 hα1 hαθ]
    simp only [hαθ, not_le.mpr hα1, ↓reduceIte]
  · rw [localInhomogeneousNorm_eq_gt_max B Ω K hθ hmax]
    simp only [not_le.mpr (lt_of_le_of_lt (le_max_right 1 θ) hmax),
      not_le.mpr (lt_of_le_of_lt (le_max_left 1 θ) hmax), ↓reduceIte]

private abbrev FlowQuots (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Set ℝ :=
  {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω K ∧
    r = |u (flow τ z) - u z| / |τ| ^ e}

private abbrev HY (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if a ≤ θ then InLocalYHolder B Ω θ a u
  else (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
    InLocalIntrinsicHolder B Ω θ (a - θ) (YBDeriv B u)

private abbrev HZ (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if a ≤ 1 then ∀ i : Fin d, InLocalZHolder B Ω i a u
  else (∀ (i : Fin d), ∀ z ∈ Ω,
      DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
    ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (a - 1) (ZBiDeriv B i u)

private abbrev SY (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if a ≤ θ then localYHolderSeminorm B Ω K θ a u
  else localIntrinsicHolderSeminorm B Ω K θ (a - θ) (YBDeriv B u)

private abbrev NY (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if a ≤ θ then localYHolderSeminorm B Ω K θ a u
  else localInhomogeneousNorm B Ω K θ (a - θ) (YBDeriv B u)

private abbrev SZ (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  ∑ i : Fin d, if a ≤ 1 then localZHolderSeminorm B Ω K i a u
    else localIntrinsicHolderSeminorm B Ω K θ (a - 1) (ZBiDeriv B i u)

private abbrev NZ (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  ∑ i : Fin d, if a ≤ 1 then localZHolderSeminorm B Ω K i a u
    else localInhomogeneousNorm B Ω K θ (a - 1) (ZBiDeriv B i u)

private lemma flowQuots_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup (FlowQuots B Ω K flow e u) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)

private lemma localFlow_deriv0_eqOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hflow : ∀ z ∈ Ω, ∀ τ, |τ| < exitRadius B Ω z → flow τ z ∈ Ω)
    {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    Set.EqOn (fun z ↦ deriv (fun τ ↦ f (flow τ z)) 0)
      (fun z ↦ deriv (fun τ ↦ g (flow τ z)) 0) Ω ∧
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0 ↔
        DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) := by
  have hev : ∀ z ∈ Ω, (fun τ ↦ f (flow τ z)) =ᶠ[𝓝 0] (fun τ ↦ g (flow τ z)) := fun z hz ↦ by
    filter_upwards [Metric.ball_mem_nhds 0 (exitRadius_pos hΩ hz)] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ; exact hfg (hflow z hz τ hτ)
  exact ⟨fun z hz ↦ (hev z hz).deriv_eq, fun z hz ↦ (hev z hz).differentiableAt_iff⟩

private lemma flowQuots_eq_of_eqOn {B : BlockDrift d} {Ω K' : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hflow : ∀ z ∈ K', ∀ τ : ℝ, |τ| < domainExitRadius B Ω K' → flow τ z ∈ Ω)
    (hK'Ω : K' ⊆ Ω) (e : ℝ) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    FlowQuots B Ω K' flow e f = FlowQuots B Ω K' flow e g := by
  ext r; constructor <;> rintro ⟨z, hz, τ, hτ0, hτδ, rfl⟩ <;> refine ⟨z, hz, τ, hτ0, hτδ, ?_⟩ <;>
    rw [hfg (hflow z hz τ hτδ), hfg (hK'Ω hz)]

private lemma local_congrOn_aux {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    (InLocalIntrinsicHolder B Ω θ α f ↔ InLocalIntrinsicHolder B Ω θ α g) ∧
      localIntrinsicHolderSeminorm B Ω K θ α f = localIntrinsicHolderSeminorm B Ω K θ α g ∧
      localInhomogeneousNorm B Ω K θ α f = localInhomogeneousNorm B Ω K θ α g := by
  have himg : ∀ u v : KolmogorovGroup B.toCLM → ℝ, Set.EqOn u v Ω →
      (fun z ↦ |u z|) '' K = (fun z ↦ |v z|) '' K := fun u v huv ↦ by
    ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [← huv (hKΩ hz), h]⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [huv (hKΩ hz), h]⟩⟩
  refine local_split_induction B θ hθ
    (fun a u ↦ ∀ v, Set.EqOn u v Ω →
      (InLocalIntrinsicHolder B Ω θ a u ↔ InLocalIntrinsicHolder B Ω θ a v) ∧
      localIntrinsicHolderSeminorm B Ω K θ a u = localIntrinsicHolderSeminorm B Ω K θ a v ∧
      localInhomogeneousNorm B Ω K θ a u = localInhomogeneousNorm B Ω K θ a v)
    (fun a u ha ihY ihZ v huv ↦ ?_) α f hα g hfg
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha, inLocalIntrinsicHolder_iff_split B Ω hθ ha,
    localIntrinsicHolderSeminorm_eq_split B Ω K hθ ha,
    localIntrinsicHolderSeminorm_eq_split B Ω K hθ ha,
    localInhomogeneousNorm_eq_split B Ω K hθ ha,
    localInhomogeneousNorm_eq_split B Ω K hθ ha, himg u v huv]
  have hY : (HY B Ω θ a u ↔ HY B Ω θ a v) ∧
      SY B Ω K θ a u = SY B Ω K θ a v ∧ NY B Ω K θ a u = NY B Ω K θ a v := by
    by_cases haθ : a ≤ θ
    · have hs : ∀ K' ⊆ Ω, FlowQuots B Ω K' (expYB B) (a / θ) u =
          FlowQuots B Ω K' (expYB B) (a / θ) v := fun _ hK'Ω ↦ flowQuots_eq_of_eqOn
        (fun _ hz _ hτ ↦ expYB_mem_of_lt_domainExitRadius hz hτ) hK'Ω (a / θ) huv
      simp only [HY, SY, NY, haθ, ↓reduceIte, inLocalYHolder_def, localYHolderSeminorm_def]
      exact ⟨forall_congr' fun K' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        imp_congr_right fun hK'Ω ↦ iff_of_eq (congrArg BddAbove (hs K' hK'Ω)),
        congrArg sSup (hs K hKΩ), congrArg sSup (hs K hKΩ)⟩
    · obtain ⟨hYe, hYd⟩ := localFlow_deriv0_eqOn hΩ
        (fun _ _ _ hτ ↦ expYB_mem_of_lt_exitRadius hτ) huv
      obtain ⟨i1, i2, i3⟩ := ihY (lt_of_not_ge haθ) (YBDeriv B v) fun z hz ↦ by
        rw [YBDeriv_def, YBDeriv_def]; exact hYe hz
      simp only [HY, SY, NY, haθ, ↓reduceIte]
      exact ⟨and_congr (forall₂_congr hYd) i1, i2, i3⟩
  have hZ : (HZ B Ω θ a u ↔ HZ B Ω θ a v) ∧
      SZ B Ω K θ a u = SZ B Ω K θ a v ∧ NZ B Ω K θ a u = NZ B Ω K θ a v := by
    by_cases ha1 : a ≤ 1
    · have hz : ∀ i : Fin d, (InLocalZHolder B Ω i a u ↔ InLocalZHolder B Ω i a v) ∧
          localZHolderSeminorm B Ω K i a u = localZHolderSeminorm B Ω K i a v := fun i ↦ by
        have hs : ∀ K' ⊆ Ω, FlowQuots B Ω K' (expZB B (coordBasis i)) a u =
            FlowQuots B Ω K' (expZB B (coordBasis i)) a v := fun _ hK'Ω ↦ flowQuots_eq_of_eqOn
          (fun _ hz _ hτ ↦ expZB_mem_of_lt_domainExitRadius hz i hτ) hK'Ω a huv
        simp only [inLocalZHolder_def, localZHolderSeminorm_def]
        exact ⟨forall_congr' fun K' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
          imp_congr_right fun hK'Ω ↦ iff_of_eq (congrArg BddAbove (hs K' hK'Ω)),
          congrArg sSup (hs K hKΩ)⟩
      simp only [HZ, SZ, NZ, ha1, ↓reduceIte]
      exact ⟨forall_congr' fun i ↦ (hz i).1,
        Finset.sum_congr rfl fun i _ ↦ (hz i).2, Finset.sum_congr rfl fun i _ ↦ (hz i).2⟩
    · have hZd := fun i ↦ localFlow_deriv0_eqOn hΩ
        (fun _ _ _ hτ ↦ expZB_mem_of_lt_exitRadius i hτ) huv
      have iZ := fun i ↦ ihZ (lt_of_not_ge ha1) i (ZBiDeriv B i v) fun z hz ↦ by
        rw [ZBiDeriv_apply, ZBDeriv_def, ZBiDeriv_apply, ZBDeriv_def]; exact (hZd i).1 hz
      simp only [HZ, SZ, NZ, ha1, ↓reduceIte]
      exact ⟨and_congr (forall_congr' fun i ↦ forall₂_congr (hZd i).2)
          (forall_congr' fun i ↦ (iZ i).1),
        Finset.sum_congr rfl fun i _ ↦ (iZ i).2.1, Finset.sum_congr rfl fun i _ ↦ (iZ i).2.2⟩
  exact ⟨and_congr hY.1 hZ.1, congrArg₂ (· + ·) hY.2.1 hZ.2.1,
    congrArg _ (congrArg₂ (· + ·) hY.2.2 hZ.2.2)⟩

theorem inLocalIntrinsicHolder_congrOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {θ α : ℝ} {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    InLocalIntrinsicHolder B Ω θ α f ↔ InLocalIntrinsicHolder B Ω θ α g := by
  by_cases h : 0 < θ ∧ 0 < α
  · exact (local_congrOn_aux hΩ (Set.empty_subset Ω) h.1 h.2 hfg).1
  · constructor <;> intro hf <;> exact absurd (inLocalIntrinsicHolder_pos hf) h

theorem localIntrinsicHolderSeminorm_congrOn {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    localIntrinsicHolderSeminorm B Ω K θ α f = localIntrinsicHolderSeminorm B Ω K θ α g :=
  (local_congrOn_aux hΩ hKΩ hθ hα hfg).2.1

theorem localInhomogeneousNorm_congrOn {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    localInhomogeneousNorm B Ω K θ α f = localInhomogeneousNorm B Ω K θ α g :=
  (local_congrOn_aux hΩ hKΩ hθ hα hfg).2.2

theorem inLocalIntrinsicHolder_zero (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    InLocalIntrinsicHolder B Ω θ α 0 ∧
      ∀ K, localIntrinsicHolderSeminorm B Ω K θ α 0 = 0 ∧
        localInhomogeneousNorm B Ω K θ α 0 = 0 := by
  have hY0 : YBDeriv B (0 : KolmogorovGroup B.toCLM → ℝ) = 0 := funext fun z ↦ YBDeriv_const B 0 z
  have hZ0 : ∀ i : Fin d, ZBiDeriv B i (0 : KolmogorovGroup B.toCLM → ℝ) = 0 :=
    fun i ↦ funext fun z ↦ by rw [ZBiDeriv_apply]; exact ZBDeriv_const B _ 0 z
  have hfl0 : ∀ (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ),
      (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K flow e 0)) ∧
      ∀ K, sSup (FlowQuots B Ω K flow e 0) = 0 := fun flow e ↦
    ⟨fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; simp⟩, fun K ↦ le_antisymm
      (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, rfl⟩; simp) le_rfl) (flowQuots_nonneg ..)⟩
  have hs0 : ∀ K, sSup ((fun z ↦ |(0 : KolmogorovGroup B.toCLM → ℝ) z|) '' K) = 0 := fun K ↦
    le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; simp) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; simp))
  refine local_split_induction B θ hθ
    (fun a u ↦ u = 0 → InLocalIntrinsicHolder B Ω θ a 0 ∧
      ∀ K, localIntrinsicHolderSeminorm B Ω K θ a 0 = 0 ∧ localInhomogeneousNorm B Ω K θ a 0 = 0)
    (fun a u ha ihY ihZ hu0 ↦ ?_) α 0 hα rfl
  subst hu0; rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha]; refine ⟨⟨?_, ?_⟩, fun K ↦ ?_⟩
  · by_cases haθ : a ≤ θ <;> simp only [haθ, ↓reduceIte]
    · rw [inLocalYHolder_def]; exact (hfl0 (expYB B) (a / θ)).1
    · rw [hY0]; exact ⟨fun _ _ ↦ differentiableAt_const 0, (ihY (lt_of_not_ge haθ) hY0).1⟩
  · by_cases ha1 : a ≤ 1 <;> simp only [ha1, ↓reduceIte]
    · intro i; rw [inLocalZHolder_def]; exact (hfl0 (expZB B (coordBasis i)) a).1
    · simp only [hZ0]; exact ⟨fun _ _ _ ↦ differentiableAt_const 0,
        fun i ↦ (ihZ (lt_of_not_ge ha1) i (hZ0 i)).1⟩
  · rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ ha,
      localInhomogeneousNorm_eq_split B Ω K hθ ha, hs0 K, zero_add]
    have hYp : SY B Ω K θ a 0 = 0 ∧ NY B Ω K θ a 0 = 0 := by
      by_cases haθ : a ≤ θ <;> simp only [SY, NY, haθ, ↓reduceIte]
      · simp only [localYHolderSeminorm_def]; exact ⟨(hfl0 _ _).2 K, (hfl0 _ _).2 K⟩
      · rw [hY0]; exact (ihY (lt_of_not_ge haθ) hY0).2 K
    have hZp : SZ B Ω K θ a 0 = 0 ∧ NZ B Ω K θ a 0 = 0 := by
      by_cases ha1 : a ≤ 1 <;> simp only [SZ, NZ, ha1, ↓reduceIte]
      · simp only [localZHolderSeminorm_def]
        exact ⟨Finset.sum_eq_zero fun i _ ↦ (hfl0 _ a).2 K,
          Finset.sum_eq_zero fun i _ ↦ (hfl0 _ a).2 K⟩
      · exact ⟨Finset.sum_eq_zero fun i _ ↦ by
            rw [hZ0 i]; exact ((ihZ (lt_of_not_ge ha1) i (hZ0 i)).2 K).1,
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hZ0 i]; exact ((ihZ (lt_of_not_ge ha1) i (hZ0 i)).2 K).2⟩
    exact ⟨by change SY B Ω K θ a 0 + SZ B Ω K θ a 0 = 0; rw [hYp.1, hZp.1, add_zero],
      by change NY B Ω K θ a 0 + NZ B Ω K θ a 0 = 0; rw [hYp.2, hZp.2, add_zero]⟩

end LocalStructure

/-! ### 3. Remark 5.2 Monotonicity, Continuity on $\Omega$, Subdomain Restriction, Linearity -/

section LocalMonotonicityAndContinuity

variable {d : ℕ}

private lemma abs_le_of_mem_uIcc {s τ : ℝ} (hs : s ∈ Set.uIcc 0 τ) : |s| ≤ |τ| := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

private lemma sup_abs_nonneg {B : BlockDrift d} (K : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup ((fun z ↦ |u z|) '' K) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

private lemma splitY_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ SY B Ω K θ α u ∧ 0 ≤ NY B Ω K θ α u := by
  by_cases h : α ≤ θ <;> simp only [SY, NY, h, ↓reduceIte]
  · exact ⟨localYHolderSeminorm_nonneg _ _ _ _ _ _, localYHolderSeminorm_nonneg _ _ _ _ _ _⟩
  · exact ⟨localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _,
      localInhomogeneousNorm_nonneg _ _ _ _ _ _⟩

private lemma splitZ_nonneg (B : BlockDrift d) (Ω K : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ SZ B Ω K θ α u ∧ 0 ≤ NZ B Ω K θ α u := by
  by_cases h : α ≤ 1 <;> simp only [SZ, NZ, h, ↓reduceIte]
  · exact ⟨Finset.sum_nonneg fun _ _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _,
      Finset.sum_nonneg fun _ _ ↦ localZHolderSeminorm_nonneg _ _ _ _ _ _⟩
  · exact ⟨Finset.sum_nonneg fun _ _ ↦ localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _,
      Finset.sum_nonneg fun _ _ ↦ localInhomogeneousNorm_nonneg _ _ _ _ _ _⟩

private lemma localFlow_hasDerivAt_seq {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    {seq : ℕ → KolmogorovGroup B.toCLM → ℝ} {n : ℕ}
    (hD : ∀ j < n, ∀ w ∈ Ω, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    {j : ℕ} (hj : j < n) {z : KolmogorovGroup B.toCLM} {s : ℝ} (hs : φ s z ∈ Ω) :
    HasDerivAt (fun r ↦ seq j (φ r z)) (seq (j + 1) (φ s z)) s := by
  have hd : HasDerivAt (fun r : ℝ ↦ r + (-s)) 1 s := by
    simpa using (hasDerivAt_id s).add_const (-s)
  have h0 : HasDerivAt (fun r ↦ seq j (φ r (φ s z))) (seq (j + 1) (φ s z))
      ((fun r : ℝ ↦ r + (-s)) s) := by
    dsimp only; rw [add_neg_cancel]; exact hD j hj (φ s z) hs
  have heq : (fun r ↦ seq j (φ (r + (-s)) (φ s z))) = fun r ↦ seq j (φ r z) := funext fun r ↦ by
    rw [← hφ_add s (r + (-s)) z, add_add_neg_cancel'_right]
  simpa [Function.comp_def, heq] using h0.comp s hd

private lemma localFlow_mvt_le {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ0 : ∀ w, φ 0 w = w) (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    {f : KolmogorovGroup B.toCLM → ℝ} (hD : ∀ w ∈ Ω, DifferentiableAt ℝ (fun r ↦ f (φ r w)) 0)
    {z : KolmogorovGroup B.toCLM} {τ M : ℝ}
    (hmem : ∀ s ∈ Set.uIcc 0 τ, φ s z ∈ Ω)
    (hM : ∀ s ∈ Set.uIcc 0 τ, |deriv (fun r ↦ f (φ r (φ s z))) 0| ≤ M) :
    |f (φ τ z) - f z| ≤ M * |τ| := by
  let seq : ℕ → KolmogorovGroup B.toCLM → ℝ
    | 0 => f | _ + 1 => fun w ↦ deriv (fun r ↦ f (φ r w)) 0
  have hDs : ∀ j < 1, ∀ w ∈ Ω, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0 := by
    rintro ⟨_ | _⟩ hj w hw; · exact (hD w hw).hasDerivAt
    · omega
  have h := (convex_uIcc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (localFlow_hasDerivAt_seq hφ_add hDs zero_lt_one (hmem s hs)).hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hM s hs) right_mem_uIcc left_mem_uIcc
  rw [abs_sub_comm]; simpa only [seq, hφ0, Real.norm_eq_abs, zero_sub, abs_neg] using h

private lemma localYHolderSeminorm_le_norm_of_le (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγθ : γ ≤ θ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    localYHolderSeminorm B Ω K θ γ u ≤ localInhomogeneousNorm B Ω K θ γ u := by
  rw [localInhomogeneousNorm_eq_split B Ω K hθ hγ]; simp only [hγθ, ↓reduceIte]
  linarith [sup_abs_nonneg K u, (splitZ_nonneg B Ω K θ γ u).2]

private lemma localZHolderSeminorm_le_norm_of_le (B : BlockDrift d)
    (Ω K : Set (KolmogorovGroup B.toCLM)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    localZHolderSeminorm B Ω K i γ u ≤ localInhomogeneousNorm B Ω K θ γ u := by
  have h := localIntrinsicHolderSeminorm_le_localInhomogeneousNorm B Ω K θ γ u
  rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hγ] at h; simp only [hγ1, ↓reduceIte] at h
  exact (Finset.single_le_sum (f := fun j ↦ localZHolderSeminorm B Ω K j γ u)
    (fun j _ ↦ localZHolderSeminorm_nonneg B Ω K j γ u) (Finset.mem_univ i)).trans
    (by linarith [(splitY_nonneg B Ω K θ γ u).1])

private lemma flowQuots_rpow_le_of_le_one {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) {u : KolmogorovGroup B.toCLM → ℝ}
    (hbdd : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K φ e₂ u)) :
    (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K φ e₁ u)) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        sSup (FlowQuots B Ω K φ e₁ u) ≤ sSup (FlowQuots B Ω K φ e₂ u) := by
  have hmem : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      ∀ r ∈ FlowQuots B Ω K φ e₁ u, r ≤ sSup (FlowQuots B Ω K φ e₂ u) := by
    intro K hK hKne hKΩ; rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
    have hpow := Real.rpow_le_rpow_of_exponent_ge hτ0
      (hτδ.le.trans (domainExitRadius_le_one B hKne)) he
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hτ0 e₂) hpow).trans
      (le_csSup (hbdd K hK hKne hKΩ) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
  exact ⟨fun K hK hKne hKΩ ↦ ⟨_, hmem K hK hKne hKΩ⟩,
    fun K hK hKne hKΩ ↦ Real.sSup_le (hmem K hK hKne hKΩ) (flowQuots_nonneg B Ω K φ e₂ u)⟩

private lemma localFlow_mono_mvt_step {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ0 : ∀ w, φ 0 w = w) (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    (hφ_mem : ∀ K, K ⊆ Ω → ∀ z ∈ K, ∀ s, |s| < domainExitRadius B Ω K → φ s z ∈ Ω)
    {θ c α' α γ C₀ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hα'c : α' ≤ c) (hcα : c < α)
    (hγ : 0 < γ) (hC₀ : 0 ≤ C₀) (u Df : KolmogorovGroup B.toCLM → ℝ)
    (hD : ∀ w ∈ Ω, DifferentiableAt ℝ (fun r ↦ u (φ r w)) 0)
    (hDf_eq : ∀ w ∈ Ω, deriv (fun r ↦ u (φ r w)) 0 = Df w) (hDf_cont : ContinuousOn Df Ω)
    (hDf_norm : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      localInhomogeneousNorm B Ω K θ γ Df ≤ C₀ * localInhomogeneousNorm B Ω K θ (α - c) Df)
    (hDf_inc : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → ∀ z ∈ K, ∀ s,
      |s| < domainExitRadius B Ω K →
      |Df (φ s z) - Df z| ≤ localInhomogeneousNorm B Ω K θ γ Df * |s| ^ (γ / c)) :
    (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K φ (α' / c) u)) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        sSup (FlowQuots B Ω K φ (α' / c) u) ≤
          (C₀ + 1) * localInhomogeneousNorm B Ω K θ (α - c) Df := by
  have hmem : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      ∀ r ∈ FlowQuots B Ω K φ (α' / c) u,
        r ≤ (C₀ + 1) * localInhomogeneousNorm B Ω K θ (α - c) Df := by
    intro K hK hKne hKΩ; rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 (α' / c))).mpr ?_
    have hpow : |τ| ≤ |τ| ^ (α' / c) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hτ0
        (hτδ.le.trans (domainExitRadius_le_one B hKne)) ((div_le_one hc).mpr hα'c)
    have hmvt := localFlow_mvt_le (M := (C₀ + 1) * localInhomogeneousNorm B Ω K θ (α - c) Df)
      hφ0 hφ_add hD (fun s hs ↦ hφ_mem K hKΩ z hz s (lt_of_le_of_lt (abs_le_of_mem_uIcc hs) hτδ))
      fun s hs ↦ by
        have hlt := lt_of_le_of_lt (abs_le_of_mem_uIcc hs) hτδ
        rw [hDf_eq _ (hφ_mem K hKΩ z hz s hlt)]
        have hs1 := Real.rpow_le_one (abs_nonneg s)
          (hlt.le.trans (domainExitRadius_le_one B hKne)) (div_pos hγ hc).le
        have hpt := abs_le_localInhomogeneousNorm (Ω := Ω) hK hθ (sub_pos.mpr hcα)
          (hDf_cont.mono hKΩ) hz
        have htri : |Df (φ s z)| ≤ |Df (φ s z) - Df z| + |Df z| := by
          simpa using abs_sub_le (Df (φ s z)) (Df z) 0
        have hinc_le := (mul_le_of_le_one_right (localInhomogeneousNorm_nonneg _ _ _ _ _ _) hs1)
          |>.trans (hDf_norm K hK hKne hKΩ)
        linarith [hDf_inc K hK hKne hKΩ z hz s hlt]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by positivity) (localInhomogeneousNorm_nonneg _ _ _ _ _ _)))
  exact ⟨fun K hK hKne hKΩ ↦ ⟨_, hmem K hK hKne hKΩ⟩, fun K hK hKne hKΩ ↦
    Real.sSup_le (hmem K hK hKne hKΩ)
      (mul_nonneg (by positivity) (localInhomogeneousNorm_nonneg _ _ _ _ _ _))⟩

private lemma local_mono_and_cont_aux {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ : ℝ} (hθ : 0 < θ) :
    ∀ (n : ℕ) (α : ℝ), 0 < α → Nat.ceil (α / min 1 θ) ≤ n →
      (∀ u : KolmogorovGroup B.toCLM → ℝ, InLocalIntrinsicHolder B Ω θ α u → ContinuousOn u Ω) ∧
      (∀ α' : ℝ, 0 < α' → α' < α → ∃ C ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
        InLocalIntrinsicHolder B Ω θ α u → InLocalIntrinsicHolder B Ω θ α' u ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ α' u ≤ C * localInhomogeneousNorm B Ω K θ α u) := by
  intro n; induction n with
  | zero =>
    intro α hα hn
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα (lt_min zero_lt_one hθ))) hn)
      (Nat.lt_irrefl 0)
  | succ n ih =>
    intro α hα hn
    have hm_pos : 0 < min 1 θ := lt_min zero_lt_one hθ
    have hstep_le : ∀ {c : ℝ}, min 1 θ ≤ c → c < α → Nat.ceil ((α - c) / min 1 θ) ≤ n :=
      fun hc hca ↦ Nat.le_of_lt_succ (lt_of_lt_of_le (ceil_sub_lt hm_pos hc hca) hn)
    have hmono : ∀ α' : ℝ, 0 < α' → α' < α → ∃ C ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
        InLocalIntrinsicHolder B Ω θ α u → InLocalIntrinsicHolder B Ω θ α' u ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ α' u ≤ C * localInhomogeneousNorm B Ω K θ α u := by
      intro α' hα' hα'α
      have hmin_cap : ∀ (c : ℝ) (hc : 0 < c) (hc_min : min 1 θ ≤ c) (hcα : c < α),
          ∃ C₀ ≥ (1 : ℝ), ∀ f : KolmogorovGroup B.toCLM → ℝ,
            InLocalIntrinsicHolder B Ω θ (α - c) f → ContinuousOn f Ω ∧
            InLocalIntrinsicHolder B Ω θ (min (α - c) c) f ∧
            ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
              localInhomogeneousNorm B Ω K θ (min (α - c) c) f ≤
                C₀ * localInhomogeneousNorm B Ω K θ (α - c) f := fun c hc hc_min hcα ↦ by
        obtain ⟨ih_cont, ih_mono⟩ := ih (α - c) (sub_pos.mpr hcα) (hstep_le hc_min hcα)
        by_cases hsub : α - c ≤ c
        · refine ⟨1, le_rfl, fun f hf ↦ ?_⟩; rw [min_eq_left hsub]
          exact ⟨ih_cont f hf, hf, fun K _ _ _ ↦ by rw [one_mul]⟩
        · obtain ⟨C₀, hC₀, hfn⟩ := ih_mono c hc (lt_of_not_ge hsub)
          refine ⟨C₀, hC₀, fun f hf ↦ ?_⟩; rw [min_eq_right (lt_of_not_ge hsub).le]
          exact ⟨ih_cont f hf, hfn f hf⟩
      obtain ⟨CY, hCY1, hCY_fn⟩ : ∃ CY ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
          InLocalIntrinsicHolder B Ω θ α u → HY B Ω θ α' u ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → NY B Ω K θ α' u ≤ CY * NY B Ω K θ α u := by
        by_cases hα'θ : α' ≤ θ <;> by_cases hαθ : α ≤ θ
        · refine ⟨1, le_rfl, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hαθ, ↓reduceIte] at hu
          have hq := flowQuots_rpow_le_of_le_one (div_le_div_of_nonneg_right hα'α.le hθ.le)
            ((inLocalYHolder_def B Ω θ α u).mp hu.1)
          simp only [HY, NY, hα'θ, hαθ, ↓reduceIte, inLocalYHolder_def, localYHolderSeminorm_def,
            one_mul]; exact hq
        · have hθα := lt_of_not_ge hαθ
          obtain ⟨C₀, _, hC₀_fn⟩ := hmin_cap θ hθ (min_le_right 1 θ) hθα
          refine ⟨C₀ + 1, by linarith, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hαθ, ↓reduceIte] at hu
          obtain ⟨hcont_Df, hDf_in, hDf_norm⟩ := hC₀_fn (YBDeriv B u) hu.1.2
          have hγ_le : min (α - θ) θ ≤ θ := min_le_right _ _
          have hγ_pos : 0 < min (α - θ) θ := lt_min (sub_pos.mpr hθα) hθ
          have hY_in : InLocalYHolder B Ω θ (min (α - θ) θ) (YBDeriv B u) := by
            rw [inLocalIntrinsicHolder_iff_split B Ω hθ hγ_pos] at hDf_in
            simp only [hγ_le, ↓reduceIte] at hDf_in; exact hDf_in.1
          have hmvt := localFlow_mono_mvt_step (expYB_zero B) (expYB_add B)
            (fun _ _ _ hz s hs ↦ expYB_mem_of_lt_domainExitRadius hz hs) hθ hθ hα'θ hθα hγ_pos
            (by linarith) u (YBDeriv B u) hu.1.1 (fun w _ ↦ (YBDeriv_def B u w).symm) hcont_Df
            hDf_norm fun K hK hKne hKΩ z hz s hs ↦
              (abs_expYB_sub_le_localYHolderSeminorm hK hKne hKΩ hθ hγ_pos hY_in hz hs).trans
                (mul_le_mul_of_nonneg_right
                  (localYHolderSeminorm_le_norm_of_le B Ω K hθ hγ_pos hγ_le _) (by positivity))
          simp only [HY, NY, hα'θ, hαθ, ↓reduceIte, inLocalYHolder_def, localYHolderSeminorm_def]
          exact hmvt
        · exact absurd hα'α (by linarith [lt_of_not_ge hα'θ])
        · have hθα' := lt_of_not_ge hα'θ; have hθα := hθα'.trans hα'α
          obtain ⟨_, ihY_mono⟩ := ih (α - θ) (sub_pos.mpr hθα) (hstep_le (min_le_right 1 θ) hθα)
          obtain ⟨CY, hCY1, hCY_fn⟩ := ihY_mono (α' - θ) (sub_pos.mpr hθα') (by linarith)
          refine ⟨CY, hCY1, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hαθ, ↓reduceIte] at hu
          obtain ⟨hreg, hnorm⟩ := hCY_fn (YBDeriv B u) hu.1.2
          simp only [HY, NY, hα'θ, hαθ, ↓reduceIte]
          exact ⟨⟨hu.1.1, hreg⟩, hnorm⟩
      obtain ⟨CZ, hCZ1, hCZ_fn⟩ : ∃ CZ ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
          InLocalIntrinsicHolder B Ω θ α u → HZ B Ω θ α' u ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → NZ B Ω K θ α' u ≤ CZ * NZ B Ω K θ α u := by
        by_cases hα'1 : α' ≤ 1 <;> by_cases hα1 : α ≤ 1
        · refine ⟨1, le_rfl, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hα1, ↓reduceIte] at hu
          have hq := fun i ↦ flowQuots_rpow_le_of_le_one hα'α.le
            ((inLocalZHolder_def B Ω i α u).mp (hu.2 i))
          simp only [HZ, NZ, hα'1, hα1, ↓reduceIte, inLocalZHolder_def, localZHolderSeminorm_def,
            Finset.mul_sum, one_mul]
          exact ⟨fun i ↦ (hq i).1, fun K hK hKne hKΩ ↦ Finset.sum_le_sum fun i _ ↦
            by simpa only [one_mul] using (hq i).2 K hK hKne hKΩ⟩
        · have h1α := lt_of_not_ge hα1
          obtain ⟨C₀, _, hC₀_fn⟩ := hmin_cap 1 zero_lt_one (min_le_left 1 θ) h1α
          refine ⟨C₀ + 1, by linarith, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hα1, ↓reduceIte] at hu
          have hγ_le : min (α - 1) 1 ≤ 1 := min_le_right _ _
          have hγ_pos : 0 < min (α - 1) 1 := lt_min (sub_pos.mpr h1α) zero_lt_one
          have hmvt : ∀ i : Fin d,
              (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
                BddAbove (FlowQuots B Ω K (expZB B (coordBasis i)) α' u)) ∧
              ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
                sSup (FlowQuots B Ω K (expZB B (coordBasis i)) α' u) ≤
                  (C₀ + 1) * localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u) := fun i ↦ by
            obtain ⟨hcont_Df, hDf_in, hDf_norm⟩ := hC₀_fn (ZBiDeriv B i u) (hu.2.2 i)
            have hZ_in : InLocalZHolder B Ω i (min (α - 1) 1) (ZBiDeriv B i u) := by
              rw [inLocalIntrinsicHolder_iff_split B Ω hθ hγ_pos] at hDf_in
              simp only [hγ_le, ↓reduceIte] at hDf_in; exact hDf_in.2 i
            simpa only [div_one] using localFlow_mono_mvt_step (expZB_zero B (coordBasis i))
              (expZB_add B (coordBasis i))
              (fun _ _ _ hz s hs ↦ expZB_mem_of_lt_domainExitRadius hz i hs)
              hθ zero_lt_one hα'1 h1α hγ_pos (by linarith) u (ZBiDeriv B i u) (hu.2.1 i)
              (fun w _ ↦ by rw [ZBiDeriv_apply, ZBDeriv_def]) hcont_Df hDf_norm
              fun K hK hKne hKΩ z hz s hs ↦ by
                simpa only [div_one] using
                  (abs_expZB_sub_le_localZHolderSeminorm hK hKne hKΩ hγ_pos hZ_in hz hs).trans
                    (mul_le_mul_of_nonneg_right
                      (localZHolderSeminorm_le_norm_of_le B Ω K hθ hγ_pos hγ_le i _)
                      (by positivity))
          simp only [HZ, NZ, hα'1, hα1, ↓reduceIte, inLocalZHolder_def, localZHolderSeminorm_def,
            Finset.mul_sum]
          exact ⟨fun i ↦ (hmvt i).1, fun K hK hKne hKΩ ↦
            Finset.sum_le_sum fun i _ ↦ (hmvt i).2 K hK hKne hKΩ⟩
        · exact absurd hα'α (by linarith [lt_of_not_ge hα'1])
        · have h1α' := lt_of_not_ge hα'1; have h1α := h1α'.trans hα'α
          obtain ⟨_, ihZ_mono⟩ := ih (α - 1) (sub_pos.mpr h1α) (hstep_le (min_le_left 1 θ) h1α)
          obtain ⟨CZ, hCZ1, hCZ_fn⟩ := ihZ_mono (α' - 1) (sub_pos.mpr h1α') (by linarith)
          refine ⟨CZ, hCZ1, fun u hu ↦ ?_⟩
          rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu; simp only [hα1, ↓reduceIte] at hu
          have hrec := fun i ↦ hCZ_fn (ZBiDeriv B i u) (hu.2.2 i)
          simp only [HZ, NZ, hα'1, hα1, ↓reduceIte, Finset.mul_sum]
          exact ⟨⟨hu.2.1, fun i ↦ (hrec i).1⟩, fun K hK hKne hKΩ ↦
            Finset.sum_le_sum fun i _ ↦ (hrec i).2 K hK hKne hKΩ⟩
      refine ⟨max CY CZ, le_trans hCY1 (le_max_left CY CZ), fun u hu ↦ ?_⟩
      obtain ⟨hYr, hYn⟩ := hCY_fn u hu; obtain ⟨hZr, hZn⟩ := hCZ_fn u hu
      refine ⟨(inLocalIntrinsicHolder_iff_split B Ω hθ hα' u).mpr ⟨hYr, hZr⟩,
        fun K hK hKne hKΩ ↦ ?_⟩
      rw [localInhomogeneousNorm_eq_split B Ω K hθ hα',
        localInhomogeneousNorm_eq_split B Ω K hθ hα]
      have hs_le := le_mul_of_one_le_left (sup_abs_nonneg K u) (hCY1.trans (le_max_left CY CZ))
      have hY_le := (hYn K hK hKne hKΩ).trans
        (mul_le_mul_of_nonneg_right (le_max_left CY CZ) (splitY_nonneg B Ω K θ α u).2)
      have hZ_le := (hZn K hK hKne hKΩ).trans
        (mul_le_mul_of_nonneg_right (le_max_right CY CZ) (splitZ_nonneg B Ω K θ α u).2)
      linarith
    refine ⟨fun u hu ↦ ?_, hmono⟩
    by_cases hle : α ≤ min 1 θ
    · exact continuousOn_of_inLocalIntrinsicHolder_le_min hB hΩ hθ hα hle hu
    · obtain ⟨_, _, hfn⟩ := hmono (min 1 θ) hm_pos (lt_of_not_ge hle)
      exact continuousOn_of_inLocalIntrinsicHolder_le_min hB hΩ hθ hm_pos le_rfl (hfn u hu).1

/-- Joint continuity on $\Omega$ of every $u \in C^\alpha(\Omega)$ ($\vartheta, \alpha > 0$). -/
theorem continuousOn_of_inLocalIntrinsicHolder {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    ContinuousOn u Ω :=
  (local_mono_and_cont_aux hB hΩ hθ (Nat.ceil (α / min 1 θ)) α hα le_rfl).1 u hu

/-- Remark 5.2 (space inclusion): $C^\alpha(\Omega) \subseteq C^{\alpha'}(\Omega)$ for
$0 < \alpha' \le \alpha$. -/
theorem inLocalIntrinsicHolder_mono {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α' α : ℝ} (hθ : 0 < θ) (hα' : 0 < α')
    (hα'α : α' ≤ α) {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    InLocalIntrinsicHolder B Ω θ α' u := by
  rcases eq_or_lt_of_le hα'α with rfl | hlt; · exact hu
  exact ((local_mono_and_cont_aux hB hΩ hθ (Nat.ceil (α / min 1 θ)) α
    (hα'.trans hlt) le_rfl).2 α' hα' hlt).choose_spec.2 u hu |>.1

/-- Remark 5.2 (inhomogeneous norm bound): there exists $C \ge 1$ depending only on $B, \Omega,
\vartheta, \alpha, \alpha'$ such that $\|u\|_{\widetilde{C}^{\alpha'}(K)} \le C
\|u\|_{\widetilde{C}^\alpha(K)}$ for every compact $K \subseteq \Omega$. -/
theorem localInhomogeneousNorm_mono {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α' α : ℝ} (hθ : 0 < θ) (hα' : 0 < α')
    (hα'α : α' ≤ α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ α' u ≤ C * localInhomogeneousNorm B Ω K θ α u := by
  rcases eq_or_lt_of_le hα'α with rfl | hlt
  · exact ⟨1, le_rfl, fun _ K _ _ _ ↦ by rw [one_mul]⟩
  obtain ⟨C, hC, hfn⟩ := (local_mono_and_cont_aux hB hΩ hθ (Nat.ceil (α / min 1 θ)) α
    (hα'.trans hlt) le_rfl).2 α' hα' hlt
  exact ⟨C, hC, fun {u} hu K hK hKne hKΩ ↦ (hfn u hu).2 K hK hKne hKΩ⟩

/-- Pointwise exit radius increases when enlarging the ambient domain
$\Omega_1 \subseteq \Omega$. -/
theorem exitRadius_mono_domain {B : BlockDrift d} {Ω₁ Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : Ω₁ ⊆ Ω) (z : KolmogorovGroup B.toCLM) : exitRadius B Ω₁ z ≤ exitRadius B Ω z := by
  rw [exitRadius_def, exitRadius_def]
  refine Real.sSup_le ?_ (by rw [← exitRadius_def]; exact exitRadius_nonneg B Ω z)
  rintro δ ⟨hδ0, hδ1, hmem⟩
  exact le_csSup ⟨1, fun _ h ↦ h.2.1⟩ ⟨hδ0, hδ1, fun τ hτ ↦
    ⟨hΩ (hmem τ hτ).1, fun i ↦ hΩ ((hmem τ hτ).2 i)⟩⟩

/-- Domain exit radius increases when enlarging the ambient domain $\Omega_1 \subseteq \Omega$. -/
theorem domainExitRadius_mono_domain {B : BlockDrift d}
    {Ω₁ Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : Ω₁ ⊆ Ω) (hKne : K.Nonempty) :
    domainExitRadius B Ω₁ K ≤ domainExitRadius B Ω K := by
  nth_rw 2 [domainExitRadius_def]; refine le_csInf (hKne.image _) ?_; rintro _ ⟨z, hz, rfl⟩
  exact (domainExitRadius_le_exitRadius B hz).trans (exitRadius_mono_domain hΩ z)

private lemma flowQuots_mono_domain {B : BlockDrift d} {Ω₁ Ω K : Set (KolmogorovGroup B.toCLM)}
    (hΩ : Ω₁ ⊆ Ω) (hKne : K.Nonempty)
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) (hbdd : BddAbove (FlowQuots B Ω K flow e u)) :
    BddAbove (FlowQuots B Ω₁ K flow e u) ∧
      sSup (FlowQuots B Ω₁ K flow e u) ≤ sSup (FlowQuots B Ω K flow e u) := by
  have hsub : FlowQuots B Ω₁ K flow e u ⊆ FlowQuots B Ω K flow e u := fun r ⟨z, hz, τ, h0, hδ, h⟩ ↦
    ⟨z, hz, τ, h0, lt_of_lt_of_le hδ (domainExitRadius_mono_domain hΩ hKne), h⟩
  exact ⟨hbdd.mono hsub, Real.sSup_le (fun r hr ↦ le_csSup hbdd (hsub hr)) (flowQuots_nonneg ..)⟩

private lemma local_mono_domain_aux {B : BlockDrift d} {Ω₁ Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : Ω₁ ⊆ Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    InLocalIntrinsicHolder B Ω₁ θ α u ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω₁ →
        localIntrinsicHolderSeminorm B Ω₁ K θ α u ≤ localIntrinsicHolderSeminorm B Ω K θ α u ∧
        localInhomogeneousNorm B Ω₁ K θ α u ≤ localInhomogeneousNorm B Ω K θ α u := by
  refine local_split_induction B θ hθ
    (fun a f ↦ InLocalIntrinsicHolder B Ω θ a f → InLocalIntrinsicHolder B Ω₁ θ a f ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω₁ →
        localIntrinsicHolderSeminorm B Ω₁ K θ a f ≤ localIntrinsicHolderSeminorm B Ω K θ a f ∧
        localInhomogeneousNorm B Ω₁ K θ a f ≤ localInhomogeneousNorm B Ω K θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [inLocalIntrinsicHolder_iff_split B Ω₁ hθ ha]
  have hY : HY B Ω₁ θ a f ∧ ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω₁ →
      SY B Ω₁ K θ a f ≤ SY B Ω K θ a f ∧ NY B Ω₁ K θ a f ≤ NY B Ω K θ a f := by
    by_cases haθ : a ≤ θ <;> simp only [HY, SY, NY, haθ, ↓reduceIte] at hf ⊢
    · have hb := (inLocalYHolder_def B Ω θ a f).mp hf.1
      refine ⟨(inLocalYHolder_def B Ω₁ θ a f).mpr fun K hK hKne hKΩ₁ ↦
          (flowQuots_mono_domain hΩ hKne (expYB B) (a / θ) f (hb K hK hKne (hKΩ₁.trans hΩ))).1,
        fun K hK hKne hKΩ₁ ↦ ?_⟩
      have hle := (flowQuots_mono_domain hΩ hKne (expYB B) (a / θ) f
        (hb K hK hKne (hKΩ₁.trans hΩ))).2
      rw [← localYHolderSeminorm_def, ← localYHolderSeminorm_def] at hle; exact ⟨hle, hle⟩
    · obtain ⟨hY_in, hY_bd⟩ := ihY (lt_of_not_ge haθ) hf.1.2
      exact ⟨⟨fun z hz ↦ hf.1.1 z (hΩ hz), hY_in⟩, hY_bd⟩
  have hZ : HZ B Ω₁ θ a f ∧ ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω₁ →
      SZ B Ω₁ K θ a f ≤ SZ B Ω K θ a f ∧ NZ B Ω₁ K θ a f ≤ NZ B Ω K θ a f := by
    by_cases ha1 : a ≤ 1 <;> simp only [HZ, SZ, NZ, ha1, ↓reduceIte] at hf ⊢
    · have hb := fun i ↦ (inLocalZHolder_def B Ω i a f).mp (hf.2 i)
      refine ⟨fun i ↦ (inLocalZHolder_def B Ω₁ i a f).mpr fun K hK hKne hKΩ₁ ↦
          (flowQuots_mono_domain hΩ hKne (expZB B (coordBasis i)) a f
            (hb i K hK hKne (hKΩ₁.trans hΩ))).1, fun K hK hKne hKΩ₁ ↦ ?_⟩
      have hle : ∀ i, localZHolderSeminorm B Ω₁ K i a f ≤ localZHolderSeminorm B Ω K i a f :=
        fun i ↦ by simpa only [localZHolderSeminorm_def] using
          (flowQuots_mono_domain hΩ hKne (expZB B (coordBasis i)) a f
            (hb i K hK hKne (hKΩ₁.trans hΩ))).2
      exact ⟨Finset.sum_le_sum fun i _ ↦ hle i, Finset.sum_le_sum fun i _ ↦ hle i⟩
    · have hrec := fun i ↦ ihZ (lt_of_not_ge ha1) i (hf.2.2 i)
      exact ⟨⟨fun i z hz ↦ hf.2.1 i z (hΩ hz), fun i ↦ (hrec i).1⟩, fun K hK hKne hKΩ₁ ↦
        ⟨Finset.sum_le_sum fun i _ ↦ ((hrec i).2 K hK hKne hKΩ₁).1,
         Finset.sum_le_sum fun i _ ↦ ((hrec i).2 K hK hKne hKΩ₁).2⟩⟩
  refine ⟨⟨hY.1, hZ.1⟩, fun K hK hKne hKΩ₁ ↦ ?_⟩
  rw [localIntrinsicHolderSeminorm_eq_split B Ω₁ K hθ ha,
    localIntrinsicHolderSeminorm_eq_split B Ω K hθ ha,
    localInhomogeneousNorm_eq_split B Ω₁ K hθ ha, localInhomogeneousNorm_eq_split B Ω K hθ ha]
  exact ⟨add_le_add (hY.2 K hK hKne hKΩ₁).1 (hZ.2 K hK hKne hKΩ₁).1,
    add_le_add le_rfl (add_le_add (hY.2 K hK hKne hKΩ₁).2 (hZ.2 K hK hKne hKΩ₁).2)⟩

/-- Restriction to a smaller domain: $C^\alpha(\Omega) \subseteq C^\alpha(\Omega_1)$ for
$\Omega_1 \subseteq \Omega$. -/
theorem inLocalIntrinsicHolder_mono_domain {B : BlockDrift d}
    {Ω₁ Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : Ω₁ ⊆ Ω) {θ α : ℝ}
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    InLocalIntrinsicHolder B Ω₁ θ α u :=
  have ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu; (local_mono_domain_aux hΩ hθ hα hu).1

/-- Subdomain seminorm monotonicity on compact $K \subseteq \Omega_1 \subseteq \Omega$. -/
theorem localIntrinsicHolderSeminorm_mono_domain {B : BlockDrift d}
    {Ω₁ Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : Ω₁ ⊆ Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ₁ : K ⊆ Ω₁) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    localIntrinsicHolderSeminorm B Ω₁ K θ α u ≤ localIntrinsicHolderSeminorm B Ω K θ α u :=
  have ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu
  ((local_mono_domain_aux hΩ hθ hα hu).2 K hK hKne hKΩ₁).1

/-- Subdomain inhomogeneous norm monotonicity on compact
$K \subseteq \Omega_1 \subseteq \Omega$. -/
theorem localInhomogeneousNorm_mono_domain {B : BlockDrift d}
    {Ω₁ Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : Ω₁ ⊆ Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ₁ : K ⊆ Ω₁) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    localInhomogeneousNorm B Ω₁ K θ α u ≤ localInhomogeneousNorm B Ω K θ α u :=
  have ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu
  ((local_mono_domain_aux hΩ hθ hα hu).2 K hK hKne hKΩ₁).2

private lemma localFlow_lincomb {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e c₁ c₂ : ℝ)
    {f g : KolmogorovGroup B.toCLM → ℝ}
    (hf : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K flow e f))
    (hg : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω → BddAbove (FlowQuots B Ω K flow e g)) :
    (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      BddAbove (FlowQuots B Ω K flow e (c₁ • f + c₂ • g))) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        sSup (FlowQuots B Ω K flow e (c₁ • f + c₂ • g)) ≤
          |c₁| * sSup (FlowQuots B Ω K flow e f) + |c₂| * sSup (FlowQuots B Ω K flow e g) := by
  have hb : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      BddAbove (FlowQuots B Ω K flow e (c₁ • f + c₂ • g)) ∧
        sSup (FlowQuots B Ω K flow e (c₁ • f + c₂ • g)) ≤
          |c₁| * sSup (FlowQuots B Ω K flow e f) + |c₂| * sSup (FlowQuots B Ω K flow e g) := by
    intro K hK hKne hKΩ
    let M := |c₁| * sSup (FlowQuots B Ω K flow e f) + |c₂| * sSup (FlowQuots B Ω K flow e g)
    have hM : ∀ r ∈ FlowQuots B Ω K flow e (c₁ • f + c₂ • g), r ≤ M := by
      rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
      refine (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mpr ?_
      have hbf := (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mp
        (le_csSup (hf K hK hKne hKΩ) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
      have hbg := (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mp
        (le_csSup (hg K hK hKne hKΩ) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
      have hsp : (c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z =
          c₁ * (f (flow τ z) - f z) + c₂ * (g (flow τ z) - g z) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have htri : |(c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z| ≤
          |c₁| * |f (flow τ z) - f z| + |c₂| * |g (flow τ z) - g z| := by
        rw [hsp]; simpa [abs_mul] using
          abs_add_le (c₁ * (f (flow τ z) - f z)) (c₂ * (g (flow τ z) - g z))
      calc |(c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z|
        _ ≤ |c₁| * (sSup (FlowQuots B Ω K flow e f) * |τ| ^ e) +
            |c₂| * (sSup (FlowQuots B Ω K flow e g) * |τ| ^ e) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hbf (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hbg (abs_nonneg _)))
        _ = M * |τ| ^ e := by dsimp [M]; ring
    exact ⟨⟨M, hM⟩, Real.sSup_le hM (add_nonneg (mul_nonneg (abs_nonneg _)
      (flowQuots_nonneg ..)) (mul_nonneg (abs_nonneg _) (flowQuots_nonneg ..)))⟩
  exact ⟨fun K hK hKne hKΩ ↦ (hb K hK hKne hKΩ).1, fun K hK hKne hKΩ ↦ (hb K hK hKne hKΩ).2⟩

private lemma local_deriv0_lincomb {B : BlockDrift d} (Ω : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (c₁ c₂ : ℝ)
    {f g : KolmogorovGroup B.toCLM → ℝ}
    (hf : ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0)
    (hg : ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) :
    (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0) ∧
    Set.EqOn (fun z ↦ deriv (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0)
      (c₁ • (fun z ↦ deriv (fun τ ↦ f (flow τ z)) 0) +
        c₂ • (fun z ↦ deriv (fun τ ↦ g (flow τ z)) 0)) Ω :=
  ⟨fun z hz ↦ ((hf z hz).const_mul c₁).add ((hg z hz).const_mul c₂), fun z hz ↦
    (deriv_fun_add ((hf z hz).const_mul c₁) ((hg z hz).const_mul c₂)).trans
      (congrArg₂ (· + ·) (deriv_const_mul _ (hf z hz)) (deriv_const_mul _ (hg z hz)))⟩

private lemma local_sum_lincomb {ι : Type*} (s : Finset ι) (c₁ c₂ : ℝ) (f1 f2 f12 : ι → ℝ)
    (h : ∀ i ∈ s, f12 i ≤ |c₁| * f1 i + |c₂| * f2 i) :
    ∑ i ∈ s, f12 i ≤ |c₁| * ∑ i ∈ s, f1 i + |c₂| * ∑ i ∈ s, f2 i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h

private lemma local_lincomb_core {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {θ α : ℝ} (c₁ c₂ : ℝ) {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    InLocalIntrinsicHolder B Ω θ α (c₁ • u + c₂ • v) ∧
      (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localIntrinsicHolderSeminorm B Ω K θ α (c₁ • u + c₂ • v) ≤
          |c₁| * localIntrinsicHolderSeminorm B Ω K θ α u +
            |c₂| * localIntrinsicHolderSeminorm B Ω K θ α v) ∧
      (B.NonDegenerate → ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ α (c₁ • u + c₂ • v) ≤
          |c₁| * localInhomogeneousNorm B Ω K θ α u +
            |c₂| * localInhomogeneousNorm B Ω K θ α v) := by
  obtain ⟨hθ0, hα0⟩ := inLocalIntrinsicHolder_pos hu
  refine local_split_induction B θ hθ0
    (fun a f ↦ ∀ g, InLocalIntrinsicHolder B Ω θ a f → InLocalIntrinsicHolder B Ω θ a g →
      InLocalIntrinsicHolder B Ω θ a (c₁ • f + c₂ • g) ∧
      (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localIntrinsicHolderSeminorm B Ω K θ a (c₁ • f + c₂ • g) ≤
          |c₁| * localIntrinsicHolderSeminorm B Ω K θ a f +
            |c₂| * localIntrinsicHolderSeminorm B Ω K θ a g) ∧
      (B.NonDegenerate → ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ a (c₁ • f + c₂ • g) ≤
          |c₁| * localInhomogeneousNorm B Ω K θ a f +
            |c₂| * localInhomogeneousNorm B Ω K θ a g))
    (fun a f ha ihY ihZ g hf hg ↦ ?_) α u hα0 v hu hv
  have hf_ori := hf; have hg_ori := hg
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ0 ha] at hf hg ⊢
  have hY : HY B Ω θ a (c₁ • f + c₂ • g) ∧ ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      SY B Ω K θ a (c₁ • f + c₂ • g) ≤ |c₁| * SY B Ω K θ a f + |c₂| * SY B Ω K θ a g ∧
      (B.NonDegenerate →
        NY B Ω K θ a (c₁ • f + c₂ • g) ≤ |c₁| * NY B Ω K θ a f + |c₂| * NY B Ω K θ a g) := by
    by_cases haθ : a ≤ θ <;> simp only [HY, SY, NY, haθ, ↓reduceIte] at hf hg ⊢
    · have hl := localFlow_lincomb (expYB B) (a / θ) c₁ c₂
        ((inLocalYHolder_def _ _ _ _ _).mp hf.1) ((inLocalYHolder_def _ _ _ _ _).mp hg.1)
      exact ⟨(inLocalYHolder_def _ _ _ _ _).mpr hl.1, fun K hK hKne hKΩ ↦
        ⟨by simpa only [localYHolderSeminorm_def] using hl.2 K hK hKne hKΩ,
         fun _ ↦ by simpa only [localYHolderSeminorm_def] using hl.2 K hK hKne hKΩ⟩⟩
    · have haθ' := lt_of_not_ge haθ
      obtain ⟨i1, i2, i3⟩ := ihY haθ' _ hf.1.2 hg.1.2
      obtain ⟨hd, hy_d⟩ := local_deriv0_lincomb Ω (expYB B) c₁ c₂ hf.1.1 hg.1.1
      have hy_eq' : Set.EqOn (YBDeriv B (c₁ • f + c₂ • g))
          (c₁ • YBDeriv B f + c₂ • YBDeriv B g) Ω := fun z hz ↦ by
        rw [YBDeriv_def]
        simpa only [YBDeriv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy_d hz
      refine ⟨⟨hd, (inLocalIntrinsicHolder_congrOn hΩ hy_eq').mpr i1⟩, fun K hK hKne hKΩ ↦
        ⟨(localIntrinsicHolderSeminorm_congrOn hΩ hKΩ hθ0 (sub_pos.mpr haθ') hy_eq').symm ▸
           i2 K hK hKne hKΩ,
         fun hB ↦ (localInhomogeneousNorm_congrOn hΩ hKΩ hθ0 (sub_pos.mpr haθ') hy_eq').symm ▸
           i3 hB K hK hKne hKΩ⟩⟩
  have hZ : HZ B Ω θ a (c₁ • f + c₂ • g) ∧ ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      SZ B Ω K θ a (c₁ • f + c₂ • g) ≤ |c₁| * SZ B Ω K θ a f + |c₂| * SZ B Ω K θ a g ∧
      (B.NonDegenerate →
        NZ B Ω K θ a (c₁ • f + c₂ • g) ≤ |c₁| * NZ B Ω K θ a f + |c₂| * NZ B Ω K θ a g) := by
    by_cases ha1 : a ≤ 1 <;> simp only [HZ, SZ, NZ, ha1, ↓reduceIte] at hf hg ⊢
    · have hz := fun i ↦ localFlow_lincomb (expZB B (coordBasis i)) a c₁ c₂
        ((inLocalZHolder_def _ _ _ _ _).mp (hf.2 i)) ((inLocalZHolder_def _ _ _ _ _).mp (hg.2 i))
      refine ⟨fun i ↦ (inLocalZHolder_def _ _ _ _ _).mpr (hz i).1, fun K hK hKne hKΩ ↦
        ⟨local_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦ ?_,
         fun _ ↦ local_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦ ?_⟩⟩ <;>
        simpa only [localZHolderSeminorm_def] using (hz i).2 K hK hKne hKΩ
    · have ha1' := lt_of_not_ge ha1
      have hdz := fun i ↦
        local_deriv0_lincomb Ω (expZB B (coordBasis i)) c₁ c₂ (hf.2.1 i) (hg.2.1 i)
      have hz_eq : ∀ i, Set.EqOn (ZBiDeriv B i (c₁ • f + c₂ • g))
          (c₁ • ZBiDeriv B i f + c₂ • ZBiDeriv B i g) Ω := fun i z hz ↦ by
        rw [ZBiDeriv_apply, ZBDeriv_def]
        simpa only [ZBiDeriv_apply, ZBDeriv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hdz i).2 hz
      have hrec := fun i ↦ ihZ ha1' i _ (hf.2.2 i) (hg.2.2 i)
      refine ⟨⟨fun i ↦ (hdz i).1, fun i ↦ (inLocalIntrinsicHolder_congrOn hΩ (hz_eq i)).mpr
          (hrec i).1⟩, fun K hK hKne hKΩ ↦ ⟨local_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦
            (localIntrinsicHolderSeminorm_congrOn hΩ hKΩ hθ0 (sub_pos.mpr ha1') (hz_eq i)).symm ▸
              (hrec i).2.1 K hK hKne hKΩ,
        fun hB ↦ local_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦
          (localInhomogeneousNorm_congrOn hΩ hKΩ hθ0 (sub_pos.mpr ha1') (hz_eq i)).symm ▸
            (hrec i).2.2 hB K hK hKne hKΩ⟩⟩
  refine ⟨⟨hY.1, hZ.1⟩, fun K hK hKne hKΩ ↦ ?_, fun hB K hK hKne hKΩ ↦ ?_⟩
  · simp only [localIntrinsicHolderSeminorm_eq_split B Ω K hθ0 ha]
    linarith [(hY.2 K hK hKne hKΩ).1, (hZ.2 K hK hKne hKΩ).1]
  · have hf_cont := continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ0 ha hf_ori
    have hg_cont := continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ0 ha hg_ori
    have hs_le : sSup ((fun z ↦ |(c₁ • f + c₂ • g) z|) '' K) ≤
        |c₁| * sSup ((fun z ↦ |f z|) '' K) + |c₂| * sSup ((fun z ↦ |g z|) '' K) := by
      refine Real.sSup_le (fun _ ⟨z, hz, hz_eq⟩ ↦ ?_) (add_nonneg
        (mul_nonneg (abs_nonneg _) (sup_abs_nonneg K f))
        (mul_nonneg (abs_nonneg _) (sup_abs_nonneg K g)))
      subst hz_eq
      have hf_le := le_csSup (hK.bddAbove_image (hf_cont.mono hKΩ).norm) ⟨z, hz, rfl⟩
      have hg_le := le_csSup (hK.bddAbove_image (hg_cont.mono hKΩ).norm) ⟨z, hz, rfl⟩
      simp only [Real.norm_eq_abs] at hf_le hg_le
      have htri : |(c₁ • f + c₂ • g) z| ≤ |c₁| * |f z| + |c₂| * |g z| := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul] using abs_add_le (c₁ * f z)
          (c₂ * g z)
      nlinarith [abs_nonneg c₁, abs_nonneg c₂]
    simp only [localInhomogeneousNorm_eq_split B Ω K hθ0 ha]
    linarith [(hY.2 K hK hKne hKΩ).2 hB, (hZ.2 K hK hKne hKΩ).2 hB]

theorem inLocalIntrinsicHolder_add {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {θ α : ℝ} {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    InLocalIntrinsicHolder B Ω θ α (u + v) := by simpa using (local_lincomb_core hΩ 1 1 hu hv).1

theorem localIntrinsicHolderSeminorm_add_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ α : ℝ} {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    localIntrinsicHolderSeminorm B Ω K θ α (u + v) ≤
      localIntrinsicHolderSeminorm B Ω K θ α u + localIntrinsicHolderSeminorm B Ω K θ α v := by
  simpa using (local_lincomb_core hΩ 1 1 hu hv).2.1 K hK hKne hKΩ

theorem inLocalIntrinsicHolder_smul {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (c : ℝ) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) : InLocalIntrinsicHolder B Ω θ α (c • u) := by
  simpa using (local_lincomb_core hΩ c 0 hu hu).1

private lemma smul_eq_of_le {G : Type*} (P : (G → ℝ) → Prop) (N : (G → ℝ) → ℝ)
    (h0 : 0 ≤ N 0) (hP : ∀ c : ℝ, ∀ f, P f → P (c • f))
    (hle : ∀ c : ℝ, ∀ f, P f → N (c • f) ≤ |c| * N f) {c : ℝ} {f : G → ℝ} (hf : P f) :
    N (c • f) = |c| * N f := by
  by_cases hc : c = 0
  · subst hc; simpa using le_antisymm (hle 0 f hf) (by simpa using h0)
  · have h2 := hle c⁻¹ (c • f) (hP c f hf); rw [inv_smul_smul₀ hc, abs_inv] at h2
    exact le_antisymm (hle c f hf) ((le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h2)

theorem localIntrinsicHolderSeminorm_smul {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) (c : ℝ) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    localIntrinsicHolderSeminorm B Ω K θ α (c • u) =
      |c| * localIntrinsicHolderSeminorm B Ω K θ α u :=
  smul_eq_of_le (InLocalIntrinsicHolder B Ω θ α) (localIntrinsicHolderSeminorm B Ω K θ α)
    (localIntrinsicHolderSeminorm_nonneg B Ω K θ α 0)
    (fun r _ hr ↦ inLocalIntrinsicHolder_smul hΩ r hr)
    (fun r _ hr ↦ by simpa using (local_lincomb_core hΩ r 0 hr hr).2.1 K hK hKne hKΩ) hu

theorem inLocalIntrinsicHolder_sub {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {θ α : ℝ} {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    InLocalIntrinsicHolder B Ω θ α (u - v) :=
  sub_eq_add_neg u v ▸ neg_one_smul ℝ v ▸
    inLocalIntrinsicHolder_add hΩ hu (inLocalIntrinsicHolder_smul hΩ (-1) hv)

theorem localInhomogeneousNorm_lincomb_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ α : ℝ} (c₁ c₂ : ℝ) {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    localInhomogeneousNorm B Ω K θ α (c₁ • u + c₂ • v) ≤
      |c₁| * localInhomogeneousNorm B Ω K θ α u + |c₂| * localInhomogeneousNorm B Ω K θ α v :=
  (local_lincomb_core hΩ c₁ c₂ hu hv).2.2 hB K hK hKne hKΩ

theorem localInhomogeneousNorm_add_le {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ α : ℝ} {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) (hv : InLocalIntrinsicHolder B Ω θ α v) :
    localInhomogeneousNorm B Ω K θ α (u + v) ≤
      localInhomogeneousNorm B Ω K θ α u + localInhomogeneousNorm B Ω K θ α v := by
  simpa using localInhomogeneousNorm_lincomb_le hB hΩ hK hKne hKΩ 1 1 hu hv

theorem localInhomogeneousNorm_smul {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) (c : ℝ) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    localInhomogeneousNorm B Ω K θ α (c • u) = |c| * localInhomogeneousNorm B Ω K θ α u :=
  smul_eq_of_le (InLocalIntrinsicHolder B Ω θ α) (localInhomogeneousNorm B Ω K θ α)
    (localInhomogeneousNorm_nonneg B Ω K θ α 0)
    (fun r _ hr ↦ inLocalIntrinsicHolder_smul hΩ r hr)
    (fun r _ hr ↦ by simpa using localInhomogeneousNorm_lincomb_le hB hΩ hK hKne hKΩ r 0 hr hr) hu

end LocalMonotonicityAndContinuity

/-! ### 4. Step Lemmas, Open-Domain Flow Taylor Engine, and $Y_B$-Taylor Bound -/

section LocalFlowTaylorSection

variable {d : ℕ}

/-- Single-step $Y_B$-differentiability and regularity decrement for $\alpha > \vartheta$. -/
theorem localStepYB_of_theta_lt {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα : θ < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    (∀ z ∈ Ω, HasDerivAt (fun r ↦ u (expYB B r z)) (YBDeriv B u z) 0) ∧
      InLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
      (∀ K, localIntrinsicHolderSeminorm B Ω K θ (α - θ) (YBDeriv B u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, localInhomogeneousNorm B Ω K θ (α - θ) (YBDeriv B u) ≤
        localInhomogeneousNorm B Ω K θ α u := by
  have hα0 := hθ.trans hα
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα0] at hu
  simp only [not_le.mpr hα, ↓reduceIte] at hu
  refine ⟨fun z hz ↦ by rw [YBDeriv_def]; exact (hu.1.1 z hz).hasDerivAt, hu.1.2,
    fun K ↦ ?_, fun K ↦ ?_⟩
  · rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hα0]; simp only [not_le.mpr hα, ↓reduceIte]
    linarith [(splitZ_nonneg B Ω K θ α u).1]
  · rw [localInhomogeneousNorm_eq_split B Ω K hθ hα0]; simp only [not_le.mpr hα, ↓reduceIte]
    linarith [sup_abs_nonneg K u, (splitZ_nonneg B Ω K θ α u).2]

/-- Single-step $Z_{B,i}$-differentiability and regularity decrement for $\alpha > 1$. -/
theorem localStepZBi_of_one_lt {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    (∀ (i : Fin d), ∀ z ∈ Ω,
        HasDerivAt (fun r ↦ u (expZB B (coordBasis i) r z)) (ZBiDeriv B i u z) 0) ∧
      (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)) ∧
      (∀ K, ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (α - 1) (ZBiDeriv B i u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, ∑ i : Fin d, localInhomogeneousNorm B Ω K θ (α - 1) (ZBiDeriv B i u) ≤
        localInhomogeneousNorm B Ω K θ α u := by
  have hα0 := zero_lt_one.trans hα
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα0] at hu
  simp only [not_le.mpr hα, ↓reduceIte] at hu
  refine ⟨fun i z hz ↦ by rw [ZBiDeriv_apply, ZBDeriv_def]; exact (hu.2.1 i z hz).hasDerivAt,
    hu.2.2, fun K ↦ ?_, fun K ↦ ?_⟩
  · rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hα0]; simp only [not_le.mpr hα, ↓reduceIte]
    linarith [(splitY_nonneg B Ω K θ α u).1]
  · rw [localInhomogeneousNorm_eq_split B Ω K hθ hα0]; simp only [not_le.mpr hα, ↓reduceIte]
    linarith [sup_abs_nonneg K u, (splitY_nonneg B Ω K θ α u).2]

/-- Base-regime $Y_B$-Hölder extraction for $0 < \alpha \le \vartheta$. -/
theorem localHolder_base_of_le_theta {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ θ) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    InLocalYHolder B Ω θ α u ∧
      (∀ K, localYHolderSeminorm B Ω K θ α u ≤ localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, localYHolderSeminorm B Ω K θ α u ≤ localInhomogeneousNorm B Ω K θ α u := by
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα0] at hu; simp only [hα, ↓reduceIte] at hu
  refine ⟨hu.1, fun K ↦ ?_, fun K ↦ localYHolderSeminorm_le_norm_of_le B Ω K hθ hα0 hα u⟩
  rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hα0]; simp only [hα, ↓reduceIte]
  linarith [(splitZ_nonneg B Ω K θ α u).1]

/-- Base-regime $Z_{B,i}$-Hölder extraction for $0 < \alpha \le 1$. -/
theorem localHolder_base_of_le_one {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα : α ≤ 1) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) :
    (∀ i : Fin d, InLocalZHolder B Ω i α u) ∧
      (∀ K, ∑ i : Fin d, localZHolderSeminorm B Ω K i α u ≤
        localIntrinsicHolderSeminorm B Ω K θ α u) ∧
      ∀ K, ∑ i : Fin d, localZHolderSeminorm B Ω K i α u ≤
        localInhomogeneousNorm B Ω K θ α u := by
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ hα0] at hu; simp only [hα, ↓reduceIte] at hu
  refine ⟨hu.2, fun K ↦ ?_, fun K ↦ ?_⟩
  · rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hα0]; simp only [hα, ↓reduceIte]
    linarith [(splitY_nonneg B Ω K θ α u).1]
  · have h := localIntrinsicHolderSeminorm_le_localInhomogeneousNorm B Ω K θ α u
    rw [localIntrinsicHolderSeminorm_eq_split B Ω K hθ hα0] at h; simp only [hα, ↓reduceIte] at h
    linarith [(splitY_nonneg B Ω K θ α u).1]

private lemma localFlow_iteratedDeriv {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    {z : KolmogorovGroup B.toCLM} (hφ_cont : Continuous fun r : ℝ ↦ φ r z)
    {seq : ℕ → KolmogorovGroup B.toCLM → ℝ} {n : ℕ}
    (hD : ∀ j < n, ∀ w ∈ Ω, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    {k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : φ s z ∈ Ω) :
    iteratedDeriv k (fun r ↦ seq 0 (φ r z)) s = seq k (φ s z) := by
  induction k generalizing s with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hev : iteratedDeriv k (fun r ↦ seq 0 (φ r z)) =ᶠ[𝓝 s] fun r ↦ seq k (φ r z) := by
      filter_upwards [(hΩ.preimage hφ_cont).mem_nhds hs] with r hr
      exact ih (Nat.le_of_succ_le hk) hr
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (localFlow_hasDerivAt_seq hφ_add hD (Nat.lt_of_succ_le hk) hs).deriv

private lemma localFlow_contDiffOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    {z : KolmogorovGroup B.toCLM} (hφ_cont : Continuous fun r : ℝ ↦ φ r z)
    {seq : ℕ → KolmogorovGroup B.toCLM → ℝ} {n : ℕ}
    (hD : ∀ j < n, ∀ w ∈ Ω, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0) :
    ∀ k j, j + k < n → ContDiffOn ℝ k (fun r ↦ seq j (φ r z)) ((fun r : ℝ ↦ φ r z) ⁻¹' Ω)
  | 0, j, hj => by
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun s hs ↦
      (localFlow_hasDerivAt_seq hφ_add hD (by omega) hs).continuousAt.continuousWithinAt
  | k + 1, j, hjk => by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (hΩ.preimage hφ_cont)]
    exact ⟨fun s hs ↦
        (localFlow_hasDerivAt_seq hφ_add hD (by omega) hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, (localFlow_contDiffOn hΩ hφ_add hφ_cont hD k (j + 1) (by omega)).congr
        fun s hs ↦ (localFlow_hasDerivAt_seq hφ_add hD (by omega) hs).deriv⟩

/-- Lagrange mean-value remainder along any continuous additive flow on open $\Omega$. -/
theorem localFlow_lagrange_remainder {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ0 : ∀ w, φ 0 w = w) (hφ_add : ∀ σ τ w, φ (σ + τ) w = φ τ (φ σ w))
    {z : KolmogorovGroup B.toCLM} (hφ_cont : Continuous fun r : ℝ ↦ φ r z)
    {seq : ℕ → KolmogorovGroup B.toCLM → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hD : ∀ j < n, ∀ w ∈ Ω, HasDerivAt (fun r ↦ seq j (φ r w)) (seq (j + 1) w) 0)
    {τ : ℝ} (hmem : ∀ s ∈ Set.uIcc 0 τ, φ s z ∈ Ω) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      seq 0 (φ τ z) - ∑ j ∈ Finset.range (n + 1), (τ ^ j / (j.factorial : ℝ)) * seq j z =
        (τ ^ n / (n.factorial : ℝ)) * (seq n (φ (δ * τ) z) - seq n z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  by_cases hτ : τ = 0
  · subst hτ; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      by simp [hφ0, Finset.sum_range_succ', zero_pow (Nat.succ_ne_zero m)]⟩
  have hI : IsOpen ((fun r : ℝ ↦ φ r z) ⁻¹' Ω) := hΩ.preimage hφ_cont
  have hfI : ContDiffOn ℝ m (fun r ↦ seq 0 (φ r z)) ((fun r : ℝ ↦ φ r z) ⁻¹' Ω) :=
    localFlow_contDiffOn hΩ hφ_add hφ_cont hD m 0 (by omega)
  have hcongr : ∀ x ∈ Set.uIoo 0 τ,
      iteratedDerivWithin m (fun r ↦ seq 0 (φ r z)) (Set.uIcc 0 τ) =ᶠ[𝓝 x]
        fun r ↦ seq m (φ r z) := fun x hx ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hyc : y ∈ Set.uIcc 0 τ := Set.Ioo_subset_Icc_self hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hτ))
      (hfI.contDiffAt (hI.mem_nhds (hmem y hyc))) hyc]
    exact localFlow_iteratedDeriv hΩ hφ_add hφ_cont hD (Nat.le_succ m) (hmem y hyc)
  obtain ⟨s', hs', hrem⟩ := taylor_mean_remainder_lagrange (x₀ := 0) (x := τ) (n := m)
    (Ne.symm hτ) (hfI.mono hmem) fun x hx ↦
      ((localFlow_hasDerivAt_seq hφ_add hD (Nat.lt_succ_self m)
        (hmem x (Set.Ioo_subset_Icc_self hx))).differentiableAt.congr_of_eventuallyEq
          (hcongr x hx)).differentiableWithinAt
  have htay : taylorWithinEval (fun r ↦ seq 0 (φ r z)) m (Set.uIcc 0 τ) 0 τ =
      ∑ j ∈ Finset.range (m + 1), (τ ^ j / (j.factorial : ℝ)) * seq j z := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (n := j)
        (uniqueDiffOn_uIcc (Ne.symm hτ)) ((hfI.of_le (Nat.cast_le.mpr hj_m)).contDiffAt
          (hI.mem_nhds (hmem 0 Set.left_mem_uIcc))) Set.left_mem_uIcc,
      localFlow_iteratedDeriv hΩ hφ_add hφ_cont hD (Nat.le_succ_of_le hj_m)
        (hmem 0 Set.left_mem_uIcc), hφ0, sub_zero]; ring
  have hm_rem : iteratedDerivWithin (m + 1) (fun r ↦ seq 0 (φ r z)) (Set.uIcc 0 τ) s' =
      seq (m + 1) (φ s' z) := by
    have hs'_nhds : Set.uIcc 0 τ ∈ 𝓝 s' :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs') Set.Ioo_subset_Icc_self
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hs'_nhds, (hcongr s' hs').deriv_eq]
    exact (localFlow_hasDerivAt_seq hφ_add hD (Nat.lt_succ_self m)
      (hmem s' (Set.Ioo_subset_Icc_self hs'))).deriv
  rw [htay, hm_rem, sub_zero] at hrem
  have hδ : s' / τ ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hτ with hneg | hpos
    · rw [Set.uIoo_of_gt hneg] at hs'
      exact ⟨div_pos_of_neg_of_neg hs'.2 hneg, (div_lt_one_of_neg hneg).mpr hs'.1⟩
    · rw [Set.uIoo_of_lt hpos] at hs'
      exact ⟨div_pos hs'.1 hpos, (div_lt_one hpos).mpr hs'.2⟩
  refine ⟨s' / τ, hδ, ?_⟩
  rw [div_mul_cancel₀ s' hτ, Finset.sum_range_succ, ← sub_sub, hrem]
  push_cast [Nat.factorial_succ]; rw [pow_succ τ m]; ring

private lemma localIterYBDeriv_reg_and_norm {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γ) u) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYBDeriv B j u) ∧
      (∀ K, localIntrinsicHolderSeminorm B Ω K θ (θ * ((n - j : ℕ) : ℝ) + γ)
          (iterYBDeriv B j u) ≤
        localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u) ∧
      ∀ K, localInhomogeneousNorm B Ω K θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYBDeriv B j u) ≤
        localInhomogeneousNorm B Ω K θ (θ * (n : ℝ) + γ) u := by
  induction j with
  | zero => rw [iterYBDeriv_zero, Nat.sub_zero]; exact ⟨hu, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | succ j ih =>
    have hj_lt := Nat.lt_of_succ_le hj; obtain ⟨ih_reg, ih_sem, ih_norm⟩ := ih hj_lt.le
    have hα : θ < θ * ((n - j : ℕ) : ℝ) + γ := by
      have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj_lt
      nlinarith
    obtain ⟨_, hY_reg, hY_sem, hY_norm⟩ := localStepYB_of_theta_lt hθ hα ih_reg
    have heq : θ * ((n - j : ℕ) : ℝ) + γ - θ = θ * ((n - (j + 1) : ℕ) : ℝ) + γ := by
      rw [← Nat.sub_sub, Nat.cast_sub (Nat.sub_pos_of_lt hj_lt), Nat.cast_one]; ring
    rw [iterYBDeriv_succ, ← heq]
    exact ⟨hY_reg, fun K ↦ (hY_sem K).trans (ih_sem K), fun K ↦ (hY_norm K).trans (ih_norm K)⟩

theorem localIterYBDeriv_inLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γ) u) {j : ℕ} (hj : j ≤ n) :
    InLocalIntrinsicHolder B Ω θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYBDeriv B j u) :=
  (localIterYBDeriv_reg_and_norm hθ hγ hu hj).1

theorem localIterYBDeriv_seminorm_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γ) u) {j : ℕ} (hj : j ≤ n) :
    localIntrinsicHolderSeminorm B Ω K θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYBDeriv B j u) ≤
      localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u :=
  (localIterYBDeriv_reg_and_norm hθ hγ hu hj).2.1 K

theorem localIterYBDeriv_norm_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ}
    {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γ) u) {j : ℕ} (hj : j ≤ n) :
    localInhomogeneousNorm B Ω K θ (θ * ((n - j : ℕ) : ℝ) + γ) (iterYBDeriv B j u) ≤
      localInhomogeneousNorm B Ω K θ (θ * (n : ℝ) + γ) u :=
  (localIterYBDeriv_reg_and_norm hθ hγ hu hj).2.2 K

/-- Local quantitative Taylor remainder bound along $e^{\tau Y_B}$ for $n \in \mathbb{N}$,
$\gamma \in (0, \vartheta]$, and $u \in C^{\vartheta n + \gamma}(\Omega)$. -/
theorem abs_sub_taylorYB_le {B : BlockDrift d}
    {Ω K : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKne : K.Nonempty)
    (hKΩ : K ⊆ Ω) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγθ : γ ≤ θ) (n : ℕ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ (θ * (n : ℝ) + γ) u)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ K) {τ : ℝ} (hτ : |τ| < domainExitRadius B Ω K) :
    |u (expYB B τ z) -
        ∑ j ∈ Finset.range (n + 1), (τ ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z| ≤
      (1 / (n.factorial : ℝ)) * localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u *
        |τ| ^ ((n : ℝ) + γ / θ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hyY0, hsemY0, _⟩ := localHolder_base_of_le_theta hθ hγ hγθ (by simpa using hu)
    simpa using (abs_expYB_sub_le_localYHolderSeminorm hK hKne hKΩ hθ hγ hyY0 hz hτ).trans
      (mul_le_mul_of_nonneg_right (hsemY0 K) (Real.rpow_nonneg (abs_nonneg τ) _))
  · obtain ⟨hyY, hsemY, _⟩ := localHolder_base_of_le_theta hθ hγ hγθ
      (by simpa using localIterYBDeriv_inLocalIntrinsicHolder hθ hγ hu le_rfl)
    have hsem_n : localIntrinsicHolderSeminorm B Ω K θ γ (iterYBDeriv B n u) ≤
        localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u := by
      simpa using localIterYBDeriv_seminorm_le hθ hγ hu le_rfl
    have hD : ∀ j < n, ∀ w ∈ Ω,
        HasDerivAt (fun r ↦ iterYBDeriv B j u (expYB B r w)) (iterYBDeriv B (j + 1) u w) 0 :=
      fun j hj w hw ↦ by
        have hα : θ < θ * ((n - j : ℕ) : ℝ) + γ := by
          have : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
          nlinarith
        rw [iterYBDeriv_succ]
        exact (localStepYB_of_theta_lt hθ hα
          (localIterYBDeriv_inLocalIntrinsicHolder hθ hγ hu hj.le)).1 w hw
    obtain ⟨δ, hδ, hrem⟩ := localFlow_lagrange_remainder (seq := fun k ↦ iterYBDeriv B k u) hΩ
      (expYB_zero B) (expYB_add B)
      ((continuous_expYB B).comp (continuous_id.prodMk continuous_const)) hn hD fun s hs ↦
        expYB_mem_of_lt_domainExitRadius hz (lt_of_le_of_lt (abs_le_of_mem_uIcc hs) hτ)
    rw [iterYBDeriv_zero] at hrem; rw [hrem, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have h2 : |δ * τ| ^ (γ / θ) ≤ |τ| ^ (γ / θ) := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact Real.rpow_le_rpow (mul_nonneg hδ.1.le (abs_nonneg τ))
        (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le) (div_pos hγ hθ).le
    have hδτ : |δ * τ| < domainExitRadius B Ω K := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact (mul_le_of_le_one_left (abs_nonneg τ) hδ.2.le).trans_lt hτ
    have hdiff : |iterYBDeriv B n u (expYB B (δ * τ) z) - iterYBDeriv B n u z| ≤
        localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u * |τ| ^ (γ / θ) :=
      (abs_expYB_sub_le_localYHolderSeminorm hK hKne hKΩ hθ hγ hyY hz hδτ).trans
        (mul_le_mul ((hsemY K).trans hsem_n) h2 (Real.rpow_nonneg (abs_nonneg _) _)
          (localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _))
    by_cases hτ0 : τ = 0
    · subst hτ0; have hexp_pos : 0 < (n : ℝ) + γ / θ := by
        have := div_pos hγ hθ; linarith [Nat.cast_nonneg (α := ℝ) n]
      simp [Nat.pos_iff_ne_zero.mp hn, Real.zero_rpow hexp_pos.ne']
    · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      calc (|τ| ^ n / (n.factorial : ℝ)) *
            |iterYBDeriv B n u (expYB B (δ * τ) z) - iterYBDeriv B n u z|
        _ ≤ (|τ| ^ n / (n.factorial : ℝ)) *
              (localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u * |τ| ^ (γ / θ)) :=
          mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg (abs_nonneg τ) n) hfac_pos.le)
        _ = (1 / (n.factorial : ℝ)) * localIntrinsicHolderSeminorm B Ω K θ (θ * (n : ℝ) + γ) u *
              |τ| ^ ((n : ℝ) + γ / θ) := by
          rw [Real.rpow_add (abs_pos.mpr hτ0), Real.rpow_natCast]; ring

end LocalFlowTaylorSection

end Papers.arxiv_2309_16350
