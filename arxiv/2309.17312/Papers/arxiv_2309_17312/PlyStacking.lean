module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Vannucci, "Elastic bounds of the
   coupling tensor of anisotropic composite laminates: a polar approach", arXiv:2309.17312,
   https://arxiv.org/abs/2309.17312, DOI: https://doi.org/10.1098/rspa.2024.0050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17312.GeneralSolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Laminate Theory Ply Stacking and Coupled Isotropic Laminates

Connects `IdenticalLayerLaminate` directly to Classical Laminate Theory (CLT) `N`-ply composite
stacking sequences of identical anisotropic layers in P. Vannucci, *Elastic bounds of the coupling
tensor of anisotropic composite laminates: a polar approach* (`arXiv:2309.17312v1`), proving
through-thickness antiderivative and weight-normalization identities, identical-layer
isotropic-invariant preservation (`T₀^A = T₀^D = T₀`, `T₁^A = T₁^D = T₁`, `T₀^B = T₁^B = 0`),
elastic symmetry inheritance for square-symmetric (`R₁ = 0`) and `R₀`-orthotropic (`R₀ = 0`) plies,
and the explicit 18-ply Werren–Norris coupled isotropic stacking sequence together with its
E-glass/epoxy instantiation satisfying `condGeneral` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_17312.BasicPly`, `BasicPly.stiffness`, `BasicPly.stiffness_eq_rotate`:
  polar representation of a single anisotropic basic ply and frame-rotation equivalence at ply
  orientation angle `α`.
- `Papers.arxiv_2309_17312.plyWeightB`, `plyWeightD`, `plyWeightB_eq_antideriv`,
  `plyWeightD_eq_antideriv`, `sum_plyWeightA`, `sum_plyWeightB`, `sum_plyWeightD`: normalized CLT
  through-thickness lamination weights, antiderivative identities, and telescoping sum laws.
- `Papers.arxiv_2309_17312.stackTensorA`, `stackTensorB`, `stackTensorD`: exact fourth-order
  CLT extension, coupling, and bending stiffness tensors of an `N`-ply stack.
- `Papers.arxiv_2309_17312.lamCos4`, `lamSin4`, `lamCos2`, `lamSin2`, `laminateOfPlyStack`,
  `laminateOfPlyStack_tensors`: lamination trigonometric moments, canonical polar extraction into
  `IdenticalLayerLaminate`, and exact agreement with `stackTensorA`, `stackTensorB`, and
  `stackTensorD`.
- `Papers.arxiv_2309_17312.laminateOfPlyStack_squareSymm`,
  `laminateOfPlyStack_r0Orthotropic`: automatic inheritance of `R₁^A = R₁^B = R₁^D = 0` when
  `R₁ = 0` and `R₀^A = R₀^B = R₀^D = 0` when `R₀ = 0`.
- `Papers.arxiv_2309_17312.werrenNorrisAngles18`, `laminateOfPlyStack_werrenNorris18`,
  `glassEpoxyPly`, `glassEpoxy18_condGeneral`: explicit 18-layer Werren–Norris coupled isotropic
  laminate (`A = D` isotropic, `B ≠ 0`) and strict positive-definiteness verification on the
  E-glass/epoxy material constants.

## Source correspondence

- `article_bounds.tex` (`arXiv:2309.17312v1`):
  Section 2 (Fig. 1 `L193`, identical-layer invariants Eq. (3) `L211–214`),
  Section 5.3 (`L664–669`), Section 5.4 (`L695–700`), and Section 5.5 (`L739–743`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_17312

open Elasticity Matrix Real

/-! ### 1. Basic Ply and Through-Thickness CLT Lamination Weights -/

/-- Polar parameters `(T₀, T₁, R₀, R₁, Φ₀, Φ₁)` of a single planar anisotropic basic ply. -/
@[ext]
structure BasicPly where
  /-- Shear-type isotropic polar invariant `T₀`. -/
  T₀ : ℝ
  /-- Bulk-type isotropic polar invariant `T₁`. -/
  T₁ : ℝ
  /-- Fourth-order anisotropic polar modulus `R₀`. -/
  R₀ : ℝ
  /-- Second-order anisotropic polar modulus `R₁`. -/
  R₁ : ℝ
  /-- Fourth-order polar orientation angle `Φ₀`. -/
  Φ₀ : ℝ
  /-- Second-order polar orientation angle `Φ₁`. -/
  Φ₁ : ℝ

/-- Planar fourth-order Hooke stiffness tensor of a basic ply `P` oriented at angle `α` in the
reference frame. -/
noncomputable def BasicPly.stiffness (P : BasicPly) (α : ℝ) : FourthOrderTensor (Fin 2) :=
  polarFourthOrder P.T₀ P.T₁ P.R₀ P.R₁ (P.Φ₀ + α) (P.Φ₁ + α) 0

theorem BasicPly.stiffness_def (P : BasicPly) (α : ℝ) :
    P.stiffness α = polarFourthOrder P.T₀ P.T₁ P.R₀ P.R₁ (P.Φ₀ + α) (P.Φ₁ + α) 0 := by rfl

/-- The oriented ply stiffness tensor `P.stiffness α` satisfies minor and major Hooke
symmetries. -/
theorem BasicPly.stiffness_isHooke (P : BasicPly) (α : ℝ) :
    IsHookeTensor (P.stiffness α) := by
  rw [BasicPly.stiffness_def]
  exact polarFourthOrder_isHookeTensor _ _ _ _ _ _ _

/-- Rotating the unoriented ply tensor by frame angle `-α` coincides with shifting both polar
angles of `P` by `+α`. -/
theorem BasicPly.stiffness_eq_rotate (P : BasicPly) (α : ℝ) :
    P.stiffness α =
      rotateFourthOrderTensor (polarRotMatrix2 (-α))
        (polarFourthOrder P.T₀ P.T₁ P.R₀ P.R₁ P.Φ₀ P.Φ₁ 0) := by
  rw [polarFourthOrder_rotate, BasicPly.stiffness_def]
  refine eq_of_isHookeTensor_fin2 (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _)
    (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111, sub_zero,
      sub_neg_eq_add]

/-- Equal-thickness extension lamination weights `1 / N` sum to `1` over `Fin N` when `0 < N`. -/
theorem sum_plyWeightA {N : ℕ} (hN : 0 < N) :
    ∑ _ : Fin N, ((1 : ℝ) / N) = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hN0]

/-- Normalized through-thickness coupling lamination weight `(2 k + 1 - N) / N^2` of the `k`-th
equal-thickness ply in an `N`-ply stack. -/
noncomputable def plyWeightB (N : ℕ) (k : Fin N) : ℝ :=
  (2 * (k : ℝ) + 1 - N) / (N : ℝ) ^ 2

theorem plyWeightB_def (N : ℕ) (k : Fin N) :
    plyWeightB N k = (2 * (k : ℝ) + 1 - N) / (N : ℝ) ^ 2 := by rfl

/-- Normalized coupling weight `plyWeightB N k` equals the exact through-thickness antiderivative
increment `(z_{k+1}^2 - z_k^2) / h^2` for equal-thickness plies `z_k = -h/2 + k (h/N)`. -/
theorem plyWeightB_eq_antideriv {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : h ≠ 0) (k : Fin N) :
    ((-(h / 2) + ((k : ℝ) + 1) * (h / N)) ^ 2 -
      (-(h / 2) + (k : ℝ) * (h / N)) ^ 2) / h ^ 2 = plyWeightB N k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [plyWeightB_def]
  field_simp [hh, hN0]
  ring

/-- The coupling lamination weights over all `N` plies sum to zero. -/
@[simp]
theorem sum_plyWeightB (N : ℕ) : ∑ k : Fin N, plyWeightB N k = 0 := by
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) - (N : ℝ) / 2) ^ 2 / (N : ℝ) ^ 2
  have htel : ∀ m : ℕ, (2 * (m : ℝ) + 1 - N) / (N : ℝ) ^ 2 = f (m + 1) - f m := fun m ↦ by
    dsimp [f]; push_cast; ring
  calc ∑ k : Fin N, plyWeightB N k
      = ∑ m ∈ Finset.range N, (f (m + 1) - f m) := by
        simp_rw [plyWeightB_def]
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ (2 * (m : ℝ) + 1 - N) / (N : ℝ) ^ 2) N]
        exact Finset.sum_congr rfl fun m _ ↦ htel m
    _ = f N - f 0 := Finset.sum_range_sub f N
    _ = 0 := by dsimp [f]; push_cast; ring

/-- Normalized through-thickness bending lamination weight
`4 ((k + 1 - N / 2)^3 - (k - N / 2)^3) / N^3` of the `k`-th equal-thickness ply in an `N`-ply
stack. -/
noncomputable def plyWeightD (N : ℕ) (k : Fin N) : ℝ :=
  4 * (((k : ℝ) + 1 - (N : ℝ) / 2) ^ 3 - ((k : ℝ) - (N : ℝ) / 2) ^ 3) / (N : ℝ) ^ 3

theorem plyWeightD_def (N : ℕ) (k : Fin N) :
    plyWeightD N k =
      4 * (((k : ℝ) + 1 - (N : ℝ) / 2) ^ 3 - ((k : ℝ) - (N : ℝ) / 2) ^ 3) / (N : ℝ) ^ 3 := by
  rfl

/-- Normalized bending weight `plyWeightD N k` equals the exact through-thickness antiderivative
increment `4 (z_{k+1}^3 - z_k^3) / h^3` for equal-thickness plies `z_k = -h/2 + k (h/N)`. -/
theorem plyWeightD_eq_antideriv {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : h ≠ 0) (k : Fin N) :
    4 * ((-(h / 2) + ((k : ℝ) + 1) * (h / N)) ^ 3 -
      (-(h / 2) + (k : ℝ) * (h / N)) ^ 3) / h ^ 3 = plyWeightD N k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [plyWeightD_def]
  field_simp [hh, hN0]
  ring

/-- The bending lamination weights over all `N` plies sum to `1` whenever `0 < N`. -/
theorem sum_plyWeightD {N : ℕ} (hN : 0 < N) : ∑ k : Fin N, plyWeightD N k = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let g : ℕ → ℝ := fun m ↦ 4 * ((m : ℝ) - (N : ℝ) / 2) ^ 3 / (N : ℝ) ^ 3
  have htel : ∀ m : ℕ,
      4 * (((m : ℝ) + 1 - (N : ℝ) / 2) ^ 3 - ((m : ℝ) - (N : ℝ) / 2) ^ 3) / (N : ℝ) ^ 3 =
        g (m + 1) - g m := fun m ↦ by
    dsimp [g]; push_cast; ring
  calc ∑ k : Fin N, plyWeightD N k
      = ∑ m ∈ Finset.range N, (g (m + 1) - g m) := by
        simp_rw [plyWeightD_def]
        rw [Fin.sum_univ_eq_sum_range
          (fun m ↦ 4 * (((m : ℝ) + 1 - (N : ℝ) / 2) ^ 3 -
            ((m : ℝ) - (N : ℝ) / 2) ^ 3) / (N : ℝ) ^ 3) N]
        exact Finset.sum_congr rfl fun m _ ↦ htel m
    _ = g N - g 0 := Finset.sum_range_sub g N
    _ = 1 := by dsimp [g]; field_simp [hN0]; ring

/-- Classical Laminate Theory extension stiffness tensor `A` of an `N`-ply stack of identical plies
`P` oriented at angles `α`. -/
noncomputable def stackTensorA (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    FourthOrderTensor (Fin 2) :=
  ∑ k : Fin N, ((1 : ℝ) / N) • P.stiffness (α k)

theorem stackTensorA_def (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    stackTensorA P N α = ∑ k : Fin N, ((1 : ℝ) / N) • P.stiffness (α k) := by rfl

/-- Classical Laminate Theory coupling stiffness tensor `B` of an `N`-ply stack of identical plies
`P` oriented at angles `α`. -/
noncomputable def stackTensorB (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    FourthOrderTensor (Fin 2) :=
  ∑ k : Fin N, plyWeightB N k • P.stiffness (α k)

theorem stackTensorB_def (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    stackTensorB P N α = ∑ k : Fin N, plyWeightB N k • P.stiffness (α k) := by rfl

/-- Classical Laminate Theory bending stiffness tensor `D` of an `N`-ply stack of identical plies
`P` oriented at angles `α`. -/
noncomputable def stackTensorD (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    FourthOrderTensor (Fin 2) :=
  ∑ k : Fin N, plyWeightD N k • P.stiffness (α k)

theorem stackTensorD_def (P : BasicPly) (N : ℕ) (α : Fin N → ℝ) :
    stackTensorD P N α = ∑ k : Fin N, plyWeightD N k • P.stiffness (α k) := by rfl

/-! ### 2. Lamination Moments and Canonical `IdenticalLayerLaminate` Construction -/

/-- Weighted fourth-harmonic cosine lamination moment `∑ k, w k * cos (4 α k)`. -/
noncomputable def lamCos4 {N : ℕ} (w α : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, w k * Real.cos (4 * α k)

theorem lamCos4_def {N : ℕ} (w α : Fin N → ℝ) :
    lamCos4 w α = ∑ k : Fin N, w k * Real.cos (4 * α k) := by rfl

/-- Weighted fourth-harmonic sine lamination moment `∑ k, w k * sin (4 α k)`. -/
noncomputable def lamSin4 {N : ℕ} (w α : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, w k * Real.sin (4 * α k)

theorem lamSin4_def {N : ℕ} (w α : Fin N → ℝ) :
    lamSin4 w α = ∑ k : Fin N, w k * Real.sin (4 * α k) := by rfl

/-- Weighted second-harmonic cosine lamination moment `∑ k, w k * cos (2 α k)`. -/
noncomputable def lamCos2 {N : ℕ} (w α : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, w k * Real.cos (2 * α k)

theorem lamCos2_def {N : ℕ} (w α : Fin N → ℝ) :
    lamCos2 w α = ∑ k : Fin N, w k * Real.cos (2 * α k) := by rfl

/-- Weighted second-harmonic sine lamination moment `∑ k, w k * sin (2 α k)`. -/
noncomputable def lamSin2 {N : ℕ} (w α : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, w k * Real.sin (2 * α k)

theorem lamSin2_def {N : ℕ} (w α : Fin N → ℝ) :
    lamSin2 w α = ∑ k : Fin N, w k * Real.sin (2 * α k) := by rfl

private noncomputable def pairRadius (a b : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b ^ 2)

private noncomputable def pairAngle (a b : ℝ) : ℝ :=
  let R := pairRadius a b
  if 0 ≤ b / R then Real.arccos (a / R) else -Real.arccos (a / R)

private lemma pairRadius_nonneg (a b : ℝ) : 0 ≤ pairRadius a b :=
  Real.sqrt_nonneg _

private lemma pairRadius_mul_cos_sin (a b : ℝ) :
    pairRadius a b * Real.cos (pairAngle a b) = a ∧
      pairRadius a b * Real.sin (pairAngle a b) = b := by
  let R := pairRadius a b
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hzero : R = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 := by rw [hzero] at hR2; linarith
    refine ⟨?_, ?_⟩ <;>
      · change R * _ = _; rw [hzero, zero_mul]; nlinarith [sq_nonneg a, sq_nonneg b]
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
    have hsq : (a / R) ^ 2 + (b / R) ^ 2 = 1 := by
      field_simp [hRpos.ne']; linarith [hR2]
    have ha : -1 ≤ a / R ∧ a / R ≤ 1 := by
      have hle1 : (a / R) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b / R), hsq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hcos : Real.cos (pairAngle a b) = a / R := by
      dsimp [pairAngle]; change Real.cos (if 0 ≤ b / R then _ else _) = a / R
      split_ifs
      · exact Real.cos_arccos ha.1 ha.2
      · rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2]
    have hsin : Real.sin (pairAngle a b) = b / R := by
      have hsin_abs : Real.sin (Real.arccos (a / R)) = |b / R| := by
        rw [Real.sin_arccos, show 1 - (a / R) ^ 2 = (b / R) ^ 2 by linarith [hsq],
          Real.sqrt_sq_eq_abs]
      dsimp [pairAngle]; change Real.sin (if 0 ≤ b / R then _ else _) = b / R
      split_ifs with hb
      · rw [hsin_abs, abs_of_nonneg hb]
      · push Not at hb; rw [Real.sin_neg, hsin_abs, abs_of_neg hb, neg_neg]
    exact ⟨by change R * _ = a; rw [hcos, mul_div_cancel₀ _ hRpos.ne'],
      by change R * _ = b; rw [hsin, mul_div_cancel₀ _ hRpos.ne']⟩

private lemma pairRadius_harmonic {N : ℕ} (R m Φ : ℝ) (w α : Fin N → ℝ) :
    pairRadius (R * ∑ k : Fin N, w k * Real.cos (m * (Φ + α k)))
        (R * ∑ k : Fin N, w k * Real.sin (m * (Φ + α k))) =
      |R| * Real.sqrt ((∑ k : Fin N, w k * Real.cos (m * α k)) ^ 2 +
        (∑ k : Fin N, w k * Real.sin (m * α k)) ^ 2) := by
  have hc : (∑ k : Fin N, w k * Real.cos (m * (Φ + α k))) =
      Real.cos (m * Φ) * (∑ k : Fin N, w k * Real.cos (m * α k)) -
        Real.sin (m * Φ) * (∑ k : Fin N, w k * Real.sin (m * α k)) := by
    simp_rw [mul_add, Real.cos_add, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg₂ Sub.sub (Finset.sum_congr rfl fun k _ ↦ by ring)
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hs : (∑ k : Fin N, w k * Real.sin (m * (Φ + α k))) =
      Real.sin (m * Φ) * (∑ k : Fin N, w k * Real.cos (m * α k)) +
        Real.cos (m * Φ) * (∑ k : Fin N, w k * Real.sin (m * α k)) := by
    simp_rw [mul_add, Real.sin_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ Add.add (Finset.sum_congr rfl fun k _ ↦ by ring)
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hsq : (R * ∑ k : Fin N, w k * Real.cos (m * (Φ + α k))) ^ 2 +
      (R * ∑ k : Fin N, w k * Real.sin (m * (Φ + α k))) ^ 2 =
      R ^ 2 * ((∑ k : Fin N, w k * Real.cos (m * α k)) ^ 2 +
        (∑ k : Fin N, w k * Real.sin (m * α k)) ^ 2) := by
    rw [hc, hs]
    linear_combination R ^ 2 *
      ((∑ k : Fin N, w k * Real.cos (m * α k)) ^ 2 +
        (∑ k : Fin N, w k * Real.sin (m * α k)) ^ 2) *
      Real.cos_sq_add_sin_sq (m * Φ)
  dsimp [pairRadius]
  rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq_eq_abs]

private lemma polarFourthOrder_weighted_sum (P : BasicPly) {N : ℕ} (w α : Fin N → ℝ) :
    let a₄ := P.R₀ * ∑ k : Fin N, w k * Real.cos (4 * (P.Φ₀ + α k))
    let b₄ := P.R₀ * ∑ k : Fin N, w k * Real.sin (4 * (P.Φ₀ + α k))
    let a₂ := P.R₁ * ∑ k : Fin N, w k * Real.cos (2 * (P.Φ₁ + α k))
    let b₂ := P.R₁ * ∑ k : Fin N, w k * Real.sin (2 * (P.Φ₁ + α k))
    polarFourthOrder ((∑ k : Fin N, w k) * P.T₀) ((∑ k : Fin N, w k) * P.T₁)
        (pairRadius a₄ b₄) (pairRadius a₂ b₂) (pairAngle a₄ b₄ / 4) (pairAngle a₂ b₂ / 2) 0 =
      ∑ k : Fin N, w k • P.stiffness (α k) := by
  intro a₄ b₄ a₂ b₂
  rcases pairRadius_mul_cos_sin a₄ b₄ with ⟨hc₄, hs₄⟩
  rcases pairRadius_mul_cos_sin a₂ b₂ with ⟨hc₂, hs₂⟩
  have hHookeSum : IsHookeTensor (∑ k : Fin N, w k • P.stiffness (α k)) := by
    rw [isHookeTensor_iff]
    exact ⟨hasMinorSymm_sum _ fun k _ ↦
        hasMinorSymm_smul _ (isHookeTensor_iff.mp (P.stiffness_isHooke (α k))).1,
      hasMajorSymm_sum _ fun k _ ↦
        hasMajorSymm_smul _ (isHookeTensor_iff.mp (P.stiffness_isHooke (α k))).2⟩
  refine eq_of_isHookeTensor_fin2 (polarFourthOrder_isHookeTensor _ _ _ _ _ _ _) hHookeSum
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [polarFourthOrder_0000, polarFourthOrder_0001, polarFourthOrder_0011,
      polarFourthOrder_0101, polarFourthOrder_0111, polarFourthOrder_1111, sub_zero,
      show 4 * (pairAngle a₄ b₄ / 4) = pairAngle a₄ b₄ by ring,
      show 2 * (pairAngle a₂ b₂ / 2) = pairAngle a₂ b₂ by ring,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BasicPly.stiffness_def]
     try rw [show 4 * pairRadius a₂ b₂ * Real.cos (pairAngle a₂ b₂) =
       4 * (pairRadius a₂ b₂ * Real.cos (pairAngle a₂ b₂)) by ring]
     try rw [show 2 * pairRadius a₂ b₂ * Real.sin (pairAngle a₂ b₂) =
       2 * (pairRadius a₂ b₂ * Real.sin (pairAngle a₂ b₂)) by ring]
     try rw [show -pairRadius a₄ b₄ * Real.sin (pairAngle a₄ b₄) =
       -(pairRadius a₄ b₄ * Real.sin (pairAngle a₄ b₄)) by ring]
     try rw [hc₄]
     try rw [hs₄]
     try rw [hc₂]
     try rw [hs₂]
     dsimp [a₄, b₄, a₂, b₂]
     simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
       ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
     refine Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Canonical `IdenticalLayerLaminate` constructed from a `BasicPly` `P`, total thickness `h`, and
`N`-ply orientation sequence `α : Fin N → ℝ` via Classical Laminate Theory through-thickness
averaging. -/
noncomputable def laminateOfPlyStack (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    IdenticalLayerLaminate :=
  let wA : Fin N → ℝ := fun _ ↦ (1 : ℝ) / N
  let a₄A := P.R₀ * ∑ k : Fin N, wA k * Real.cos (4 * (P.Φ₀ + α k))
  let b₄A := P.R₀ * ∑ k : Fin N, wA k * Real.sin (4 * (P.Φ₀ + α k))
  let a₂A := P.R₁ * ∑ k : Fin N, wA k * Real.cos (2 * (P.Φ₁ + α k))
  let b₂A := P.R₁ * ∑ k : Fin N, wA k * Real.sin (2 * (P.Φ₁ + α k))
  let a₄D := P.R₀ * ∑ k : Fin N, plyWeightD N k * Real.cos (4 * (P.Φ₀ + α k))
  let b₄D := P.R₀ * ∑ k : Fin N, plyWeightD N k * Real.sin (4 * (P.Φ₀ + α k))
  let a₂D := P.R₁ * ∑ k : Fin N, plyWeightD N k * Real.cos (2 * (P.Φ₁ + α k))
  let b₂D := P.R₁ * ∑ k : Fin N, plyWeightD N k * Real.sin (2 * (P.Φ₁ + α k))
  let a₄B := P.R₀ * ∑ k : Fin N, plyWeightB N k * Real.cos (4 * (P.Φ₀ + α k))
  let b₄B := P.R₀ * ∑ k : Fin N, plyWeightB N k * Real.sin (4 * (P.Φ₀ + α k))
  let a₂B := P.R₁ * ∑ k : Fin N, plyWeightB N k * Real.cos (2 * (P.Φ₁ + α k))
  let b₂B := P.R₁ * ∑ k : Fin N, plyWeightB N k * Real.sin (2 * (P.Φ₁ + α k))
  { T₀ := P.T₀
    T₁ := P.T₁
    h := h
    R₀A := pairRadius a₄A b₄A
    R₁A := pairRadius a₂A b₂A
    Φ₀A := pairAngle a₄A b₄A / 4
    Φ₁A := pairAngle a₂A b₂A / 2
    R₀D := pairRadius a₄D b₄D
    R₁D := pairRadius a₂D b₂D
    Φ₀D := pairAngle a₄D b₄D / 4
    Φ₁D := pairAngle a₂D b₂D / 2
    R₀B := pairRadius a₄B b₄B
    R₁B := pairRadius a₂B b₂B
    Φ₀B := pairAngle a₄B b₄B / 4
    Φ₁B := pairAngle a₂B b₂B / 2 }

@[simp, grind =]
theorem laminateOfPlyStack_T₀ (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).T₀ = P.T₀ := by rfl

@[simp, grind =]
theorem laminateOfPlyStack_T₁ (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).T₁ = P.T₁ := by rfl

@[simp, grind =]
theorem laminateOfPlyStack_h (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).h = h := by rfl

/-- Closed-form polar modulus `R₀^A` of `laminateOfPlyStack` in terms of fourth-harmonic extension
lamination moments. -/
theorem laminateOfPlyStack_R₀A (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₀A =
      |P.R₀| * Real.sqrt (lamCos4 (fun _ ↦ (1 : ℝ) / N) α ^ 2 +
        lamSin4 (fun _ ↦ (1 : ℝ) / N) α ^ 2) :=
  pairRadius_harmonic P.R₀ 4 P.Φ₀ (fun _ ↦ (1 : ℝ) / N) α

/-- Closed-form polar modulus `R₁^A` of `laminateOfPlyStack` in terms of second-harmonic extension
lamination moments. -/
theorem laminateOfPlyStack_R₁A (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₁A =
      |P.R₁| * Real.sqrt (lamCos2 (fun _ ↦ (1 : ℝ) / N) α ^ 2 +
        lamSin2 (fun _ ↦ (1 : ℝ) / N) α ^ 2) :=
  pairRadius_harmonic P.R₁ 2 P.Φ₁ (fun _ ↦ (1 : ℝ) / N) α

/-- Closed-form polar modulus `R₀^B` of `laminateOfPlyStack` in terms of fourth-harmonic coupling
lamination moments. -/
theorem laminateOfPlyStack_R₀B (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₀B =
      |P.R₀| * Real.sqrt (lamCos4 (plyWeightB N) α ^ 2 + lamSin4 (plyWeightB N) α ^ 2) :=
  pairRadius_harmonic P.R₀ 4 P.Φ₀ (plyWeightB N) α

/-- Closed-form polar modulus `R₁^B` of `laminateOfPlyStack` in terms of second-harmonic coupling
lamination moments. -/
theorem laminateOfPlyStack_R₁B (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₁B =
      |P.R₁| * Real.sqrt (lamCos2 (plyWeightB N) α ^ 2 + lamSin2 (plyWeightB N) α ^ 2) :=
  pairRadius_harmonic P.R₁ 2 P.Φ₁ (plyWeightB N) α

/-- Closed-form polar modulus `R₀^D` of `laminateOfPlyStack` in terms of fourth-harmonic bending
lamination moments. -/
theorem laminateOfPlyStack_R₀D (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₀D =
      |P.R₀| * Real.sqrt (lamCos4 (plyWeightD N) α ^ 2 + lamSin4 (plyWeightD N) α ^ 2) :=
  pairRadius_harmonic P.R₀ 4 P.Φ₀ (plyWeightD N) α

/-- Closed-form polar modulus `R₁^D` of `laminateOfPlyStack` in terms of second-harmonic bending
lamination moments. -/
theorem laminateOfPlyStack_R₁D (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).R₁D =
      |P.R₁| * Real.sqrt (lamCos2 (plyWeightD N) α ^ 2 + lamSin2 (plyWeightD N) α ^ 2) :=
  pairRadius_harmonic P.R₁ 2 P.Φ₁ (plyWeightD N) α

/-- Fundamental Classical Laminate Theory representation theorem: for any positive ply count
`0 < N`, `laminateOfPlyStack P h α` reproduces the exact through-thickness stiffness tensors
`stackTensorA`, `stackTensorB`, and `stackTensorD` (establishing `T₀^A = T₀^D = T₀`,
`T₁^A = T₁^D = T₁`, and `T₀^B = T₁^B = 0`) and has nonnegative anisotropic polar moduli whenever
`0 < P.T₀`, `0 < P.T₁`, and `0 < h`. -/
theorem laminateOfPlyStack_tensors (P : BasicPly) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (α : Fin N → ℝ) :
    (laminateOfPlyStack P h α).tensorA 0 = stackTensorA P N α ∧
    (laminateOfPlyStack P h α).tensorB 0 = stackTensorB P N α ∧
    (laminateOfPlyStack P h α).tensorD 0 = stackTensorD P N α ∧
    (0 < P.T₀ → 0 < P.T₁ → 0 < h → (laminateOfPlyStack P h α).HasNonnegAnisoModuli) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum := polarFourthOrder_weighted_sum P (fun _ : Fin N ↦ (1 : ℝ) / N) α
    rw [sum_plyWeightA hN, one_mul, one_mul] at hsum
    rw [IdenticalLayerLaminate.tensorA_def, stackTensorA_def]
    exact hsum
  · have hsum := polarFourthOrder_weighted_sum P (plyWeightB N) α
    rw [sum_plyWeightB N, zero_mul, zero_mul] at hsum
    rw [IdenticalLayerLaminate.tensorB_def, stackTensorB_def]
    exact hsum
  · have hsum := polarFourthOrder_weighted_sum P (plyWeightD N) α
    rw [sum_plyWeightD hN, one_mul, one_mul] at hsum
    rw [IdenticalLayerLaminate.tensorD_def, stackTensorD_def]
    exact hsum
  · intro hT₀ hT₁ hh
    rw [IdenticalLayerLaminate.hasNonnegAnisoModuli_iff]
    exact ⟨hT₀, hT₁, hh, pairRadius_nonneg _ _, pairRadius_nonneg _ _, pairRadius_nonneg _ _,
      pairRadius_nonneg _ _, pairRadius_nonneg _ _, pairRadius_nonneg _ _⟩

/-! ### 3. Elastic Symmetry Inheritance from the Basic Layer -/

/-- Stacking square-symmetric basic plies (`P.R₁ = 0`) automatically produces a fully
square-symmetric laminate (`R₁^A = R₁^B = R₁^D = 0`) for any orientation sequence `α`. -/
theorem laminateOfPlyStack_squareSymm (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ)
    (hR₁ : P.R₁ = 0) :
    (laminateOfPlyStack P h α).R₁A = 0 ∧
    (laminateOfPlyStack P h α).R₁B = 0 ∧
    (laminateOfPlyStack P h α).R₁D = 0 := by
  rw [laminateOfPlyStack_R₁A, laminateOfPlyStack_R₁B, laminateOfPlyStack_R₁D, hR₁]
  simp

/-- Stacking `R₀`-orthotropic basic plies (`P.R₀ = 0`) automatically produces an `R₀`-orthotropic
laminate (`R₀^A = R₀^B = R₀^D = 0`) for any orientation sequence `α`. -/
theorem laminateOfPlyStack_r0Orthotropic (P : BasicPly) (h : ℝ) {N : ℕ} (α : Fin N → ℝ)
    (hR₀ : P.R₀ = 0) :
    (laminateOfPlyStack P h α).R₀A = 0 ∧
    (laminateOfPlyStack P h α).R₀B = 0 ∧
    (laminateOfPlyStack P h α).R₀D = 0 := by
  rw [laminateOfPlyStack_R₀A, laminateOfPlyStack_R₀B, laminateOfPlyStack_R₀D, hR₀]
  simp

/-! ### 4. Explicit 18-Layer Werren–Norris Coupled Isotropic Laminate and Glass-Epoxy Witness -/

/-- Eighteen-ply Werren–Norris orientation sequence
`[0°, 60°, -60°₂, 60°₂, -60°, 0°, 60°₂, 0°, -60°, 0°, -60°, 0°₂, -60°, 60°]` (in radians)
generating coupled laminates with isotropic extension and bending stiffnesses `A = D`. -/
noncomputable def werrenNorrisAngles18 : Fin 18 → ℝ :=
  ![0, Real.pi / 3, -(Real.pi / 3), -(Real.pi / 3), Real.pi / 3, Real.pi / 3,
    -(Real.pi / 3), 0, Real.pi / 3, Real.pi / 3, 0, -(Real.pi / 3),
    0, -(Real.pi / 3), 0, 0, -(Real.pi / 3), Real.pi / 3]

theorem werrenNorrisAngles18_def :
    werrenNorrisAngles18 =
      ![0, Real.pi / 3, -(Real.pi / 3), -(Real.pi / 3), Real.pi / 3, Real.pi / 3,
        -(Real.pi / 3), 0, Real.pi / 3, Real.pi / 3, 0, -(Real.pi / 3),
        0, -(Real.pi / 3), 0, 0, -(Real.pi / 3), Real.pi / 3] := by rfl

private lemma sum_fin18 (f : Fin 18 → ℝ) :
    ∑ k : Fin 18, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
        f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
    (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + 0))))))))))))))))) = _
  ring

private lemma trig_pi_div_three_identities :
    Real.cos (2 * (Real.pi / 3)) = -1 / 2 ∧
    Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 ∧
    Real.cos (2 * -(Real.pi / 3)) = -1 / 2 ∧
    Real.sin (2 * -(Real.pi / 3)) = -(Real.sqrt 3 / 2) ∧
    Real.cos (4 * (Real.pi / 3)) = -1 / 2 ∧
    Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) ∧
    Real.cos (4 * -(Real.pi / 3)) = -1 / 2 ∧
    Real.sin (4 * -(Real.pi / 3)) = Real.sqrt 3 / 2 := by
  have hc2 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * (Real.pi / 3)) = -1 / 2 := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  refine ⟨hc2, hs2, ?_, ?_, hc4, hs4, ?_, ?_⟩
  · rw [mul_neg, Real.cos_neg, hc2]
  · rw [mul_neg, Real.sin_neg, hs2]
  · rw [mul_neg, Real.cos_neg, hc4]
  · rw [mul_neg, Real.sin_neg, hs4, neg_neg]

private lemma werrenNorris18_moments :
    lamCos4 (fun _ : Fin 18 ↦ (1 : ℝ) / (18 : ℕ)) werrenNorrisAngles18 = 0 ∧
    lamSin4 (fun _ : Fin 18 ↦ (1 : ℝ) / (18 : ℕ)) werrenNorrisAngles18 = 0 ∧
    lamCos2 (fun _ : Fin 18 ↦ (1 : ℝ) / (18 : ℕ)) werrenNorrisAngles18 = 0 ∧
    lamSin2 (fun _ : Fin 18 ↦ (1 : ℝ) / (18 : ℕ)) werrenNorrisAngles18 = 0 ∧
    lamCos4 (plyWeightD 18) werrenNorrisAngles18 = 0 ∧
    lamSin4 (plyWeightD 18) werrenNorrisAngles18 = 0 ∧
    lamCos2 (plyWeightD 18) werrenNorrisAngles18 = 0 ∧
    lamSin2 (plyWeightD 18) werrenNorrisAngles18 = 0 ∧
    lamCos4 (plyWeightB 18) werrenNorrisAngles18 = 7 / 108 ∧
    lamSin4 (plyWeightB 18) werrenNorrisAngles18 = 7 * Real.sqrt 3 / 324 ∧
    lamCos2 (plyWeightB 18) werrenNorrisAngles18 = 7 / 108 ∧
    lamSin2 (plyWeightB 18) werrenNorrisAngles18 = -(7 * Real.sqrt 3 / 324) := by
  rcases trig_pi_div_three_identities with ⟨hc2, hs2, hc2n, hs2n, hc4, hs4, hc4n, hs4n⟩
  have hw0 : werrenNorrisAngles18 0 = 0 := rfl
  have hw1 : werrenNorrisAngles18 1 = Real.pi / 3 := rfl
  have hw2 : werrenNorrisAngles18 2 = -(Real.pi / 3) := rfl
  have hw3 : werrenNorrisAngles18 3 = -(Real.pi / 3) := rfl
  have hw4 : werrenNorrisAngles18 4 = Real.pi / 3 := rfl
  have hw5 : werrenNorrisAngles18 5 = Real.pi / 3 := rfl
  have hw6 : werrenNorrisAngles18 6 = -(Real.pi / 3) := rfl
  have hw7 : werrenNorrisAngles18 7 = 0 := rfl
  have hw8 : werrenNorrisAngles18 8 = Real.pi / 3 := rfl
  have hw9 : werrenNorrisAngles18 9 = Real.pi / 3 := rfl
  have hw10 : werrenNorrisAngles18 10 = 0 := rfl
  have hw11 : werrenNorrisAngles18 11 = -(Real.pi / 3) := rfl
  have hw12 : werrenNorrisAngles18 12 = 0 := rfl
  have hw13 : werrenNorrisAngles18 13 = -(Real.pi / 3) := rfl
  have hw14 : werrenNorrisAngles18 14 = 0 := rfl
  have hw15 : werrenNorrisAngles18 15 = 0 := rfl
  have hw16 : werrenNorrisAngles18 16 = -(Real.pi / 3) := rfl
  have hw17 : werrenNorrisAngles18 17 = Real.pi / 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [lamCos4_def] | rw [lamSin4_def] | rw [lamCos2_def] | rw [lamSin2_def]) <;>
    rw [sum_fin18] <;>
    simp only [plyWeightB_def, plyWeightD_def, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9,
      hw10, hw11, hw12, hw13, hw14, hw15, hw16, hw17, mul_zero, Real.cos_zero, Real.sin_zero,
      hc2, hs2, hc2n, hs2n, hc4, hs4, hc4n, hs4n, Fin.isValue, Fin.coe_ofNat_eq_mod] <;>
    norm_num <;>
    ring

/-- For any basic ply `P` with nonnegative anisotropic moduli `0 ≤ P.R₀` and `0 ≤ P.R₁`, the
18-ply Werren–Norris laminate `L := laminateOfPlyStack P h werrenNorrisAngles18` has vanishing
extension and bending anisotropic moduli (`R₀^A = R₁^A = R₀^D = R₁^D = 0`), equal isotropic
extension and bending stiffnesses `A = D = isotropicElasticity (2 * P.T₁) P.T₀`, exact coupling
polar moduli `R₀^B = (7 √3 / 162) P.R₀` and `R₁^B = (7 √3 / 162) P.R₁`, and nonvanishing coupling
tensor `B ≠ 0` whenever `P.R₀ + P.R₁ ≠ 0`. -/
theorem laminateOfPlyStack_werrenNorris18 (P : BasicPly) (h : ℝ)
    (hR₀ : 0 ≤ P.R₀) (hR₁ : 0 ≤ P.R₁) :
    let L := laminateOfPlyStack P h werrenNorrisAngles18
    (L.R₀A = 0 ∧ L.R₁A = 0 ∧ L.R₀D = 0 ∧ L.R₁D = 0) ∧
    (L.tensorA 0 = L.tensorD 0 ∧ L.tensorA 0 = isotropicElasticity (2 * P.T₁) P.T₀) ∧
    (L.R₀B = (7 * Real.sqrt 3 / 162) * P.R₀ ∧ L.R₁B = (7 * Real.sqrt 3 / 162) * P.R₁) ∧
    (P.R₀ + P.R₁ ≠ 0 → L.R₀B + L.R₁B ≠ 0 ∧ L.tensorB 0 ≠ 0) := by
  intro L
  rcases werrenNorris18_moments with
    ⟨hc4A, hs4A, hc2A, hs2A, hc4D, hs4D, hc2D, hs2D, hc4B, hs4B, hc2B, hs2B⟩
  have hR₀A : L.R₀A = 0 := by
    dsimp [L]; rw [laminateOfPlyStack_R₀A, hc4A, hs4A]; simp
  have hR₁A : L.R₁A = 0 := by
    dsimp [L]; rw [laminateOfPlyStack_R₁A, hc2A, hs2A]; simp
  have hR₀D : L.R₀D = 0 := by
    dsimp [L]; rw [laminateOfPlyStack_R₀D, hc4D, hs4D]; simp
  have hR₁D : L.R₁D = 0 := by
    dsimp [L]; rw [laminateOfPlyStack_R₁D, hc2D, hs2D]; simp
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad : Real.sqrt ((7 / 108 : ℝ) ^ 2 + (7 * Real.sqrt 3 / 324) ^ 2) =
      7 * Real.sqrt 3 / 162 := by
    have hsq : (7 / 108 : ℝ) ^ 2 + (7 * Real.sqrt 3 / 324) ^ 2 =
        (7 * Real.sqrt 3 / 162) ^ 2 := by
      linear_combination -(147 / 104976) * hsq3
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hR₀B : L.R₀B = (7 * Real.sqrt 3 / 162) * P.R₀ := by
    dsimp [L]
    rw [laminateOfPlyStack_R₀B, hc4B, hs4B, hrad, abs_of_nonneg hR₀, mul_comm]
  have hR₁B : L.R₁B = (7 * Real.sqrt 3 / 162) * P.R₁ := by
    dsimp [L]
    rw [laminateOfPlyStack_R₁B, hc2B, hs2B, neg_sq, hrad, abs_of_nonneg hR₁, mul_comm]
  have htA : L.tensorA 0 = isotropicElasticity (2 * P.T₁) P.T₀ := by
    rw [IdenticalLayerLaminate.tensorA_def, hR₀A, hR₁A]
    exact polarFourthOrder_eq_isotropicElasticity_of_R_zero P.T₀ P.T₁ L.Φ₀A L.Φ₁A 0
  have htD : L.tensorD 0 = isotropicElasticity (2 * P.T₁) P.T₀ := by
    rw [IdenticalLayerLaminate.tensorD_def, hR₀D, hR₁D]
    exact polarFourthOrder_eq_isotropicElasticity_of_R_zero P.T₀ P.T₁ L.Φ₀D L.Φ₁D 0
  refine ⟨⟨hR₀A, hR₁A, hR₀D, hR₁D⟩, ⟨htA.trans htD.symm, htA⟩, ⟨hR₀B, hR₁B⟩, ?_⟩
  intro hsum_ne
  have hfac : (7 * Real.sqrt 3 / 162 : ℝ) ≠ 0 := by positivity
  have hBsum : L.R₀B + L.R₁B ≠ 0 := by
    rw [hR₀B, hR₁B, ← mul_add]
    exact mul_ne_zero hfac hsum_ne
  refine ⟨hBsum, fun hB0 ↦ hBsum ?_⟩
  rcases (tensorB_eq_zero_iff L).mp hB0 with ⟨h0, h1⟩
  simp [h0, h1]

/-- Benchmark orthotropic E-glass/epoxy basic ply with polar moduli `T₀ = 92.38`, `T₁ = 86.97`,
`R₀ = 44.86`, `R₁ = 43.82` (in MPa) and aligned polar angles `Φ₀ = Φ₁ = 0`. -/
noncomputable def glassEpoxyPly : BasicPly where
  T₀ := 9238 / 100
  T₁ := 8697 / 100
  R₀ := 4486 / 100
  R₁ := 4382 / 100
  Φ₀ := 0
  Φ₁ := 0

@[simp, grind =] theorem glassEpoxyPly_T₀ : glassEpoxyPly.T₀ = 9238 / 100 := by rfl
@[simp, grind =] theorem glassEpoxyPly_T₁ : glassEpoxyPly.T₁ = 8697 / 100 := by rfl
@[simp, grind =] theorem glassEpoxyPly_R₀ : glassEpoxyPly.R₀ = 4486 / 100 := by rfl
@[simp, grind =] theorem glassEpoxyPly_R₁ : glassEpoxyPly.R₁ = 4382 / 100 := by rfl
@[simp, grind =] theorem glassEpoxyPly_Φ₀ : glassEpoxyPly.Φ₀ = 0 := by rfl
@[simp, grind =] theorem glassEpoxyPly_Φ₁ : glassEpoxyPly.Φ₁ = 0 := by rfl

/-- The 18-ply Werren–Norris coupled isotropic E-glass/epoxy laminate of unit thickness satisfies
`condGeneral`, has equal isotropic extension and bending tensors `A = D`, has a nonzero coupling
tensor `B ≠ 0`, and has a uniformly positive-definite `4 × 4` polar coupling matrix `[M(φ_ε, φ_κ)]`
across all principal directions `(φ_ε, φ_κ)`. -/
theorem glassEpoxy18_condGeneral :
    let L := laminateOfPlyStack glassEpoxyPly 1 werrenNorrisAngles18
    condGeneral L ∧
    L.tensorA 0 = L.tensorD 0 ∧
    L.tensorB 0 ≠ 0 ∧
    ∀ fe fk : ℝ, (couplingMatrix L fe fk).PosDef := by
  intro L
  have hWN := laminateOfPlyStack_werrenNorris18 glassEpoxyPly 1 (by norm_num) (by norm_num)
  dsimp only at hWN
  change _ ∧ _ ∧ _ ∧ _ at hWN
  rcases hWN with ⟨⟨hR₀A, hR₁A, hR₀D, hR₁D⟩, ⟨hAD, _⟩, ⟨hR₀B, hR₁B⟩, hBne_imp⟩
  have hBne : L.tensorB 0 ≠ 0 := (hBne_imp (by norm_num)).2
  have hT₀ : L.T₀ = 9238 / 100 := rfl
  have hT₁ : L.T₁ = 8697 / 100 := rfl
  have hL : L.HasNonnegAnisoModuli :=
    (laminateOfPlyStack_tensors glassEpoxyPly 1 (by decide : 0 < 18)
      werrenNorrisAngles18).2.2.2 (by norm_num) (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR₀B_sq : L.R₀B ^ 2 = 49 / 8748 * (4486 / 100) ^ 2 := by
    rw [hR₀B, glassEpoxyPly_R₀]
    linear_combination (49 / 26244) * (4486 / 100 : ℝ) ^ 2 * hsq3
  have hR₁B_sq : L.R₁B ^ 2 = 49 / 8748 * (4382 / 100) ^ 2 := by
    rw [hR₁B, glassEpoxyPly_R₁]
    linear_combination (49 / 26244) * (4382 / 100 : ℝ) ^ 2 * hsq3
  have hM2 : condM2 L := by
    rw [condM2_iff, hT₀, hT₁, hR₀A, hR₁A]; norm_num
  have hM3 : condM3 L := by
    rw [condM3_iff, exactCondM3_4_def, hT₀, hT₁, hR₀A, hR₁A, hR₁B_sq]; norm_num
  have hM4s : ∀ fe fk : ℝ, 0 < normM4 (L.rotateFrame L.Φ₁B) fe fk := fun fe fk ↦ by
    rw [normM4_shifted, hT₀, hT₁, hR₀A, hR₁A, hR₀D, hR₁D]
    have hnn36 : 0 ≤ 36 * L.R₁B ^ 4 * Real.cos (2 * fe) ^ 2 * Real.cos (2 * fk) ^ 2 := by
      positivity
    have hc_fe : Real.cos (2 * fe) ^ 2 ≤ 1 := Real.cos_sq_le_one (2 * fe)
    have hc_fk : Real.cos (2 * fk) ^ 2 ≤ 1 := Real.cos_sq_le_one (2 * fk)
    have hc_mix : Real.cos (2 * (2 * L.phiB - fe - fk)) ^ 2 ≤ 1 :=
      Real.cos_sq_le_one (2 * (2 * L.phiB - fe - fk))
    have hR₀B_nn : 0 ≤ L.R₀B ^ 2 := sq_nonneg L.R₀B
    have hR₁B_nn : 0 ≤ L.R₁B ^ 2 := sq_nonneg L.R₁B
    nlinarith [hnn36, hc_fe, hc_fk, hc_mix, hR₀B_sq, hR₁B_sq, hR₀B_nn, hR₁B_nn]
  have hG : condGeneral L := condGeneral_iff.mpr ⟨hL, hM2, hM3, hM4s⟩
  exact ⟨hG, hAD, hBne, (forall_posDef_iff_condGeneral L hL).mpr hG⟩

end Papers.arxiv_2309_17312
