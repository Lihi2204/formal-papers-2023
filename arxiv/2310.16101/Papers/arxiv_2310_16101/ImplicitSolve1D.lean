module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.BlockGrid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Implicit 3x3 Cut-Cell Solvability and Forward-Slope Coefficients (`arXiv:2310.16101v1`)

Formalizes the Wendroff-White leading error and perturbation coefficients (`wwBeta`,
`fwdTransitionCoeff`, `wwGammaCoeff`), the 4-case explicit evaluation of the forward-slope 1D
MUSCL-Trap update operator `blockMusclTrapPhi`, and the constructive block-decoupled $3 \times 3$
implicit solver `blockImplicitResolv` and one-step time advance `blockMusclTrapStep` on
`BlockGrid L K`.

## Main declarations

- `Papers.arxiv_2310_16101.wwBeta`, `fwdTransitionCoeff`, `wwGammaCoeff`,
  `abs_fwdTransitionCoeff_le`, `abs_wwGammaCoeff_le`
- `Papers.arxiv_2310_16101.blockMusclTrapPhi_forward_normal`,
  `blockMusclTrapPhi_forward_K`, `blockMusclTrapPhi_forward_zero`,
  `blockMusclTrapPhi_forward_one`
- `Papers.arxiv_2310_16101.cutCellImplicitMatrix`, `cutCellImplicitDet`,
  `det_cutCellImplicitMatrix`, `cutCellImplicitDet_pos`
- `Papers.arxiv_2310_16101.blockImplicitResolv`, `sub_phi_zero_eq_iff_eq_blockImplicitResolv`,
  `norm_blockImplicitResolv_le`, `blockMusclTrapStep`,
  `eq_blockMusclTrapPhi_iff_eq_blockMusclTrapStep`, `blockMusclTrapStep_eq_phi`,
  `sum_blockMusclTrapStep_conservation`, `blockMusclTrapStep_const`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: 1step forward}` (L900-907): `wwBeta`, `fwdTransitionCoeff`,
    `blockMusclTrapPhi_forward_normal`, `blockMusclTrapPhi_forward_K`,
    `blockMusclTrapPhi_forward_zero`, `blockMusclTrapPhi_forward_one`.
  - `\label{eq: def w alpha=1}`, `\label{eq: def w alpha != 1}` (L873-918): `wwGammaCoeff`.
  - `\label{eq: mixed scheme in 1d}` (L397-435): `cutCellImplicitMatrix`,
    `det_cutCellImplicitMatrix`, `blockImplicitResolv`, `blockMusclTrapStep`,
    `eq_blockMusclTrapPhi_iff_eq_blockMusclTrapStep`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

/-! ### 1. Wendroff-White Coefficients for Forward-Slope MUSCL-Trap -/

/-- Normalized adjacent center-spacing ratio $\beta = \frac{1 + \alpha}{2}$ next to a cut cell of
volume fraction $\alpha$. -/
noncomputable def wwBeta (α : ℝ) : ℝ := (1 + α) / 2

theorem wwBeta_def (α : ℝ) : wwBeta α = (1 + α) / 2 := by rfl

/-- Leading $h^2 s_{xx}$ transition error coefficient on the left neighbor of a cut cell for 1D
MUSCL-Trap with unlimited forward difference slopes. -/
noncomputable def fwdTransitionCoeff (α lam : ℝ) : ℝ :=
  (lam / 4) * (-lam ^ 2 + (1 - wwBeta α) - (α ^ 2 - 1) / (12 * wwBeta α))

theorem fwdTransitionCoeff_def (α lam : ℝ) :
    fwdTransitionCoeff α lam =
      (lam / 4) * (-lam ^ 2 + (1 - wwBeta α) - (α ^ 2 - 1) / (12 * wwBeta α)) := by rfl

/-- Wendroff-White cut-cell perturbation coefficient multiplying $h^2 s_{xx}(t^n, x_0)$ on the
cut cell. -/
noncomputable def wwGammaCoeff (α lam : ℝ) : ℝ :=
  (wwBeta α / 2) * (-lam ^ 2 + (1 - wwBeta α) - (α ^ 2 - 1) / (12 * wwBeta α))

theorem wwGammaCoeff_def (α lam : ℝ) :
    wwGammaCoeff α lam =
      (wwBeta α / 2) * (-lam ^ 2 + (1 - wwBeta α) - (α ^ 2 - 1) / (12 * wwBeta α)) := by rfl

theorem fwdTransitionCoeff_one (lam : ℝ) :
    fwdTransitionCoeff 1 lam = -(1 / 4) * lam ^ 3 := by
  rw [fwdTransitionCoeff_def, wwBeta_def]; ring

theorem wwGammaCoeff_one (lam : ℝ) :
    wwGammaCoeff 1 lam = -(1 / 2) * lam ^ 2 := by
  rw [wwGammaCoeff_def, wwBeta_def]; ring

theorem fwdTransitionCoeff_eq_simplified {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    fwdTransitionCoeff α lam = -(lam * (2 * α + 3 * lam ^ 2 - 2)) / 12 := by
  rw [fwdTransitionCoeff_def, wwBeta_def]
  have h1 : 1 + α ≠ 0 := by linarith
  field_simp; ring

theorem wwGammaCoeff_eq_simplified {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    wwGammaCoeff α lam = -((α + 1) * (2 * α + 3 * lam ^ 2 - 2)) / 12 := by
  rw [wwGammaCoeff_def, wwBeta_def]
  have h1 : 1 + α ≠ 0 := by linarith
  field_simp; ring

theorem abs_fwdTransitionCoeff_le {α lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    |fwdTransitionCoeff α lam| ≤ 1 / 4 := by
  rw [fwdTransitionCoeff_eq_simplified hα lam, abs_div, abs_neg, abs_mul, abs_of_nonneg hlam,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hb : |2 * α + 3 * lam ^ 2 - 2| ≤ 3 := by rw [abs_le]; constructor <;> nlinarith
  nlinarith

theorem abs_wwGammaCoeff_le {α lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    |wwGammaCoeff α lam| ≤ 1 / 2 := by
  rw [wwGammaCoeff_eq_simplified hα lam, abs_div, abs_neg, abs_mul,
    abs_of_pos (by linarith : 0 < α + 1), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hb : |2 * α + 3 * lam ^ 2 - 2| ≤ 3 := by rw [abs_le]; constructor <;> nlinarith
  nlinarith

/-! ### 2. Index Helpers and 4-Case Forward-Slope `blockMusclTrapPhi` Formulas -/

private theorem abs_lincomb3_le {c1 c2 c3 e1 e2 e3 R B : ℝ}
    (h1 : |e1| ≤ R) (h2 : |e2| ≤ R) (h3 : |e3| ≤ R) (hB : |c1| + |c2| + |c3| ≤ B) :
    |c1 * e1 + c2 * e2 + c3 * e3| ≤ B * R := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h1
  have ht : |c1 * e1 + c2 * e2 + c3 * e3| ≤ |c1| * |e1| + |c2| * |e2| + |c3| * |e3| := by
    have a1 := abs_add_le (c1 * e1 + c2 * e2) (c3 * e3)
    have a2 := abs_add_le (c1 * e1) (c2 * e2)
    simp only [abs_mul] at a1 a2; linarith
  have m1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c1)
  have m2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c2)
  have m3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg c3)
  nlinarith

theorem blockSucc_snd_of_lt {L K : ℕ} (p : BlockGrid L K) (h : p.2.1 < K) :
    (blockSucc p).2.1 = p.2.1 + 1 := by
  rcases p with ⟨b, r⟩; dsimp at h
  simp [blockSucc_of_lt b r (by omega)]

theorem blockSucc_snd_of_eq {L K : ℕ} (p : BlockGrid L K) (h : p.2.1 = K) :
    (blockSucc p).2.1 = 0 := by
  rcases p with ⟨b, ⟨r, hr⟩⟩; dsimp at h; subst r
  simp [blockSucc_last b]

theorem blockPred_snd_of_pos {L K : ℕ} (p : BlockGrid L K) (h : 0 < p.2.1) :
    (blockPred p).2.1 = p.2.1 - 1 := by
  rcases p with ⟨b, r⟩; dsimp at h
  simp [blockPred_of_pos b r h]

theorem blockPred_snd_of_zero {L K : ℕ} (p : BlockGrid L K) (h : p.2.1 = 0) :
    (blockPred p).2.1 = K := by
  rcases p with ⟨b, ⟨r, hr⟩⟩; dsimp at h; subst r
  exact congrArg (fun x : BlockGrid L K ↦ x.2.1) (blockPred_zero (K := K) b)

private theorem blockMusclFlux_forward_normal {L K : ℕ} {u lam α h : ℝ} (hh : h ≠ 0)
    (Sn : BlockGrid L K → ℝ) (p : BlockGrid L K) (hK : p.2.1 ≠ K) (h0 : p.2.1 ≠ 0) :
    blockMusclFlux u lam α h (blockForwardSlope α h) Sn p =
      u * (Sn p + (1 - lam) / 2 * (Sn (blockSucc p) - Sn p)) := by
  simp only [blockMusclFlux_def, blockForwardSlope_def, blockCellWidth_def,
    blockCenterSpacing_def, hK, h0, or_self, ↓reduceIte]
  field_simp

private theorem blockTrapFlux_forward_K {L K : ℕ} {u α h : ℝ} (hα : 0 < α) (hh : h ≠ 0)
    (hKpos : 0 < K) (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) (hp : p.2.1 = K) :
    blockTrapFlux u α h (blockForwardSlope α h) Sn Snp1 p =
      (u / (2 * (1 + α))) * (α * Sn p + Sn (blockSucc p) + α * Snp1 p + Snp1 (blockSucc p)) := by
  have hK0 : K ≠ 0 := by omega
  have h1α : 1 + α ≠ 0 := by linarith
  simp only [blockTrapFlux_def, blockForwardSlope_def, blockCellWidth_def,
    blockCenterSpacing_def, hp, hK0, true_or, ↓reduceIte]
  field_simp; ring

private theorem blockTrapFlux_forward_zero {L K : ℕ} {u α h : ℝ} (hα : 0 < α) (hh : h ≠ 0)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) (hp : p.2.1 = 0) :
    blockTrapFlux u α h (blockForwardSlope α h) Sn Snp1 p =
      (u / (2 * (1 + α))) * (Sn p + α * Sn (blockSucc p) + Snp1 p + α * Snp1 (blockSucc p)) := by
  have h1α : 1 + α ≠ 0 := by linarith
  simp only [blockTrapFlux_def, blockForwardSlope_def, blockCellWidth_def,
    blockCenterSpacing_def, hp, or_true, ↓reduceIte]
  field_simp; ring

/-- Explicit evaluation of forward-slope `blockMusclTrapPhi` on a Cartesian background cell
(`p.2.1 ∉ {K, 0, 1}`). -/
theorem blockMusclTrapPhi_forward_normal {L K : ℕ} {u dt lam α h : ℝ}
    (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K)
    (hK : p.2.1 ≠ K) (h0 : p.2.1 ≠ 0) (h1 : p.2.1 ≠ 1) :
    blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn Snp1 p =
      Sn p - lam * ((Sn p + (1 - lam) / 2 * (Sn (blockSucc p) - Sn p)) -
        (Sn (blockPred p) + (1 - lam) / 2 * (Sn p - Sn (blockPred p)))) := by
  have hpv : (blockPred p).2.1 = p.2.1 - 1 := blockPred_snd_of_pos p (by omega)
  have hpn0 : (blockPred p).2.1 ≠ 0 := by omega
  have hpnK : (blockPred p).2.1 ≠ K := by have := p.2.2; omega
  simp only [blockMusclTrapPhi_def, blockCellWidth_def, blockMusclTrapFlux_def, hK, h0, hpnK, hpn0,
    or_self, ↓reduceIte]
  rw [blockMusclFlux_forward_normal hh Sn p hK h0,
    blockMusclFlux_forward_normal hh Sn (blockPred p) hpnK hpn0, blockSucc_blockPred, hdt]
  field_simp

/-- Explicit evaluation of forward-slope `blockMusclTrapPhi` on the left neighbor of a cut cell
(`p.2.1 = K`). -/
theorem blockMusclTrapPhi_forward_K {L K : ℕ} {u dt lam α h : ℝ}
    (hK2 : 2 ≤ K) (hα : 0 < α) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) (hp : p.2.1 = K) :
    blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn Snp1 p =
      Sn p - lam * ((α * Sn p + Sn (blockSucc p) + α * Snp1 p + Snp1 (blockSucc p)) /
        (2 * (1 + α)) - (Sn (blockPred p) + (1 - lam) / 2 * (Sn p - Sn (blockPred p)))) := by
  have hK0 : K ≠ 0 := by omega
  have hpv : (blockPred p).2.1 = K - 1 := by rw [blockPred_snd_of_pos p (by omega), hp]
  have hpn0 : (blockPred p).2.1 ≠ 0 := by omega
  have hpnK : (blockPred p).2.1 ≠ K := by omega
  have h1α : 1 + α ≠ 0 := by linarith
  simp only [blockMusclTrapPhi_def, blockCellWidth_def, blockMusclTrapFlux_def, hp, hK0, hpnK, hpn0,
    true_or, or_self, ↓reduceIte]
  rw [blockTrapFlux_forward_K hα hh (by omega) Sn Snp1 p hp,
    blockMusclFlux_forward_normal hh Sn (blockPred p) hpnK hpn0, blockSucc_blockPred, hdt]
  field_simp

/-- Explicit evaluation of forward-slope `blockMusclTrapPhi` on a cut cell (`p.2.1 = 0`). -/
theorem blockMusclTrapPhi_forward_zero {L K : ℕ} {u dt lam α h : ℝ}
    (hK2 : 2 ≤ K) (hα : 0 < α) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) (hp : p.2.1 = 0) :
    blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn Snp1 p =
      Sn p - (lam / (2 * (1 + α))) *
        (Sn (blockSucc p) - Sn (blockPred p) + Snp1 (blockSucc p) - Snp1 (blockPred p)) := by
  have hpv : (blockPred p).2.1 = K := blockPred_snd_of_zero p hp
  have hα0 : α ≠ 0 := ne_of_gt hα
  have h1α : 1 + α ≠ 0 := by linarith
  simp only [blockMusclTrapPhi_def, blockCellWidth_def, blockMusclTrapFlux_def, hp, hpv, or_true,
    true_or, ↓reduceIte]
  rw [blockTrapFlux_forward_zero hα hh Sn Snp1 p hp,
    blockTrapFlux_forward_K hα hh (by omega) Sn Snp1 (blockPred p) hpv, blockSucc_blockPred, hdt]
  field_simp; ring

/-- Explicit evaluation of forward-slope `blockMusclTrapPhi` on the right neighbor of a cut cell
(`p.2.1 = 1`). -/
theorem blockMusclTrapPhi_forward_one {L K : ℕ} {u dt lam α h : ℝ}
    (hK2 : 2 ≤ K) (hα : 0 < α) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (Sn Snp1 : BlockGrid L K → ℝ) (p : BlockGrid L K) (hp : p.2.1 = 1) :
    blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn Snp1 p =
      Sn p - lam * ((Sn p + (1 - lam) / 2 * (Sn (blockSucc p) - Sn p)) -
        (Sn (blockPred p) + α * Sn p + Snp1 (blockPred p) + α * Snp1 p) / (2 * (1 + α))) := by
  have h0 : p.2.1 ≠ 0 := by omega
  have hK : p.2.1 ≠ K := by omega
  have hpv : (blockPred p).2.1 = 0 := by rw [blockPred_snd_of_pos p (by omega), hp]
  have h1α : 1 + α ≠ 0 := by linarith
  simp only [blockMusclTrapPhi_def, blockCellWidth_def, blockMusclTrapFlux_def, h0, hK, hpv,
    or_self, or_true, ↓reduceIte]
  rw [blockMusclFlux_forward_normal hh Sn p hK h0,
    blockTrapFlux_forward_zero hα hh Sn Snp1 (blockPred p) hpv, blockSucc_blockPred, hdt]
  field_simp

/-! ### 3. Constructive 3x3 Implicit System Solvability (`blockMusclTrapStep`) -/

/-- Local $3 \times 3$ linear system matrix coupling the implicit unknowns $(S_{-1}^{n+1},
S_0^{n+1}, S_1^{n+1})$ around a cut cell of volume fraction $\alpha$ at CFL number $\lambda$ under
forward-difference MUSCL-Trap. -/
noncomputable def cutCellImplicitMatrix (α lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 + lam * α / (2 * (α + 1)), lam / (2 * (α + 1)), 0],
    ![-lam / (2 * (α + 1)), 1, lam / (2 * (α + 1))],
    ![0, -lam / (2 * (α + 1)), 1 - lam * α / (2 * (α + 1))]]

theorem cutCellImplicitMatrix_def (α lam : ℝ) :
    cutCellImplicitMatrix α lam =
      ![![1 + lam * α / (2 * (α + 1)), lam / (2 * (α + 1)), 0],
        ![-lam / (2 * (α + 1)), 1, lam / (2 * (α + 1))],
        ![0, -lam / (2 * (α + 1)), 1 - lam * α / (2 * (α + 1))]] := by rfl

/-- Closed-form determinant of `cutCellImplicitMatrix α lam`. -/
noncomputable def cutCellImplicitDet (α lam : ℝ) : ℝ :=
  (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2)

theorem cutCellImplicitDet_def (α lam : ℝ) :
    cutCellImplicitDet α lam =
      (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2) := by rfl

/-- Exact determinant formula for the $3 \times 3$ local implicit cut-cell matrix. -/
theorem det_cutCellImplicitMatrix {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    (cutCellImplicitMatrix α lam).det = cutCellImplicitDet α lam := by
  rw [Matrix.det_fin_three, cutCellImplicitMatrix_def, cutCellImplicitDet_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : α + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Strict positivity of the $3 \times 3$ local implicit determinant for all $0 < \alpha \le 1$. -/
theorem cutCellImplicitDet_pos {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) :
    0 < cutCellImplicitDet α lam := by
  rw [cutCellImplicitDet_def]
  have h2α : 0 < 2 - α ^ 2 := by nlinarith
  have hnum : 0 < 4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2 := by positivity
  exact div_pos hnum (by positivity)

/-- Explicit inverse operator solving $(I - B) V = r$ on `BlockGrid L K` via the exact
$3 \times 3$ adjugate inverse on each decoupled cut-cell triple and the identity elsewhere. -/
noncomputable def blockImplicitResolv {L K : ℕ} (α lam : ℝ) (r : BlockGrid L K → ℝ)
    (p : BlockGrid L K) : ℝ :=
  let d := 2 * (α + 1)
  let c := lam * α / d
  let q := lam / d
  let det := cutCellImplicitDet α lam
  if p.2.1 = K then
    ((1 - c + q ^ 2) * r p - q * (1 - c) * r (blockSucc p) +
      q ^ 2 * r (blockSucc (blockSucc p))) / det
  else if p.2.1 = 0 then
    (q * (1 - c) * r (blockPred p) + (1 - c ^ 2) * r p - q * (1 + c) * r (blockSucc p)) / det
  else if p.2.1 = 1 then
    (q ^ 2 * r (blockPred (blockPred p)) + q * (1 + c) * r (blockPred p) +
      (1 + c + q ^ 2) * r p) / det
  else r p

theorem blockImplicitResolv_def {L K : ℕ} (α lam : ℝ) (r : BlockGrid L K → ℝ) (p : BlockGrid L K) :
    blockImplicitResolv α lam r p =
      let d := 2 * (α + 1)
      let c := lam * α / d
      let q := lam / d
      let det := cutCellImplicitDet α lam
      if p.2.1 = K then
        ((1 - c + q ^ 2) * r p - q * (1 - c) * r (blockSucc p) +
          q ^ 2 * r (blockSucc (blockSucc p))) / det
      else if p.2.1 = 0 then
        (q * (1 - c) * r (blockPred p) + (1 - c ^ 2) * r p - q * (1 + c) * r (blockSucc p)) / det
      else if p.2.1 = 1 then
        (q ^ 2 * r (blockPred (blockPred p)) + q * (1 + c) * r (blockPred p) +
          (1 + c + q ^ 2) * r p) / det
      else r p := by rfl

private theorem solve3x3_left {α lam : ℝ} (v0 v1 v2 r0 r1 r2 : ℝ)
    (h1 : 1 + α ≠ 0) (hden : 4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2 ≠ 0)
    (e0 : v0 + lam * (α * v0 + v1) / (2 * (1 + α)) = r0)
    (e1 : v1 + lam / (2 * (1 + α)) * (v2 - v0) = r1)
    (e2 : v2 - lam * (v1 + α * v2) / (2 * (1 + α)) = r2) :
    let d := 2 * (α + 1)
    let c := lam * α / d
    let q := lam / d
    let det := (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2)
    v0 = ((1 - c + q ^ 2) * r0 - q * (1 - c) * r1 + q ^ 2 * r2) / det ∧
    v1 = (q * (1 - c) * r0 + (1 - c ^ 2) * r1 - q * (1 + c) * r2) / det ∧
    v2 = (q ^ 2 * r0 + q * (1 + c) * r1 + (1 + c + q ^ 2) * r2) / det := by
  have hα1 : α + 1 ≠ 0 := fun h ↦ h1 (by linarith)
  have hdet : (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2) ≠ 0 :=
    div_ne_zero hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα1))
  dsimp only; rw [← e0, ← e1, ← e2]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [eq_div_iff hdet]; field_simp; ring)

private theorem solve3x3_right {α lam : ℝ} (r0 r1 r2 : ℝ)
    (h1 : 1 + α ≠ 0) (hden : 4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2 ≠ 0) :
    let d := 2 * (α + 1)
    let c := lam * α / d
    let q := lam / d
    let det := (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2)
    let v0 := ((1 - c + q ^ 2) * r0 - q * (1 - c) * r1 + q ^ 2 * r2) / det
    let v1 := (q * (1 - c) * r0 + (1 - c ^ 2) * r1 - q * (1 + c) * r2) / det
    let v2 := (q ^ 2 * r0 + q * (1 + c) * r1 + (1 + c + q ^ 2) * r2) / det
    v0 + lam * (α * v0 + v1) / (2 * (1 + α)) = r0 ∧
    v1 + lam / (2 * (1 + α)) * (v2 - v0) = r1 ∧
    v2 - lam * (v1 + α * v2) / (2 * (1 + α)) = r2 := by
  have hα1 : α + 1 ≠ 0 := fun h ↦ h1 (by linarith)
  have hdet : (4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2) / (4 * (α + 1) ^ 2) ≠ 0 :=
    div_ne_zero hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα1))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show ∀ a b D : ℝ, a / D + lam * (α * (a / D) + b / D) / (2 * (1 + α)) =
      (a + lam * (α * a + b) / (2 * (1 + α))) / D by intros; ring, div_eq_iff hdet]
    field_simp; ring
  · rw [show ∀ a b c D : ℝ, b / D + lam / (2 * (1 + α)) * (c / D - a / D) =
      (b + lam / (2 * (1 + α)) * (c - a)) / D by intros; ring, div_eq_iff hdet]
    field_simp; ring
  · rw [show ∀ b c D : ℝ, c / D - lam * (b / D + α * (c / D)) / (2 * (1 + α)) =
      (c - lam * (b + α * c) / (2 * (1 + α))) / D by intros; ring, div_eq_iff hdet]
    field_simp; ring

/-- Exact equivalence characterizing solutions of $V - \Phi(0, V) = r$ via `blockImplicitResolv`. -/
theorem sub_phi_zero_eq_iff_eq_blockImplicitResolv {L K : ℕ} (hK2 : 2 ≤ K) {u dt lam α h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (r V : BlockGrid L K → ℝ) :
    (∀ p, V p - blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) 0 V p = r p) ↔
      V = blockImplicitResolv α lam r := by
  have h1α : 1 + α ≠ 0 := by linarith
  have hden : 4 * (α + 1) ^ 2 + (2 - α ^ 2) * lam ^ 2 ≠ 0 := by
    have hpos := cutCellImplicitDet_pos hα hα1 lam
    rw [cutCellImplicitDet_def] at hpos
    exact ne_of_gt ((div_pos_iff_of_pos_right (by positivity)).1 hpos)
  constructor
  · intro hV; ext p
    by_cases hpK : p.2.1 = K
    · have h0 := hV p; have h1 := hV (blockSucc p); have h2 := hV (blockSucc (blockSucc p))
      have hs1 : (blockSucc p).2.1 = 0 := blockSucc_snd_of_eq p hpK
      have hs2 : (blockSucc (blockSucc p)).2.1 = 1 := by
        rw [blockSucc_snd_of_lt (blockSucc p) (by omega), hs1]
      rw [blockMusclTrapPhi_forward_K hK2 hα hu hh hdt 0 V p hpK] at h0
      rw [blockMusclTrapPhi_forward_zero hK2 hα hu hh hdt 0 V _ hs1, blockPred_blockSucc] at h1
      rw [blockMusclTrapPhi_forward_one hK2 hα hu hh hdt 0 V _ hs2, blockPred_blockSucc] at h2
      simp only [Pi.zero_apply] at h0 h1 h2
      have hsol := (solve3x3_left (V p) (V (blockSucc p)) (V (blockSucc (blockSucc p)))
        (r p) (r (blockSucc p)) (r (blockSucc (blockSucc p))) h1α hden
        (by rw [← h0]; ring) (by rw [← h1]; ring) (by rw [← h2]; ring)).1
      simp only [blockImplicitResolv_def, cutCellImplicitDet_def, hpK, ↓reduceIte]
      exact hsol
    · by_cases hp0 : p.2.1 = 0
      · have h0 := hV (blockPred p); have h1 := hV p; have h2 := hV (blockSucc p)
        have hpp : (blockPred p).2.1 = K := blockPred_snd_of_zero p hp0
        have hps : (blockSucc p).2.1 = 1 := by rw [blockSucc_snd_of_lt p (by omega), hp0]
        rw [blockMusclTrapPhi_forward_K hK2 hα hu hh hdt 0 V _ hpp, blockSucc_blockPred] at h0
        rw [blockMusclTrapPhi_forward_zero hK2 hα hu hh hdt 0 V p hp0] at h1
        rw [blockMusclTrapPhi_forward_one hK2 hα hu hh hdt 0 V _ hps, blockPred_blockSucc] at h2
        simp only [Pi.zero_apply] at h0 h1 h2
        have hsol := (solve3x3_left (V (blockPred p)) (V p) (V (blockSucc p))
          (r (blockPred p)) (r p) (r (blockSucc p)) h1α hden
          (by rw [← h0]; ring) (by rw [← h1]; ring) (by rw [← h2]; ring)).2.1
        simp only [blockImplicitResolv_def, cutCellImplicitDet_def, hpK, ↓reduceIte]
        simp only [hp0, ↓reduceIte]
        exact hsol
      · by_cases hp1 : p.2.1 = 1
        · have h0 := hV (blockPred (blockPred p)); have h1 := hV (blockPred p); have h2 := hV p
          have hpp : (blockPred p).2.1 = 0 := by rw [blockPred_snd_of_pos p (by omega), hp1]
          have hppp : (blockPred (blockPred p)).2.1 = K := blockPred_snd_of_zero _ hpp
          rw [blockMusclTrapPhi_forward_K hK2 hα hu hh hdt 0 V _ hppp, blockSucc_blockPred] at h0
          rw [blockMusclTrapPhi_forward_zero hK2 hα hu hh hdt 0 V _ hpp, blockSucc_blockPred] at h1
          rw [blockMusclTrapPhi_forward_one hK2 hα hu hh hdt 0 V p hp1] at h2
          simp only [Pi.zero_apply] at h0 h1 h2
          have hsol := (solve3x3_left (V (blockPred (blockPred p))) (V (blockPred p)) (V p)
            (r (blockPred (blockPred p))) (r (blockPred p)) (r p) h1α hden
            (by rw [← h0]; ring) (by rw [← h1]; ring) (by rw [← h2]; ring)).2.2
          simp only [blockImplicitResolv_def, cutCellImplicitDet_def, hpK, ↓reduceIte]
          simp only [hp0, ↓reduceIte]
          simp only [hp1, ↓reduceIte]
          exact hsol
        · have h0 := hV p
          rw [blockMusclTrapPhi_forward_normal hu hh hdt 0 V p hpK hp0 hp1] at h0
          simp only [Pi.zero_apply] at h0
          simp only [blockImplicitResolv_def, hpK, hp0, hp1, ↓reduceIte]; linarith
  · rintro rfl p
    by_cases hpK : p.2.1 = K
    · have hs1 : (blockSucc p).2.1 = 0 := blockSucc_snd_of_eq p hpK
      have hs1K : (blockSucc p).2.1 ≠ K := by omega
      rw [blockMusclTrapPhi_forward_K hK2 hα hu hh hdt 0 _ p hpK]
      simp only [Pi.zero_apply]
      rw [blockImplicitResolv_def, blockImplicitResolv_def, cutCellImplicitDet_def]
      simp only [hpK, hs1K, ↓reduceIte]
      simp only [hs1, ↓reduceIte, blockPred_blockSucc]
      have key := (solve3x3_right (r p) (r (blockSucc p))
        (r (blockSucc (blockSucc p))) h1α hden).1
      conv_rhs => rw [← key]
      ring
    · by_cases hp0 : p.2.1 = 0
      · have hpp : (blockPred p).2.1 = K := blockPred_snd_of_zero p hp0
        have hps : (blockSucc p).2.1 = 1 := by rw [blockSucc_snd_of_lt p (by omega), hp0]
        have hsK : (blockSucc p).2.1 ≠ K := by omega
        have hs0 : (blockSucc p).2.1 ≠ 0 := by omega
        rw [blockMusclTrapPhi_forward_zero hK2 hα hu hh hdt 0 _ p hp0]
        simp only [Pi.zero_apply]
        rw [blockImplicitResolv_def, blockImplicitResolv_def, blockImplicitResolv_def,
          cutCellImplicitDet_def]
        simp only [hpp, hpK, hsK, ↓reduceIte]
        simp only [hp0, hs0, ↓reduceIte]
        simp only [hps, ↓reduceIte, blockSucc_blockPred, blockPred_blockSucc]
        have key := (solve3x3_right (r (blockPred p)) (r p)
          (r (blockSucc p)) h1α hden).2.1
        conv_rhs => rw [← key]
        ring
      · by_cases hp1 : p.2.1 = 1
        · have hpp : (blockPred p).2.1 = 0 := by rw [blockPred_snd_of_pos p (by omega), hp1]
          have hppK : (blockPred p).2.1 ≠ K := by omega
          rw [blockMusclTrapPhi_forward_one hK2 hα hu hh hdt 0 _ p hp1]
          simp only [Pi.zero_apply]
          rw [blockImplicitResolv_def, blockImplicitResolv_def, cutCellImplicitDet_def]
          simp only [hppK, hpK, ↓reduceIte]
          simp only [hpp, hp0, ↓reduceIte]
          simp only [hp1, ↓reduceIte, blockSucc_blockPred]
          have key := (solve3x3_right (r (blockPred (blockPred p))) (r (blockPred p))
            (r p) h1α hden).2.2
          conv_rhs => rw [← key]
          ring
        · rw [blockMusclTrapPhi_forward_normal hu hh hdt 0 _ p hpK hp0 hp1]
          simp only [Pi.zero_apply, blockImplicitResolv_def, hpK, hp0, hp1, ↓reduceIte]; ring

/-- Uniform $L^\infty$ operator bound on `blockImplicitResolv α lam`: for $0 < \alpha \le 1$ and
$0 \le \lambda \le 1$, $\| (I - B)^{-1} r \|_\infty \le 3 \| r \|_\infty$. -/
theorem norm_blockImplicitResolv_le {L K : ℕ} {α lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (r : BlockGrid L K → ℝ) :
    ‖blockImplicitResolv α lam r‖ ≤ 3 * ‖r‖ := by
  have hdet_ge : 1 ≤ cutCellImplicitDet α lam := by
    rw [cutCellImplicitDet_def, one_le_div (by positivity)]
    have h2α : 0 ≤ 2 - α ^ 2 := by nlinarith
    have hmul : 0 ≤ (2 - α ^ 2) * lam ^ 2 := mul_nonneg h2α (sq_nonneg lam)
    linarith
  have hdet_pos : 0 < cutCellImplicitDet α lam := lt_of_lt_of_le zero_lt_one hdet_ge
  set d := 2 * (α + 1); set c := lam * α / d; set q := lam / d
  have hc_nn : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith : 0 < d)]; nlinarith
  have hq_nn : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith : 0 < d)]; nlinarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [Real.norm_eq_abs, blockImplicitResolv_def]
  have hrp : ∀ x, |r x| ≤ ‖r‖ := fun x ↦ norm_le_pi_norm r x
  have hnr : 0 ≤ ‖r‖ := norm_nonneg r
  dsimp only; split_ifs
  · rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have h1 : |(1 - c + q ^ 2) * r p + (-(q * (1 - c))) * r (blockSucc p) +
        q ^ 2 * r (blockSucc (blockSucc p))| ≤ 3 * ‖r‖ :=
      abs_lincomb3_le (hrp p) (hrp _) (hrp _) (by
        rw [abs_of_nonneg (by nlinarith), abs_neg, abs_of_nonneg (by nlinarith),
          abs_of_nonneg (sq_nonneg q)]; nlinarith)
    have heq : (1 - c + q ^ 2) * r p - q * (1 - c) * r (blockSucc p) +
        q ^ 2 * r (blockSucc (blockSucc p)) =
        (1 - c + q ^ 2) * r p + (-(q * (1 - c))) * r (blockSucc p) +
        q ^ 2 * r (blockSucc (blockSucc p)) := by ring
    rw [heq]; nlinarith
  · rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have h1 : |(q * (1 - c)) * r (blockPred p) + (1 - c ^ 2) * r p +
        (-(q * (1 + c))) * r (blockSucc p)| ≤ 3 * ‖r‖ :=
      abs_lincomb3_le (hrp _) (hrp p) (hrp _) (by
        rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_neg,
          abs_of_nonneg (by nlinarith)]; nlinarith)
    have heq : q * (1 - c) * r (blockPred p) + (1 - c ^ 2) * r p -
        q * (1 + c) * r (blockSucc p) =
        (q * (1 - c)) * r (blockPred p) + (1 - c ^ 2) * r p +
        (-(q * (1 + c))) * r (blockSucc p) := by ring
    rw [heq]; nlinarith
  · rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
    have h1 : |q ^ 2 * r (blockPred (blockPred p)) + (q * (1 + c)) * r (blockPred p) +
        (1 + c + q ^ 2) * r p| ≤ 3 * ‖r‖ :=
      abs_lincomb3_le (hrp _) (hrp _) (hrp p) (by
        rw [abs_of_nonneg (sq_nonneg q), abs_of_nonneg (by nlinarith),
          abs_of_nonneg (by nlinarith)]; nlinarith)
    nlinarith
  · linarith [hrp p]

/-- Constructive explicit one-step time advance `S^{n+1}` solving the implicit forward-slope
MUSCL-Trap equation $S^{n+1} = \Phi(S^n, S^{n+1})$ on `BlockGrid L K`. -/
noncomputable def blockMusclTrapStep {L K : ℕ} (u dt lam α h : ℝ)
    (Sn : BlockGrid L K → ℝ) : BlockGrid L K → ℝ :=
  blockImplicitResolv α lam (blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn 0)

theorem blockMusclTrapStep_def {L K : ℕ} (u dt lam α h : ℝ) (Sn : BlockGrid L K → ℝ) :
    blockMusclTrapStep u dt lam α h Sn =
      blockImplicitResolv α lam
        (blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn 0) := by rfl

/-- Unique solvability of the implicit forward-slope MUSCL-Trap update on `BlockGrid L K`
($K \ge 2$, $0 < \alpha \le 1$, $\Delta t = \lambda h / u$). -/
theorem eq_blockMusclTrapPhi_iff_eq_blockMusclTrapStep {L K : ℕ} (hK2 : 2 ≤ K)
    {u dt lam α h : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : h ≠ 0)
    (hdt : dt = lam * h / u) (Sn Snp1 : BlockGrid L K → ℝ) :
    Snp1 = blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn Snp1 ↔
      Snp1 = blockMusclTrapStep u dt lam α h Sn := by
  rw [blockMusclTrapStep_def,
    ← sub_phi_zero_eq_iff_eq_blockImplicitResolv hK2 hα hα1 hu hh hdt]
  have hlin := blockMusclTrapPhi_add u dt lam α h (blockForwardSlope_add α h) Sn 0 0 Snp1
  simp only [add_zero, zero_add] at hlin
  constructor
  · intro heq p; have hp := congr_fun heq p; have hlp := congr_fun hlin p
    simp only [Pi.add_apply] at hlp; linarith
  · intro hsub; ext p; have hp := hsub p; have hlp := congr_fun hlin p
    simp only [Pi.add_apply] at hlp; linarith

/-- The constructive update `blockMusclTrapStep` satisfies the implicit MUSCL-Trap equation. -/
theorem blockMusclTrapStep_eq_phi {L K : ℕ} (hK2 : 2 ≤ K) {u dt lam α h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    (Sn : BlockGrid L K → ℝ) :
    blockMusclTrapStep u dt lam α h Sn =
      blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Sn
        (blockMusclTrapStep u dt lam α h Sn) :=
  (eq_blockMusclTrapPhi_iff_eq_blockMusclTrapStep hK2 hα hα1 hu hh hdt Sn _).2 rfl

/-- Additivity of `blockImplicitResolv` in its right-hand side. -/
theorem blockImplicitResolv_add {L K : ℕ} (α lam : ℝ) (r₁ r₂ : BlockGrid L K → ℝ) :
    blockImplicitResolv α lam (r₁ + r₂) =
      blockImplicitResolv α lam r₁ + blockImplicitResolv α lam r₂ := by
  ext p; rw [Pi.add_apply, blockImplicitResolv_def, blockImplicitResolv_def,
    blockImplicitResolv_def]
  dsimp only; split_ifs <;> simp only [Pi.add_apply] <;> ring

/-- Exact decomposition of a perturbed implicit equation $E^{n+1} = \Phi(E^n, E^{n+1}) + L^n$:
the homogeneous operator part equals `blockMusclTrapStep E^n + (blockImplicitResolv L^n - L^n)`. -/
theorem blockMusclTrapPhi_eq_step_add_resolv_sub {L K : ℕ} (hK2 : 2 ≤ K) {u dt lam α h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u)
    {Eprev Ecurr err : BlockGrid L K → ℝ}
    (heq : Ecurr = blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Eprev Ecurr + err) :
    blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Eprev Ecurr =
      blockMusclTrapStep u dt lam α h Eprev + (blockImplicitResolv α lam err - err) := by
  have hsub : ∀ p, Ecurr p - blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) 0 Ecurr p =
      (blockMusclTrapPhi u dt lam α h (blockForwardSlope α h) Eprev 0 + err) p := fun p ↦ by
    have hlin := blockMusclTrapPhi_add u dt lam α h (blockForwardSlope_add α h) Eprev 0 0 Ecurr
    simp only [add_zero, zero_add] at hlin
    have hp := congr_fun heq p; have hlp := congr_fun hlin p
    simp only [Pi.add_apply] at hp hlp ⊢; linarith
  have hE : Ecurr = blockMusclTrapStep u dt lam α h Eprev + blockImplicitResolv α lam err := by
    have hsol := (sub_phi_zero_eq_iff_eq_blockImplicitResolv hK2 hα hα1 hu hh hdt _ Ecurr).1 hsub
    rw [hsol, blockImplicitResolv_add, ← blockMusclTrapStep_def]
  ext p
  have hp := congr_fun heq p
  have hEp := congr_fun hE p
  simp only [Pi.add_apply, Pi.sub_apply] at hp hEp ⊢
  linarith

/-- Exact discrete periodic mass conservation of the constructive step `blockMusclTrapStep`. -/
theorem sum_blockMusclTrapStep_conservation {L K : ℕ} (hK2 : 2 ≤ K) {u dt lam α h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : 0 < h) (hdt : dt = lam * h / u)
    (Sn : BlockGrid L K → ℝ) :
    (∑ p : BlockGrid L K, blockCellWidth α h p * blockMusclTrapStep u dt lam α h Sn p) =
      ∑ p : BlockGrid L K, blockCellWidth α h p * Sn p := by
  have hstep := blockMusclTrapStep_eq_phi hK2 hα hα1 hu (ne_of_gt hh) hdt Sn
  conv_lhs => arg 2; ext p; rw [congr_fun hstep p]
  exact sum_blockMusclTrapPhi_conservation hα hh u dt lam (blockForwardSlope α h) Sn _

/-- Constant-state preservation of the constructive step `blockMusclTrapStep`. -/
theorem blockMusclTrapStep_const {L K : ℕ} (hK2 : 2 ≤ K) {u dt lam α h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hu : u ≠ 0) (hh : h ≠ 0) (hdt : dt = lam * h / u) (c : ℝ) :
    blockMusclTrapStep u dt lam α h (fun _ : BlockGrid L K ↦ c) = fun _ ↦ c := by
  symm
  rw [← eq_blockMusclTrapPhi_iff_eq_blockMusclTrapStep hK2 hα hα1 hu hh hdt]
  ext p; rw [blockMusclTrapPhi_def]
  have hF : ∀ q : BlockGrid L K,
      blockMusclTrapFlux u lam α h (blockForwardSlope α h) (fun _ ↦ c) (fun _ ↦ c) q = u * c :=
    fun q ↦ by
      rw [blockMusclTrapFlux_def]; split_ifs
      · rw [blockTrapFlux_def, blockForwardSlope_def]; ring
      · rw [blockMusclFlux_def, blockForwardSlope_def]; ring
  rw [hF p, hF (blockPred p)]; ring

end Papers.arxiv_2310_16101
