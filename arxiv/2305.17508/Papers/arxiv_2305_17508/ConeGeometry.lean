module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.Defs
public import PaperLib.Geometry.Complex.Norden.HolomorphicCurvature
public import PaperLib.Geometry.Complex.Norden.KahlerCurvature
public import PaperLib.Geometry.Contact.KahlerCone
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import PaperLib.Geometry.RobertsonWalker.Spacetime

import all PaperLib.Geometry.Complex.Norden.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Cone Geometry over 2-Dimensional Almost Complex Norden Manifolds

Formalization of the Section 6 warped-cone construction from Mancho Manev,
*Pairs of associated Yamabe almost solitons with vertical potential on almost contact complex
Riemannian manifolds* (`arXiv:2305.17508v1`):
- 2-dimensional almost complex Norden manifolds (`Manifold.NordenStructure` with
  `Module.finrank ℝ EF = 2`), neutral signature `(1, 1)`, adapted Norden basis, associated metric
  `g̃'`, `HasConstSectionalCurvature`, and the 2D Kähler–Norden flatness rigidity theorem (`R' = 0`,
  `R̃' = 0`);
- the 3-dimensional warped cone `coneBMetric S2` on `PosReal × N` (`\eqref{C-str}`,
  `\eqref{fbasis}`), Levi-Civita connections (`\eqref{nxi-Ex}`, `\eqref{tnxi-Ex}`), fundamental
  tensor `F`, `θ^*(ξ) = 2 / t` (`\eqref{t*t}`), adapted basis derivatives `∇_{e₁} e₃ = (1/t) e₁`,
  `∇_{e₂} e₃ = (1/t) e₂`, `∇_{e₃} e₃ = 0`, GMG classification `𝓕₁ ⊕ 𝓕₅`, `𝓕₅ ↔ ∇' J = 0`,
  `𝓕₅⁰` under Kähler–Norden (`IsW0`), and flatness of `N` when the cone lies in `𝓕₅`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 6: L801–869
  (`\eqref{C-str}`, `\eqref{fbasis}`, `\eqref{t*t}`, `\eqref{nxi-Ex}`) and L903–915
  (`\eqref{tnxi-Ex}`). See `Papers/arxiv_2305_17508/README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_17508

/-! ### 1. 2-Dimensional Almost Complex Norden Manifolds and Kähler–Norden Rigidity -/

section NordenDimTwo

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] [IsManifold JF ∞ N]

/-- Every 2-dimensional almost complex Norden metric has neutral signature `(1, 1)`. -/
theorem signature_metric_of_dim_two (S2 : Manifold.NordenStructure JF N)
    (hdim : Module.finrank ℝ EF = 2) (p : N) : S2.metric.signature p = (1, 1) := by
  rw [S2.signature_metric p, S2.halfDim_def, hdim]

omit [FiniteDimensional ℝ EF] in
private lemma linearIndependent_pair_J (S2 : Manifold.NordenStructure JF N) (p : N)
    {v : TangentSpace JF p} (hv : v ≠ 0) :
    LinearIndependent ℝ (![v, S2.J p v] : Fin 2 → TangentSpace JF p) := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hf
  have hJ : f 0 • S2.J p v - f 1 • v = 0 := by
    have h := congrArg (S2.J p) hf
    rw [map_add, map_smul, map_smul, map_zero, S2.J_apply_J, smul_neg, ← sub_eq_add_neg] at h
    exact h
  have hsq : (f 0 ^ 2 + f 1 ^ 2) • v = 0 := by
    calc (f 0 ^ 2 + f 1 ^ 2) • v
        = f 0 • (f 0 • v + f 1 • S2.J p v) - f 1 • (f 0 • S2.J p v - f 1 • v) := by module
      _ = 0 := by rw [hf, hJ, smul_zero, smul_zero, sub_self]
  have h01 : f 0 ^ 2 + f 1 ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hv
  intro i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith

private lemma decomp_nordenBasis (S2 : Manifold.NordenStructure JF N)
    (hdim : Module.finrank ℝ EF = 2) (p : N) {e₁ e₂ : TangentSpace JF p}
    (h11 : S2.metric p e₁ e₁ = 1) (h22 : S2.metric p e₂ e₂ = -1)
    (h12 : S2.metric p e₁ e₂ = 0) (u : TangentSpace JF p) :
    u = S2.metric p u e₁ • e₁ - S2.metric p u e₂ • e₂ := by
  let _ : FiniteDimensional ℝ (TangentSpace JF p) := ‹FiniteDimensional ℝ EF›
  have h21 : S2.metric p e₂ e₁ = 0 := by rw [S2.metric.apply_comm, h12]
  have hli : LinearIndependent ℝ (![e₁, e₂] : Fin 2 → TangentSpace JF p) := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hf
    have hc : ∀ w, f 0 * S2.metric p e₁ w + f 1 * S2.metric p e₂ w = 0 := fun w ↦ by
      have := congrArg (fun z ↦ S2.metric p z w) hf
      simpa only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply]
    intro i; fin_cases i
    · have := hc e₁; rw [h11, h21] at this; dsimp only [Fin.zero_eta]; linarith
    · have := hc e₂; rw [h12, h22] at this; dsimp only [Fin.mk_one]; linarith
  let b := basisOfLinearIndependentOfCardEqFinrank hli ((Fintype.card_fin 2).trans hdim.symm)
  have hu : u = b.repr u 0 • e₁ + b.repr u 1 • e₂ := by
    have h := (b.sum_repr u).symm
    simpa only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h
  have hm : ∀ w, S2.metric p u w = b.repr u 0 * S2.metric p e₁ w + b.repr u 1 * S2.metric p e₂ w :=
    fun w ↦ by conv_lhs => rw [hu]; simp [add_apply, smul_apply]
  rw [hm e₁, hm e₂, h11, h22, h12, h21]; nth_rw 1 [hu]; module

/-- Existence of an adapted Norden orthonormal basis `{e₁, e₂}` at every point `p : N` of a
2-dimensional Norden manifold: `J e₁ = e₂`, `J e₂ = -e₁`, `g'(e₁, e₁) = 1`, `g'(e₂, e₂) = -1`,
`g'(e₁, e₂) = 0`. -/
theorem exists_nordenBasis_of_dim_two (S2 : Manifold.NordenStructure JF N)
    (hdim : Module.finrank ℝ EF = 2) (p : N) :
    ∃ (e₁ e₂ : TangentSpace JF p),
      S2.J p e₁ = e₂ ∧ S2.J p e₂ = -e₁ ∧
        S2.metric p e₁ e₁ = 1 ∧ S2.metric p e₂ e₂ = -1 ∧ S2.metric p e₁ e₂ = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace JF p) := ‹FiniteDimensional ℝ EF›
  have : Nontrivial (TangentSpace JF p) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 0 < Module.finrank ℝ EF; rw [hdim]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace JF p)
  set a := S2.metric p v v; set b := S2.metric p v (S2.J p v)
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; have ha : a = 0 := (by nlinarith); have hb : b = 0 := (by nlinarith)
    let B := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pair_J S2 p hv)
      ((Fintype.card_fin 2).trans hdim.symm)
    refine hv ((S2.metric.nondegenerate p).1 v fun z ↦ ?_)
    have hz := (B.sum_repr z).symm
    simp only [Fin.sum_univ_two, B, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    change S2.metric p v z = 0
    rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; change _ * a + _ * b = 0
    rw [ha, hb]; ring
  set r := Real.sqrt (a ^ 2 + b ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr hab
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  set x := a / r; set y := b / r
  have hxy : x ^ 2 + y ^ 2 = 1 := by dsimp only [x, y]; field_simp [hr.ne']; linarith
  have hx1 : 0 ≤ (1 + x) / 2 := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : 0 ≤ (1 - x) / 2 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  set c := Real.sqrt ((1 + x) / 2); set d := Real.sqrt ((1 - x) / 2)
  set sg : ℝ := if 0 ≤ y then 1 else -1; set s := sg * d
  have hcs_sub : c ^ 2 - s ^ 2 = x := by
    have hsg2 : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
    linarith [Real.sq_sqrt hx1, show s ^ 2 = (1 - x) / 2 by
      rw [mul_pow, hsg2, one_mul, Real.sq_sqrt hx2]]
  have h2cs : 2 * c * s = y := by
    have hcd : 2 * c * d = |y| := by
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
      rw [← h4, mul_assoc, ← Real.sqrt_mul hx1, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show 4 * (((1 + x) / 2) * ((1 - x) / 2)) = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rw [show 2 * c * s = sg * (2 * c * d) by dsimp only [s]; ring, hcd]
    dsimp only [sg]; split_ifs with hy <;>
      [rw [one_mul, abs_of_nonneg hy]; (rw [abs_of_neg (not_le.mp hy)]; ring)]
  let w : TangentSpace JF p := c • v + s • S2.J p v
  have hJw : S2.J p w = -s • v + c • S2.J p v := by
    simp only [w, map_add, map_smul, S2.J_apply_J]; module
  have h1 : S2.metric p (S2.J p v) v = b := by rw [S2.metric.apply_comm]
  have h2 : S2.metric p (S2.J p v) (S2.J p v) = -a := S2.metric_J_J p v v
  have hww : S2.metric p w w = r := by
    rw [show S2.metric p w w = (c ^ 2 - s ^ 2) * a + (2 * c * s) * b by
      simp only [w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2]
      dsimp only [a, b]; ring, hcs_sub, h2cs]
    dsimp only [x, y]; field_simp [hr.ne']; exact hr_sq.symm
  have hwJw : S2.metric p w (S2.J p w) = 0 := by
    rw [show S2.metric p w (S2.J p w) = (c ^ 2 - s ^ 2) * b - (2 * c * s) * a by
      simp only [w, hJw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2]
      dsimp only [a, b]; ring, hcs_sub, h2cs]; dsimp only [x, y]; ring
  let α : ℝ := (Real.sqrt r)⁻¹
  have hα2 : α ^ 2 * r = 1 := by rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  refine ⟨α • w, S2.J p (α • w), rfl, S2.J_apply_J p (α • w),
    by simp only [map_smul, smul_apply, smul_eq_mul, hww]; linarith [hα2],
    by rw [S2.metric_J_J]; simp only [map_smul, smul_apply, smul_eq_mul, hww]; linarith [hα2],
    by rw [map_smul]; simp [smul_apply, hwJw]⟩

/-- Constant sectional curvature `k'` on `(N, J, g')`: every non-degenerate 2-plane has
indefinite sectional curvature `k'`. -/
def HasConstSectionalCurvature [T2Space N] (S2 : Manifold.NordenStructure JF N) (k' : ℝ) :
    Prop :=
  ∀ (p : N) (u v : TangentSpace JF p), S2.metric.IsNonDegeneratePlane p u v →
    S2.sectionalCurv p u v = k'

theorem hasConstSectionalCurvature_def [T2Space N] (S2 : Manifold.NordenStructure JF N)
    (k' : ℝ) :
    HasConstSectionalCurvature S2 k' ↔
      ∀ (p : N) (u v : TangentSpace JF p), S2.metric.IsNonDegeneratePlane p u v →
        S2.sectionalCurv p u v = k' := Iff.rfl

@[simp] theorem hasConstSectionalCurvature_iff [T2Space N] (S2 : Manifold.NordenStructure JF N)
    (k' : ℝ) :
    HasConstSectionalCurvature S2 k' ↔
      ∀ (p : N) (u v : TangentSpace JF p), S2.metric.IsNonDegeneratePlane p u v →
        S2.sectionalCurv p u v = k' := Iff.rfl

/-- Constant sectional curvature `k'` on a 2D Norden manifold is equivalent to
`R'(u, v) w = k' (g'(v, w) u - g'(u, w) v)`. -/
theorem hasConstSectionalCurvature_iff_curvatureTensor [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2) (k' : ℝ) :
    HasConstSectionalCurvature S2 k' ↔
      ∀ (p : N) (u v w : TangentSpace JF p),
        S2.cov.curvatureTensor p u v w =
          k' • (S2.metric p v w • u - S2.metric p u w • v) := by
  refine ⟨fun hK p u v w ↦ ?_, fun hR p u v hnd ↦ ?_⟩
  · obtain ⟨e₁, e₂, _, _, h11, h22, h12⟩ := exists_nordenBasis_of_dim_two S2 hdim p
    have h21 : S2.metric p e₂ e₁ = 0 := by rw [S2.metric.apply_comm, h12]
    have hdisc : S2.metric.planeDisc p e₁ e₂ = -1 := by
      rw [ContMDiffNondegenerateMetric.planeDisc_def, h11, h22, h12]; ring
    have hsec := hK p e₁ e₂ (by
      rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, hdisc]; norm_num)
    rw [S2.sectionalCurv_def, ContMDiffNondegenerateMetric.sectionalCurvature_def, hdisc] at hsec
    set R := S2.cov.curvatureTensor p
    have hsk : ∀ a b, S2.metric p (R e₁ e₂ a) b = -S2.metric p (R e₁ e₂ b) a := fun a b ↦ by
      have h := S2.isLeviCivitaConnection.apply_curvatureTensor_eq_neg p e₁ e₂ a b
      rw [S2.metric.apply_comm p a] at h; exact h
    have hR1221 : S2.metric p (R e₁ e₂ e₂) e₁ = -k' := by linarith
    have hR1211 : S2.metric p (R e₁ e₂ e₁) e₁ = 0 := by linarith [hsk e₁ e₁]
    have hR1222 : S2.metric p (R e₁ e₂ e₂) e₂ = 0 := by linarith [hsk e₂ e₂]
    have hR1212 : S2.metric p (R e₁ e₂ e₁) e₂ = k' := by linarith [hsk e₁ e₂]
    have hg_exp : ∀ a b, S2.metric p a b =
        S2.metric p a e₁ * S2.metric p b e₁ - S2.metric p a e₂ * S2.metric p b e₂ := fun a b ↦ by
      conv_lhs =>
        rw [decomp_nordenBasis S2 hdim p h11 h22 h12 a, decomp_nordenBasis S2 hdim p h11 h22 h12 b]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h11, h22, h12, h21]; ring
    have hR_pair : R u v =
        (S2.metric p u e₂ * S2.metric p v e₁ - S2.metric p u e₁ * S2.metric p v e₂) • R e₁ e₂ := by
      conv_lhs =>
        rw [decomp_nordenBasis S2 hdim p h11 h22 h12 u, decomp_nordenBasis S2 hdim p h11 h22 h12 v]
      simp only [R, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        CovariantDerivative.curvatureTensor_self,
        CovariantDerivative.curvatureTensor_antisymm _ p e₂ e₁, smul_zero, sub_zero, zero_sub,
        smul_neg]; module
    have hR_wz : ∀ z, S2.metric p (R e₁ e₂ w) z =
        (S2.metric p w e₂ * S2.metric p z e₁ - S2.metric p w e₁ * S2.metric p z e₂) * k' :=
          fun z ↦ by
      conv_lhs =>
        rw [decomp_nordenBasis S2 hdim p h11 h22 h12 w, decomp_nordenBasis S2 hdim p h11 h22 h12 z]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hR1211, hR1222, hR1212,
        hR1221]; ring
    refine sub_eq_zero.mp ((S2.metric.nondegenerate p).1 _ fun z ↦ ?_)
    change S2.metric p (R u v w - k' • (S2.metric p v w • u - S2.metric p u w • v)) z = 0
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hR_pair, LinearMap.smul_apply,
      hR_wz z, hg_exp v w, hg_exp u z, hg_exp u w, hg_exp v z]; ring
  · rw [S2.sectionalCurv_def]
    exact S2.metric.sectionalCurvature_eq_of_curvatureTensor S2.cov p k' (hR p) hnd

/-- **2D Kähler–Norden Rigidity Theorem**: every 2D Kähler–Norden (`𝒲₀`) manifold is flat
(`R' = 0`). -/
theorem curvatureTensor_eq_zero_of_isW0_of_dim_two [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) (p : N) :
    S2.cov.curvatureTensor p = 0 := by
  ext u v w; simp only [LinearMap.zero_apply]
  obtain ⟨e₁, e₂, hJe₁, _, h11, h22, h12⟩ := exists_nordenBasis_of_dim_two S2 hdim p
  let R := S2.cov.curvatureTensor p u v
  have hlc := S2.isLeviCivitaConnection
  have h1 : S2.metric p (R e₁) e₁ = 0 := by
    linarith [hlc.apply_curvatureTensor_eq_neg p u v e₁ e₁, S2.metric.apply_comm p e₁ (R e₁)]
  have h2 : S2.metric p (R e₁) e₂ = 0 := by
    have hJ : R e₂ = S2.J p (R e₁) := by
      rw [← hJe₁]; exact hK.curvatureTensor_apply_J p u v e₁
    linarith [hlc.apply_curvatureTensor_eq_neg p u v e₁ e₂,
      show S2.metric p e₁ (R e₂) = S2.metric p (R e₁) e₂ by
        rw [hJ, ← S2.metric_J_apply, hJe₁, S2.metric.apply_comm]]
  have hRe₁ : R e₁ = 0 := by
    rw [decomp_nordenBasis S2 hdim p h11 h22 h12 (R e₁), h1, h2, zero_smul, zero_smul, sub_self]
  have hRe₂ : R e₂ = 0 := by
    rw [← hJe₁, hK.curvatureTensor_apply_J p u v e₁, hRe₁, map_zero]
  rw [decomp_nordenBasis S2 hdim p h11 h22 h12 w, map_sub, map_smul, map_smul, hRe₁, hRe₂,
    smul_zero, smul_zero, sub_self]

/-- Every 2-dimensional Kähler–Norden (`𝒲₀`) manifold has constant sectional curvature `0`. -/
theorem hasConstSectionalCurvature_zero_of_isW0_of_dim_two [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) : HasConstSectionalCurvature S2 0 :=
  (hasConstSectionalCurvature_iff_curvatureTensor S2 hdim 0).mpr fun p u v w ↦ by
    rw [curvatureTensor_eq_zero_of_isW0_of_dim_two S2 hdim hK p]; simp

/-- A nonempty 2D Kähler–Norden (`𝒲₀`) manifold of constant sectional curvature `k'` has
`k' = 0`. -/
theorem eq_zero_of_hasConstSectionalCurvature_of_isW0_of_dim_two [T2Space N] [Nonempty N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) {k' : ℝ} (hsec : HasConstSectionalCurvature S2 k') : k' = 0 := by
  obtain ⟨p⟩ := ‹Nonempty N›
  obtain ⟨e₁, e₂, _, _, h11, h22, h12⟩ := exists_nordenBasis_of_dim_two S2 hdim p
  have hnd : S2.metric.IsNonDegeneratePlane p e₁ e₂ := by
    rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
      ContMDiffNondegenerateMetric.planeDisc_def, h11, h22, h12]; norm_num
  exact (hsec p e₁ e₂ hnd).symm.trans
    (hasConstSectionalCurvature_zero_of_isW0_of_dim_two S2 hdim hK p e₁ e₂ hnd)

private lemma associatedMetric_leviCivitaConnection (S2 : Manifold.NordenStructure JF N)
    (hK : S2.IsW0) {Y : Π y : N, TangentSpace JF y} {p : N} (hY : MDiffAt (T% Y) p)
    (u : TangentSpace JF p) :
    S2.associatedMetric.leviCivitaConnection Y p u = S2.cov Y p u := by
  rw [Manifold.NordenStructure.isW0_iff_covDerivJ_eq_zero] at hK
  have hlc : S2.associatedMetric.IsLeviCivitaConnection S2.cov := by
    refine ⟨?_, S2.isLeviCivitaConnection.torsion⟩
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro q A B hA hB v
    have hfun : (fun y ↦ S2.associatedMetric y (A y) (B y)) =
        fun y ↦ S2.metric y (A y) (S2.toAlmostComplex y (B y)) :=
      funext fun y ↦ (S2.associatedMetric_apply y (A y) (B y)).trans (by rw [S2.J_apply])
    have hcomm : S2.cov (fun y ↦ S2.toAlmostComplex y (B y)) q v =
        S2.toAlmostComplex q (S2.cov B q v) := by
      have h0 := sub_eq_zero.mp ((S2.covDerivJ_apply hB v).symm.trans (hK q v (B q)))
      simpa only [S2.J_apply] using h0
    rw [hfun, S2.isMetricCompatible.mvfderiv_eq hA
      (S2.toAlmostComplex.mdifferentiableAt_apply hB) v, hcomm,
      S2.associatedMetric_apply, S2.associatedMetric_apply, S2.J_apply, S2.J_apply]
  exact S2.associatedMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hY u

/-- On a 2D Kähler–Norden (`𝒲₀`) manifold, the associated metric `g̃'` is also flat (`R̃' = 0`). -/
theorem associatedMetric_curvatureTensor_eq_zero_of_isW0_of_dim_two [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) (p : N) :
    S2.associatedMetric.leviCivitaConnection.curvatureTensor p = 0 := by
  rw [S2.associatedMetric.leviCivitaConnection.curvatureTensor_congr
    (cov' := S2.cov) (fun σ hσ y ↦ by
      ext v
      exact associatedMetric_leviCivitaConnection S2 hK ((hσ y).mdifferentiableAt (by simp)) v) p]
  exact curvatureTensor_eq_zero_of_isW0_of_dim_two S2 hdim hK p

omit [FiniteDimensional ℝ EF] in
@[simp] theorem toAssociatedStructure_norden_metric (S2 : Manifold.NordenStructure JF N) :
    S2.toAssociatedStructure.metric = S2.associatedMetric := by rfl

omit [FiniteDimensional ℝ EF] in
@[simp] theorem toAssociatedStructure_norden_J (S2 : Manifold.NordenStructure JF N) (x : N) :
    S2.toAssociatedStructure.J x = S2.J x := by rfl

theorem toAssociatedStructure_norden_cov (S2 : Manifold.NordenStructure JF N) :
    S2.toAssociatedStructure.cov = S2.associatedMetric.leviCivitaConnection := by
  rw [S2.toAssociatedStructure.cov_def, toAssociatedStructure_norden_metric]

/-- On a 2D Kähler–Norden (`𝒲₀`) manifold, the associated Norden structure `(J, g̃')` has
constant sectional curvature `0`. -/
theorem toAssociatedStructure_hasConstSectionalCurvature_zero_of_isW0_of_dim_two [T2Space N]
    (S2 : Manifold.NordenStructure JF N) (hdim : Module.finrank ℝ EF = 2)
    (hK : S2.IsW0) : HasConstSectionalCurvature S2.toAssociatedStructure 0 :=
  (hasConstSectionalCurvature_iff_curvatureTensor S2.toAssociatedStructure hdim 0).mpr
    fun p u v w ↦ by
      rw [S2.toAssociatedStructure.cov.curvatureTensor_congr
        (cov' := S2.associatedMetric.leviCivitaConnection)
        (fun _ _ _ ↦ by rw [toAssociatedStructure_norden_cov]) p,
        associatedMetric_curvatureTensor_eq_zero_of_isW0_of_dim_two S2 hdim hK p]
      simp

end NordenDimTwo

/-! ### 2. Warped Cone `PosReal ×_t N`, `coneBMetric S2`, Connection & GMG Classification -/

@[simp] theorem mem_PosReal {t : ℝ} : t ∈ posRealOpens ↔ 0 < t := Iff.rfl

/-- The positive line-element metric `+dt²` on `PosReal`. -/
def posTimeMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := PosReal) :=
  negNondegenerateMetric (negTimeMetric posRealOpens)
@[simp] theorem posTimeMetric_apply (t : PosReal) (u w : TangentSpace 𝓘(ℝ, ℝ) t) :
    posTimeMetric t u w =
      NormedSpace.fromTangentSpace t.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u) *
        NormedSpace.fromTangentSpace t.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t w) := by
  rw [posTimeMetric, negNondegenerateMetric_apply, negTimeMetric_apply, neg_neg]

private lemma isLeviCivitaConnection_negNondegenerateMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hlc : g.IsLeviCivitaConnection cov) :
    (negNondegenerateMetric g).IsLeviCivitaConnection cov := by
  refine ⟨?_, hlc.torsion⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ v
  have hfun : (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) = -(fun y ↦ g y (Y y) (Z y)) :=
    funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
  rw [hfun, mvfderiv_neg, neg_apply, hlc.isMetricCompatible.mvfderiv_eq hY hZ v,
    negNondegenerateMetric_apply, negNondegenerateMetric_apply]; ring

@[simp] theorem posTimeMetric_leviCivitaConnection_openRealUnitField (t : PosReal)
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    posTimeMetric.leviCivitaConnection (openRealUnitField posRealOpens) t u = 0 := by
  rw [posTimeMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivitaConnection_negNondegenerateMetric _
      (negTimeMetric posRealOpens).isLeviCivitaConnection_leviCivitaConnection)
    ((contMDiff_openRealUnitField posRealOpens t).mdifferentiableAt (by simp)) u,
    leviCivitaConnection_negTimeMetric_openRealUnitField]

/-- The radial cone coordinate `t : PosReal × N → ℝ` extracting `coneWarp p.1 = p.1.1 > 0`. -/
@[expose] def coneCoord {N : Type*} (p : PosReal × N) : ℝ := coneWarp p.1
@[simp] theorem coneCoord_def {N : Type*} (p : PosReal × N) : coneCoord p = p.1.1 := rfl
theorem coneCoord_pos {N : Type*} (p : PosReal × N) : 0 < coneCoord p := coneWarp_pos p.1
theorem coneCoord_ne_zero {N : Type*} (p : PosReal × N) : coneCoord p ≠ 0 :=
  coneWarp_ne_zero p.1

theorem contMDiff_coneCoord
    {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (coneCoord (N := N)) :=
  contMDiff_subtype_val.comp contMDiff_fst

private lemma contMDiff_zeroPosReal :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞ (T% (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t)) :=
  contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))

private lemma hbm_diag {f : Fin 3 → Fin 3 → ℝ}
    (h : ∀ i j, f i j = if i = j then (![1, -1, 1] : Fin 3 → ℝ) i else 0) :
    f 0 0 = 1 ∧ f 1 1 = -1 ∧ f 0 1 = 0 ∧ f 1 0 = 0 ∧ f 0 2 = 0 ∧ f 1 2 = 0 := by simp [h]

private lemma isManifold_minSmoothness_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)

section WarpedCone

variable
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HF N] [IsManifold JF ∞ N]

/-- The general warped cone metric `dt² + t² g₂` on `PosReal × N`. -/
def warpedConeMetric (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N)) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod JF) (M := PosReal × N) :=
  warpedNondegenerateMetric posTimeMetric coneWarp contMDiff_coneWarp coneWarp_ne_zero g₂
omit [FiniteDimensional ℝ EF] in
@[simp] theorem warpedConeMetric_apply (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    warpedConeMetric g₂ p u v =
      NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1.1 ^ 2 * g₂ p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [warpedConeMetric, warpedNondegenerateMetric_apply, posTimeMetric_apply]; rfl

private lemma mvfderiv_coneWarp (t : PosReal) (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    mvfderiv 𝓘(ℝ, ℝ) coneWarp t u =
      NormedSpace.fromTangentSpace t.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u) := by
  rw [mvfderiv_openReal_eq_mul_timeDeriv, show timeDeriv posRealOpens coneWarp t = 1 by
    change timeDeriv posRealOpens Subtype.val t = 1
    simpa [deriv_id''] using
      timeDeriv_comp_subtypeVal posRealOpens (h := _root_.id) differentiableAt_id,
    mul_one]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
private lemma mvfderiv_fst_comp_posReal {h : ℝ → ℝ} {p : PosReal × N}
    (hh : DifferentiableAt ℝ h p.1.1) (z : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : PosReal × N ↦ h q.1.1) p z =
      deriv h p.1.1 * NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p z).1) := by
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod JF) ((h ∘ Subtype.val) ∘ Prod.fst) p z =
      mvfderiv 𝓘(ℝ, ℝ) (h ∘ Subtype.val) p.1 (tangentSpaceProdEquiv p z).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, tangentSpaceProdEquiv_apply]
  change mvfderiv (𝓘(ℝ, ℝ).prod JF) ((h ∘ Subtype.val) ∘ Prod.fst) p z = _
  rw [hfst, mvfderiv_openReal_eq_mul_timeDeriv, timeDeriv_comp_subtypeVal posRealOpens hh, mul_comm]

/-- Levi-Civita derivative of `∂_t` on `PosReal ×_t N`: `∇_u ∂_t = (0, (1 / t) • u₂)`. -/
theorem warpedCone_cov_unitTimeField (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((warpedConeMetric g₂).leviCivitaConnection (grwUnitTimeField (JF := JF) posRealOpens N) p
          u) =
      (0, (1 / p.1.1) • (tangentSpaceProdEquiv p u).2) := by
  have hhoriz := leviCivitaConnection_warpedNondegenerateMetric_horizontal posTimeMetric
    contMDiff_coneWarp coneWarp_ne_zero g₂
    ((contMDiff_openRealUnitField posRealOpens p.1).mdifferentiableAt (by simp)) u
  rw [warpedConeMetric, grwUnitTimeField_def]
  change tangentSpaceProdEquiv p
      ((warpedNondegenerateMetric posTimeMetric coneWarp contMDiff_coneWarp
        coneWarp_ne_zero g₂).leviCivitaConnection
        (prodVectorField (openRealUnitField posRealOpens) 0) p u) = _
  rw [hhoriz, posTimeMetric_leviCivitaConnection_openRealUnitField, mvfderiv_coneWarp,
    fromTangentSpace_openRealUnitField]; rfl

/-- Levi-Civita derivative of a fiber vector field `(0, Y₂)` on `PosReal ×_t N`:
`∇_{(u₁ ∂_t, u₂)} (0, Y₂) = (-(t g₂(u₂, Y₂)) ∂_t, (u₁ / t) Y₂ + ∇²_{u₂} Y₂)`. -/
theorem warpedCone_cov_fiberLift (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    {Y₂ : Π y : N, TangentSpace JF y} {p : PosReal × N} (hY₂ : MDiffAt (T% Y₂) p.2)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((warpedConeMetric g₂).leviCivitaConnection (prodVectorField 0 Y₂) p u) =
      (-(p.1.1 * g₂ p.2 (tangentSpaceProdEquiv p u).2 (Y₂ p.2)) •
          openRealUnitField posRealOpens p.1,
        (NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) / p.1.1) •
            Y₂ p.2 + g₂.leviCivitaConnection Y₂ p.2 (tangentSpaceProdEquiv p u).2) := by
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  set u₁ := NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e u).1)
  have h0₁ := (contMDiff_zeroPosReal p.1).mdifferentiableAt (by simp)
  have hext : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p,
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent (T% (extend ℝ (e v).1)) p.1 ∧
      MDiffAt (T% (extend EF (e v).2)) p.2 ∧
      prodVectorField (extend ℝ (e v).1) (extend EF (e v).2) p = v := fun v ↦
    ⟨mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (e v).1, mdifferentiableAt_extend JF EF (e v).2,
      e.injective (by rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self,
        extend_apply_self])⟩
  obtain ⟨hX₁, hX₂, hXp⟩ := hext u
  apply e.symm.injective
  apply (warpedConeMetric g₂).injective_apply_mdifferentiableAt_vectorField p; ext Z hZ
  obtain ⟨hZ₁, hZ₂, hZp⟩ := hext (Z p)
  have hkoszul := (warpedConeMetric g₂).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField h0₁ hY₂)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  have hkos₁ : posTimeMetric.koszul (extend ℝ (e u).1) 0 (extend ℝ (e (Z p)).1) p.1 = 0 := by
    rw [← posTimeMetric.two_apply_leviCivitaConnection_eq_koszul hX₁ h0₁ hZ₁,
      posTimeMetric.leviCivitaConnection.isCovariantDerivativeOnUniv.zero]; simp
  have hkw := koszul_warpedNondegenerateMetric_prodVectorField posTimeMetric
    contMDiff_coneWarp coneWarp_ne_zero g₂ hX₁ h0₁ hZ₁ hX₂ hY₂ hZ₂
  change _ = (warpedNondegenerateMetric posTimeMetric coneWarp
    contMDiff_coneWarp coneWarp_ne_zero g₂).koszul _ _ _ p at hkoszul
  rw [hkw, hkos₁, ← g₂.two_apply_leviCivitaConnection_eq_koszul hX₂ hY₂ hZ₂, hXp, hZp,
    extend_apply_self, extend_apply_self, extend_apply_self, extend_apply_self,
    mvfderiv_coneWarp, mvfderiv_coneWarp, mvfderiv_coneWarp] at hkoszul
  rw [e.symm_apply_apply]
  change warpedConeMetric g₂ p ((warpedConeMetric g₂).leviCivitaConnection _ p u) (Z p) =
    warpedConeMetric g₂ p (e.symm _) (Z p)
  rw [warpedConeMetric_apply g₂ p (e.symm _), e.apply_symm_apply]
  simp only [Pi.zero_apply, map_zero, zero_mul, add_zero, zero_add, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul, fromTangentSpace_openRealUnitField, mul_one,
    coneWarp_def] at hkoszul ⊢
  have hdiv : p.1.1 ^ 2 * (u₁ / p.1.1 * g₂ p.2 (Y₂ p.2) (e (Z p)).2) =
      p.1.1 * (u₁ * g₂ p.2 (Y₂ p.2) (e (Z p)).2) := by field_simp [p.1.2.ne']
  rw [mul_add]; dsimp only [e] at hdiv hkoszul; rw [hdiv]; dsimp only [u₁] at hkoszul ⊢; linarith

section ConeStructure

/-- The warped cone metric `g = dt² + t² g'` on `PosReal × N` over a Norden manifold `S2`. -/
def coneMetric (S2 : Manifold.NordenStructure JF N) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod JF) (M := PosReal × N) :=
  warpedConeMetric S2.metric

omit [FiniteDimensional ℝ EF] in
theorem coneMetric_def (S2 : Manifold.NordenStructure JF N) :
    coneMetric S2 = warpedConeMetric S2.metric := by
  rw [coneMetric]

omit [FiniteDimensional ℝ EF] in
@[simp] theorem coneMetric_apply (S2 : Manifold.NordenStructure JF N)
    (p : PosReal × N) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    coneMetric S2 p u v =
      NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1.1 ^ 2 * S2.metric p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [coneMetric_def, warpedConeMetric_apply]

private def conePhiCLM (S2 : Manifold.NordenStructure JF N) (p : PosReal × N) :
    TangentSpace (𝓘(ℝ, ℝ).prod JF) p →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod JF) p :=
  let e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  e.symm.toContinuousLinearMap.comp
    (((0 : TangentSpace 𝓘(ℝ, ℝ) p.1 →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p.1).prodMap
      (S2.J p.2)).comp e.toContinuousLinearMap)
omit [FiniteDimensional ℝ EF] in
private lemma conePhiCLM_apply (S2 : Manifold.NordenStructure JF N) (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p (conePhiCLM S2 p u) = (0, S2.J p.2 (tangentSpaceProdEquiv p u).2) := by
  rw [conePhiCLM]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_prodMap']; rfl

private def coneEta (p : PosReal × N) : Module.Dual ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :=
  ((NormedSpace.fromTangentSpace p.1.1).toLinearMap.comp
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1).toLinearMap).comp
    ((LinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace JF p.2)).comp
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p).toLinearMap)
omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ N] in
private lemma coneEta_apply (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    coneEta p u = NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := rfl

private def coneAlmostContact (S2 : Manifold.NordenStructure JF N) (p : PosReal × N) :
    TauCeti.AlmostContactStructure (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) where
  φ := (conePhiCLM S2 p).toLinearMap
  ξ := grwUnitTimeField (JF := JF) posRealOpens N p
  η := coneEta p
  η_ξ := by
    rw [coneEta_apply, tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  φ_apply_φ u := (tangentSpaceProdEquiv p).injective (by
    rw [map_add, map_neg, map_smul, tangentSpaceProdEquiv_grwUnitTimeField]
    change tangentSpaceProdEquiv p (conePhiCLM S2 p (conePhiCLM S2 p u)) = _
    rw [conePhiCLM_apply, conePhiCLM_apply, S2.J_apply_J, coneEta_apply]
    refine Prod.ext ?_ (by simp; rfl)
    change 0 = -(tangentSpaceProdEquiv p u).1 + NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
      openRealUnitField posRealOpens p.1
    rw [← eq_smul_openRealUnitField posRealOpens p.1, neg_add_cancel])

omit [FiniteDimensional ℝ EF] in
private lemma contMDiff_conePhiCLM (S2 : Manifold.NordenStructure JF N) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) ((𝓘(ℝ, ℝ).prod JF).prod 𝓘(ℝ, ℝ × EF →L[ℝ] ℝ × EF)) ∞
      (fun p ↦ TotalSpace.mk' (ℝ × EF →L[ℝ] ℝ × EF)
        (E := fun q : PosReal × N ↦
          TangentSpace (𝓘(ℝ, ℝ).prod JF) q →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod JF) q)
        p (conePhiCLM S2 p)) := by
  intro p₀; rw [contMDiffAt_section_iff]
  have hJ := S2.toAlmostComplex.toEndomorphism.contMDiff p₀.2; rw [contMDiffAt_section_iff] at hJ
  apply ((contMDiffAt_const (c := (0 : ℝ →L[ℝ] ℝ))).clm_prodMap
    (hJ.comp p₀ (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := JF)))).congr_of_eventuallyEq
  let T := trivializationAt (ℝ × EF) (TangentSpace (𝓘(ℝ, ℝ).prod JF)) p₀
  let T₂ := trivializationAt EF (TangentSpace JF) p₀.2
  filter_upwards [T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p₀)] with q hq
  have hq' : q ∈ (chartAt (ModelProd ℝ HF) p₀).source := by simpa [T] using hq
  have hq₂ : q.2 ∈ T₂.baseSet := by simpa [T₂] using hq'.2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap']
  have heq : conePhiCLM S2 q (T.symmL ℝ q v) =
      T.symmL ℝ q (0, T₂.continuousLinearMapAt ℝ q.2
        (S2.J q.2 (T₂.symmL ℝ q.2 v.2))) := (tangentSpaceProdEquiv q).injective (by
    rw [conePhiCLM_apply, tangentSpaceProdEquiv_symmL_trivializationAt hq',
      tangentSpaceProdEquiv_symmL_trivializationAt hq']
    exact Prod.ext (by simp) (T₂.symmL_continuousLinearMapAt hq₂ _).symm)
  change T.continuousLinearMapAt ℝ q (conePhiCLM S2 q (T.symmL ℝ q v)) = _
  rw [heq, T.continuousLinearMapAt_symmL hq]; rfl

/-- The **warped-cone almost contact B-metric structure** `(φ, ξ, η, g)` on `PosReal × N` over an
almost complex Norden manifold `(N, J, g')` (`\eqref{C-str}`); 3-dimensional when `dim N = 2`. -/
def coneBMetric (S2 : Manifold.NordenStructure JF N) :
    AlmostContactBMetricStructure (𝓘(ℝ, ℝ).prod JF) (PosReal × N) where
  toAlmostContact := coneAlmostContact S2; metric := coneMetric S2
  contMDiff_ξ := contMDiff_grwUnitTimeField (JF := JF) posRealOpens (F := N)
  contMDiff_φ := contMDiff_conePhiCLM S2
  metric_φ_φ p u v := by
    change coneMetric S2 p (conePhiCLM S2 p u) (conePhiCLM S2 p v) =
      -coneMetric S2 p u v + coneEta p u * coneEta p v
    rw [coneMetric_apply, coneMetric_apply, conePhiCLM_apply, conePhiCLM_apply,
      coneEta_apply, coneEta_apply, S2.metric_J_J]; simp [map_zero]

section Properties

variable (S2 : Manifold.NordenStructure JF N)

@[simp] theorem coneBMetric_halfDim (hdim : Module.finrank ℝ EF = 2) :
    (coneBMetric S2).halfDim = 1 := by
  rw [AlmostContactBMetricStructure.halfDim_def, Module.finrank_prod, Module.finrank_self, hdim]
@[simp] theorem coneBMetric_metric : (coneBMetric S2).metric = coneMetric S2 := by
  rw [coneBMetric]
theorem coneBMetric_metric_apply (p : PosReal × N)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).metric p u v =
      NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) +
        p.1.1 ^ 2 * S2.metric p.2 (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 :=
  coneMetric_apply S2 p u v
theorem coneBMetric_φ_apply (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p ((coneBMetric S2).φ p u) =
      (0, S2.J p.2 (tangentSpaceProdEquiv p u).2) := by
  rw [coneBMetric]; exact conePhiCLM_apply S2 p u
@[simp] theorem coneBMetric_ξ (p : PosReal × N) :
    (coneBMetric S2).ξ p = grwUnitTimeField (JF := JF) posRealOpens N p := by
  rw [coneBMetric]; rfl
@[simp] theorem coneBMetric_η_apply (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).η p u = NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) := by
  rw [coneBMetric]; rfl
theorem coneBMetric_horizProj_apply (p : PosReal × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p ((coneBMetric S2).horizProj p u) =
      (0, (tangentSpaceProdEquiv p u).2) := by
  rw [(coneBMetric S2).horizProj_apply, map_sub, map_smul, coneBMetric_ξ,
    tangentSpaceProdEquiv_grwUnitTimeField, coneBMetric_η_apply]
  refine Prod.ext ?_ (by simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero])
  change (tangentSpaceProdEquiv p u).1 - NormedSpace.fromTangentSpace p.1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) •
      openRealUnitField posRealOpens p.1 = 0
  rw [← eq_smul_openRealUnitField posRealOpens p.1, sub_self]

/-- The associated B-metric `g̃` of `coneBMetric S2` is the warped cone over
`S2.associatedMetric`. -/
theorem coneBMetric_associatedMetric_eq :
    (coneBMetric S2).associatedMetric = warpedConeMetric S2.associatedMetric := by
  refine ContMDiffNondegenerateMetric.ext fun p u v ↦ ?_
  rw [(coneBMetric S2).associatedMetric_apply, coneBMetric_metric_apply, coneBMetric_φ_apply,
    coneBMetric_η_apply, coneBMetric_η_apply, warpedConeMetric_apply, S2.associatedMetric_apply]
  simp [map_zero]; ring

private lemma warpedCone_cov_ξ_eq (g₂ : ContMDiffNondegenerateMetric (I := JF) (M := N))
    (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (warpedConeMetric g₂).leviCivitaConnection (coneBMetric S2).ξ p u =
      -(1 / p.1.1) • (coneBMetric S2).φ p ((coneBMetric S2).φ p u) :=
  (tangentSpaceProdEquiv p).injective (by
    rw [show (coneBMetric S2).ξ = grwUnitTimeField posRealOpens N from
        funext (coneBMetric_ξ S2),
      warpedCone_cov_unitTimeField, map_smul, coneBMetric_φ_apply, coneBMetric_φ_apply,
      S2.J_apply_J]
    exact Prod.ext (by simp) (by simp [neg_smul]))

/-- `\eqref{nxi-Ex}`: `∇_u ξ = -(1 / t) φ² u` on `coneBMetric S2`. -/
theorem coneBMetric_cov_ξ (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).cov (coneBMetric S2).ξ p u =
      -(1 / p.1.1) • (coneBMetric S2).φ p ((coneBMetric S2).φ p u) := by
  rw [AlmostContactBMetricStructure.cov_def, coneBMetric_metric, coneMetric_def]
  exact warpedCone_cov_ξ_eq S2 S2.metric p u

/-- `\eqref{tnxi-Ex}`: `∇̃_u ξ = -(1 / t) φ² u` on `coneBMetric S2`. -/
theorem coneBMetric_associatedCov_ξ (p : PosReal × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).associatedCov (coneBMetric S2).ξ p u =
      -(1 / p.1.1) • (coneBMetric S2).φ p ((coneBMetric S2).φ p u) := by
  rw [AlmostContactBMetricStructure.associatedCov_def, coneBMetric_associatedMetric_eq]
  exact warpedCone_cov_ξ_eq S2 S2.associatedMetric p u

/-- Levi-Civita connection of `coneBMetric S2` on a fiber-lifted vector field `(0, Y₂)`. -/
theorem coneBMetric_cov_fiberLift {Y₂ : Π y : N, TangentSpace JF y} {p : PosReal × N}
    (hY₂ : MDiffAt (T% Y₂) p.2) (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p ((coneBMetric S2).cov (prodVectorField 0 Y₂) p u) =
      (-(p.1.1 * S2.metric p.2 (tangentSpaceProdEquiv p u).2 (Y₂ p.2)) •
          openRealUnitField posRealOpens p.1,
        ((coneBMetric S2).η p u / p.1.1) • Y₂ p.2 +
          S2.metric.leviCivitaConnection Y₂ p.2 (tangentSpaceProdEquiv p u).2) := by
  rw [AlmostContactBMetricStructure.cov_def, coneBMetric_metric, coneMetric_def,
    warpedCone_cov_fiberLift S2.metric hY₂ u, coneBMetric_η_apply]

/-- Fundamental `(0, 3)`-tensor `F` of `coneBMetric S2` in terms of `∇' J` and the `𝓕₅` term. -/
theorem coneBMetric_tensorF (p : PosReal × N) (u v w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    (coneBMetric S2).tensorF p u v w =
      p.1.1 ^ 2 * S2.metric p.2 (S2.covDerivJ p.2 (tangentSpaceProdEquiv p u).2
            (tangentSpaceProdEquiv p v).2) (tangentSpaceProdEquiv p w).2 -
        (1 / p.1.1) * ((coneBMetric S2).metric p u ((coneBMetric S2).φ p v) *
            (coneBMetric S2).η p w +
          (coneBMetric S2).metric p u ((coneBMetric S2).φ p w) *
            (coneBMetric S2).η p v) := by
  set S := coneBMetric S2; set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have hhoriz : ∀ v' w', S.tensorF p u (S.horizProj p v') (S.horizProj p w') =
      p.1.1 ^ 2 * S2.metric p.2 (S2.covDerivJ p.2 (e u).2 (e v').2) (e w').2 := fun v' w' ↦ by
    let Y₂ := extend EF (e v').2; have hY₂ := mdifferentiableAt_extend JF EF (e v').2
    have hYp : prodVectorField (0 : Π t : PosReal, TangentSpace 𝓘(ℝ, ℝ) t) Y₂ p =
        S.horizProj p v' := e.injective (by
      rw [tangentSpaceProdEquiv_prodVectorField, coneBMetric_horizProj_apply]
      exact Prod.ext rfl (extend_apply_self ..))
    have hφY : (fun q ↦ S.φ q (prodVectorField 0 Y₂ q)) =
        prodVectorField 0 (fun y ↦ S2.J y (Y₂ y)) := funext fun q ↦
      (tangentSpaceProdEquiv q).injective (by
        rw [coneBMetric_φ_apply, tangentSpaceProdEquiv_prodVectorField,
          tangentSpaceProdEquiv_prodVectorField]; rfl)
    have hcovJ : S2.covDerivJ p.2 (e u).2 (Y₂ p.2) =
        S2.cov (fun y ↦ S2.J y (Y₂ y)) p.2 (e u).2 - S2.J p.2 (S2.cov Y₂ p.2 (e u).2) :=
      S2.covDerivJ_apply hY₂ (e u).2
    have hJY₂ : MDiffAt (T% fun y ↦ S2.J y (Y₂ y)) p.2 := by
      simpa only [S2.J_apply] using S2.toAlmostComplex.mdifferentiableAt_apply hY₂
    rw [← hYp, S.tensorF_apply (mdifferentiableAt_prodVectorField
        ((contMDiff_zeroPosReal p.1).mdifferentiableAt (by simp)) hY₂) u (S.horizProj p w'),
      hφY, coneBMetric_metric_apply, coneBMetric_horizProj_apply, map_sub (tangentSpaceProdEquiv p)]
    simp only [map_zero, mul_zero, zero_add, Prod.snd_sub, S]
    rw [coneBMetric_cov_fiberLift S2 hJY₂ u, coneBMetric_φ_apply,
      coneBMetric_cov_fiberLift S2 hY₂ u]
    have hcovJ' : S2.covDerivJ p.2 (e u).2 (e v').2 =
        S2.metric.leviCivitaConnection
            (fun y ↦ S2.J y (extend EF (e v').2 y)) p.2 (e u).2 -
          S2.J p.2 (S2.metric.leviCivitaConnection (extend EF (e v').2) p.2 (e u).2) := by
      have h0 := hcovJ
      dsimp only [Y₂] at h0
      rw [extend_apply_self] at h0
      rw [← S2.cov_def, h0]
    dsimp only [Prod.snd_sub]
    dsimp only [Y₂]
    rw [extend_apply_self, hcovJ']
    congr 3
    rw [map_add, map_smul]
    abel
  have hξ : ∀ a, S.tensorF p u a (S.ξ p) = -(1 / p.1.1) * S.metric p u (S.φ p a) := fun a ↦ by
    rw [S.tensorF_apply_ξ_eq, coneBMetric_cov_ξ, map_smul, smul_apply, smul_eq_mul,
      S.metric_φ_apply, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ,
      S.η_φ, mul_zero, add_zero, S.metric_φ_apply]; ring
  conv_lhs => rw [← S.horizProj_add_smul_ξ p v, ← S.horizProj_add_smul_ξ p w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    S.tensorF_ξ_ξ, mul_zero, add_zero]
  rw [hhoriz v w, hξ (S.horizProj p v), S.tensorF_comm_right p u (S.ξ p), hξ (S.horizProj p w),
    S.φ_horizProj, S.φ_horizProj]; ring

/-- `\eqref{t*t}`: `θ^*(ξ) = 2 / t` on `coneBMetric S2` when `dim N = 2`. -/
theorem coneBMetric_leeFormThetaStar_ξ (hdim : Module.finrank ℝ EF = 2) (p : PosReal × N) :
    (coneBMetric S2).leeFormThetaStar p ((coneBMetric S2).ξ p) = 2 / p.1.1 := by
  rw [(coneBMetric S2).leeFormThetaStar_ξ_of_torseForming (f := fun q ↦ 1 / q.1.1)
    (fun q u ↦ coneBMetric_cov_ξ S2 q u) p, coneBMetric_halfDim S2 hdim]; ring

/-- Existence of an adapted pseudo-orthonormal basis `{e₁, e₂, e₃}` (`\eqref{fbasis}`) at any point
`p` of `coneBMetric S2` when `dim N = 2`. -/
theorem coneBMetric_exists_fbasis (hdim : Module.finrank ℝ EF = 2) (p : PosReal × N) :
    ∃ (e₁ e₂ e₃ : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      (coneBMetric S2).φ p e₁ = e₂ ∧ (coneBMetric S2).φ p e₂ = -e₁ ∧
      e₃ = (coneBMetric S2).ξ p ∧
      (coneBMetric S2).metric p e₁ e₁ = 1 ∧ (coneBMetric S2).metric p e₂ e₂ = -1 ∧
      (coneBMetric S2).metric p e₃ e₃ = 1 ∧ (coneBMetric S2).metric p e₁ e₂ = 0 ∧
      (coneBMetric S2).metric p e₁ e₃ = 0 ∧ (coneBMetric S2).metric p e₂ e₃ = 0 := by
  obtain ⟨u₁, u₂, hJu₁, hJu₂, h11, h22, h12⟩ := exists_nordenBasis_of_dim_two S2 hdim p.2
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p; have ht0 := p.1.2.ne'
  have hnorm : ∀ {u : TangentSpace JF p.2} {c : ℝ}, S2.metric p.2 u u = c →
      (coneBMetric S2).metric p (e.symm (0, p.1.1⁻¹ • u)) (e.symm (0, p.1.1⁻¹ • u)) = c := by
    intro u c hu; rw [coneBMetric_metric_apply, e.apply_symm_apply]
    simp only [map_zero, mul_zero, zero_add, map_smul, smul_apply, smul_eq_mul, hu]
    field_simp [ht0]
  have hξ0 : ∀ u : TangentSpace JF p.2,
      (coneBMetric S2).metric p (e.symm (0, u)) ((coneBMetric S2).ξ p) = 0 := fun u ↦ by
    rw [(coneBMetric S2).metric_apply_ξ, coneBMetric_η_apply, e.apply_symm_apply]
    simp [map_zero]
  refine ⟨e.symm (0, p.1.1⁻¹ • u₁), e.symm (0, p.1.1⁻¹ • u₂), (coneBMetric S2).ξ p,
    e.injective (by rw [coneBMetric_φ_apply, e.apply_symm_apply, e.apply_symm_apply]
                    exact Prod.ext rfl (by dsimp only; rw [map_smul]; exact congrArg _ hJu₁)),
    e.injective (by rw [coneBMetric_φ_apply, map_neg, e.apply_symm_apply, e.apply_symm_apply]
                    exact Prod.ext (by simp) (by
                      dsimp only; rw [map_smul, hJu₂, smul_neg]; rfl)),
    rfl, hnorm h11, hnorm h22, (coneBMetric S2).metric_ξ_ξ p,
    by rw [coneBMetric_metric_apply, e.apply_symm_apply, e.apply_symm_apply]; simp [map_zero, h12],
    hξ0 _, hξ0 _⟩

/-- Levi-Civita covariant derivatives of `e₃ = ξ` along an adapted basis `{e₁, e₂, e₃}`
(`\eqref{fbasis}`, L860): `∇_{e₁} e₃ = (1 / t) • e₁`, `∇_{e₂} e₃ = (1 / t) • e₂`, and
`∇_{e₃} e₃ = 0`. -/
theorem coneBMetric_cov_fbasis_ξ (p : PosReal × N)
    {e₁ e₂ e₃ : TangentSpace (𝓘(ℝ, ℝ).prod JF) p}
    (hφ₁ : (coneBMetric S2).φ p e₁ = e₂)
    (hφ₂ : (coneBMetric S2).φ p e₂ = -e₁)
    (he₃ : e₃ = (coneBMetric S2).ξ p) :
    (coneBMetric S2).cov (coneBMetric S2).ξ p e₁ = (1 / p.1.1) • e₁ ∧
      (coneBMetric S2).cov (coneBMetric S2).ξ p e₂ = (1 / p.1.1) • e₂ ∧
      (coneBMetric S2).cov (coneBMetric S2).ξ p e₃ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coneBMetric_cov_ξ, hφ₁, hφ₂, smul_neg, neg_smul, neg_neg]
  · rw [coneBMetric_cov_ξ, hφ₂, map_neg, hφ₁, smul_neg, neg_smul, neg_neg]
  · rw [he₃, coneBMetric_cov_ξ, (coneBMetric S2).φ_ξ, map_zero, smul_zero]

omit [IsManifold JF ∞ N] in
private lemma coneBMetric_finrank (hdim : Module.finrank ℝ EF = 2) (p : PosReal × N) :
    Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) = 3 := by
  change Module.finrank ℝ (ℝ × EF) = 3; rw [Module.finrank_prod, Module.finrank_self, hdim]

/-- Packaged adapted pseudo-orthonormal `Fin 3`-basis `b` (`\eqref{fbasis}`) at any point `p` of
`coneBMetric S2` when `dim N = 2`, bundling its `φ`-action, Reeb vector alignment, horizontality,
metric Gram matrix `diag(1, -1, 1)`, and horizontal projection decomposition. -/
theorem coneBMetric_exists_fbasis_pack (hdim : Module.finrank ℝ EF = 2) (p : PosReal × N) :
    ∃ (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p)),
      (coneBMetric S2).φ p (b 0) = b 1 ∧ (coneBMetric S2).φ p (b 1) = -b 0 ∧
      b 2 = (coneBMetric S2).ξ p ∧
      (coneBMetric S2).horizProj p (b 0) = b 0 ∧
      (coneBMetric S2).horizProj p (b 1) = b 1 ∧
      (∀ i j : Fin 3, (coneBMetric S2).metric p (b i) (b j) =
        if i = j then (![1, -1, 1] : Fin 3 → ℝ) i else 0) ∧
      (∀ u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p,
        (coneBMetric S2).horizProj p u =
          (coneBMetric S2).metric p u (b 0) • b 0 -
            (coneBMetric S2).metric p u (b 1) • b 1) := by
  obtain ⟨e₁, e₂, e₃, hφ₁, hφ₂, he₃, h11, h22, h33, h12, h13, h23⟩ :=
    coneBMetric_exists_fbasis S2 hdim p
  set S := coneBMetric S2
  have h21 : S.metric p e₂ e₁ = 0 := by rw [S.metric.apply_comm, h12]
  have h31 : S.metric p e₃ e₁ = 0 := by rw [S.metric.apply_comm, h13]
  have h32 : S.metric p e₃ e₂ = 0 := by rw [S.metric.apply_comm, h23]
  let _ : FiniteDimensional ℝ (TangentSpace (𝓘(ℝ, ℝ).prod JF) p) := inferInstance
  have hli : LinearIndependent ℝ (![e₁, e₂, e₃] : Fin 3 → TangentSpace (𝓘(ℝ, ℝ).prod JF) p) := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hf
    have hc : ∀ w, f 0 * S.metric p e₁ w + f 1 * S.metric p e₂ w + f 2 * S.metric p e₃ w = 0 :=
      fun w ↦ by
        have := congrArg (fun z ↦ S.metric p z w) hf
        simpa only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero, zero_apply]
    intro i; fin_cases i <;>
      first | (have := hc e₁; rw [h11, h21, h31] at this; dsimp only [Fin.zero_eta]; linarith)
            | (have := hc e₂; rw [h12, h22, h32] at this; dsimp only [Fin.mk_one]; linarith)
            | (have := hc e₃; rw [h13, h23, h33] at this; dsimp only [Fin.reduceFinMk]; linarith)
  let b := basisOfLinearIndependentOfCardEqFinrank hli
    ((Fintype.card_fin 3).trans (coneBMetric_finrank hdim p).symm)
  obtain ⟨hb0, hb1, hb2⟩ : b 0 = e₁ ∧ b 1 = e₂ ∧ b 2 = e₃ := by simp [b]
  refine ⟨b, by rw [hb0, hb1, hφ₁], by rw [hb0, hb1, hφ₂], by rw [hb2, he₃],
    by rw [hb0, S.horizProj_apply, ← S.metric_apply_ξ, ← he₃, h13, zero_smul, sub_zero],
    by rw [hb1, S.horizProj_apply, ← S.metric_apply_ξ, ← he₃, h23, zero_smul, sub_zero],
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb0, hb1, hb2, ite_true, ite_false,
          Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, h11, h22, h33, h12, h13, h23, h21, h31, h32],
    fun u ↦ ?_⟩
  have hu : u = b.repr u 0 • e₁ + b.repr u 1 • e₂ + b.repr u 2 • e₃ := by
    have h := (b.sum_repr u).symm; rw [Fin.sum_univ_three, hb0, hb1, hb2] at h; exact h
  have hmc : ∀ w, S.metric p u w = b.repr u 0 * S.metric p e₁ w +
      b.repr u 1 * S.metric p e₂ w + b.repr u 2 * S.metric p e₃ w := fun w ↦ by
    conv_lhs => rw [hu]; simp [add_apply, smul_apply]
  rw [hb0, hb1, S.horizProj_apply, ← S.metric_apply_ξ, ← he₃, hmc e₁, hmc e₂, hmc e₃,
    h11, h22, h33, h12, h13, h23, h21, h31, h32]; nth_rw 1 [hu]; module

private lemma gmgComponents_zero_two_of_fbasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : AlmostContactBMetricStructure I M) (hdim : S.halfDim = 1) (p : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (hφ₁ : S.φ p (b 0) = b 1) (hφ₂ : S.φ p (b 1) = -b 0) (hb2 : b 2 = S.ξ p)
    (hh₁ : S.horizProj p (b 0) = b 0) (hh₂ : S.horizProj p (b 1) = b 1)
    (hbm : ∀ i j : Fin 3, S.metric p (b i) (b j) =
      if i = j then (![1, -1, 1] : Fin 3 → ℝ) i else 0)
    (hdecomp : ∀ u : TangentSpace I p,
      S.horizProj p u = S.metric p u (b 0) • b 0 - S.metric p u (b 1) • b 1)
    (u v w : TangentSpace I p) :
    S.gmgComponent 0 p u v w = S.tensorF p (S.horizProj p u) (S.horizProj p v) (S.horizProj p w) ∧
      S.gmgComponent 2 p u v w = 0 := by
  let c₀ x := S.metric p x (b 0); let c₁ x := S.metric p x (b 1)
  obtain ⟨h11, h22, h12, h21, _, _⟩ := hbm_diag (f := fun i j ↦ S.metric p (b i) (b j)) hbm
  have hF_J : ∀ x y z, S.tensorF p (S.horizProj p x) (S.φ p y) (S.φ p z) =
      S.tensorF p (S.horizProj p x) (S.horizProj p y) (S.horizProj p z) := fun x y z ↦ by
    have h := S.tensorF_eq_tensorF_φ_φ p (S.horizProj p x) (S.horizProj p y) (S.horizProj p z)
    rw [S.η_horizProj, S.η_horizProj, S.φ_horizProj, S.φ_horizProj] at h; linarith
  have hFe12 : ∀ x, S.tensorF p (S.horizProj p x) (b 0) (b 1) = 0 := fun x ↦ by
    have h1 := hF_J x (b 0) (b 1)
    rw [hφ₁, hφ₂, hh₁, hh₂, map_neg, S.tensorF_comm_right p _ (b 1) (b 0)] at h1; linarith
  have hFe21 : ∀ x, S.tensorF p (S.horizProj p x) (b 1) (b 0) = 0 := fun x ↦ by
    rw [S.tensorF_comm_right, hFe12]
  have hFe22 : ∀ x, S.tensorF p (S.horizProj p x) (b 1) (b 1) =
      S.tensorF p (S.horizProj p x) (b 0) (b 0) := fun x ↦ by
    simpa [hφ₁, hh₁] using hF_J x (b 0) (b 0)
  set P := S.tensorF p (b 0) (b 0) (b 0); set Q := S.tensorF p (b 1) (b 0) (b 0)
  have hfh : ∀ x y z, S.tensorF p (S.horizProj p x) (S.horizProj p y) (S.horizProj p z) =
      (c₀ x * P - c₁ x * Q) * (c₀ y * c₀ z + c₁ y * c₁ z) := fun x y z ↦ by
    rw [hdecomp y, hdecomp z]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hFe12, hFe21, hFe22]
    rw [hdecomp x]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [P, Q, c₀, c₁]; ring
  have hθ_eval : ∀ z, S.leeFormTheta p z = S.tensorF p (b 0) (b 0) z - S.tensorF p (b 1) (b 1) z :=
    fun z ↦ by
      rw [S.leeFormTheta_def, LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal
        (S.metric p).toBilinForm (S.metric.nondegenerate p) _ b (![1, -1, 1] : Fin 3 → ℝ)
        (fun i ↦ by fin_cases i <;> norm_num) hbm, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, LinearMap.BilinForm.comp_apply, LinearMap.mk₂_apply, hh₁, hh₂, hb2,
        S.horizProj_ξ, map_zero]; ring
  have hθe₁ : S.leeFormTheta p (b 0) = P := by
    have h := hFe21 (b 1); rw [hh₂] at h; rw [hθ_eval, h, sub_zero]
  have hθe₂ : S.leeFormTheta p (b 1) = -Q := by
    have h1 := hFe12 (b 0); rw [hh₁] at h1; have h2 := hFe22 (b 1); rw [hh₂] at h2
    rw [hθ_eval, h1, h2, zero_sub]
  have hφ_d : ∀ x, S.φ p x = c₁ x • b 0 + c₀ x • b 1 := fun x ↦ by
    rw [← S.φ_horizProj, hdecomp x, map_sub, map_smul, map_smul, hφ₁, hφ₂, smul_neg,
      sub_neg_eq_add, add_comm]
  have hφφ_d : ∀ x, S.φ p (S.φ p x) = -(c₀ x • b 0 - c₁ x • b 1) := fun x ↦ by
    rw [S.φ_apply_φ, ← hdecomp x, S.horizProj_apply]; abel
  have hgφφ : ∀ x y, S.metric p (S.φ p x) (S.φ p y) = -(c₀ x * c₀ y - c₁ x * c₁ y) := fun x y ↦ by
    rw [hφ_d x, hφ_d y]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [h11, h22, h12, h21]; ring
  have hgφ : ∀ x y, S.metric p x (S.φ p y) = c₁ x * c₀ y + c₀ x * c₁ y := fun x y ↦ by
    rw [hφ_d y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [c₀, c₁]; ring
  have hθφ : ∀ x, S.leeFormTheta p (S.φ p x) = c₁ x * P - c₀ x * Q := fun x ↦ by
    rw [hφ_d x, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hθe₁, hθe₂]; ring
  have hθφφ : ∀ x, S.leeFormTheta p (S.φ p (S.φ p x)) = -(c₀ x * P + c₁ x * Q) := fun x ↦ by
    rw [hφφ_d x, map_neg, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hθe₁, hθe₂]; ring
  refine ⟨by
    rw [S.gmgComponent_zero, hdim, Nat.cast_one, hgφφ u v, hgφφ u w, hgφ u v, hgφ u w,
      hθφφ w, hθφφ v, hθφ w, hθφ v, hfh u v w]; ring, by
    rw [S.gmgComponent_two, hfh u v w, hfh v w u, hfh w u v, hfh (S.φ p v) (S.φ p w) u,
      hfh (S.φ p w) u (S.φ p v)]
    simp only [c₀, c₁, S.metric_φ_apply p v (b 0), S.metric_φ_apply p v (b 1),
      S.metric_φ_apply p w (b 0), S.metric_φ_apply p w (b 1), hφ₁, hφ₂, map_neg]; ring⟩

/-- **GMG classification of the warped cone**: when `dim N = 2`, `coneBMetric S2` belongs to
`𝓕₁ ⊕ 𝓕₅` (`IsInGMGClassSet {0, 4}`). -/
theorem coneBMetric_isInGMGClassSet_F1_F5 (hdim : Module.finrank ℝ EF = 2) :
    (coneBMetric S2).IsInGMGClassSet {0, 4} := by
  have h5 := (coneBMetric S2).isInGMGClassSet_of_torseForming (f := fun q ↦ 1 / q.1.1)
    (fun q u ↦ coneBMetric_cov_ξ S2 q u)
  rw [AlmostContactBMetricStructure.isInGMGClassSet_iff] at h5 ⊢
  have hg12 : ∀ p u v w, (coneBMetric S2).gmgComponent 0 p u v w =
        (coneBMetric S2).tensorF p ((coneBMetric S2).horizProj p u)
          ((coneBMetric S2).horizProj p v) ((coneBMetric S2).horizProj p w) ∧
      (coneBMetric S2).gmgComponent 2 p u v w = 0 := fun p u v w ↦ by
    obtain ⟨b, hφ₁, hφ₂, hb2, hh₁, hh₂, hbm, hdecomp⟩ := coneBMetric_exists_fbasis_pack S2 hdim p
    exact gmgComponents_zero_two_of_fbasis (coneBMetric S2) (coneBMetric_halfDim S2 hdim) p b
      hφ₁ hφ₂ hb2 hh₁ hh₂ hbm hdecomp u v w
  intro k hk p u v w; fin_cases k <;>
    first
    | exact absurd (by decide) hk
    | exact h5 _ (by decide) p u v w
    | exact (hg12 p u v w).2
    | (change (coneBMetric S2).gmgComponent 1 p u v w = 0
       rw [(coneBMetric S2).gmgComponent_one, (hg12 p u v w).1, (hg12 p u v w).2]; ring)
    | (change (coneBMetric S2).gmgComponent 9 p u v w = 0
       rw [(coneBMetric S2).gmgComponent_nine, coneBMetric_tensorF, coneBMetric_ξ,
         tangentSpaceProdEquiv_grwUnitTimeField, map_zero, LinearMap.zero_apply, map_zero,
         zero_apply, mul_zero, (coneBMetric S2).η_horizProj,
         (coneBMetric S2).η_horizProj]; ring)

/-- When `dim N = 2`, the warped cone `coneBMetric S2` lies in class `𝓕₅` iff `S2` is
Kähler–Norden (`S2.IsW0`, equivalently `∇' J = 0`). -/
theorem coneBMetric_isF5_iff (hdim : Module.finrank ℝ EF = 2) :
    (coneBMetric S2).IsF5 ↔ S2.IsW0 := by
  rw [(coneBMetric S2).isF5_iff, Manifold.NordenStructure.isW0_iff_covDerivJ_eq_zero]
  refine ⟨fun h5 p u v ↦ ?_, fun hK p u v w ↦ ?_⟩
  · let q : PosReal × N := (⟨1, mem_PosReal.mpr (by norm_num)⟩, p)
    set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) q
    refine (S2.metric.nondegenerate p).1 (S2.covDerivJ p u v) fun w ↦ ?_
    have hF := h5 q (e.symm (0, u)) (e.symm (0, v)) (e.symm (0, w))
    rw [coneBMetric_tensorF, (coneBMetric S2).gmgComponent_four,
      coneBMetric_leeFormThetaStar_ξ S2 hdim, coneBMetric_halfDim S2 hdim] at hF
    simp only [coneBMetric_η_apply, e, ContinuousLinearEquiv.apply_symm_apply] at hF
    simpa [q] using hF
  · rw [coneBMetric_tensorF, (coneBMetric S2).gmgComponent_four,
      coneBMetric_leeFormThetaStar_ξ S2 hdim, coneBMetric_halfDim S2 hdim, hK p.2, map_zero,
      zero_apply, mul_zero, zero_sub]
    field_simp [p.1.2.ne']; ring

/-- No nonempty warped cone `coneBMetric S2` over a 2D Norden manifold is cosymplectic
(`∉ 𝓕₀`). -/
theorem coneBMetric_not_isCosymplectic [Nonempty N] (hdim : Module.finrank ℝ EF = 2) :
    ¬ (coneBMetric S2).IsCosymplectic := by
  intro hcos; obtain ⟨y⟩ := ‹Nonempty N›
  let p : PosReal × N := (⟨1, mem_PosReal.mpr (by norm_num)⟩, y)
  have h0 := congrArg (fun f ↦ f ((coneBMetric S2).ξ p)) (hcos.leeFormThetaStar_eq_zero p)
  rw [coneBMetric_leeFormThetaStar_ξ S2 hdim, LinearMap.zero_apply] at h0; norm_num [p] at h0

/-- No nonempty warped cone `coneBMetric S2` over a 2D Norden manifold belongs to the basic class
`𝓕₁`. -/
theorem coneBMetric_not_isGMGBasicClass_zero [Nonempty N] (hdim : Module.finrank ℝ EF = 2) :
    ¬ (coneBMetric S2).IsGMGBasicClass 0 := by
  intro h0; obtain ⟨y⟩ := ‹Nonempty N›
  exact absurd ((coneBMetric S2).eq_four_of_isGMGBasicClass_of_torseForming
    (by simp [coneBMetric_halfDim S2 hdim]) (f := fun q ↦ 1 / q.1.1)
    (fun q u ↦ coneBMetric_cov_ξ S2 q u) h0
    ⟨(⟨1, mem_PosReal.mpr (by norm_num)⟩, y), by norm_num⟩) (by decide)

/-- Every 2D Kähler–Norden (`𝒲₀`) warped cone belongs to the closed-Lee-form subclass `𝓕₅⁰`. -/
theorem coneBMetric_isF5Zero_of_isW0 (hdim : Module.finrank ℝ EF = 2) (hK : S2.IsW0) :
    IsF5Zero (coneBMetric S2) := by
  rw [isF5Zero_iff]; set S := coneBMetric S2
  have h5 : S.IsF5 := (coneBMetric_isF5_iff S2 hdim).mpr hK
  refine ⟨h5, fun X Y p hX hY ↦ ?_⟩
  let f : PosReal × N → ℝ := fun q ↦ 2 * Real.log q.1.1
  have hf_sm : ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ f := fun q ↦
    ((contDiffAt_const (c := (2 : ℝ))).mul ((Real.contDiffAt_log (n := ∞)).mpr
      (coneCoord_ne_zero q))).comp_contMDiffAt (contMDiff_coneCoord q)
  have hθs_eq : ∀ q z, S.leeFormThetaStar q z = (2 / q.1.1) * S.η q z := fun q z ↦ by
    have htr : S.leeFormThetaStar q z = (S.metric q).toBilinForm.metricTrace
        (S.metric.nondegenerate q)
        (((1 / q.1.1) * S.η q z) • ((S.metric q).toBilinForm - (S.η q).smulRight (S.η q))) := by
      rw [S.leeFormThetaStar_def]; congr 1; ext a b
      change S.tensorF q a (S.φ q b) z =
        ((1 / q.1.1) * S.η q z) * (S.metric q a b - S.η q a * S.η q b)
      rw [(S.isF5_iff.mp h5) q a (S.φ q b) z, S.gmgComponent_four,
        coneBMetric_leeFormThetaStar_ξ S2 hdim, coneBMetric_halfDim S2 hdim, S.η_φ, mul_zero,
        add_zero, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ]
      field_simp [q.1.2.ne']; ring
    rw [htr, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
      LinearMap.BilinForm.metricTrace_self, S.η_def, (S.isBMetric q).metricTrace_etaMulEta,
      coneBMetric_finrank hdim q]; norm_num; ring
  have hmvf : ∀ q z, mvfderiv (𝓘(ℝ, ℝ).prod JF) f q z = (2 / q.1.1) * S.η q z := fun q z ↦ by
    rw [mvfderiv_fst_comp_posReal ((Real.differentiableAt_log q.1.2.ne').const_mul 2) z,
      deriv_const_mul _ (Real.differentiableAt_log q.1.2.ne'), Real.deriv_log, div_eq_mul_inv,
      coneBMetric_η_apply]
  have _ : IsManifold (𝓘(ℝ, ℝ).prod JF) (minSmoothness ℝ 2) (PosReal × N) :=
    isManifold_minSmoothness_two
  have hbr := mvfderiv_mlieBracket ((hf_sm p).of_le (by simp)) le_rfl hX hY
  have heq : ∀ Z : Π q, TangentSpace (𝓘(ℝ, ℝ).prod JF) q,
      (fun q ↦ S.leeFormThetaStar q (Z q)) = fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod JF) f q (Z q) :=
    fun Z ↦ funext fun q ↦ (hθs_eq q (Z q)).trans (hmvf q (Z q)).symm
  rw [heq Y, heq X, hθs_eq p (mlieBracket (𝓘(ℝ, ℝ).prod JF) X Y p), ← hmvf]; linarith

/-- Every 3-dimensional warped cone `coneBMetric S2` in class `𝓕₅` automatically belongs to the
closed-Lee-form subclass `𝓕₅⁰` (L823–825). -/
theorem coneBMetric_isF5Zero_of_isF5 (hdim : Module.finrank ℝ EF = 2)
    (h5 : (coneBMetric S2).IsF5) : IsF5Zero (coneBMetric S2) :=
  coneBMetric_isF5Zero_of_isW0 S2 hdim ((coneBMetric_isF5_iff S2 hdim).mp h5)

/-- Any warped cone `coneBMetric S2` over a 2D Norden manifold in class `𝓕₅` forces `S2` to be
flat (`R' = 0`). -/
theorem coneBMetric_isF5_implies_curvatureTensor_eq_zero [T2Space N]
    (hdim : Module.finrank ℝ EF = 2) (h5 : (coneBMetric S2).IsF5) (p : N) :
    S2.cov.curvatureTensor p = 0 :=
  curvatureTensor_eq_zero_of_isW0_of_dim_two S2 hdim ((coneBMetric_isF5_iff S2 hdim).mp h5) p

end Properties
end ConeStructure
end WarpedCone
end Papers.arxiv_2305_17508
