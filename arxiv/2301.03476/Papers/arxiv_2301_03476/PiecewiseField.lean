module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v2),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PiecewiseChainRule.MuratTrombetti
public import Papers.arxiv_2301_03476.Rates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone

/-!
# Clamped Chemostat Vector Field, Piecewise-$C^1$ Decomposition, and Borel Jacobians

Global Lipschitz clamping of the constant-parameter marine mucilage chemostat vector field on
$\mathbb{R}^6 \times \mathbb{R}^{15}$, $C^1$ quadratic-shoulder extensions, finite Borel
partition into regimes with globally Lipschitz $C^1$ extensions, bounded Borel Jacobians $D_X F$
and $D_A F$, and the Murat–Trombetti Sobolev chain-rule bridge for Charles Pierre and Guy Vallet,
*A mathematical model of marine mucilage, the case of the liga on the Basque coast*
(`arXiv:2301.03476v2`, Section 4.3, `hal_2023_01.tex:1387-1444`, `\eqref{ODENabla}`), proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function MeasureTheory Metric ODE Real Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Combined state-parameter Euclidean space $\mathbb{R}^6 \times \mathbb{R}^{15}$ with $\ell^2$
product norm. -/
abbrev StateParamSpace : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 15))

/-! ## 1. Clamped Global Vector Field on `StateParamSpace` (`hal_2023_01.tex:1392`) -/

section ClampedField
/-- Scalar parameter clamping function $g(x) = \max(1 / M, \min(M, x))$. -/
noncomputable def clampParam (M x : ℝ) : ℝ := max (1 / M) (min M x)
theorem clampParam_def (M x : ℝ) : clampParam M x = max (1 / M) (min M x) := by rfl
/-- Scalar state clamping function $h(x) = \min(K, \max(x, 0))$. -/
noncomputable def clampState (K x : ℝ) : ℝ := min K (max x 0)
theorem clampState_def (K x : ℝ) : clampState K x = min K (max x 0) := by rfl
/-- Agreement `clampParam M x = x` on $[1 / M, M]$. -/
theorem clampParam_eq_self {M x : ℝ} (hx : x ∈ Icc (1 / M) M) : clampParam M x = x := by
  rw [clampParam_def, min_eq_right hx.2, max_eq_right hx.1]
/-- Range bound `clampParam M x ∈ [1 / M, M]` when $1 < M$. -/
theorem clampParam_mem_Icc {M : ℝ} (hM : 1 < M) (x : ℝ) : clampParam M x ∈ Icc (1 / M) M :=
  ⟨le_max_left _ _, max_le (((div_lt_one (zero_lt_one.trans hM)).mpr hM).le.trans hM.le)
    (min_le_left _ _)⟩
/-- Agreement `clampState K x = max x 0` for $0 \le K$ and $x \le K$. -/
theorem clampState_eq_posPart {K x : ℝ} (hK : 0 ≤ K) (hx : x ≤ K) : clampState K x = max x 0 := by
  rw [clampState_def]; exact min_eq_right (max_le hx hK)
/-- Agreement `clampState K x = x` on $[0, K]$. -/
theorem clampState_eq_self {K x : ℝ} (hx : x ∈ Icc 0 K) : clampState K x = x := by
  rw [clampState_def, max_eq_left hx.1, min_eq_right hx.2]
/-- Range bound `clampState K x ∈ [0, K]` when $0 \le K$. -/
theorem clampState_mem_Icc {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : clampState K x ∈ Icc 0 K :=
  ⟨le_min hK (le_max_right x 0), min_le_left K _⟩
/-- `1`-Lipschitz continuity of `clampParam M` on $\mathbb{R}$. -/
theorem lipschitzWith_one_clampParam (M : ℝ) : LipschitzWith 1 (clampParam M) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [clampParam_def, Real.dist_eq] using (abs_max_sub_max_le_max (1 / M) (min M x)
      (1 / M) (min M y)).trans (by simpa using abs_min_sub_min_le_max M x M y)
/-- `1`-Lipschitz continuity of `clampState K` on $\mathbb{R}$. -/
theorem lipschitzWith_one_clampState (K : ℝ) : LipschitzWith 1 (clampState K) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [clampState_def, Real.dist_eq] using (abs_min_sub_min_le_max K (max x 0) K
      (max y 0)).trans (by simpa using abs_posPart_sub_le x y)

private lemma lip_mapPiLp {n : ℕ} {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (fun X : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ f (X i))) :=
  LipschitzWith.of_dist_le_mul fun X Y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦
      sq_le_sq.mpr (by simpa [Real.dist_eq] using hf.dist_le_mul (X i) (Y i))

/-- Coordinatewise clamping of a parameter vector in $\mathbb{R}^{15}$ into $[1 / M, M]^{15}$. -/
noncomputable def clampParamVec (M : ℝ) (A : EuclideanSpace ℝ (Fin 15)) :
    EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2 (fun i ↦ clampParam M (A i))
theorem clampParamVec_def (M : ℝ) (A : EuclideanSpace ℝ (Fin 15)) :
    clampParamVec M A = WithLp.toLp 2 (fun i ↦ clampParam M (A i)) := by rfl
@[simp] theorem clampParamVec_apply (M : ℝ) (A : EuclideanSpace ℝ (Fin 15)) (i : Fin 15) :
    clampParamVec M A i = clampParam M (A i) := by rfl
/-- Coordinatewise clamping fixes parameter vectors in `closedParamBox M`. -/
theorem clampParamVec_eq_self {M : ℝ} {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) : clampParamVec M A = A := by
  ext i; exact clampParam_eq_self (mem_closedParamBox_iff.mp hA i)
/-- Every clamped parameter vector belongs to `closedParamBox M` when $1 < M$. -/
theorem clampParamVec_mem_closedParamBox {M : ℝ} (hM : 1 < M) (A : EuclideanSpace ℝ (Fin 15)) :
    clampParamVec M A ∈ closedParamBox M :=
  mem_closedParamBox_iff.mpr fun i ↦ clampParam_mem_Icc hM (A i)
/-- `1`-Lipschitz continuity of `clampParamVec M` on `EuclideanSpace ℝ (Fin 15)`. -/
theorem lipschitzWith_one_clampParamVec (M : ℝ) : LipschitzWith 1 (clampParamVec M) :=
  lip_mapPiLp (lipschitzWith_one_clampParam M)

/-- Coordinatewise clamping of a state vector in $\mathbb{R}^6$ into $[0, K]^6$. -/
noncomputable def clampStateVec (K : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i ↦ clampState K (Y i))
theorem clampStateVec_def (K : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) :
    clampStateVec K Y = WithLp.toLp 2 (fun i ↦ clampState K (Y i)) := by rfl
@[simp] theorem clampStateVec_apply (K : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    clampStateVec K Y i = clampState K (Y i) := by rfl
/-- Coordinatewise state clamping fixes vectors in `ODE.boxCube (Fin 6) 0 K`. -/
theorem clampStateVec_eq_self {K : ℝ} {Y : EuclideanSpace ℝ (Fin 6)}
    (hY : Y ∈ ODE.boxCube (Fin 6) 0 K) : clampStateVec K Y = Y := by
  ext i; exact clampState_eq_self (ODE.mem_boxCube_iff.mp hY i)
/-- On `ODE.boxCube (Fin 6) (-K) K` with $0 \le K$, `clampStateVec K Y = posPartVec Y`. -/
theorem clampStateVec_eq_posPartVec {K : ℝ} (hK : 0 ≤ K) {Y : EuclideanSpace ℝ (Fin 6)}
    (hY : Y ∈ ODE.boxCube (Fin 6) (-K) K) : clampStateVec K Y = posPartVec Y := by
  ext i; rw [clampStateVec_apply, posPartVec_apply]
  exact clampState_eq_posPart hK (ODE.mem_boxCube_iff.mp hY i).2
/-- Every clamped state vector belongs to `ODE.boxCube (Fin 6) 0 K` when $0 \le K$. -/
theorem clampStateVec_mem_boxCube {K : ℝ} (hK : 0 ≤ K) (Y : EuclideanSpace ℝ (Fin 6)) :
    clampStateVec K Y ∈ ODE.boxCube (Fin 6) 0 K :=
  ODE.mem_boxCube_iff.mpr fun i ↦ clampState_mem_Icc hK (Y i)
/-- `1`-Lipschitz continuity of `clampStateVec K` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem lipschitzWith_one_clampStateVec (K : ℝ) : LipschitzWith 1 (clampStateVec K) :=
  lip_mapPiLp (lipschitzWith_one_clampState K)

/-- Clamped constant-parameter chemostat vector field on `StateParamSpace`. -/
noncomputable def clampedConstField (M K : ℝ) (z : StateParamSpace) : EuclideanSpace ℝ (Fin 6) :=
  mucilageField (MucilageParameters.ofConst (clampParamVec M (WithLp.ofLp z).2)) 0
    (clampStateVec K (WithLp.ofLp z).1)
theorem clampedConstField_def (M K : ℝ) (z : StateParamSpace) :
    clampedConstField M K z =
      mucilageField (MucilageParameters.ofConst (clampParamVec M (WithLp.ofLp z).2)) 0
        (clampStateVec K (WithLp.ofLp z).1) := by rfl
/-- Agreement of `clampedConstField M K` with `mucilageField` on
`ODE.boxCube (Fin 6) 0 K × closedParamBox M`. -/
theorem clampedConstField_eq_mucilageField {M K : ℝ} {Y : EuclideanSpace ℝ (Fin 6)}
    {A : EuclideanSpace ℝ (Fin 15)} (hY : Y ∈ ODE.boxCube (Fin 6) 0 K)
    (hA : A ∈ closedParamBox M) : clampedConstField M K (WithLp.toLp 2 (Y, A)) =
      mucilageField (MucilageParameters.ofConst A) 0 Y := by
  simp only [clampedConstField_def, clampParamVec_eq_self hA, clampStateVec_eq_self hY]
/-- Agreement of `clampedConstField M K` with `mucilageFieldPosPart` on
`ODE.boxCube (Fin 6) (-K) K × closedParamBox M` for $0 \le K$. -/
theorem clampedConstField_eq_mucilageFieldPosPart {M K : ℝ} (hK : 0 ≤ K)
    {Y : EuclideanSpace ℝ (Fin 6)} {A : EuclideanSpace ℝ (Fin 15)}
    (hY : Y ∈ ODE.boxCube (Fin 6) (-K) K) (hA : A ∈ closedParamBox M) :
    clampedConstField M K (WithLp.toLp 2 (Y, A)) =
      mucilageFieldPosPart (MucilageParameters.ofConst A) 0 Y := by
  simp only [clampedConstField_def, mucilageFieldPosPart_def, clampParamVec_eq_self hA,
    clampStateVec_eq_posPartVec hK hY]

private noncomputable def assembleCoord (y : Fin 6 → ℝ) (a : Fin 15 → ℝ) (auxG auxS : ℝ)
    (k : Fin 6) : ℝ :=
  let upN := a 3 * (y 0 / (a 4 + y 0)); let upC := a 5 * (y 1 / (a 6 + y 1))
  match k with
  | 0 => a 0 * (a 1 - y 0) - upN * y 4 | 1 => a 0 * (a 2 - y 1) - upC * y 4
  | 2 => upN - a 12 * auxG - (a 10 * auxG) * y 2
  | 3 => upC - (a 9 * (a 12 * auxG) + a 13 * auxS) - (a 10 * auxG) * y 3
  | 4 => (a 10 * auxG) * y 4 - (a 0 + a 14) * y 4 | 5 => (a 11 * auxS) * y 4 - a 0 * y 5

private lemma clampedConstField_eq_assembleCoord (M K : ℝ) (z : StateParamSpace) (k : Fin 6) :
    clampedConstField M K z k = assembleCoord (fun i ↦ clampState K ((WithLp.ofLp z).1 i))
      (fun j ↦ clampParam M ((WithLp.ofLp z).2 j))
      (auxA (clampParam M ((WithLp.ofLp z).2 7)) (clampState K ((WithLp.ofLp z).1 3))
        (clampParam M ((WithLp.ofLp z).2 8)) (clampState K ((WithLp.ofLp z).1 2)))
      (auxA (clampParam M ((WithLp.ofLp z).2 7)) (clampState K ((WithLp.ofLp z).1 3))
        (clampParam M ((WithLp.ofLp z).2 9) * max (clampState K ((WithLp.ofLp z).1 2)) 0)
        (clampState K ((WithLp.ofLp z).1 3))) k := by
  open MucilageParameters in rw [clampedConstField_def]
  fin_cases k <;> simp [assembleCoord, uptakeN_def, uptakeC_def, consumptionRateN_def,
    consumptionRateC_def, consumptionRateM_def, growthRateD_def, secretionRateM_def]

private def HasReg (p : WithTop ℕ∞) (f : StateParamSpace → ℝ) : Prop :=
  ContDiff ℝ p f ∧ (∃ L : ℝ≥0, LipschitzWith L f) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |f z| ≤ B
private lemma HasReg.const {p} (c : ℝ) : HasReg p (fun _ ↦ c) :=
  ⟨contDiff_const, ⟨0, LipschitzWith.const c⟩, |c|, abs_nonneg c, fun _ ↦ le_rfl⟩
private lemma HasReg.add {p f g} (hf : HasReg p f) (hg : HasReg p g) :
    HasReg p (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, ⟨_, hf.2.1.choose_spec.add hg.2.1.choose_spec⟩, _, add_nonneg
    hf.2.2.choose_spec.1 hg.2.2.choose_spec.1, fun z ↦ (abs_add_le _ _).trans (add_le_add
    (hf.2.2.choose_spec.2 z) (hg.2.2.choose_spec.2 z))⟩
private lemma HasReg.sub {p f g} (hf : HasReg p f) (hg : HasReg p g) :
    HasReg p (fun z ↦ f z - g z) :=
  ⟨hf.1.sub hg.1, ⟨_, hf.2.1.choose_spec.sub hg.2.1.choose_spec⟩, _, add_nonneg
    hf.2.2.choose_spec.1 hg.2.2.choose_spec.1, fun z ↦ (abs_sub _ _).trans (add_le_add
    (hf.2.2.choose_spec.2 z) (hg.2.2.choose_spec.2 z))⟩
private lemma HasReg.mul {p f g} (hf : HasReg p f) (hg : HasReg p g) :
    HasReg p (fun z ↦ f z * g z) := by
  rcases hf with ⟨cf, ⟨Lf, hLf⟩, Bf, hBf0, hBf⟩; rcases hg with ⟨cg, ⟨Lg, hLg⟩, Bg, hBg0, hBg⟩
  refine ⟨cf.mul cg, ⟨⟨Lf * Bg + Bf * Lg, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y
    ↦ ?_⟩, Bf * Bg, mul_nonneg hBf0 hBg0, fun z ↦ abs_mul (f z) (g z) ▸ mul_le_mul (hBf z)
      (hBg z) (abs_nonneg _) hBf0⟩
  have df := hLf.dist_le_mul x y; have dg := hLg.dist_le_mul x y
  simp only [Real.dist_eq] at df dg ⊢
  calc |f x * g x - f y * g y| = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| :=
        (abs_add_le _ _).trans_eq (by simp only [abs_mul])
    _ ≤ (Lf * dist x y) * Bg + Bf * (Lg * dist x y) := add_le_add (mul_le_mul df (hBg x)
        (abs_nonneg _) (by positivity)) (mul_le_mul (hBf y) dg (abs_nonneg _) hBf0)
    _ = ((Lf : ℝ) * Bg + Bf * Lg) * dist x y := by ring
private lemma HasReg.div_of_ge {p f g} {δ : ℝ} (hδ : 0 < δ) (hf : HasReg p f)
    (hg : HasReg p g) (hge : ∀ z, δ ≤ g z) : HasReg p (fun z ↦ f z / g z) := by
  rcases hg with ⟨hg1, ⟨Lg, hLg⟩, _, _, _⟩
  have hinv : HasReg p (fun z ↦ (g z)⁻¹) :=
    ⟨hg1.inv fun z ↦ (hδ.trans_le (hge z)).ne', ⟨⟨Lg / (δ * δ), by positivity⟩,
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hgx := hδ.trans_le (hge x); have hgy := hδ.trans_le (hge y)
        have dg := hLg.dist_le_mul x y; simp only [Real.dist_eq] at dg ⊢
        change |(g x)⁻¹ - (g y)⁻¹| ≤ ((Lg : ℝ) / (δ * δ)) * dist x y
        rw [inv_sub_inv hgx.ne' hgy.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hgx hgy)]
        exact ((div_le_div_of_nonneg_right dg (mul_pos hgx hgy).le).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hδ)
            (mul_le_mul (hge x) (hge y) hδ.le hgx.le))).trans_eq (by ring)⟩,
      1 / δ, by positivity, fun z ↦ by
        simpa [abs_of_pos (inv_pos.mpr (hδ.trans_le (hge z))), one_div] using
          one_div_le_one_div_of_le hδ (hge z)⟩
  simpa only [div_eq_mul_inv] using hf.mul hinv
private lemma HasReg.of_lip_bdd {f : StateParamSpace → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z, |f z| ≤ B) : HasReg 0 f :=
  ⟨contDiff_zero.mpr hL.continuous, ⟨L, hL⟩, B, hB0, hB⟩

private lemma hasReg_assembleCoord {p} {y : Fin 6 → StateParamSpace → ℝ}
    {a : Fin 15 → StateParamSpace → ℝ} {auxG auxS : StateParamSpace → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ i, HasReg p (y i)) (ha : ∀ j, HasReg p (a j)) (hG : HasReg p auxG)
    (hS : HasReg p auxS) (h40 : ∀ z, δ ≤ a 4 z + y 0 z) (h61 : ∀ z, δ ≤ a 6 z + y 1 z)
    (k : Fin 6) : HasReg p (fun z ↦ assembleCoord (y · z) (a · z) (auxG z) (auxS z) k) := by
  have upN := (ha 3).mul ((hy 0).div_of_ge hδ ((ha 4).add (hy 0)) h40)
  have upC := (ha 5).mul ((hy 1).div_of_ge hδ ((ha 6).add (hy 1)) h61)
  fin_cases k <;> [exact ((ha 0).mul ((ha 1).sub (hy 0))).sub (upN.mul (hy 4));
    exact ((ha 0).mul ((ha 2).sub (hy 1))).sub (upC.mul (hy 4));
    exact (upN.sub ((ha 12).mul hG)).sub (((ha 10).mul hG).mul (hy 2));
    exact (upC.sub (((ha 9).mul ((ha 12).mul hG)).add ((ha 13).mul hS))).sub
      (((ha 10).mul hG).mul (hy 3));
    exact (((ha 10).mul hG).mul (hy 4)).sub (((ha 0).add (ha 14)).mul (hy 4));
    exact (((ha 11).mul hS).mul (hy 4)).sub ((ha 0).mul (hy 5))]

private noncomputable def stateCoordL (i : Fin 6) : StateParamSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 15)))
private noncomputable def paramCoordL (j : Fin 15) : StateParamSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 15)))
private lemma lip_coordL {n : ℕ} (P : StateParamSpace →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (i : Fin n) :
    LipschitzWith 1 ((EuclideanSpace.proj (𝕜 := ℝ) i).comp P) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (PiLp.norm_apply_le _ i).trans (hP _)
private lemma lip_stateCoord (i : Fin 6) : LipschitzWith 1 (stateCoordL i) :=
  lip_coordL _ (fun z ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg z)).mp
    (WithLp.prod_norm_sq_eq_of_L2 z ▸ le_add_of_nonneg_right (sq_nonneg _))) i
private lemma lip_paramCoord (j : Fin 15) : LipschitzWith 1 (paramCoordL j) :=
  lip_coordL _ (fun z ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg z)).mp
    (WithLp.prod_norm_sq_eq_of_L2 z ▸ le_add_of_nonneg_left (sq_nonneg _))) j

/-- Existence of a global Lipschitz constant for `clampedConstField M K` when $1 < M$ and
$0 \le K$. -/
theorem exists_lipschitzWith_clampedConstField {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) :
    ∃ L : ℝ≥0, LipschitzWith L (clampedConstField M K) := by
  have hM0 : 0 < M := zero_lt_one.trans hM; have hinv0 : 0 < 1 / M := one_div_pos.mpr hM0
  let y i z := clampState K (stateCoordL i z); let a j z := clampParam M (paramCoordL j z)
  have hlY i : LipschitzWith 1 (y i) := by
    simpa only [one_mul, comp_def] using (lipschitzWith_one_clampState K).comp (lip_stateCoord i)
  have hlA j : LipschitzWith 1 (a j) := by
    simpa only [one_mul, comp_def] using (lipschitzWith_one_clampParam M).comp (lip_paramCoord j)
  have hY i := HasReg.of_lip_bdd (hlY i) hK fun z ↦
    (abs_of_nonneg (clampState_mem_Icc hK _).1).trans_le (clampState_mem_Icc hK _).2
  have hA j := HasReg.of_lip_bdd (hlA j) hM0.le fun z ↦
    (abs_of_nonneg (hinv0.le.trans (clampParam_mem_Icc hM _).1)).trans_le
      (clampParam_mem_Icc hM _).2
  have hAuxG := HasReg.of_lip_bdd (L := ⟨6 * M, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      change |auxA (a 7 z₁) (y 3 z₁) (a 8 z₁) (y 2 z₁) -
        auxA (a 7 z₂) (y 3 z₂) (a 8 z₂) (y 2 z₂)| ≤ (6 * M) * dist z₁ z₂
      have := (hlA 7).dist_le_mul z₁ z₂; have := (hlA 8).dist_le_mul z₁ z₂
      have := (hlY 3).dist_le_mul z₁ z₂; have := (hlY 2).dist_le_mul z₁ z₂
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at *
      refine (abs_auxA_sub_auxA_le hinv0 (clampParam_mem_Icc hM _).1 (clampParam_mem_Icc hM _).1
        (clampParam_mem_Icc hM _).1 (clampParam_mem_Icc hM _).1).trans ?_
      rw [← add_div, div_le_iff₀ hinv0,
        show 6 * M * dist z₁ z₂ * (1 / M) = 6 * dist z₁ z₂ by field_simp [hM0.ne']]; linarith)
    zero_le_one fun _ ↦ (abs_of_nonneg (auxA_nonneg _ _ _ _)).trans_le (auxA_le_one _ _ _ _)
  obtain ⟨_, ⟨L92, hL92⟩, _, _, _⟩ := (hA 9).mul (hY 2)
  have hAuxS := HasReg.of_lip_bdd (L := ⟨2 * (2 + L92) * M, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      change |auxA (a 7 z₁) (y 3 z₁) (a 9 z₁ * max (y 2 z₁) 0) (y 3 z₁) -
        auxA (a 7 z₂) (y 3 z₂) (a 9 z₂ * max (y 2 z₂) 0) (y 3 z₂)| ≤
        (2 * (2 + (L92 : ℝ)) * M) * dist z₁ z₂
      rw [max_eq_left (clampState_mem_Icc hK _).1, max_eq_left (clampState_mem_Icc hK _).1]
      have := (hlA 7).dist_le_mul z₁ z₂; have := (hlY 3).dist_le_mul z₁ z₂
      have := hL92.dist_le_mul z₁ z₂; simp only [Real.dist_eq, NNReal.coe_one, one_mul] at *
      refine (abs_auxA_sub_auxA_same_le hinv0 (clampParam_mem_Icc hM _).1
        (clampParam_mem_Icc hM _).1).trans ?_
      rw [div_le_iff₀ hinv0, show 2 * (2 + (L92 : ℝ)) * M * dist z₁ z₂ * (1 / M) =
        2 * (2 + (L92 : ℝ)) * dist z₁ z₂ by field_simp [hM0.ne']]; linarith)
    zero_le_one fun _ ↦ (abs_of_nonneg (auxA_nonneg _ _ _ _)).trans_le (auxA_le_one _ _ _ _)
  have hcoord k : ∃ Lk : ℝ≥0, LipschitzWith Lk (fun z ↦ clampedConstField M K z k) := by
    obtain ⟨_, ⟨Lk, hLk⟩, _⟩ := hasReg_assembleCoord hinv0 hY hA hAuxG hAuxS
      (fun _ ↦ (add_le_add (clampParam_mem_Icc hM _).1 (clampState_mem_Icc hK _).1).trans_eq'
        (add_zero _))
      (fun _ ↦ (add_le_add (clampParam_mem_Icc hM _).1 (clampState_mem_Icc hK _).1).trans_eq'
        (add_zero _)) k
    exact ⟨Lk, fun z₁ z₂ ↦ by dsimp only; rw [clampedConstField_eq_assembleCoord,
      clampedConstField_eq_assembleCoord]; exact hLk z₁ z₂⟩
  refine ⟨∑ k : Fin 6, (hcoord k).choose, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, NNReal.coe_sum, ← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) dist_nonneg),
    EuclideanSpace.real_norm_sq_eq]
  exact ((Finset.sum_le_sum fun k _ ↦ (by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      simpa [Real.dist_eq] using (hcoord k).choose_spec.dist_le_mul z₁ z₂) 2)).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
      mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).trans_eq (by rw [Finset.sum_mul])

/-- Global Lipschitz constant for `clampedConstField M K` on `StateParamSpace`. -/
noncomputable def clampedFieldLipConst (M K : ℝ) : ℝ≥0 :=
  @dite _ (1 < M ∧ 0 ≤ K) (Classical.propDecidable _)
    (fun h ↦ (exists_lipschitzWith_clampedConstField h.1 h.2).choose) (fun _ ↦ 0)
/-- Global Lipschitz continuity of `clampedConstField M K` for $1 < M$ and $0 \le K$. -/
theorem lipschitzWith_clampedConstField {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) :
    LipschitzWith (clampedFieldLipConst M K) (clampedConstField M K) := by
  rw [clampedFieldLipConst]; split_ifs with h
  · exact (exists_lipschitzWith_clampedConstField hM hK).choose_spec
  · exact absurd ⟨hM, hK⟩ h
/-- Coordinatewise global Lipschitz continuity of `clampedConstField M K` for $1 < M$ and
$0 \le K$. -/
theorem lipschitzWith_clampedConstField_coord {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) (k : Fin 6) :
    LipschitzWith (clampedFieldLipConst M K) (fun z ↦ clampedConstField M K z k) := by
  rw [← lipschitzOnWith_univ]
  exact ((lipschitzWith_clampedConstField hM hK).lipschitzOnWith (s := univ)).euclidean_coord k
end ClampedField

/-! ## 2. Globally Lipschitz $C^1$ Quadratic-Shoulder Clamp (`smoothShoulder`) -/

section SmoothShoulder
/-- $C^1$ quadratic-shoulder clamping function coinciding with the identity on $[a, b]$ and
taking constant values $a - \delta / 2$ below $a - \delta$ and $b + \delta / 2$ above
$b + \delta$. -/
noncomputable def smoothShoulder (a b δ x : ℝ) : ℝ :=
  if x ≤ a - δ then a - δ / 2 else if x ≤ a then a + (x - a) + (x - a) ^ 2 / (2 * δ)
  else if x ≤ b then x else if x ≤ b + δ then b + (x - b) - (x - b) ^ 2 / (2 * δ) else b + δ / 2

private noncomputable def shoulderDeriv (a b δ x : ℝ) : ℝ :=
  if x ≤ a - δ then 0 else if x ≤ a then 1 + (x - a) / δ
  else if x ≤ b then 1 else if x ≤ b + δ then 1 - (x - b) / δ else 0

private lemma hasC1_ite_le {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : (∀ x, HasDerivAt f (f' x) x) ∧ Continuous f')
    (hg : (∀ x, HasDerivAt g (g' x) x) ∧ Continuous g') (hval : f c = g c) (hder : f' c = g' c) :
    (∀ x, HasDerivAt (fun y ↦ if y ≤ c then f y else g y) (if x ≤ c then f' x else g' x) x) ∧
      Continuous (fun x ↦ if x ≤ c then f' x else g' x) := by
  refine ⟨fun x ↦ ?_, Continuous.if_le hf.2 hg.2 continuous_id continuous_const fun _ h ↦ h ▸ hder⟩
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact (hf.1 x).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hy).le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine ((hf.1 x).hasDerivWithinAt.congr
      (fun _ hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hy) h) (by simp)).union ?_
    rw [hder]; refine (hg.1 x).hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [hval])
    by_cases hyx : y ≤ x
    · simp [le_antisymm hyx (mem_Ici.mp hy), hval]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hyx
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    exact (hg.1 x).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (mem_Ioi.mp hy).not_ge)

private lemma hasDerivAt_quad (a s δ x : ℝ) (hδ : 0 < δ) :
    HasDerivAt (fun y ↦ a + (y - a) + s * ((y - a) ^ 2 / (2 * δ))) (1 + s * ((x - a) / δ)) x := by
  convert (((hasDerivAt_id x).sub_const a).const_add a).add (((((hasDerivAt_id x).sub_const
    a).mul ((hasDerivAt_id x).sub_const a)).div_const (2 * δ)).const_mul s) using 1 <;>
    [ext y; dsimp]
  · simp [sq]
  · field_simp [hδ.ne']; ring

private lemma hasC1_smoothShoulder {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    (∀ x, HasDerivAt (smoothShoulder a b δ) (shoulderDeriv a b δ x) x) ∧
      Continuous (shoulderDeriv a b δ) := by
  have hR : ∀ y, HasDerivAt (fun z ↦ b + (z - b) - (z - b) ^ 2 / (2 * δ)) (1 - (y - b) / δ) y :=
    fun y ↦ by simpa [sub_eq_add_neg] using hasDerivAt_quad b (-1) δ y hδ
  have hL : ∀ y, HasDerivAt (fun z ↦ a + (z - a) + (z - a) ^ 2 / (2 * δ)) (1 + (y - a) / δ) y :=
    fun y ↦ by simpa using hasDerivAt_quad a 1 δ y hδ
  have hs4 := hasC1_ite_le ⟨hR, by continuity⟩
    ⟨fun y ↦ hasDerivAt_const y (b + δ / 2), continuous_const⟩ (c := b + δ)
    (by field_simp [hδ.ne']; ring) (by field_simp [hδ.ne']; ring)
  have hs3 := hasC1_ite_le ⟨hasDerivAt_id, continuous_const⟩ hs4 (c := b)
    (by simp [hδ.le]) (by simp [hδ.le])
  have hs2 := hasC1_ite_le ⟨hL, by continuity⟩ hs3 (c := a) (by simp [hab]) (by simp [hab])
  exact hasC1_ite_le ⟨fun y ↦ hasDerivAt_const y (a - δ / 2), continuous_const⟩ hs2 (c := a - δ)
    (by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : a - δ ≤ a) h]
        field_simp [hδ.ne']; ring)
    (by rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : a - δ ≤ a) h]
        field_simp [hδ.ne']; ring)

private lemma shoulderDeriv_mem {a b δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    shoulderDeriv a b δ x ∈ Icc 0 1 := by
  dsimp only [shoulderDeriv]; split_ifs with h1 _ h3 _
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1; exact ⟨by linarith [(le_div_iff₀ hδ).mpr (by linarith : -1 * δ ≤ x - a)],
      by linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : x - a ≤ 0) hδ.le]⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h3; exact ⟨by linarith [(div_le_one hδ).mpr (by linarith : x - b ≤ δ)],
      by linarith [div_nonneg (by linarith : 0 ≤ x - b) hδ.le]⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hasReg_smoothShoulder {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothShoulder a b δ) ∧ LipschitzWith 1 (smoothShoulder a b δ) ∧
      ∀ x, smoothShoulder a b δ x ∈ Icc (a - δ / 2) (b + δ / 2) := by
  have h := hasC1_smoothShoulder hab hδ
  have hc : ContDiff ℝ 1 (smoothShoulder a b δ) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (h.1 x).differentiableAt, h.2.congr fun x ↦ (h.1 x).deriv.symm⟩
  have hl : LipschitzWith 1 (smoothShoulder a b δ) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (h.1 x).differentiableAt) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, (h.1 x).deriv,
        abs_of_nonneg (shoulderDeriv_mem hδ x).1]; exact (shoulderDeriv_mem hδ x).2
  have hm : Monotone (smoothShoulder a b δ) := monotone_of_deriv_nonneg
    (fun y ↦ (h.1 y).differentiableAt) fun y ↦ (h.1 y).deriv.symm ▸ (shoulderDeriv_mem hδ y).1
  refine ⟨hc, hl, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (ite_eq_left_iff.mpr fun h ↦ absurd (min_le_right x (a - δ)) h :
      smoothShoulder a b δ (min x (a - δ)) = a - δ / 2) ▸ hm (min_le_left _ _)
  · exact (by rw [smoothShoulder]; split_ifs <;> linarith [le_max_right x (b + δ + 1)] :
      smoothShoulder a b δ (max x (b + δ + 1)) = b + δ / 2) ▸ hm (le_max_left _ _)

private lemma smoothShoulder_eq_self {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc a b) :
    smoothShoulder a b δ x = x := by
  rw [smoothShoulder, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hx.1])]
  by_cases hxa : x ≤ a
  · obtain rfl := le_antisymm hxa hx.1; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxa, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
end SmoothShoulder

/-! ## 3. Finite Pairwise-Disjoint Borel Partition and Globally Lipschitz $C^1$ Extensions -/

section Partition
/-- Three-branch classifier on $\mathbb{R}$: `0` on $(-\infty, a]$, `1` on $(a, b)$, `2` on
$[b, +\infty)$. -/
noncomputable def intervalBranch (a b x : ℝ) : Fin 3 :=
  if x ≤ a then 0 else if x < b then 1 else 2
/-- Borel interval piece on $\mathbb{R}$ corresponding to each branch `i : Fin 3`. -/
noncomputable def branchSet (a b : ℝ) : Fin 3 → Set ℝ | 0 => Iic a | 1 => Ioo a b | 2 => Ici b
/-- Globally Lipschitz $C^1$ extension on $\mathbb{R}$ agreeing with $\max(a, \min(b, \cdot))$ on
`branchSet a b i`. -/
noncomputable def branchSmoothExt (a b δ : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ a | 1 => smoothShoulder a b δ | 2 => fun _ ↦ b

private lemma ite_fin3_eq_iff (P Q : Prop) [Decidable P] [Decidable Q] (r : Fin 3) :
    (if P then (0 : Fin 3) else if Q then 1 else 2) = r ↔
      match r with | 0 => P | 1 => ¬P ∧ Q | 2 => ¬P ∧ ¬Q := by
  fin_cases r <;> split_ifs <;> simp_all
private lemma mem_branchSet_iff {a b x : ℝ} (hab : a < b) {i : Fin 3} :
    x ∈ branchSet a b i ↔ intervalBranch a b x = i := by
  rw [intervalBranch, ite_fin3_eq_iff]
  fin_cases i <;> simp only [branchSet, mem_Iic, mem_Ioo, mem_Ici, not_le, not_lt]
  exact ⟨fun h ↦ ⟨hab.trans_le h, h⟩, fun h ↦ h.2⟩
private lemma branchSmoothExt_mem_Icc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (i : Fin 3)
    (x : ℝ) : branchSmoothExt a b δ i x ∈ Icc (a - δ / 2) (b + δ / 2) := by
  fin_cases i <;> [exact ⟨by change a - δ / 2 ≤ a; linarith, by change a ≤ b + δ / 2; linarith⟩;
    exact (hasReg_smoothShoulder hab hδ).2.2 x;
    exact ⟨by change a - δ / 2 ≤ b; linarith, by change b ≤ b + δ / 2; linarith⟩]
private lemma branchSmoothExt_eq_max_min {a b δ x : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {i : Fin 3}
    (hx : x ∈ branchSet a b i) : branchSmoothExt a b δ i x = max a (min b x) := by
  fin_cases i
  · change x ≤ a at hx; change a = _; rw [min_eq_right (hx.trans hab), max_eq_left hx]
  · change a < x ∧ x < b at hx; change smoothShoulder a b δ x = _
    rw [smoothShoulder_eq_self hδ ⟨hx.1.le, hx.2.le⟩, min_eq_right hx.2.le, max_eq_right hx.1.le]
  · change b ≤ x at hx; change b = _; rw [min_eq_left hx, max_eq_right hab]

/-- Three-regime classifier for the Droop–Liebig growth cutoff $\mathbb{A}(a, b, c, d)$. -/
noncomputable def growthRegime (a b c d : ℝ) : Fin 3 :=
  if b ≤ a ∨ d ≤ c then 0 else if c * b ≤ a * d then 1 else 2
/-- Borel subset of $\mathbb{R}^4$ corresponding to each branch of `growthRegime`. -/
noncomputable def growthRegimeSet : Fin 3 → Set (ℝ × ℝ × ℝ × ℝ)
  | 0 => {q | q.2.1 ≤ q.1} ∪ {q | q.2.2.2 ≤ q.2.2.1}
  | 1 => {q | q.1 < q.2.1} ∩ {q | q.2.2.1 < q.2.2.2} ∩ {q | q.2.2.1 * q.2.1 ≤ q.1 * q.2.2.2}
  | 2 => {q | q.1 < q.2.1} ∩ {q | q.2.2.1 < q.2.2.2} ∩ {q | q.1 * q.2.2.2 < q.2.2.1 * q.2.1}
/-- Three-regime classifier for the mucilage secretion cutoff $\mathbb{A}(a, b, c, b)$. -/
noncomputable def secretionRegime (a b c : ℝ) : Fin 3 :=
  if b ≤ a ∨ b ≤ c then 0 else if c ≤ a then 1 else 2
/-- Borel subset of $\mathbb{R}^3$ corresponding to each branch of `secretionRegime`. -/
noncomputable def secretionRegimeSet : Fin 3 → Set (ℝ × ℝ × ℝ)
  | 0 => {q | q.2.1 ≤ q.1} ∪ {q | q.2.1 ≤ q.2.2}
  | 1 => {q | q.1 < q.2.1} ∩ {q | q.2.2 < q.2.1} ∩ {q | q.2.2 ≤ q.1}
  | 2 => {q | q.1 < q.2.1} ∩ {q | q.2.2 < q.2.1} ∩ {q | q.1 < q.2.2}

private lemma mem_growthRegimeSet_iff (q : ℝ × ℝ × ℝ × ℝ) (r : Fin 3) :
    q ∈ growthRegimeSet r ↔ growthRegime q.1 q.2.1 q.2.2.1 q.2.2.2 = r := by
  rw [growthRegime, ite_fin3_eq_iff]; fin_cases r <;>
    simp only [growthRegimeSet, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_le]
private lemma mem_secretionRegimeSet_iff (q : ℝ × ℝ × ℝ) (r : Fin 3) :
    q ∈ secretionRegimeSet r ↔ secretionRegime q.1 q.2.1 q.2.2 = r := by
  rw [secretionRegime, ite_fin3_eq_iff]; fin_cases r <;>
    simp only [secretionRegimeSet, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_le]

private lemma auxA_pos_min {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d) :
    auxA a b c d = min (1 - a / b) (1 - c / d) := by
  have hb := ha.trans_lt hab; have hd := hc.trans_lt hcd
  rw [auxA_eq_min_of_pos ha hb hc hd, max_eq_left (sub_nonneg.mpr ((div_le_one hb).mpr hab.le)),
    max_eq_left (sub_nonneg.mpr ((div_le_one hd).mpr hcd.le))]
private lemma auxA_eq_of_mem_growthRegimeSet {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) {r : Fin 3}
    (hr : (a, b, c, d) ∈ growthRegimeSet r) :
    auxA a b c d = match r with | 0 => 0 | 1 => 1 - a / b | 2 => 1 - c / d := by
  fin_cases r
  · exact hr.elim (auxA_eq_zero_of_le_left ha) (auxA_eq_zero_of_le_right hc)
  · rcases hr with ⟨⟨hab, hcd⟩, hmul⟩; rw [auxA_pos_min ha.le hc.le hab hcd]
    exact min_eq_left (by linarith [(div_le_div_iff₀ (hc.trans hcd) (ha.trans hab)).mpr hmul])
  · rcases hr with ⟨⟨hab, hcd⟩, hmul⟩; rw [auxA_pos_min ha.le hc.le hab hcd]
    exact min_eq_right (by linarith [(div_le_div_iff₀ (ha.trans hab) (hc.trans hcd)).mpr hmul.le])
private lemma auxA_eq_of_mem_secretionRegimeSet {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {r : Fin 3}
    (hr : (a, b, c) ∈ secretionRegimeSet r) :
    auxA a b c b = match r with | 0 => 0 | 1 => 1 - a / b | 2 => 1 - c / b := by
  fin_cases r
  · rcases le_or_gt b a with hba | hab
    · exact auxA_eq_zero_of_le_left ha hba
    · exact hr.elim (fun hba ↦ absurd hba hab.not_ge)
        (fun hbc ↦ auxA_eq_zero_of_le_right ((ha.trans hab).trans_le hbc) hbc)
  · rcases hr with ⟨⟨hab, hcb⟩, hca⟩; rw [auxA_pos_min ha.le hc hab hcb]
    exact min_eq_left (by linarith [div_le_div_of_nonneg_right hca (ha.trans hab).le])
  · rcases hr with ⟨⟨hab, hcb⟩, hac⟩; rw [auxA_pos_min ha.le hc hab hcb]
    exact min_eq_right (by linarith [div_le_div_of_nonneg_right hac.le (ha.trans hab).le])

/-- Index structure for the finite pairwise-disjoint Borel partition of `StateParamSpace`. -/
@[ext] structure PieceIdx where
  /-- Coordinate interval branch indices on $\mathbb{R}^6$. -/
  stateBranch : Fin 6 → Fin 3
  /-- Coordinate interval branch indices on $\mathbb{R}^{15}$. -/
  paramBranch : Fin 15 → Fin 3
  /-- Regime index for the Droop–Liebig growth cutoff. -/
  growthBranch : Fin 3
  /-- Regime index for the mucilage secretion cutoff. -/
  secretionBranch : Fin 3

/-- Finite type instance on `PieceIdx`. -/
noncomputable instance instFintypePieceIdx : Fintype PieceIdx :=
  let _ : Finite PieceIdx := Finite.of_equiv ((Fin 6 → Fin 3) × (Fin 15 → Fin 3) × Fin 3 × Fin 3)
    ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩, fun i ↦ (i.1, i.2, i.3, i.4),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  Fintype.ofFinite PieceIdx

/-- Total classifier assigning each `z : StateParamSpace` to its partition index in `PieceIdx`. -/
noncomputable def pieceIdxOf (M K : ℝ) (z : StateParamSpace) : PieceIdx where
  stateBranch i := intervalBranch 0 K ((WithLp.ofLp z).1 i)
  paramBranch j := intervalBranch (1 / M) M ((WithLp.ofLp z).2 j)
  growthBranch := growthRegime (clampParam M ((WithLp.ofLp z).2 7))
    (clampState K ((WithLp.ofLp z).1 3)) (clampParam M ((WithLp.ofLp z).2 8))
    (clampState K ((WithLp.ofLp z).1 2))
  secretionBranch := secretionRegime (clampParam M ((WithLp.ofLp z).2 7))
    (clampState K ((WithLp.ofLp z).1 3))
    (clampParam M ((WithLp.ofLp z).2 9) * clampState K ((WithLp.ofLp z).1 2))

/-- Borel partition piece in `StateParamSpace` indexed by `idx : PieceIdx`. -/
noncomputable def pieceSet (M K : ℝ) (idx : PieceIdx) : Set StateParamSpace :=
  (⋂ i, stateCoordL i ⁻¹' branchSet 0 K (idx.stateBranch i)) ∩
  (⋂ j, paramCoordL j ⁻¹' branchSet (1 / M) M (idx.paramBranch j)) ∩
  ((fun z ↦ (clampParam M (paramCoordL 7 z), clampState K (stateCoordL 3 z),
    clampParam M (paramCoordL 8 z), clampState K (stateCoordL 2 z))) ⁻¹'
    growthRegimeSet idx.growthBranch) ∩
  ((fun z ↦ (clampParam M (paramCoordL 7 z), clampState K (stateCoordL 3 z),
    clampParam M (paramCoordL 9 z) * clampState K (stateCoordL 2 z))) ⁻¹'
    secretionRegimeSet idx.secretionBranch)

/-- Borel measurability of every partition piece `pieceSet M K idx`. -/
theorem measurableSet_pieceSet (M K : ℝ) (idx : PieceIdx) : MeasurableSet (pieceSet M K idx) := by
  have cY i := (lip_stateCoord i).continuous; have cA j := (lip_paramCoord j).continuous
  have cCP j := (lipschitzWith_one_clampParam M).continuous.comp (cA j)
  have cCS i := (lipschitzWith_one_clampState K).continuous.comp (cY i)
  have hb a b (r : Fin 3) : MeasurableSet (branchSet a b r) := by
    fin_cases r <;> [exact measurableSet_Iic; exact measurableSet_Ioo; exact measurableSet_Ici]
  have hg : MeasurableSet (growthRegimeSet idx.growthBranch) := by
    rcases idx with ⟨_, _, r, _⟩; fin_cases r <;>
      [exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.union
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet;
       exact ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet).inter
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet;
       exact ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet).inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet]
  have hs : MeasurableSet (secretionRegimeSet idx.secretionBranch) := by
    rcases idx with ⟨_, _, _, r⟩; fin_cases r <;>
      [exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.union
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet;
       exact ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet).inter
        (isClosed_le (by fun_prop) (by fun_prop)).measurableSet;
       exact ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet).inter
        (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet]
  exact (((MeasurableSet.iInter fun i ↦ (hb 0 K _).preimage (cY i).measurable).inter
    (MeasurableSet.iInter fun j ↦ (hb (1 / M) M _).preimage (cA j).measurable)).inter
    (hg.preimage ((cCP 7).prodMk ((cCS 3).prodMk ((cCP 8).prodMk (cCS 2)))).measurable)).inter
    (hs.preimage ((cCP 7).prodMk ((cCS 3).prodMk ((cCP 9).mul (cCS 2)))).measurable)
/-- Exact equivalence `z ∈ pieceSet M K idx ↔ pieceIdxOf M K z = idx` for $1 < M$ and
$1 / M \le K$. -/
theorem mem_pieceSet_iff {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) {z : StateParamSpace}
    {idx : PieceIdx} : z ∈ pieceSet M K idx ↔ pieceIdxOf M K z = idx := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  simp only [pieceSet, mem_inter_iff, mem_iInter, mem_preimage,
    mem_branchSet_iff ((one_div_pos.mpr hM0).trans_le hK),
    mem_branchSet_iff (((div_lt_one hM0).mpr hM).trans hM), mem_growthRegimeSet_iff,
    mem_secretionRegimeSet_iff, pieceIdxOf, PieceIdx.ext_iff, funext_iff, and_assoc]; rfl
/-- Coverage of `StateParamSpace` by `pieceSet M K` when $1 < M$ and $1 / M \le K$. -/
theorem exists_mem_pieceSet {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (z : StateParamSpace) :
    ∃ idx : PieceIdx, z ∈ pieceSet M K idx :=
  ⟨pieceIdxOf M K z, (mem_pieceSet_iff hM hK).mpr rfl⟩
/-- Union identity `(⋃ idx, pieceSet M K idx) = univ` for $1 < M$ and $1 / M \le K$. -/
theorem iUnion_pieceSet {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    (⋃ idx : PieceIdx, pieceSet M K idx) = univ :=
  eq_univ_iff_forall.mpr fun z ↦ mem_iUnion.mpr (exists_mem_pieceSet hM hK z)
/-- Pairwise disjointness of `pieceSet M K` for $1 < M$ and $1 / M \le K$. -/
theorem pairwise_disjoint_pieceSet {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    Pairwise (Disjoint on pieceSet M K) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hzi hzj ↦
    hij (((mem_pieceSet_iff hM hK).mp hzi).symm.trans ((mem_pieceSet_iff hM hK).mp hzj))

private noncomputable def extState (M K : ℝ) (idx : PieceIdx) (i : Fin 6) (z : StateParamSpace) :
    ℝ := branchSmoothExt 0 K (1 / (2 * M)) (idx.stateBranch i) (stateCoordL i z)
private noncomputable def extParam (M : ℝ) (idx : PieceIdx) (j : Fin 15) (z : StateParamSpace) :
    ℝ := branchSmoothExt (1 / M) M (1 / (2 * M)) (idx.paramBranch j) (paramCoordL j z)
private noncomputable def extQuota (M K : ℝ) (idx : PieceIdx) (i : Fin 6) (z : StateParamSpace) :
    ℝ :=
  branchSmoothExt (1 / M) (max K (1 / M)) (1 / (2 * M)) (idx.stateBranch i) (stateCoordL i z)
private noncomputable def auxGExt (M K : ℝ) (idx : PieceIdx) (z : StateParamSpace) : ℝ :=
  match idx.growthBranch with
  | 0 => 0 | 1 => 1 - extParam M idx 7 z / extQuota M K idx 3 z
  | 2 => 1 - extParam M idx 8 z / extQuota M K idx 2 z
private noncomputable def auxSExt (M K : ℝ) (idx : PieceIdx) (z : StateParamSpace) : ℝ :=
  match idx.secretionBranch with
  | 0 => 0 | 1 => 1 - extParam M idx 7 z / extQuota M K idx 3 z
  | 2 => 1 - (extParam M idx 9 z * extState M K idx 2 z) / extQuota M K idx 3 z

/-- Globally Lipschitz $C^1$ extension $\widetilde{F}_k^{\mathrm{idx}}$ on `StateParamSpace`
agreeing with coordinate `k` of `clampedConstField M K` on `pieceSet M K idx`. -/
noncomputable def pieceFieldExt (M K : ℝ) (k : Fin 6) (idx : PieceIdx) (z : StateParamSpace) :
    ℝ :=
  assembleCoord (extState M K idx · z) (extParam M idx · z) (auxGExt M K idx z)
    (auxSExt M K idx z) k

private lemma hasReg_branchComp {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (br : Fin 3)
    (L : StateParamSpace →L[ℝ] ℝ) (hL : LipschitzWith 1 L) :
    HasReg 1 (fun z ↦ branchSmoothExt a b δ br (L z)) :=
  have hs := hasReg_smoothShoulder hab hδ
  ⟨(by fin_cases br <;> [exact contDiff_const; exact hs.1; exact contDiff_const] :
      ContDiff ℝ 1 _).comp L.contDiff,
   ⟨1, by simpa only [one_mul, comp_def] using
     (by fin_cases br <;> [exact (LipschitzWith.const a).weaken zero_le_one; exact hs.2.1;
       exact (LipschitzWith.const b).weaken zero_le_one] :
       LipschitzWith 1 (branchSmoothExt a b δ br)).comp hL⟩,
   |a - δ / 2| + |b + δ / 2|, by positivity, fun z ↦ by
     rcases branchSmoothExt_mem_Icc hab hδ br (L z) with ⟨h1, h2⟩
     exact abs_le.mpr ⟨by linarith [neg_abs_le (a - δ / 2), abs_nonneg (b + δ / 2)],
       by linarith [le_abs_self (b + δ / 2), abs_nonneg (a - δ / 2)]⟩⟩

private lemma hasReg_pieceFieldExt {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (k : Fin 6)
    (idx : PieceIdx) : HasReg 1 (pieceFieldExt M K k idx) := by
  have hM0 : 0 < M := zero_lt_one.trans hM; have hK0 : 0 ≤ K := (one_div_pos.mpr hM0).le.trans hK
  have hinvM : 1 / M ≤ M := (((div_lt_one hM0).mpr hM).trans hM).le
  have hδ : 0 < 1 / (2 * M) := by positivity
  have hδQ : 0 < 3 / (4 * M) := by positivity
  have cy i := hasReg_branchComp hK0 hδ (idx.stateBranch i) (stateCoordL i) (lip_stateCoord i)
  have ca j := hasReg_branchComp hinvM hδ (idx.paramBranch j) (paramCoordL j) (lip_paramCoord j)
  have cq i := hasReg_branchComp (le_max_right K (1 / M)) hδ (idx.stateBranch i)
    (stateCoordL i) (lip_stateCoord i)
  have hgeU j i z : 1 / (2 * M) ≤ extParam M idx j z + extState M K idx i z := by
    have := (branchSmoothExt_mem_Icc hinvM hδ (idx.paramBranch j) (paramCoordL j z)).1
    have := (branchSmoothExt_mem_Icc hK0 hδ (idx.stateBranch i) (stateCoordL i z)).1
    change _ ≤ branchSmoothExt _ _ _ _ _ + branchSmoothExt _ _ _ _ _
    linarith [show 1 / M - (1 / (2 * M)) / 2 + (0 - (1 / (2 * M)) / 2) = 1 / (2 * M) by
      field_simp [hM0.ne']; ring]
  have hgeQ i z : 3 / (4 * M) ≤ extQuota M K idx i z := by
    have := (branchSmoothExt_mem_Icc (le_max_right K (1 / M)) hδ
      (idx.stateBranch i) (stateCoordL i z)).1
    change _ ≤ branchSmoothExt _ _ _ _ _
    linarith [show 1 / M - (1 / (2 * M)) / 2 = 3 / (4 * M) by field_simp [hM0.ne']; ring]
  have hAuxG : HasReg 1 (auxGExt M K idx) := by
    rcases idx with ⟨_, _, b, _⟩; fin_cases b <;> [exact HasReg.const 0;
      exact (HasReg.const 1).sub ((ca 7).div_of_ge hδQ (cq 3) (hgeQ 3));
      exact (HasReg.const 1).sub ((ca 8).div_of_ge hδQ (cq 2) (hgeQ 2))]
  have hAuxS : HasReg 1 (auxSExt M K idx) := by
    rcases idx with ⟨_, _, _, b⟩; fin_cases b <;> [exact HasReg.const 0;
      exact (HasReg.const 1).sub ((ca 7).div_of_ge hδQ (cq 3) (hgeQ 3));
      exact (HasReg.const 1).sub (((ca 9).mul (cy 2)).div_of_ge hδQ (cq 3) (hgeQ 3))]
  exact hasReg_assembleCoord hδ cy ca hAuxG hAuxS (hgeU 4 0) (hgeU 6 1) k

/-- Global $C^1$ regularity of `pieceFieldExt M K k idx` for $1 < M$ and $1 / M \le K$. -/
theorem contDiff_pieceFieldExt {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (k : Fin 6)
    (idx : PieceIdx) : ContDiff ℝ 1 (pieceFieldExt M K k idx) :=
  (hasReg_pieceFieldExt hM hK k idx).1
/-- Global Lipschitz continuity of `pieceFieldExt M K k idx` for $1 < M$ and $1 / M \le K$. -/
theorem exists_lipschitzWith_pieceFieldExt {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (k : Fin 6)
    (idx : PieceIdx) : ∃ L : ℝ≥0, LipschitzWith L (pieceFieldExt M K k idx) :=
  (hasReg_pieceFieldExt hM hK k idx).2.1

private lemma quotaExt_eq_clamp {M K y : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) {b : Fin 3}
    (hb : y ∈ branchSet 0 K b) (hgt : 1 / M < clampState K y) :
    branchSmoothExt (1 / M) (max K (1 / M)) (1 / (2 * M)) b y = clampState K y := by
  have hM0 : 0 < M := zero_lt_one.trans hM; have hK0 : 0 ≤ K := (one_div_pos.mpr hM0).le.trans hK
  fin_cases b
  · change y ≤ 0 at hb; rw [clampState_def, max_eq_right hb, min_eq_right hK0] at hgt
    linarith [one_div_pos.mpr hM0]
  · change 0 < y ∧ y < K at hb; rw [clampState_eq_self ⟨hb.1.le, hb.2.le⟩] at hgt ⊢
    change smoothShoulder _ _ _ _ = _; rw [max_eq_left hK]
    exact smoothShoulder_eq_self (by positivity) ⟨hgt.le, hb.2.le⟩
  · change K ≤ y at hb; change max K (1 / M) = _
    rw [max_eq_left hK, clampState_def, max_eq_left (hK0.trans hb), min_eq_left hb]

/-- Pointwise agreement of `clampedConstField M K z k` with `pieceFieldExt M K k idx z` on every
partition piece `pieceSet M K idx` for $1 < M$ and $1 / M \le K$. -/
theorem clampedConstField_eq_pieceFieldExt {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (k : Fin 6)
    {idx : PieceIdx} {z : StateParamSpace} (hz : z ∈ pieceSet M K idx) :
    clampedConstField M K z k = pieceFieldExt M K k idx z := by
  have hM0 : 0 < M := zero_lt_one.trans hM; have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM0
  have hK0 : 0 ≤ K := hinv_pos.le.trans hK; have hδ : 0 < 1 / (2 * M) := by positivity
  have hinvM : 1 / M ≤ M := (((div_lt_one hM0).mpr hM).trans hM).le
  rcases hz with ⟨⟨⟨hyB, haB⟩, hgR⟩, hmR⟩
  have hgR' : (clampParam M ((WithLp.ofLp z).2 7), clampState K ((WithLp.ofLp z).1 3),
      clampParam M ((WithLp.ofLp z).2 8), clampState K ((WithLp.ofLp z).1 2)) ∈
      growthRegimeSet idx.growthBranch := hgR
  have hmR' : (clampParam M ((WithLp.ofLp z).2 7), clampState K ((WithLp.ofLp z).1 3),
      clampParam M ((WithLp.ofLp z).2 9) * clampState K ((WithLp.ofLp z).1 2)) ∈
      secretionRegimeSet idx.secretionBranch := hmR
  have hy_eq : (fun i ↦ clampState K ((WithLp.ofLp z).1 i)) = (extState M K idx · z) :=
    funext fun i ↦ by
      change clampState K (stateCoordL i z) = _
      rw [extState, branchSmoothExt_eq_max_min hK0 hδ (mem_iInter.mp hyB i), clampState_def]
      rcases le_total (stateCoordL i z) 0 with h | h
      · rw [max_eq_right h, min_eq_right hK0, min_eq_right (h.trans hK0), max_eq_left h]
      · rw [max_eq_left h, max_eq_right (le_min hK0 h)]
  have ha_eq : (fun j ↦ clampParam M ((WithLp.ofLp z).2 j)) = (extParam M idx · z) :=
    funext fun j ↦ (branchSmoothExt_eq_max_min hinvM hδ (mem_iInter.mp haB j)).symm
  have ha7 := (clampParam_mem_Icc hM ((WithLp.ofLp z).2 7)).1
  have ha8 := (clampParam_mem_Icc hM ((WithLp.ofLp z).2 8)).1
  have ha9 := hinv_pos.le.trans (clampParam_mem_Icc hM ((WithLp.ofLp z).2 9)).1
  have hy2 := (clampState_mem_Icc hK0 ((WithLp.ofLp z).1 2)).1
  have hauxG : auxA (clampParam M ((WithLp.ofLp z).2 7)) (clampState K ((WithLp.ofLp z).1 3))
      (clampParam M ((WithLp.ofLp z).2 8)) (clampState K ((WithLp.ofLp z).1 2)) =
      auxGExt M K idx z := by
    rw [auxA_eq_of_mem_growthRegimeSet (hinv_pos.trans_le ha7) (hinv_pos.trans_le ha8) hgR']
    dsimp only [auxGExt]; rcases idx with ⟨_, _, b, _⟩; fin_cases b
    · rfl
    · rw [← congrFun ha_eq 7]; exact congrArg (1 - _ / ·)
        (quotaExt_eq_clamp hM hK (mem_iInter.mp hyB 3) (ha7.trans_lt hgR'.1.1)).symm
    · rw [← congrFun ha_eq 8]; exact congrArg (1 - _ / ·)
        (quotaExt_eq_clamp hM hK (mem_iInter.mp hyB 2) (ha8.trans_lt hgR'.1.2)).symm
  have hauxS : auxA (clampParam M ((WithLp.ofLp z).2 7)) (clampState K ((WithLp.ofLp z).1 3))
      (clampParam M ((WithLp.ofLp z).2 9) * max (clampState K ((WithLp.ofLp z).1 2)) 0)
      (clampState K ((WithLp.ofLp z).1 3)) = auxSExt M K idx z := by
    rw [max_eq_left hy2,
      auxA_eq_of_mem_secretionRegimeSet (hinv_pos.trans_le ha7) (mul_nonneg ha9 hy2) hmR']
    dsimp only [auxSExt]; rcases idx with ⟨_, _, _, b⟩; fin_cases b
    · rfl
    · rw [← congrFun ha_eq 7]; exact congrArg (1 - _ / ·)
        (quotaExt_eq_clamp hM hK (mem_iInter.mp hyB 3) (ha7.trans_lt hmR'.1.1)).symm
    · rw [← congrFun ha_eq 9, ← congrFun hy_eq 2]; exact congrArg (1 - _ / ·)
        (quotaExt_eq_clamp hM hK (mem_iInter.mp hyB 3) (ha7.trans_lt hmR'.1.1)).symm
  rw [clampedConstField_eq_assembleCoord, pieceFieldExt, hy_eq, ha_eq, hauxG, hauxS]
end Partition

/-! ## 4. Bounded Borel Jacobians `jacobianX` & `jacobianA` and Chain-Rule Bridge -/

section Jacobians
/-- Continuous linear inclusion $Y \mapsto (Y, 0)$ of $\mathbb{R}^6$ into `StateParamSpace`. -/
noncomputable def stateInlL : EuclideanSpace ℝ (Fin 6) →L[ℝ] StateParamSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 6))
    (EuclideanSpace ℝ (Fin 15))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 15)))
@[simp] theorem stateInlL_apply (Y : EuclideanSpace ℝ (Fin 6)) :
    stateInlL Y = WithLp.toLp 2 (Y, 0) := by rfl
/-- Operator norm bound `‖stateInlL‖ ≤ 1`. -/
theorem norm_stateInlL_le : ‖stateInlL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Y ↦ by
    rw [one_mul, stateInlL_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp
/-- Continuous linear inclusion $A \mapsto (0, A)$ of $\mathbb{R}^{15}$ into `StateParamSpace`. -/
noncomputable def paramInrL : EuclideanSpace ℝ (Fin 15) →L[ℝ] StateParamSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 6))
    (EuclideanSpace ℝ (Fin 15))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 15)))
@[simp] theorem paramInrL_apply (A : EuclideanSpace ℝ (Fin 15)) :
    paramInrL A = WithLp.toLp 2 (0, A) := by rfl
/-- Operator norm bound `‖paramInrL‖ ≤ 1`. -/
theorem norm_paramInrL_le : ‖paramInrL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul, paramInrL_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp

/-- Piecewise-$C^1$ Borel Fréchet derivative $DF(z)$ of `clampedConstField M K`. -/
noncomputable def piecewiseDF (M K : ℝ) (z : StateParamSpace) :
    StateParamSpace →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  ∑ k : Fin 6, ContinuousLinearMap.smulRight
    (∑ idx : PieceIdx, (pieceSet M K idx).indicator
      (fun w ↦ fderiv ℝ (pieceFieldExt M K k idx) w) z) (EuclideanSpace.single k (1 : ℝ))
theorem piecewiseDF_def (M K : ℝ) (z : StateParamSpace) :
    piecewiseDF M K z = ∑ k : Fin 6, ContinuousLinearMap.smulRight
      (∑ idx : PieceIdx, (pieceSet M K idx).indicator
        (fun w ↦ fderiv ℝ (pieceFieldExt M K k idx) w) z)
      (EuclideanSpace.single k (1 : ℝ)) := by rfl
/-- Bounded Borel state Jacobian $D_X F(Y, A)$ from $\mathbb{R}^6$ to $\mathbb{R}^6$. -/
noncomputable def jacobianX (M K : ℝ) (Y : EuclideanSpace ℝ (Fin 6))
    (A : EuclideanSpace ℝ (Fin 15)) : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (piecewiseDF M K (WithLp.toLp 2 (Y, A))).comp stateInlL
theorem jacobianX_def (M K : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15)) :
    jacobianX M K Y A = (piecewiseDF M K (WithLp.toLp 2 (Y, A))).comp stateInlL := by rfl
/-- Bounded Borel parameter Jacobian $D_A F(Y, A)$ from $\mathbb{R}^{15}$ to $\mathbb{R}^6$. -/
noncomputable def jacobianA (M K : ℝ) (Y : EuclideanSpace ℝ (Fin 6))
    (A : EuclideanSpace ℝ (Fin 15)) : EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  (piecewiseDF M K (WithLp.toLp 2 (Y, A))).comp paramInrL
theorem jacobianA_def (M K : ℝ) (Y : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15)) :
    jacobianA M K Y A = (piecewiseDF M K (WithLp.toLp 2 (Y, A))).comp paramInrL := by rfl

private lemma indicator_sum_pieceFieldExt_eq {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K)
    (k : Fin 6) (z : StateParamSpace) :
    (∑ idx : PieceIdx, (pieceSet M K idx).indicator
      (fun w ↦ fderiv ℝ (pieceFieldExt M K k idx) w) z) =
      fderiv ℝ (pieceFieldExt M K k (pieceIdxOf M K z)) z := by
  rw [Finset.sum_eq_single (pieceIdxOf M K z)
    (fun _ _ hne ↦ indicator_of_notMem (fun hz ↦ hne ((mem_pieceSet_iff hM hK).mp hz).symm) _)
    (fun h ↦ (h (Finset.mem_univ _)).elim), indicator_of_mem ((mem_pieceSet_iff hM hK).mpr rfl)]

/-- Evaluation of coordinate `k` of `piecewiseDF M K z` via `pieceIdxOf M K z` for $1 < M$ and
$1 / M \le K$. -/
theorem proj_comp_piecewiseDF_eq {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) (k : Fin 6)
    (z : StateParamSpace) : (EuclideanSpace.proj (𝕜 := ℝ) k).comp (piecewiseDF M K z) =
      fderiv ℝ (pieceFieldExt M K k (pieceIdxOf M K z)) z := by
  ext v; simp only [piecewiseDF_def, indicator_sum_pieceFieldExt_eq hM hK,
    ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
    map_smul, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Borel measurability of `piecewiseDF M K` on `StateParamSpace` for $1 < M$ and
$1 / M \le K$. -/
theorem measurable_piecewiseDF {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    Measurable (piecewiseDF M K) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    ((ContinuousLinearMap.smulRightL ℝ StateParamSpace (EuclideanSpace ℝ (Fin 6))).flip
      (EuclideanSpace.single k (1 : ℝ))).continuous.measurable.comp
      (Finset.measurable_sum Finset.univ fun idx _ ↦
        ((contDiff_pieceFieldExt hM hK k idx).continuous_fderiv one_ne_zero).measurable.indicator
          (measurableSet_pieceSet M K idx))
/-- Joint Borel measurability of `(Y, A) ↦ jacobianX M K Y A` for $1 < M$ and $1 / M \le K$. -/
theorem measurable_uncurry_jacobianX {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    Measurable (Function.uncurry (jacobianX M K)) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 6)) StateParamSpace
    (EuclideanSpace ℝ (Fin 6))).flip stateInlL).continuous.measurable.comp
    (measurable_piecewiseDF hM hK)).comp (WithLp.prod_continuous_toLp 2 _ _).measurable
/-- Joint Borel measurability of `(Y, A) ↦ jacobianA M K Y A` for $1 < M$ and $1 / M \le K$. -/
theorem measurable_uncurry_jacobianA {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    Measurable (Function.uncurry (jacobianA M K)) :=
  (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15)) StateParamSpace
    (EuclideanSpace ℝ (Fin 6))).flip paramInrL).continuous.measurable.comp
    (measurable_piecewiseDF hM hK)).comp (WithLp.prod_continuous_toLp 2 _ _).measurable

/-- Uniform operator-norm bound on `piecewiseDF M K` for $1 < M$ and $1 / M \le K$. -/
theorem exists_norm_piecewiseDF_le {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    ∃ C : ℝ≥0, ∀ z : StateParamSpace, ‖piecewiseDF M K z‖ ≤ C := by
  obtain ⟨L, hL⟩ := (Set.finite_range fun p : Fin 6 × PieceIdx ↦
    (exists_lipschitzWith_pieceFieldExt hM hK p.1 p.2).choose).bddAbove
  refine ⟨6 * L, fun z ↦ ?_⟩; rw [piecewiseDF_def]
  calc ‖∑ k : Fin 6, ContinuousLinearMap.smulRight (∑ idx : PieceIdx, (pieceSet M K idx).indicator
        (fun w ↦ fderiv ℝ (pieceFieldExt M K k idx) w) z) (EuclideanSpace.single k (1 : ℝ))‖
      ≤ ∑ k : Fin 6, ‖ContinuousLinearMap.smulRight (fderiv ℝ (pieceFieldExt M K k
          (pieceIdxOf M K z)) z) (EuclideanSpace.single k (1 : ℝ))‖ :=
        by simpa only [indicator_sum_pieceFieldExt_eq hM hK] using norm_sum_le Finset.univ _
    _ ≤ ∑ _k : Fin 6, (L : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ ((exists_lipschitzWith_pieceFieldExt hM hK k
          (pieceIdxOf M K z)).choose_spec.weaken (hL (mem_range_self (k, pieceIdxOf M K z))))
    _ = ↑(6 * L) := by simp [Finset.sum_const]
/-- Uniform operator-norm bound on `jacobianX M K` and `jacobianA M K` for $1 < M$ and
$1 / M \le K$. -/
theorem exists_norm_jacobian_le {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K) :
    ∃ C : ℝ≥0, ∀ (Y : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15)),
      ‖jacobianX M K Y A‖ ≤ C ∧ ‖jacobianA M K Y A‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_piecewiseDF_le hM hK
  exact ⟨C, fun Y A ↦
    ⟨((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _) norm_stateInlL_le
      (norm_nonneg _) (NNReal.coe_nonneg C))).trans_eq (mul_one _),
     ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _) norm_paramInrL_le
      (norm_nonneg _) (NNReal.coe_nonneg C))).trans_eq (mul_one _)⟩⟩

/-- **Murat–Trombetti chain-rule bridge for the clamped chemostat vector field.** For any
finite-dimensional real inner product space `E`, open set `Ω : Opens E`, and jointly Lipschitz map
`y ↦ WithLp.toLp 2 (uX y, uA y)` on `Ω`, the Fréchet derivative of each coordinate
`y ↦ clampedConstField M K (WithLp.toLp 2 (uX y, uA y)) k` equals
`(EuclideanSpace.proj k).comp ((jacobianX M K (uX x) (uA x)).comp (fderiv ℝ uX x) +
(jacobianA M K (uX x) (uA x)).comp (fderiv ℝ uA x))` at `volume.restrict Ω`-almost every `x`. -/
theorem ae_fderiv_clampedConstField_comp
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}
    {M K : ℝ} (hM : 1 < M) (hK : 1 / M ≤ K)
    {Ku : ℝ≥0} {uX : E → EuclideanSpace ℝ (Fin 6)} {uA : E → EuclideanSpace ℝ (Fin 15)}
    (hu : LipschitzOnWith Ku (fun y ↦ WithLp.toLp 2 (uX y, uA y)) Ω) (k : Fin 6) :
    ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      fderiv ℝ (fun y ↦ clampedConstField M K (WithLp.toLp 2 (uX y, uA y)) k) x =
        (EuclideanSpace.proj (𝕜 := ℝ) k).comp
          ((jacobianX M K (uX x) (uA x)).comp (fderiv ℝ uX x) +
            (jacobianA M K (uX x) (uA x)).comp (fderiv ℝ uA x)) := by
  have hK0 : 0 ≤ K := (one_div_pos.mpr (zero_lt_one.trans hM)).le.trans hK
  let u : E → StateParamSpace := fun y ↦ WithLp.toLp 2 (uX y, uA y)
  let G : StateParamSpace → ℝ := fun z ↦ clampedConstField M K z k
  have hGu : LipschitzOnWith (clampedFieldLipConst M K * Ku) (G ∘ u) Ω :=
    (lipschitzWith_clampedConstField_coord hM hK0 k).lipschitzOnWith.comp hu (mapsTo_univ _ _)
  have hmt := Sobolev.ae_fderiv_eq_sum_of_piecewise_contDiffOn (μ := volume) (Ω := Ω)
    (P := pieceSet M K) (W := fun _ ↦ univ) (G_tilde := pieceFieldExt M K k) hu hGu
    (fun x _ ↦ exists_mem_pieceSet hM hK (u x)) (pairwise_disjoint_pieceSet hM hK)
    (fun _ ↦ subset_univ _) (fun _ ↦ isOpen_univ)
    (fun idx ↦ (contDiff_pieceFieldExt hM hK k idx).contDiffOn)
    (fun idx _ hz ↦ clampedConstField_eq_pieceFieldExt hM hK k hz)
  have hu_loc : LocallyLipschitzOn (Ω : Set E) u := fun _ _ ↦ ⟨Ku, Ω, self_mem_nhdsWithin, hu⟩
  have hdiff : ∀ᵐ x ∂(volume : Measure E).restrict Ω, DifferentiableAt ℝ u x :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (hu_loc.ae_differentiableAt_of_mem Ω.isOpen)
  filter_upwards [hmt, hdiff] with x hx hdu
  have hduX : HasFDerivAt uX (fderiv ℝ uX x) x := ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 6))
    (EuclideanSpace ℝ (Fin 15))).differentiableAt.comp x hdu).hasFDerivAt
  have hduA : HasFDerivAt uA (fderiv ℝ uA x) x := ((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 6))
    (EuclideanSpace ℝ (Fin 15))).differentiableAt.comp x hdu).hasFDerivAt
  have hfdu : fderiv ℝ u x = stateInlL.comp (fderiv ℝ uX x) + paramInrL.comp (fderiv ℝ uA x) :=
    ((stateInlL.hasFDerivAt.comp x hduX).add (paramInrL.hasFDerivAt.comp x hduA)).fderiv ▸
      congrArg (fun f ↦ fderiv ℝ f x) (funext fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 15))).injective
        (Prod.ext (by simp [u]) (by simp [u])) : u = fun y ↦ stateInlL (uX y) + paramInrL (uA y))
  have hsum_eq : (∑ idx : PieceIdx, (u ⁻¹' pieceSet M K idx).indicator
      (fun w ↦ (fderiv ℝ (pieceFieldExt M K k idx) (u w)).comp (fderiv ℝ u w)) x) =
      (fderiv ℝ (pieceFieldExt M K k (pieceIdxOf M K (u x))) (u x)).comp (fderiv ℝ u x) := by
    rw [Finset.sum_eq_single (pieceIdxOf M K (u x)) (fun _ _ hne ↦ indicator_of_notMem
        (s := u ⁻¹' pieceSet M K _) (fun hxu ↦ hne ((mem_pieceSet_iff hM hK).mp hxu).symm) _)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact indicator_of_mem (s := u ⁻¹' pieceSet M K _) ((mem_pieceSet_iff hM hK).mpr rfl) _
  change fderiv ℝ (G ∘ u) x = _; dsimp only [u, G] at hx hsum_eq ⊢
  rw [hx, hsum_eq, ← proj_comp_piecewiseDF_eq hM hK k (u x), hfdu]
  ext v; simp [u, jacobianX_def, jacobianA_def]
end Jacobians

end Papers.arxiv_2301_03476
