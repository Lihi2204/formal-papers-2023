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

public import Papers.arxiv_2310_16101.ImplicitSolve1D
import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Wendroff-White Truncation Error Analysis for 1D MUSCL-Trap (`arXiv:2310.16101v1`)

Formalizes the periodic exact cell averages `blockExactAvg`, the 4-case one-step truncation error
expansions of 1D forward-slope MUSCL-Trap on `BlockGrid L K`, and the Wendroff-White modified grid
function `wwGridFunc = blockExactAvg + wwGamma` whose one-step truncation error is uniformly third
order $O(h^3)$ across all background, transition, and cut cells.

## Main declarations

- `Papers.arxiv_2310_16101.blockExactAvg`, `exactOneStepErrConst`
- `Papers.arxiv_2310_16101.blockOneStepError_exactAvg_normal`,
  `blockOneStepError_exactAvg_K`, `blockOneStepError_exactAvg_zero`,
  `blockOneStepError_exactAvg_one`
- `Papers.arxiv_2310_16101.wwGamma`, `wwGridFunc`, `wwOneStepErrConst`
- `Papers.arxiv_2310_16101.wwGridFunc_sub_exactAvg_bound`, `wwGridFunc_oneStepError_bound`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: 1step forward}` (L900-907): `blockOneStepError_exactAvg_normal`,
    `blockOneStepError_exactAvg_K`, `blockOneStepError_exactAvg_zero`,
    `blockOneStepError_exactAvg_one`.
  - `\label{eq: def w alpha=1}`, `\label{eq: def gnn}`
    (L873-926): `wwGamma`, `wwGridFunc`, `wwGridFunc_sub_exactAvg_bound`,
    `wwGridFunc_oneStepError_bound`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open MeasureTheory

/-! ### 1. Exact Periodic Cell Averages and Local Cubic-Taylor Approximation -/

/-- Exact cell averages of the 1D linear advection solution `advectionSol1D u t₀ s₀ t` on
`BlockGrid L K`. -/
noncomputable def blockExactAvg {L K : ℕ} (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) :
    BlockGrid L K → ℝ :=
  blockCellAverage α h (advectionSol1D u t₀ s₀ t)

theorem blockExactAvg_def {L K : ℕ} (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) :
    blockExactAvg (L := L) (K := K) α h u t₀ s₀ t =
      blockCellAverage α h (advectionSol1D u t₀ s₀ t) := by rfl

@[simp]
theorem blockExactAvg_apply {L K : ℕ} (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) (p : BlockGrid L K) :
    blockExactAvg α h u t₀ s₀ t p = blockCellAverage α h (advectionSol1D u t₀ s₀ t) p := by rfl

/-- Dimensionless truncation-error constant bounding the cubic-Taylor and quartic-remainder
contributions to the one-step error of `blockExactAvg` on all cells. -/
noncomputable def exactOneStepErrConst (D M₃ M₄ : ℝ) : ℝ := M₃ / 3 + 7 * M₄ * D

theorem exactOneStepErrConst_def (D M₃ M₄ : ℝ) :
    exactOneStepErrConst D M₃ M₄ = M₃ / 3 + 7 * M₄ * D := by rfl

private theorem integral_periodic_add_int {f : ℝ → ℝ} {D : ℝ} (hper : Function.Periodic f D)
    (k : ℤ) (a b : ℝ) :
    (∫ x in (a + (k : ℝ) * D)..(b + (k : ℝ) * D), f x) = ∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_comp_add_right f ((k : ℝ) * D)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show x + (k : ℝ) * D = x + k • D by rw [zsmul_eq_mul], hper.zsmul k x]

private theorem blockCellLeftEdge_succ_mod {L K : ℕ} (hK1 : 1 ≤ K) (α h : ℝ)
    (p : BlockGrid L K) :
    ∃ k : ℤ, blockCellLeftEdge α h (blockSucc p) + (k : ℝ) * blockDomainLength L K α h =
      blockCellRightEdge α h p := by
  rcases p with ⟨⟨b, hb⟩, ⟨r, hr⟩⟩
  by_cases hlt : r + 1 < K + 1
  · refine ⟨0, ?_⟩
    rw [blockSucc_of_lt ⟨b, hb⟩ ⟨r, hr⟩ hlt, blockCellLeftEdge_def, blockCellRightEdge_def,
      blockCellLeftEdge_def, blockCellWidth_def]
    simp only [Int.cast_zero, zero_mul, add_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hr1 : r + 1 ≠ 0 := by omega
      simp only [hr0, hr1, ↓reduceIte]; push_cast; ring
  · have hrK : r = K := by omega
    subst r
    have hK0 : K ≠ 0 := by omega
    by_cases hb1 : b + 1 < L
    · refine ⟨0, ?_⟩
      rw [blockSucc_last ⟨b, hb⟩, blockCellLeftEdge_def, blockCellRightEdge_def,
        blockCellLeftEdge_def, blockCellWidth_def]
      simp only [Int.cast_zero, zero_mul, add_zero, Fin.val_zero, ↓reduceIte, hK0,
        Nat.mod_eq_of_lt hb1]
      push_cast; ring
    · have hbL : b + 1 = L := by omega
      refine ⟨1, ?_⟩
      rw [blockSucc_last ⟨b, hb⟩, blockCellLeftEdge_def, blockCellRightEdge_def,
        blockCellLeftEdge_def, blockCellWidth_def, blockDomainLength_def]
      have hmod : (b + 1) % L = 0 := by rw [hbL, Nat.mod_self]
      simp only [Int.cast_one, one_mul, Fin.val_zero, ↓reduceIte, hK0, hmod, Nat.cast_zero,
        zero_mul, zero_add]
      have hb_cast : (L : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hbL.symm
      rw [hb_cast]; ring

private noncomputable def cubicAvgVal (a0 a1 a2 a3 m w : ℝ) : ℝ :=
  a0 + a1 * m + a2 / 2 * (m ^ 2 + w ^ 2 / 12) + a3 / 6 * (m ^ 3 + m * w ^ 2 / 4)

private theorem blockCellAverage_shifted_cubic_le {L K : ℕ} {α h : ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hper : Function.Periodic f (blockDomainLength L K α h))
    {M₄ : ℝ} (hM₄ : ∀ y, |iteratedDeriv 4 f y| ≤ M₄)
    (p : BlockGrid L K) (shift z₀ R m w : ℝ) (k : ℤ)
    (hw : w = blockCellWidth α h p) (hw_pos : 0 < w)
    (hleft : blockCellLeftEdge α h p + (k : ℝ) * blockDomainLength L K α h = z₀ + m - w / 2)
    (ha : |m - w / 2 - shift| ≤ R) (hb : |m + w / 2 - shift| ≤ R) :
    |blockCellAverage α h (fun x ↦ f (x - shift)) p -
      cubicAvgVal (f z₀) (iteratedDeriv 1 f z₀) (iteratedDeriv 2 f z₀) (iteratedDeriv 3 f z₀)
        (m - shift) w| ≤ M₄ / 24 * R ^ 4 := by
  set a := z₀ + m - w / 2 - shift
  set b := z₀ + m + w / 2 - shift
  have hba : b - a = w := by dsimp only [a, b]; ring
  have hper' : Function.Periodic (fun x ↦ f (x - shift)) (blockDomainLength L K α h) := fun x ↦ by
    dsimp only
    rw [show x + blockDomainLength L K α h - shift =
      (x - shift) + blockDomainLength L K α h by ring, hper]
  have havg : blockCellAverage α h (fun x ↦ f (x - shift)) p =
      (b - a)⁻¹ * ∫ x in a..b, f x := by
    rw [blockCellAverage_def, ← hw, ← hba]
    congr 1
    rw [← integral_periodic_add_int hper' k, hleft, blockCellRightEdge_def, ← hw]
    have hre : blockCellLeftEdge α h p + w + (k : ℝ) * blockDomainLength L K α h =
        z₀ + m + w / 2 := by linarith
    rw [hre]
    exact intervalIntegral.integral_comp_sub_right f shift
  rw [havg]
  have hpoly := intervalAverage_cubicTaylorPoly f z₀ (ne_of_lt (by linarith : a < b))
  have hcubic : (b - a)⁻¹ * (∫ x in a..b, cubicTaylorPoly f z₀ x) =
      cubicAvgVal (f z₀) (iteratedDeriv 1 f z₀) (iteratedDeriv 2 f z₀) (iteratedDeriv 3 f z₀)
        (m - shift) w := by
    rw [hpoly]; dsimp only [cubicAvgVal, a, b]; ring
  rw [← hcubic]
  exact abs_intervalAverage_sub_cubicTaylorPoly_le hf hM₄ (by linarith)
    (by rwa [show a - z₀ = m - w / 2 - shift by dsimp only [a]; ring])
    (by rwa [show b - z₀ = m + w / 2 - shift by dsimp only [b]; ring])

private theorem blockCellAverage_local_approx {L K : ℕ} (hK2 : 2 ≤ K) {α h lam : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hper : Function.Periodic f (blockDomainLength L K α h))
    {M₄ : ℝ} (hM₄ : ∀ y, |iteratedDeriv 4 f y| ≤ M₄) (p : BlockGrid L K) :
    let x₀ := blockCellCenter α h p
    let w₀ := blockCellWidth α h p
    let wm := blockCellWidth α h (blockPred p)
    let wp := blockCellWidth α h (blockSucc p)
    let a0 := f x₀; let a1 := iteratedDeriv 1 f x₀
    let a2 := iteratedDeriv 2 f x₀; let a3 := iteratedDeriv 3 f x₀
    let f' := fun x ↦ f (x - lam * h)
    let R := M₄ / 24 * (3 * h) ^ 4
    |blockCellAverage α h f (blockPred p) - cubicAvgVal a0 a1 a2 a3 (-(w₀ + wm) / 2) wm| ≤ R ∧
    |blockCellAverage α h f p - cubicAvgVal a0 a1 a2 a3 0 w₀| ≤ R ∧
    |blockCellAverage α h f (blockSucc p) - cubicAvgVal a0 a1 a2 a3 ((w₀ + wp) / 2) wp| ≤ R ∧
    |blockCellAverage α h f' (blockPred p) -
        cubicAvgVal a0 a1 a2 a3 (-(w₀ + wm) / 2 - lam * h) wm| ≤ R ∧
    |blockCellAverage α h f' p - cubicAvgVal a0 a1 a2 a3 (-lam * h) w₀| ≤ R ∧
    |blockCellAverage α h f' (blockSucc p) -
        cubicAvgVal a0 a1 a2 a3 ((w₀ + wp) / 2 - lam * h) wp| ≤ R := by
  intro x₀ w₀ wm wp a0 a1 a2 a3 f' R
  have hw₀ : 0 < w₀ := blockCellWidth_pos hα hh p
  have hwm : 0 < wm := blockCellWidth_pos hα hh (blockPred p)
  have hwp : 0 < wp := blockCellWidth_pos hα hh (blockSucc p)
  have hw₀_le : w₀ ≤ h := by dsimp only [w₀]; rw [blockCellWidth_def]; split_ifs <;> nlinarith
  have hwm_le : wm ≤ h := by dsimp only [wm]; rw [blockCellWidth_def]; split_ifs <;> nlinarith
  have hwp_le : wp ≤ h := by dsimp only [wp]; rw [blockCellWidth_def]; split_ifs <;> nlinarith
  have hx₀_l : blockCellLeftEdge α h p = x₀ - w₀ / 2 := by
    dsimp only [x₀, w₀]; rw [blockCellCenter_def, blockCellRightEdge_def]; ring
  have hx₀_r : blockCellRightEdge α h p = x₀ + w₀ / 2 := by
    dsimp only [x₀, w₀]; rw [blockCellCenter_def, blockCellRightEdge_def]; ring
  obtain ⟨kp, hkp⟩ := blockCellLeftEdge_succ_mod (by omega : 1 ≤ K) α h p
  obtain ⟨km, hkm⟩ := blockCellLeftEdge_succ_mod (by omega : 1 ≤ K) α h (blockPred p)
  rw [blockSucc_blockPred, blockCellRightEdge_def] at hkm
  have hlm : blockCellLeftEdge α h (blockPred p) + ((-km : ℤ) : ℝ) * blockDomainLength L K α h =
      x₀ + (-(w₀ + wm) / 2) - wm / 2 := by push_cast; linarith
  have hl0 : blockCellLeftEdge α h p + ((0 : ℤ) : ℝ) * blockDomainLength L K α h =
      x₀ + 0 - w₀ / 2 := by simp [hx₀_l]
  have hlp : blockCellLeftEdge α h (blockSucc p) + (kp : ℝ) * blockDomainLength L K α h =
      x₀ + ((w₀ + wp) / 2) - wp / 2 := by linarith
  have h0f : (fun x ↦ f (x - 0)) = f := by ext x; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [h0f, sub_zero] using blockCellAverage_shifted_cubic_le hf hper hM₄ (blockPred p)
      0 x₀ (3 * h) (-(w₀ + wm) / 2) wm (-km) rfl hwm hlm
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  · simpa only [h0f, sub_zero] using blockCellAverage_shifted_cubic_le hf hper hM₄ p
      0 x₀ (3 * h) 0 w₀ 0 rfl hw₀ hl0
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  · simpa only [h0f, sub_zero] using blockCellAverage_shifted_cubic_le hf hper hM₄ (blockSucc p)
      0 x₀ (3 * h) ((w₀ + wp) / 2) wp kp rfl hwp hlp
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  · exact blockCellAverage_shifted_cubic_le hf hper hM₄ (blockPred p)
      (lam * h) x₀ (3 * h) (-(w₀ + wm) / 2) wm (-km) rfl hwm hlm
      (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> nlinarith)
  · simpa only [zero_sub, neg_mul] using blockCellAverage_shifted_cubic_le hf hper hM₄ p
      (lam * h) x₀ (3 * h) 0 w₀ 0 rfl hw₀ hl0
      (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> nlinarith)
  · exact blockCellAverage_shifted_cubic_le hf hper hM₄ (blockSucc p)
      (lam * h) x₀ (3 * h) ((w₀ + wp) / 2) wp kp rfl hwp hlp
      (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> nlinarith)

private theorem advectionSol1D_contDiff {u t₀ : ℝ} {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) (t : ℝ) :
    ContDiff ℝ 4 (advectionSol1D u t₀ s₀ t) := by
  have hfun : advectionSol1D u t₀ s₀ t = fun z ↦ s₀ (z - u * (t - t₀)) := by
    ext z; exact advectionSol1D_apply u t₀ s₀ t z
  rw [hfun]
  exact hs₀.comp (contDiff_id.sub contDiff_const)

private theorem advectionSol1D_periodic {u t₀ D : ℝ} {s₀ : ℝ → ℝ}
    (hper : Function.Periodic s₀ D) (t : ℝ) :
    Function.Periodic (advectionSol1D u t₀ s₀ t) D := fun x ↦ by
  simp only [advectionSol1D_apply]
  rw [show x + D - u * (t - t₀) = (x - u * (t - t₀)) + D by ring, hper]

private theorem advectionSol1D_iteratedDeriv {u t₀ : ℝ} {s₀ : ℝ → ℝ} (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (advectionSol1D u t₀ s₀ t) x = iteratedDeriv k s₀ (x - u * (t - t₀)) := by
  have hfun : advectionSol1D u t₀ s₀ t = fun z ↦ s₀ (z - u * (t - t₀)) := by
    ext z; exact advectionSol1D_apply u t₀ s₀ t z
  rw [hfun, iteratedDeriv_comp_sub_const]

private theorem advectionSol1D_step_eq {u dt lam h t₀ : ℝ} (hu : u ≠ 0) (hdt : dt = lam * h / u)
    (s₀ : ℝ → ℝ) (t : ℝ) :
    advectionSol1D u t₀ s₀ (t + dt) = fun x ↦ advectionSol1D u t₀ s₀ t (x - lam * h) := by
  ext x; simp only [advectionSol1D_apply, hdt]; congr 1; field_simp; ring

/-! ### 2. Factored Scalar Algebraic Identities and Bound Helpers -/

private theorem abs_lincomb5_le {c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 R B : ℝ}
    (h1 : |e1| ≤ R) (h2 : |e2| ≤ R) (h3 : |e3| ≤ R) (h4 : |e4| ≤ R) (h5 : |e5| ≤ R)
    (hB : |c1| + |c2| + |c3| + |c4| + |c5| ≤ B) :
    |c1 * e1 + c2 * e2 + c3 * e3 + c4 * e4 + c5 * e5| ≤ B * R := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h1
  have a1 := abs_add_le (c1 * e1 + c2 * e2 + c3 * e3 + c4 * e4) (c5 * e5)
  have a2 := abs_add_le (c1 * e1 + c2 * e2 + c3 * e3) (c4 * e4)
  have a3 := abs_add_le (c1 * e1 + c2 * e2) (c3 * e3)
  have a4 := abs_add_le (c1 * e1) (c2 * e2)
  simp only [abs_mul] at a1 a2 a3 a4
  have m1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c1)
  have m2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c2)
  have m3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg c3)
  have m4 := mul_le_mul_of_nonneg_left h4 (abs_nonneg c4)
  have m5 := mul_le_mul_of_nonneg_left h5 (abs_nonneg c5)
  nlinarith

private theorem exactAvg_bound_of_decomp {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {α h M₃ M₄ c a3 err rem : ℝ} (hα : 0 < α) (hh : 0 < h) (hM₄ : 0 ≤ M₄)
    (hdecomp : err = c * a3 * h ^ 3 + rem) (hc : |c| ≤ 1 / 3) (ha3 : |a3| ≤ M₃)
    (hrem : |rem| ≤ 5 * (M₄ / 24 * (3 * h) ^ 4)) :
    |err| ≤ exactOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hK3' : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hLK : 3 ≤ (L : ℝ) * ((K : ℝ) + α) := by nlinarith
  have hle : 3 * h ≤ blockDomainLength L K α h := by
    rw [blockDomainLength_def]; nlinarith
  have h5R : 5 * (M₄ / 24 * (3 * h) ^ 4) ≤ 7 * M₄ * blockDomainLength L K α h * h ^ 3 := by
    have h4 : 5 * (M₄ / 24 * (3 * h) ^ 4) = (45 / 8) * (M₄ * h ^ 3 * (3 * h)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ M₄ * h ^ 3 by positivity)
    have hDnn : 0 ≤ M₄ * h ^ 3 * blockDomainLength L K α h := by
      rw [blockDomainLength_def]; positivity
    linarith
  have h1b : |c * a3 * h ^ 3| ≤ M₃ / 3 * h ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 3)]
    have := mul_le_mul hc ha3 (abs_nonneg _) (by norm_num)
    nlinarith [pow_pos hh 3]
  rw [hdecomp, exactOneStepErrConst_def]
  linarith [abs_add_le (c * a3 * h ^ 3) rem]

private theorem poly_id_normal (a0 a1 a2 a3 h lam vm v0 vp v0' : ℝ) :
    v0 - lam * ((v0 + (1 - lam) / 2 * (vp - v0)) - (vm + (1 - lam) / 2 * (v0 - vm))) - v0' =
      (lam * (lam - 1) * (lam + 1) / 6) * a3 * h ^ 3 +
        ((1 - lam ^ 2) * (v0 - cubicAvgVal a0 a1 a2 a3 0 h) +
          (lam * (1 + lam) / 2) * (vm - cubicAvgVal a0 a1 a2 a3 (-(h + h) / 2) h) +
          (-(lam * (1 - lam) / 2)) * (vp - cubicAvgVal a0 a1 a2 a3 ((h + h) / 2) h) +
          (-1) * (v0' - cubicAvgVal a0 a1 a2 a3 (-lam * h) h) +
          0 * (v0 - cubicAvgVal a0 a1 a2 a3 0 h)) := by
  dsimp only [cubicAvgVal]; ring

private theorem poly_id_K {α : ℝ} (h1α : 1 + α ≠ 0) (a0 a1 a2 a3 h lam vm v0 vp v0' vp' : ℝ) :
    v0 - lam * ((α * v0 + vp + α * v0' + vp') / (2 * (1 + α)) -
        (vm + (1 - lam) / 2 * (v0 - vm))) - v0' -
      -(lam * (2 * α + 3 * lam ^ 2 - 2)) / 12 * h ^ 2 * a2 =
      (-lam * (α ^ 2 - 2 * α * lam + α - 2 * lam ^ 3 - lam ^ 2 + lam + 2) / 24) * a3 * h ^ 3 +
        ((1 + lam * (1 - lam) / 2 - lam * α / (2 * (1 + α))) *
            (v0 - cubicAvgVal a0 a1 a2 a3 0 h) +
          (lam * (1 + lam) / 2) * (vm - cubicAvgVal a0 a1 a2 a3 (-(h + h) / 2) h) +
          (-(lam / (2 * (1 + α)))) *
            (vp - cubicAvgVal a0 a1 a2 a3 ((h + α * h) / 2) (α * h)) +
          (-(1 + lam * α / (2 * (1 + α)))) *
            (v0' - cubicAvgVal a0 a1 a2 a3 (-lam * h) h) +
          (-(lam / (2 * (1 + α)))) *
            (vp' - cubicAvgVal a0 a1 a2 a3 ((h + α * h) / 2 - lam * h) (α * h))) := by
  dsimp only [cubicAvgVal]; field_simp; ring

private theorem poly_id_zero {α : ℝ} (h1α : 1 + α ≠ 0)
    (a0 a1 a2 a3 h lam vm v0 vp vm' v0' vp' : ℝ) :
    v0 - lam / (2 * (1 + α)) * (vp - vm + vp' - vm') - v0' =
      (-lam * (α + lam ^ 2 + 1) / 12) * a3 * h ^ 3 +
        (((v0 - cubicAvgVal a0 a1 a2 a3 0 (α * h)) -
            (v0' - cubicAvgVal a0 a1 a2 a3 (-lam * h) (α * h))) +
          ((-(lam / (2 * (1 + α)))) *
              (vp - cubicAvgVal a0 a1 a2 a3 ((α * h + h) / 2) h) +
            (lam / (2 * (1 + α))) *
              (vm - cubicAvgVal a0 a1 a2 a3 (-(α * h + h) / 2) h) +
            (-(lam / (2 * (1 + α)))) *
              (vp' - cubicAvgVal a0 a1 a2 a3 ((α * h + h) / 2 - lam * h) h) +
            (lam / (2 * (1 + α))) *
              (vm' - cubicAvgVal a0 a1 a2 a3 (-(α * h + h) / 2 - lam * h) h))) := by
  dsimp only [cubicAvgVal]; field_simp; ring

private theorem poly_id_one {α : ℝ} (h1α : 1 + α ≠ 0) (a0 a1 a2 a3 h lam vm v0 vp vm' v0' : ℝ) :
    v0 - lam * ((v0 + (1 - lam) / 2 * (vp - v0)) -
        (vm + α * v0 + vm' + α * v0') / (2 * (1 + α))) - v0' -
      -(-(lam * (2 * α + 3 * lam ^ 2 - 2)) / 12) * h ^ 2 * a2 =
      (-lam * (α ^ 2 + 2 * α * lam + α + 2 * lam ^ 3 - lam ^ 2 - lam + 2) / 24) * a3 * h ^ 3 +
        ((1 - lam * (1 + lam) / 2 + lam * α / (2 * (1 + α))) *
            (v0 - cubicAvgVal a0 a1 a2 a3 0 h) +
          (-(lam * (1 - lam) / 2)) * (vp - cubicAvgVal a0 a1 a2 a3 ((h + h) / 2) h) +
          (lam / (2 * (1 + α))) *
            (vm - cubicAvgVal a0 a1 a2 a3 (-(h + α * h) / 2) (α * h)) +
          (-(1 - lam * α / (2 * (1 + α)))) *
            (v0' - cubicAvgVal a0 a1 a2 a3 (-lam * h) h) +
          (lam / (2 * (1 + α))) *
            (vm' - cubicAvgVal a0 a1 a2 a3 (-(h + α * h) / 2 - lam * h) (α * h))) := by
  dsimp only [cubicAvgVal]; field_simp; ring

/-! ### 3. Four-Case One-Step Error Expansions for `blockExactAvg` -/

private theorem exactAvg_local_approx {L K : ℕ} (hK2 : 2 ≤ K) {u lam α h t₀ M₃ M₄ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) :
    let f := advectionSol1D u t₀ s₀ t
    let x₀ := blockCellCenter α h p
    let w₀ := blockCellWidth α h p
    let wm := blockCellWidth α h (blockPred p)
    let wp := blockCellWidth α h (blockSucc p)
    let a0 := f x₀; let a1 := iteratedDeriv 1 f x₀
    let a2 := iteratedDeriv 2 f x₀; let a3 := iteratedDeriv 3 f x₀
    let f' := fun x ↦ f (x - lam * h)
    let R := M₄ / 24 * (3 * h) ^ 4
    0 ≤ M₄ ∧ |a3| ≤ M₃ ∧
    |blockCellAverage α h f (blockPred p) - cubicAvgVal a0 a1 a2 a3 (-(w₀ + wm) / 2) wm| ≤ R ∧
    |blockCellAverage α h f p - cubicAvgVal a0 a1 a2 a3 0 w₀| ≤ R ∧
    |blockCellAverage α h f (blockSucc p) - cubicAvgVal a0 a1 a2 a3 ((w₀ + wp) / 2) wp| ≤ R ∧
    |blockCellAverage α h f' (blockPred p) -
        cubicAvgVal a0 a1 a2 a3 (-(w₀ + wm) / 2 - lam * h) wm| ≤ R ∧
    |blockCellAverage α h f' p - cubicAvgVal a0 a1 a2 a3 (-lam * h) w₀| ≤ R ∧
    |blockCellAverage α h f' (blockSucc p) -
        cubicAvgVal a0 a1 a2 a3 ((w₀ + wp) / 2 - lam * h) wp| ≤ R := by
  have hM₄f : ∀ y, |iteratedDeriv 4 (advectionSol1D u t₀ s₀ t) y| ≤ M₄ := fun y ↦ by
    rw [advectionSol1D_iteratedDeriv]; exact hM₄ _
  refine ⟨le_trans (abs_nonneg _) (hM₄ 0), by rw [advectionSol1D_iteratedDeriv]; exact hM₃ _,
    blockCellAverage_local_approx hK2 hα hα1 hh hlam hlam1
      (advectionSol1D_contDiff hs₀ t) (advectionSol1D_periodic hper t) hM₄f p⟩

/-- One-step truncation error on Cartesian background cells away from the cut cell
(`p.2.1 ∉ {K, 0, 1}`): third order $O(h^3)$. -/
theorem blockOneStepError_exactAvg_normal {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ M₃ M₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdt : dt = lam * h / u)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) (hK : p.2.1 ≠ K) (h0 : p.2.1 ≠ 0) (h1 : p.2.1 ≠ 1) :
    |blockOneStepError u dt lam α h (blockForwardSlope α h)
        (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p| ≤
      exactOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  rcases exactAvg_local_approx (u := u) (t₀ := t₀) (by omega : 2 ≤ K) hα hα1 hh hlam hlam1
    hs₀ hper hM₃ hM₄ t p with ⟨hM₄_nn, hfM₃, hm, h0a, hp, _, h0a', _⟩
  have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_pos p (by omega)]; omega
  have hsn0 : (blockSucc p).2.1 ≠ 0 := by
    rw [blockSucc_snd_of_lt p (by have := p.2.2; omega)]; omega
  simp only [blockCellWidth_def, h0, hpn0, hsn0, ↓reduceIte] at hm h0a hp h0a'
  rw [blockOneStepError_def,
    blockMusclTrapPhi_forward_normal (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hK h0 h1]
  simp only [blockExactAvg_apply, advectionSol1D_step_eq (ne_of_gt hu) hdt s₀ t]
  refine exactAvg_bound_of_decomp hL hK3 hα hh hM₄_nn
    (poly_id_normal (advectionSol1D u t₀ s₀ t (blockCellCenter α h p))
      (iteratedDeriv 1 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 3 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      h lam _ _ _ _) ?_ hfM₃ ?_
  · rw [abs_le]
    have h1m : 0 ≤ lam * (1 - lam) := by nlinarith
    have h2m : lam * (1 - lam) ≤ 1 := by nlinarith
    constructor <;> nlinarith [mul_nonneg h1m (show 0 ≤ lam + 1 by linarith)]
  · exact abs_lincomb5_le h0a hm hp h0a' h0a (B := 5) (by
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_neg,
        abs_of_nonneg (by nlinarith), abs_neg, abs_one, abs_zero]; nlinarith)

/-- One-step truncation error on the left transition cell (`p.2.1 = K`, cell $-1$): leading
$h^2 s_{xx}$ term with coefficient `fwdTransitionCoeff α lam` plus $O(h^3)$ remainder. -/
theorem blockOneStepError_exactAvg_K {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ M₃ M₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdt : dt = lam * h / u)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) (hp : p.2.1 = K) :
    |blockOneStepError u dt lam α h (blockForwardSlope α h)
        (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p -
      fwdTransitionCoeff α lam * h ^ 2 *
        iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)| ≤
      exactOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  rcases exactAvg_local_approx (u := u) (t₀ := t₀) (by omega : 2 ≤ K) hα hα1 hh hlam hlam1
    hs₀ hper hM₃ hM₄ t p with ⟨hM₄_nn, hfM₃, hm, h0a, hp_a, _, h0a', hp'⟩
  have h0_ne : p.2.1 ≠ 0 := by omega
  have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_pos p (by omega)]; omega
  have hs0 : (blockSucc p).2.1 = 0 := blockSucc_snd_of_eq p hp
  simp only [blockCellWidth_def, h0_ne, hpn0, hs0, ↓reduceIte] at hm h0a hp_a h0a' hp'
  rw [blockOneStepError_def,
    blockMusclTrapPhi_forward_K (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hp,
    fwdTransitionCoeff_eq_simplified hα lam]
  simp only [blockExactAvg_apply, advectionSol1D_step_eq (ne_of_gt hu) hdt s₀ t]
  have h1α : 1 + α ≠ 0 := by linarith
  have hq : lam / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hqa : lam * α / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  refine exactAvg_bound_of_decomp hL hK3 hα hh hM₄_nn
    (poly_id_K h1α (advectionSol1D u t₀ s₀ t (blockCellCenter α h p))
      (iteratedDeriv 1 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 3 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      h lam _ _ _ _ _) ?_ hfM₃ ?_
  · have hpoly : |α ^ 2 - 2 * α * lam + α - 2 * lam ^ 3 - lam ^ 2 + lam + 2| ≤ 8 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam, pow_nonneg hlam 3]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    nlinarith
  · exact abs_lincomb5_le h0a hm hp_a h0a' hp' (B := 5) (by
      simp only [abs_neg]
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith),
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith)

/-- One-step truncation error on the cut cell (`p.2.1 = 0`, cell $0$): third order $O(h^3)$
uniformly in $\alpha \in (0, 1]$ with exact cancellation of $h^2 s_{xx}$ and $1/\alpha$ terms. -/
theorem blockOneStepError_exactAvg_zero {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ M₃ M₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdt : dt = lam * h / u)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) (hp : p.2.1 = 0) :
    |blockOneStepError u dt lam α h (blockForwardSlope α h)
        (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p| ≤
      exactOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  rcases exactAvg_local_approx (u := u) (t₀ := t₀) (by omega : 2 ≤ K) hα hα1 hh hlam hlam1
    hs₀ hper hM₃ hM₄ t p with ⟨hM₄_nn, hfM₃, hm, h0a, hp_a, hm', h0a', hp'⟩
  have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_zero p hp]; omega
  have hsn0 : (blockSucc p).2.1 ≠ 0 := by rw [blockSucc_snd_of_lt p (by omega), hp]; omega
  simp only [blockCellWidth_def, hp, hpn0, hsn0, ↓reduceIte] at hm h0a hp_a hm' h0a' hp'
  rw [blockOneStepError_def,
    blockMusclTrapPhi_forward_zero (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hp]
  simp only [blockExactAvg_apply, advectionSol1D_step_eq (ne_of_gt hu) hdt s₀ t]
  have h1α : 1 + α ≠ 0 := by linarith
  have hq : lam / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hq_nn : 0 ≤ lam / (2 * (1 + α)) := by positivity
  refine exactAvg_bound_of_decomp hL hK3 hα hh hM₄_nn
    (poly_id_zero h1α (advectionSol1D u t₀ s₀ t (blockCellCenter α h p))
      (iteratedDeriv 1 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 3 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      h lam _ _ _ _ _ _) ?_ hfM₃ ?_
  · rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hlam,
      abs_of_pos (by nlinarith : 0 < α + lam ^ 2 + 1), abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    nlinarith
  · have h4 := abs_lincomb5_le
      (show |(0 : ℝ)| ≤ M₄ / 24 * (3 * h) ^ 4 by simp only [abs_zero]; positivity)
      hp_a hm hp' hm' (c1 := 0) (c2 := -(lam / (2 * (1 + α)))) (c3 := lam / (2 * (1 + α)))
      (c4 := -(lam / (2 * (1 + α)))) (c5 := lam / (2 * (1 + α))) (B := 2) (by
        simp only [abs_zero, abs_neg, abs_of_nonneg hq_nn]; linarith)
    simp only [zero_mul, zero_add] at h4
    have he0 := le_trans (abs_sub _ _) (add_le_add h0a h0a')
    have hR_nn : 0 ≤ M₄ / 24 * (3 * h) ^ 4 := by positivity
    exact le_trans (abs_add_le _ _) (by linarith [he0, h4])

/-- One-step truncation error on the right transition cell (`p.2.1 = 1`, cell $+1$): leading
$h^2 s_{xx}$ term with coefficient `-fwdTransitionCoeff α lam` plus $O(h^3)$ remainder. -/
theorem blockOneStepError_exactAvg_one {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ M₃ M₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdt : dt = lam * h / u)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) (hp : p.2.1 = 1) :
    |blockOneStepError u dt lam α h (blockForwardSlope α h)
        (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p -
      (-fwdTransitionCoeff α lam) * h ^ 2 *
        iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)| ≤
      exactOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  rcases exactAvg_local_approx (u := u) (t₀ := t₀) (by omega : 2 ≤ K) hα hα1 hh hlam hlam1
    hs₀ hper hM₃ hM₄ t p with ⟨hM₄_nn, hfM₃, hm, h0a, hp_a, hm', h0a', _⟩
  have h0_ne : p.2.1 ≠ 0 := by omega
  have hp0 : (blockPred p).2.1 = 0 := by rw [blockPred_snd_of_pos p (by omega), hp]
  have hsn0 : (blockSucc p).2.1 ≠ 0 := by rw [blockSucc_snd_of_lt p (by omega), hp]; omega
  simp only [blockCellWidth_def, h0_ne, hp0, hsn0, ↓reduceIte] at hm h0a hp_a hm' h0a'
  rw [blockOneStepError_def,
    blockMusclTrapPhi_forward_one (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hp,
    fwdTransitionCoeff_eq_simplified hα lam]
  simp only [blockExactAvg_apply, advectionSol1D_step_eq (ne_of_gt hu) hdt s₀ t]
  have h1α : 1 + α ≠ 0 := by linarith
  have hq : lam / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hqa : lam * α / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  refine exactAvg_bound_of_decomp hL hK3 hα hh hM₄_nn
    (poly_id_one h1α (advectionSol1D u t₀ s₀ t (blockCellCenter α h p))
      (iteratedDeriv 1 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      (iteratedDeriv 3 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p))
      h lam _ _ _ _ _) ?_ hfM₃ ?_
  · have hpoly : |α ^ 2 + 2 * α * lam + α + 2 * lam ^ 3 - lam ^ 2 - lam + 2| ≤ 8 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam, pow_nonneg hlam 3]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    nlinarith
  · exact abs_lincomb5_le h0a hp_a hm h0a' hm' (B := 5) (by
      simp only [abs_neg]
      rw [abs_of_nonneg (by nlinarith [show 0 ≤ lam * α / (2 * (1 + α)) by positivity]),
        abs_of_nonneg (by nlinarith), abs_of_nonneg (by positivity),
        abs_of_nonneg (by linarith)]
      nlinarith)

/-! ### 4. Wendroff-White Perturbation `wwGamma`, `wwGridFunc`, and Cancellation -/

/-- Wendroff-White cut-cell perturbation supported on cut cells (`p.2.1 = 0`). -/
noncomputable def wwGamma {L K : ℕ} (α h u t₀ lam : ℝ) (s₀ : ℝ → ℝ) (t : ℝ)
    (p : BlockGrid L K) : ℝ :=
  if p.2.1 = 0 then
    wwGammaCoeff α lam * h ^ 2 *
      iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)
  else 0

theorem wwGamma_def {L K : ℕ} (α h u t₀ lam : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) (p : BlockGrid L K) :
    wwGamma α h u t₀ lam s₀ t p =
      if p.2.1 = 0 then
        wwGammaCoeff α lam * h ^ 2 *
          iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)
      else 0 := by rfl

/-- Wendroff-White modified grid function $\bar{w}^n = \bar{s}^n + \gamma^n$ on `BlockGrid L K`. -/
noncomputable def wwGridFunc {L K : ℕ} (α h u t₀ lam : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) :
    BlockGrid L K → ℝ :=
  blockExactAvg α h u t₀ s₀ t + wwGamma α h u t₀ lam s₀ t

theorem wwGridFunc_def {L K : ℕ} (α h u t₀ lam : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) :
    wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t =
      blockExactAvg α h u t₀ s₀ t + wwGamma α h u t₀ lam s₀ t := by rfl

/-- Uniform constant for the third-order Wendroff-White one-step truncation error bound. -/
noncomputable def wwOneStepErrConst (D M₃ M₄ : ℝ) : ℝ := 2 * M₃ + 7 * M₄ * D

theorem wwOneStepErrConst_def (D M₃ M₄ : ℝ) :
    wwOneStepErrConst D M₃ M₄ = 2 * M₃ + 7 * M₄ * D := by rfl

private theorem abs_iteratedDeriv2_sub_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₃ : ℝ}
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (x y : ℝ) :
    |iteratedDeriv 2 s₀ x - iteratedDeriv 2 s₀ y| ≤ M₃ * |x - y| := by
  have hdiff : Differentiable ℝ (iteratedDeriv 2 s₀) :=
    hs₀.differentiable_iteratedDeriv 2 (by norm_num)
  have hderiv : ∀ z, ‖deriv (iteratedDeriv 2 s₀) z‖ ≤ M₃ := fun z ↦ by
    rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hM₃ z
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ hderiv z) convex_univ (Set.mem_univ y) (Set.mem_univ x)

private theorem abs_wwGamma_step_sub_le {L K : ℕ} {u dt lam α h t₀ M₃ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hdt : dt = lam * h / u) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (t : ℝ) (p : BlockGrid L K) :
    |wwGamma α h u t₀ lam s₀ (t + dt) p - wwGamma α h u t₀ lam s₀ t p| ≤
      (1 / 2) * M₃ * h ^ 3 := by
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  rw [wwGamma_def, wwGamma_def]; split_ifs
  · have hu0 : u ≠ 0 := ne_of_gt hu
    set x := blockCellCenter α h p - u * (t - t₀)
    have hfac : wwGammaCoeff α lam * h ^ 2 *
        iteratedDeriv 2 (advectionSol1D u t₀ s₀ (t + dt)) (blockCellCenter α h p) -
        wwGammaCoeff α lam * h ^ 2 *
        iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p) =
        wwGammaCoeff α lam * h ^ 2 *
          (iteratedDeriv 2 s₀ (x - lam * h) - iteratedDeriv 2 s₀ x) := by
      rw [advectionSol1D_iteratedDeriv, advectionSol1D_iteratedDeriv, hdt]
      have heq : blockCellCenter α h p - u * (t + lam * h / u - t₀) = x - lam * h := by
        dsimp only [x]; field_simp; ring
      rw [heq]; ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos (pow_pos hh 2)]
    have hlip := abs_iteratedDeriv2_sub_le hs₀ hM₃ (x - lam * h) x
    have hdx : |(x - lam * h) - x| = lam * h := by
      rw [show (x - lam * h) - x = -(lam * h) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdx] at hlip
    have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
    have hml : M₃ * (lam * h) ≤ M₃ * h := by nlinarith [mul_nonneg hM₃_nn (le_of_lt hh)]
    have h1 := mul_le_mul_of_nonneg_right (abs_wwGammaCoeff_le hα hα1 hlam hlam1) (sq_nonneg h)
    have h2 := mul_le_mul h1 (le_trans hlip hml) (abs_nonneg _) (by positivity)
    linarith [show (1 / 2) * h ^ 2 * (M₃ * h) = (1 / 2) * M₃ * h ^ 3 by ring]
  · simp only [sub_self, abs_zero]; positivity

private theorem abs_s2_succ_sub_le {L K : ℕ} (hK1 : 1 ≤ K) {α h u t₀ M₃ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (t : ℝ) (p : BlockGrid L K) :
    |iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p) -
      iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h (blockSucc p))| ≤
      M₃ * h := by
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  obtain ⟨k, hk⟩ := blockCellLeftEdge_succ_mod hK1 α h p
  set d := (blockCellWidth α h p + blockCellWidth α h (blockSucc p)) / 2
  have hmid : blockCellCenter α h (blockSucc p) + (k : ℝ) * blockDomainLength L K α h =
      blockCellCenter α h p + d := by
    dsimp only [d]
    rw [blockCellCenter_def, blockCellCenter_def, blockCellRightEdge_def, blockCellRightEdge_def]
    rw [blockCellRightEdge_def] at hk; linarith
  have hper2 : Function.Periodic (iteratedDeriv 2 (advectionSol1D u t₀ s₀ t))
      (blockDomainLength L K α h) := (advectionSol1D_periodic hper t).iteratedDeriv 2
  have hshift : iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h (blockSucc p)) =
      iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p + d) := by
    rw [← hmid, ← zsmul_eq_mul, hper2.zsmul]
  rw [hshift, advectionSol1D_iteratedDeriv, advectionSol1D_iteratedDeriv]
  have hlip := abs_iteratedDeriv2_sub_le hs₀ hM₃
    (blockCellCenter α h p - u * (t - t₀)) (blockCellCenter α h p + d - u * (t - t₀))
  have hw1 : blockCellWidth α h p ≤ h := by rw [blockCellWidth_def]; split_ifs <;> nlinarith
  have hw2 : blockCellWidth α h (blockSucc p) ≤ h := by
    rw [blockCellWidth_def]; split_ifs <;> nlinarith
  have hd_pos : 0 < d := by
    dsimp only [d]; linarith [blockCellWidth_pos hα hh p, blockCellWidth_pos hα hh (blockSucc p)]
  have hdx : |(blockCellCenter α h p - u * (t - t₀)) -
      (blockCellCenter α h p + d - u * (t - t₀))| = d := by
    rw [show (blockCellCenter α h p - u * (t - t₀)) -
      (blockCellCenter α h p + d - u * (t - t₀)) = -d by ring, abs_neg, abs_of_pos hd_pos]
  rw [hdx] at hlip; dsimp only [d] at hlip; nlinarith

private theorem ww_transition_bound {D M₃ M₄ h fwd s2diff q gdiff base : ℝ}
    (hh : 0 < h) (hM₃ : 0 ≤ M₃)
    (hbase : |base| ≤ (M₃ / 3 + 7 * M₄ * D) * h ^ 3)
    (hfwd : |fwd| ≤ 1 / 4) (hs2 : |s2diff| ≤ M₃ * h)
    (hq_nn : 0 ≤ q) (hq : q ≤ 1 / 2) (hg : |gdiff| ≤ (1 / 2) * M₃ * h ^ 3) :
    |base + fwd * h ^ 2 * s2diff + q * gdiff| ≤ (2 * M₃ + 7 * M₄ * D) * h ^ 3 := by
  have ht2 : |fwd * h ^ 2 * s2diff| ≤ (1 / 4) * M₃ * h ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 2)]
    have h1 := mul_le_mul_of_nonneg_right hfwd (sq_nonneg h)
    have h2 := mul_le_mul h1 hs2 (abs_nonneg _) (by positivity)
    linarith [show (1 / 4) * h ^ 2 * (M₃ * h) = (1 / 4) * M₃ * h ^ 3 by ring]
  have ht3 : |q * gdiff| ≤ (1 / 4) * M₃ * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg hq_nn]
    have h2 := mul_le_mul hq hg (abs_nonneg _) (by norm_num)
    linarith [show (1 / 2) * ((1 / 2) * M₃ * h ^ 3) = (1 / 4) * M₃ * h ^ 3 by ring]
  have a1 := abs_add_le (base + fwd * h ^ 2 * s2diff) (q * gdiff)
  have a2 := abs_add_le base (fwd * h ^ 2 * s2diff)
  nlinarith [pow_pos hh 3]

/-- First Wendroff-White condition: the modified grid function `wwGridFunc` differs from the exact
cell averages `blockExactAvg` by at most $\frac{1}{2} M_2 h^2$ uniformly in $t$ and grid cell. -/
theorem wwGridFunc_sub_exactAvg_bound {L K : ℕ} {α h u t₀ lam M₂ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {s₀ : ℝ → ℝ} (hM₂ : ∀ y, |iteratedDeriv 2 s₀ y| ≤ M₂) (t : ℝ) :
    ‖wwGridFunc (L := L) (K := K) α h u t₀ lam s₀ t - blockExactAvg α h u t₀ s₀ t‖ ≤
      (1 / 2) * M₂ * h ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  rw [wwGridFunc_def, add_sub_cancel_left, pi_norm_le_iff_of_nonneg (by positivity)]
  intro p; rw [Real.norm_eq_abs, wwGamma_def]; split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 2), advectionSol1D_iteratedDeriv]
    have h1 := mul_le_mul_of_nonneg_right (abs_wwGammaCoeff_le hα hα1 hlam hlam1) (sq_nonneg h)
    have h2 := mul_le_mul h1 (hM₂ (blockCellCenter α h p - u * (t - t₀)))
      (abs_nonneg _) (by positivity)
    linarith [show (1 / 2) * h ^ 2 * M₂ = (1 / 2) * M₂ * h ^ 2 by ring]
  · simp only [abs_zero]; positivity

/-- Second Wendroff-White condition: the one-step truncation error of `wwGridFunc` is uniformly
third order $O(h^3)$ on every cell of `BlockGrid L K`. -/
theorem wwGridFunc_oneStepError_bound {L K : ℕ} (hL : 1 ≤ L) (hK3 : 3 ≤ K)
    {u dt lam α h t₀ M₃ M₄ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hdt : dt = lam * h / u)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ (blockDomainLength L K α h))
    (hM₃ : ∀ y, |iteratedDeriv 3 s₀ y| ≤ M₃) (hM₄ : ∀ y, |iteratedDeriv 4 s₀ y| ≤ M₄)
    (t : ℝ) (p : BlockGrid L K) :
    |blockOneStepError u dt lam α h (blockForwardSlope α h)
        (wwGridFunc α h u t₀ lam s₀ t) (wwGridFunc α h u t₀ lam s₀ (t + dt)) p| ≤
      wwOneStepErrConst (blockDomainLength L K α h) M₃ M₄ * h ^ 3 := by
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have h1α : 1 + α ≠ 0 := by linarith
  have hq : lam / (2 * (1 + α)) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcancel : lam / (1 + α) * wwGammaCoeff α lam = fwdTransitionCoeff α lam := by
    rw [wwGammaCoeff_eq_simplified hα lam, fwdTransitionCoeff_eq_simplified hα lam]
    field_simp; ring
  have hdecomp :
      blockOneStepError u dt lam α h (blockForwardSlope α h)
          (wwGridFunc α h u t₀ lam s₀ t) (wwGridFunc α h u t₀ lam s₀ (t + dt)) p =
        blockOneStepError u dt lam α h (blockForwardSlope α h)
          (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p +
        blockOneStepError u dt lam α h (blockForwardSlope α h)
          (wwGamma α h u t₀ lam s₀ t) (wwGamma α h u t₀ lam s₀ (t + dt)) p := by
    rw [wwGridFunc_def, wwGridFunc_def, blockOneStepError_def, blockOneStepError_def,
      blockOneStepError_def, blockMusclTrapPhi_add u dt lam α h (blockForwardSlope_add α h)]
    simp only [Pi.add_apply]; ring
  rw [hdecomp, wwOneStepErrConst_def]
  by_cases hpK : p.2.1 = K
  · have hbase := blockOneStepError_exactAvg_K hL hK3 (t₀ := t₀) hα hα1 hh hu hlam hlam1 hdt
      hs₀ hper hM₃ hM₄ t p hpK
    rw [exactOneStepErrConst_def] at hbase
    have hp0 : p.2.1 ≠ 0 := by omega
    have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_pos p (by omega)]; omega
    have hs0 : (blockSucc p).2.1 = 0 := blockSucc_snd_of_eq p hpK
    have hgam :
        blockOneStepError u dt lam α h (blockForwardSlope α h)
            (wwGamma α h u t₀ lam s₀ t) (wwGamma α h u t₀ lam s₀ (t + dt)) p =
          -(lam / (2 * (1 + α))) * (wwGamma α h u t₀ lam s₀ t (blockSucc p) +
            wwGamma α h u t₀ lam s₀ (t + dt) (blockSucc p)) := by
      rw [blockOneStepError_def,
        blockMusclTrapPhi_forward_K (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hpK]
      simp only [wwGamma_def, hp0, hpn0, ↓reduceIte]; ring
    rw [hgam]
    set g0 := wwGamma α h u t₀ lam s₀ t (blockSucc p)
    set g1 := wwGamma α h u t₀ lam s₀ (t + dt) (blockSucc p)
    set s2p := iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)
    set s2s := iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h (blockSucc p))
    have hg0 : g0 = wwGammaCoeff α lam * h ^ 2 * s2s := by
      dsimp only [g0, s2s]; rw [wwGamma_def]; simp [hs0]
    rw [show blockOneStepError u dt lam α h (blockForwardSlope α h)
          (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p +
        -(lam / (2 * (1 + α))) * (g0 + g1) =
        (blockOneStepError u dt lam α h (blockForwardSlope α h)
          (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p -
          fwdTransitionCoeff α lam * h ^ 2 * s2p) +
        fwdTransitionCoeff α lam * h ^ 2 * (s2p - s2s) +
        (lam / (2 * (1 + α))) * (-(g1 - g0)) by rw [hg0, ← hcancel]; field_simp; ring]
    exact ww_transition_bound hh hM₃_nn hbase (abs_fwdTransitionCoeff_le hα hα1 hlam hlam1)
      (abs_s2_succ_sub_le (by omega) hα hα1 hh hs₀ hper hM₃ t p) (by positivity) hq
      (by rw [abs_neg]; exact abs_wwGamma_step_sub_le hα hα1 hh hu hlam hlam1 hdt hs₀ hM₃ t _)
  · by_cases hp0 : p.2.1 = 0
    · have hbase := blockOneStepError_exactAvg_zero hL hK3 (t₀ := t₀) hα hα1 hh hu hlam hlam1 hdt
        hs₀ hper hM₃ hM₄ t p hp0
      rw [exactOneStepErrConst_def] at hbase
      have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_zero p hp0]; omega
      have hsn0 : (blockSucc p).2.1 ≠ 0 := by rw [blockSucc_snd_of_lt p (by omega), hp0]; omega
      have hgam :
          blockOneStepError u dt lam α h (blockForwardSlope α h)
              (wwGamma α h u t₀ lam s₀ t) (wwGamma α h u t₀ lam s₀ (t + dt)) p =
            -(wwGamma α h u t₀ lam s₀ (t + dt) p - wwGamma α h u t₀ lam s₀ t p) := by
        rw [blockOneStepError_def,
          blockMusclTrapPhi_forward_zero (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh)
            hdt _ _ p hp0]
        simp only [wwGamma_def, hpn0, hsn0, ↓reduceIte]; ring
      rw [hgam]
      have hdt_g := abs_wwGamma_step_sub_le (t₀ := t₀) hα hα1 hh hu hlam hlam1 hdt hs₀ hM₃ t p
      have a1 := abs_add_le
        (blockOneStepError u dt lam α h (blockForwardSlope α h)
          (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p)
        (-(wwGamma α h u t₀ lam s₀ (t + dt) p - wwGamma α h u t₀ lam s₀ t p))
      rw [abs_neg] at a1; nlinarith [pow_pos hh 3]
    · by_cases hp1 : p.2.1 = 1
      · have hbase := blockOneStepError_exactAvg_one hL hK3 (t₀ := t₀) hα hα1 hh hu hlam hlam1 hdt
          hs₀ hper hM₃ hM₄ t p hp1
        rw [exactOneStepErrConst_def] at hbase
        have hpred0 : (blockPred p).2.1 = 0 := by rw [blockPred_snd_of_pos p (by omega), hp1]
        have hsn0 : (blockSucc p).2.1 ≠ 0 := by rw [blockSucc_snd_of_lt p (by omega), hp1]; omega
        have hgam :
            blockOneStepError u dt lam α h (blockForwardSlope α h)
                (wwGamma α h u t₀ lam s₀ t) (wwGamma α h u t₀ lam s₀ (t + dt)) p =
              (lam / (2 * (1 + α))) * (wwGamma α h u t₀ lam s₀ t (blockPred p) +
                wwGamma α h u t₀ lam s₀ (t + dt) (blockPred p)) := by
          rw [blockOneStepError_def,
            blockMusclTrapPhi_forward_one (by omega : 2 ≤ K) hα (ne_of_gt hu) (ne_of_gt hh)
              hdt _ _ p hp1]
          simp only [wwGamma_def, hp0, hsn0, ↓reduceIte]; ring
        rw [hgam]
        set g0 := wwGamma α h u t₀ lam s₀ t (blockPred p)
        set g1 := wwGamma α h u t₀ lam s₀ (t + dt) (blockPred p)
        set s2p := iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h p)
        set s2m := iteratedDeriv 2 (advectionSol1D u t₀ s₀ t) (blockCellCenter α h (blockPred p))
        have hg0 : g0 = wwGammaCoeff α lam * h ^ 2 * s2m := by
          dsimp only [g0, s2m]; rw [wwGamma_def]; simp [hpred0]
        rw [show blockOneStepError u dt lam α h (blockForwardSlope α h)
              (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p +
            (lam / (2 * (1 + α))) * (g0 + g1) =
            (blockOneStepError u dt lam α h (blockForwardSlope α h)
              (blockExactAvg α h u t₀ s₀ t) (blockExactAvg α h u t₀ s₀ (t + dt)) p -
              (-fwdTransitionCoeff α lam) * h ^ 2 * s2p) +
            fwdTransitionCoeff α lam * h ^ 2 * (s2m - s2p) +
            (lam / (2 * (1 + α))) * (g1 - g0) by rw [hg0, ← hcancel]; field_simp; ring]
        have hs2m_sub : |s2m - s2p| ≤ M₃ * h := by
          have h' := abs_s2_succ_sub_le (u := u) (t₀ := t₀) (by omega) hα hα1 hh hs₀ hper hM₃ t
            (blockPred p)
          rwa [blockSucc_blockPred] at h'
        exact ww_transition_bound hh hM₃_nn hbase (abs_fwdTransitionCoeff_le hα hα1 hlam hlam1)
          hs2m_sub (by positivity) hq
          (abs_wwGamma_step_sub_le (t₀ := t₀) hα hα1 hh hu hlam hlam1 hdt hs₀ hM₃ t (blockPred p))
      · have hbase := blockOneStepError_exactAvg_normal hL hK3 (t₀ := t₀) hα hα1 hh hu hlam hlam1
          hdt hs₀ hper hM₃ hM₄ t p hpK hp0 hp1
        rw [exactOneStepErrConst_def] at hbase
        have hpn0 : (blockPred p).2.1 ≠ 0 := by rw [blockPred_snd_of_pos p (by omega)]; omega
        have hsn0 : (blockSucc p).2.1 ≠ 0 := by
          rw [blockSucc_snd_of_lt p (by have := p.2.2; omega)]; omega
        have hgam :
            blockOneStepError u dt lam α h (blockForwardSlope α h)
                (wwGamma α h u t₀ lam s₀ t) (wwGamma α h u t₀ lam s₀ (t + dt)) p = 0 := by
          rw [blockOneStepError_def,
            blockMusclTrapPhi_forward_normal (ne_of_gt hu) (ne_of_gt hh) hdt _ _ p hpK hp0 hp1]
          simp only [wwGamma_def, hp0, hpn0, hsn0, ↓reduceIte]; ring
        rw [hgam, add_zero]; nlinarith [pow_pos hh 3]

end Papers.arxiv_2310_16101
