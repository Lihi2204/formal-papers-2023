module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.SPLS1D
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Streamline Diffusion (`SD`) Discretization and Error Analysis (`arXiv:2302.07809v2`)

Formalizes Subsection 4.4 (`\ref{ssec:SD}`) of
`NotesArxivFE4CD-V2.tex` under standard Lean axioms:

1. Discrete streamline-diffusion formulation `\eqref{SD4model-h}` (`IsDiscreteSD1D`), coercivity
   with lower weight bound, and Lax–Milgram unique solvability.
2. Uniform weight `δ = 2 h / 3`: bilinear form identification with `convDiffForm (ε + 2 h / 3)`,
   right-hand side `\eqref{eq:RHS-sd}`, matrix assembly with `((ε / h + 2 / 3) S + C)`,
   equivalence criterion `\eqref{eq:RHS=}` between `pgLoadVec` and `sdLoadVec`, constant-forcing
   vanishing (`f = constOneL2`), and boundary-index note on `φ_n(1) = 1`.
3. Error analysis in the streamline-diffusion norm `\eqref{eq:EE-sd}`:
   * Counterexample `not_universal_sd_error_bound_without_eps_le_h` showing no universal
     `O(h^{3/2} ‖u''‖)` bound holds without an `ε ≲ h` regime hypothesis.
   * Sharp unconditional error bound `sdNorm_sub_le_unconditional` and repaired `O(h^{3/2})` bound
     `sdNorm_sub_le_of_eps_le` under `ε ≤ C₀ h`, plus a non-vacuity witness.

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809v2`), Subsection 4.4
(`\eqref{SD4model-h}`–`\eqref{eq:EE-sd}`, lines 949–1008).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix TopologicalSpace
open TauCeti (W1p Wkp)
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureIoo01SD1D :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma intervalIntegrable_unitIntervalL2_mul_sd (g₁ g₂ : UnitIntervalL2) :
    IntervalIntegrable (fun x ↦ (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((Lp.memLp g₁).integrable_mul (Lp.memLp g₂))

private lemma integral_on_meshCell_sd {n : ℕ} (hn : 1 ≤ n) (m : Fin n) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (meshNode n m.1) (meshNode n (m.1 + 1)))] g) :
    (∫ x in meshNode n m.1..meshNode n (m.1 + 1), f x) =
      ∫ x in meshNode n m.1..meshNode n (m.1 + 1), g x := by
  have hle := (meshNode_lt_succ hn m.1).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma inner_unitIntervalL2_eq_intervalIntegral (g₁ g₂ : UnitIntervalL2) :
    ⟪g₁, g₂⟫_ℝ = ∫ x in (0 : ℝ)..1, (g₁ : ℝ → ℝ) x * (g₂ : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### 1. Streamline Diffusion Discrete Problem `\eqref{SD4model-h}` and Coercivity -/

/-- Discrete streamline-diffusion variational problem `\eqref{SD4model-h}`:
find `u_h ∈ ℳ_h` such that `b_{sd}(w_h, u_h) = F_{sd}(w_h)` for all `w_h ∈ ℳ_h`. -/
def IsDiscreteSD1D (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) (f : UnitIntervalL2) (u_h : H01) : Prop :=
  u_h ∈ p1Subspace n ∧ ∀ w_h ∈ p1Subspace n, sdBilinearForm n ε δ w_h u_h = sdForcing n δ f w_h

/-- Unfolding identity for `IsDiscreteSD1D`. -/
theorem isDiscreteSD1D_def (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteSD1D n ε δ f u_h =
      (u_h ∈ p1Subspace n ∧
        ∀ w_h ∈ p1Subspace n, sdBilinearForm n ε δ w_h u_h = sdForcing n δ f w_h) := by rfl

/-- Equivalence characterization of `IsDiscreteSD1D`. -/
@[simp, grind =]
theorem isDiscreteSD1D_iff (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteSD1D n ε δ f u_h ↔
      u_h ∈ p1Subspace n ∧
        ∀ w_h ∈ p1Subspace n, sdBilinearForm n ε δ w_h u_h = sdForcing n δ f w_h := by rfl

/-- Diagonal identity for `sdBilinearForm`. -/
theorem sdBilinearForm_self (n : ℕ) (ε : ℝ) (δ : Fin n → ℝ) (v : H01) :
    sdBilinearForm n ε δ v v =
      ε * ‖v‖ ^ 2 +
        ∑ i : Fin n, δ i *
          ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 := by
  rw [sdBilinearForm_apply, real_inner_self_eq_norm_sq, convectionForm_self, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [sq]

/-- Coercivity lower bound `(ε + δMin) * ‖v‖^2 ≤ sdBilinearForm n ε δ v v` when `1 ≤ n` and
`∀ i, δMin ≤ δ i`. -/
theorem sdBilinearForm_coercive {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {δ : Fin n → ℝ} {δMin : ℝ}
    (hδ : ∀ i : Fin n, δMin ≤ δ i) (v : H01) :
    (ε + δMin) * ‖v‖ ^ 2 ≤ sdBilinearForm n ε δ v v := by
  rw [sdBilinearForm_self]
  have hsum : δMin * ‖v‖ ^ 2 ≤
      ∑ i : Fin n, δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 := by
    have hcell : ∀ i : Fin n,
        δMin * (∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2) ≤
          δ i * ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 := fun i ↦
      mul_le_mul_of_nonneg_right (hδ i)
        (intervalIntegral.integral_nonneg (meshNode_lt_succ hn i.1).le fun _ _ ↦ sq_nonneg _)
    have hmesh : ∑ i : Fin n,
          ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 = ‖v‖ ^ 2 := by
      have hi : IntervalIntegrable (fun x ↦ ((v : ℝ → ℝ) x) ^ 2) volume 0 1 := by
        simpa only [sq] using
          intervalIntegrable_unitIntervalL2_mul_sd (v : UnitIntervalL2) (v : UnitIntervalL2)
      rw [sum_intervalIntegral_mesh hn hi, ← TauCeti.D1p0.norm_sq_eq_intervalIntegral zero_le_one v]
    calc δMin * ‖v‖ ^ 2
        = ∑ i : Fin n, δMin *
            ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 := by
          rw [← Finset.mul_sum, hmesh]
      _ ≤ ∑ i : Fin n, δ i *
            ∫ x in meshNode n i.1..meshNode n (i.1 + 1), ((v : ℝ → ℝ) x) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcell i
  linarith

/-- Existence and uniqueness of the discrete streamline-diffusion solution `\eqref{SD4model-h}`
when `1 ≤ n` and `∃ δMin, (∀ i, δMin ≤ δ i) ∧ 0 < ε + δMin`. -/
theorem existsUnique_isDiscreteSD1D {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {δ : Fin n → ℝ}
    (f : UnitIntervalL2) (hpos : ∃ δMin : ℝ, (∀ i : Fin n, δMin ≤ δ i) ∧ 0 < ε + δMin) :
    ∃! u_h : H01, IsDiscreteSD1D n ε δ f u_h := by
  obtain ⟨δMin, hδ, hcoer_pos⟩ := hpos
  let B : p1Subspace n →L[ℝ] p1Subspace n →L[ℝ] ℝ :=
    ((sdBilinearForm n ε δ).bilinearComp (p1Subspace n).subtypeL (p1Subspace n).subtypeL).flip
  have hcoer : IsCoercive B := ⟨ε + δMin, hcoer_pos, fun v ↦ by
    change (ε + δMin) * ‖v‖ * ‖v‖ ≤ sdBilinearForm n ε δ v.1 v.1
    rw [mul_assoc, ← sq, ← Submodule.norm_coe]
    exact sdBilinearForm_coercive hn ε hδ v.1⟩
  let ℓ : StrongDual ℝ (p1Subspace n) :=
    LinearMap.mkContinuous ((sdForcing n δ f).toLinearMap.comp (p1Subspace n).subtype)
      ‖sdForcing n δ f‖ fun v ↦ by
        simpa [Real.norm_eq_abs, Submodule.norm_coe] using (sdForcing n δ f).le_opNorm v.1
  obtain ⟨u_sub, hu_sub, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  refine ⟨u_sub.1, ⟨u_sub.2, fun w_h hw_h ↦ ?_⟩, fun u' ⟨hu'_mem, hu'_var⟩ ↦ ?_⟩
  · simpa [B, ℓ] using hu_sub ⟨w_h, hw_h⟩
  · exact congrArg Subtype.val (huniq ⟨u', hu'_mem⟩ fun w_sub ↦ by
      simpa [B, ℓ] using hu'_var w_sub.1 w_sub.2)

/-- Existence and uniqueness of `\eqref{SD4model-h}` when `1 ≤ n`, `0 ≤ ε`, and `∀ i, 0 < δ i`. -/
theorem existsUnique_isDiscreteSD1D_of_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, 0 < δ i) (f : UnitIntervalL2) :
    ∃! u_h : H01, IsDiscreteSD1D n ε δ f u_h := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ δ hne
  exact existsUnique_isDiscreteSD1D hn f
    ⟨δ i0, fun i ↦ hi0 i (Finset.mem_univ i), add_pos_of_nonneg_of_pos hε (hδ i0)⟩

/-! ### 2. Uniform Weight `δ = 2h/3`, Matrix Assembly, and PG–SD Comparison -/

/-- For uniform weights `δ_i = 2 h / 3` (`1 ≤ n`), `b_{sd}(w, u) = (ε + 2h/3) ⟪u, w⟫ + (u', w)`. -/
theorem sdBilinearForm_uniform_eq {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (w u : H01) :
    sdBilinearForm n ε (fun _ ↦ 2 * meshStep n / 3) w u =
      (ε + 2 * meshStep n / 3) * ⟪u, w⟫_ℝ + convectionForm w u := by
  rw [sdBilinearForm_apply, ← Finset.mul_sum,
    sum_intervalIntegral_mesh hn
      (intervalIntegrable_unitIntervalL2_mul_sd (u : UnitIntervalL2) (w : UnitIntervalL2)),
    ← TauCeti.D1p0.inner_eq_intervalIntegral zero_le_one u w]
  ring

/-- Identification `sdBilinearForm n ε (fun _ ↦ 2h/3) w u = convDiffForm (ε + 2h/3) w u`. -/
theorem sdBilinearForm_uniform_eq_convDiffForm {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (w u : H01) :
    sdBilinearForm n ε (fun _ ↦ 2 * meshStep n / 3) w u =
      convDiffForm (ε + 2 * meshStep n / 3) w u := by
  rw [sdBilinearForm_uniform_eq hn, convDiffForm_apply]

/-- Streamline-diffusion forcing `\eqref{eq:RHS-sd}` for uniform weight `δ = 2 h / 3`. -/
theorem sdForcing_uniform_eq {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2) (w : H01) :
    sdForcing n (fun _ ↦ 2 * meshStep n / 3) f w =
      l2Forcing f w + (2 * meshStep n / 3) * ⟪f, (w : UnitIntervalL2)⟫_ℝ := by
  rw [sdForcing_apply, ← Finset.mul_sum,
    sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_sd f (w : UnitIntervalL2)),
    ← inner_unitIntervalL2_eq_intervalIntegral]

/-- Equivalence between uniform-weight `\eqref{SD4model-h}` and the linear system
`((ε / h + 2 / 3) S + C) *ᵥ U = sdLoadVec n f` for a nodal coordinate vector `U`. -/
theorem isDiscreteSD1D_uniform_sum_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2)
    (U : Fin (n - 1) → ℝ) :
    IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f
        (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ↔
      ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
        sdLoadVec n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu0 : (∑ i : Fin (0 - 1), U i • hatBasisH01 0 i) = 0 := by simp
    have hbot : ∀ w ∈ p1Subspace 0, w = 0 := fun w hw ↦ by
      rw [p1Subspace_def, Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨V, rfl⟩ := hw
      simp
    simp only [isDiscreteSD1D_iff, hu0]
    refine ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ ↦ ⟨(p1Subspace 0).zero_mem, fun w hw ↦ ?_⟩⟩
    simp [hbot w hw]
  · have hcoeff : (ε + 2 * meshStep n / 3) / meshStep n = ε / meshStep n + 2 / 3 := by
      have hh := (meshStep_pos hn).ne'
      field_simp [hh]
    have humem : (∑ i : Fin (n - 1), U i • hatBasisH01 n i) ∈ p1Subspace n :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n i)
    rw [isDiscreteSD1D_iff]
    have hcoord : (∀ j : Fin (n - 1),
        sdBilinearForm n ε (fun _ ↦ 2 * meshStep n / 3) (hatBasisH01 n j)
            (∑ i : Fin (n - 1), U i • hatBasisH01 n i) =
          sdForcing n (fun _ ↦ 2 * meshStep n / 3) f (hatBasisH01 n j)) ↔
        ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
          sdLoadVec n f := by
      refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
      · have hj := h j
        simp_rw [sdBilinearForm_uniform_eq_convDiffForm hn, map_sum, map_smul, smul_eq_mul,
          convDiffForm_hatBasisH01, hcoeff] at hj
        simpa [Matrix.mulVec, dotProduct, sdLoadVec_apply, mul_comm (U _)] using hj
      · have hj := congrFun h j
        simp_rw [sdBilinearForm_uniform_eq_convDiffForm hn, map_sum, map_smul, smul_eq_mul,
          convDiffForm_hatBasisH01, hcoeff]
        simpa [Matrix.mulVec, dotProduct, sdLoadVec_apply, mul_comm (U _)] using hj
    refine ⟨fun ⟨_, hvar⟩ ↦ hcoord.mp fun j ↦ hvar _ (hatBasisH01_mem_p1Subspace n j),
      fun hmat ↦ ⟨humem, fun w_h hw_h ↦ ?_⟩⟩
    rw [p1Subspace_def, Submodule.mem_span_range_iff_exists_fun] at hw_h
    obtain ⟨V, rfl⟩ := hw_h
    have hcol := hcoord.mpr hmat
    have hsum : sdBilinearForm n ε (fun _ ↦ 2 * meshStep n / 3)
          (∑ j : Fin (n - 1), V j • hatBasisH01 n j) =
        ∑ j : Fin (n - 1),
          V j • sdBilinearForm n ε (fun _ ↦ 2 * meshStep n / 3) (hatBasisH01 n j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    rw [hsum, sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_apply, smul_eq_mul, hcol j, map_smul, smul_eq_mul]

/-- Full equivalence between uniform-weight `\eqref{SD4model-h}` and the matrix equation
`((ε / h + 2 / 3) S + C) *ᵥ U = sdLoadVec n f`. -/
theorem isDiscreteSD1D_uniform_iff_matrixEq (n : ℕ) (ε : ℝ) (f : UnitIntervalL2) (u_h : H01) :
    IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f u_h ↔
      ∃ U : Fin (n - 1) → ℝ, u_h = ∑ i : Fin (n - 1), U i • hatBasisH01 n i ∧
        ((ε / meshStep n + 2 / 3) • stiffnessMatrixS n + convectionMatrixC n) *ᵥ U =
          sdLoadVec n f := by
  constructor
  · intro hu
    obtain ⟨U, hU, -⟩ := (mem_p1Subspace_iff_existsUnique_coord n u_h).mp hu.1
    exact ⟨U, hU, (isDiscreteSD1D_uniform_sum_iff_matrixEq n ε f U).mp (hU ▸ hu)⟩
  · rintro ⟨U, rfl, hmat⟩
    exact (isDiscreteSD1D_uniform_sum_iff_matrixEq n ε f U).mpr hmat

/-- Integral of the sum of all cell bubbles over `[0, 1]` equals `2 / 3` (`1 ≤ n`). -/
theorem integral_sum_bubbleFun {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, ∑ i : Fin n, bubbleFun n i x = 2 / 3 := by
  rw [intervalIntegral.integral_finsetSum
    fun i _ ↦ (continuous_bubbleFun n i).intervalIntegrable 0 1]
  simp_rw [intervalIntegral_bubbleFun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, meshStep_eq]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

private lemma intervalIntegrable_mul_bubbleSum (n : ℕ) (f w : UnitIntervalL2) :
    IntervalIntegrable
      (fun x ↦ (f : ℝ → ℝ) x * ((w : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x)) volume 0 1 := by
  let Bsum : ℝ → ℝ := fun x ↦ ∑ i : Fin n, bubbleFun n i x
  have hBcont : Continuous Bsum :=
    continuous_finsetSum _ fun i _ ↦ continuous_bubbleFun n i
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont.continuousOn
  have hfw : IntegrableOn (fun x ↦ (f : ℝ → ℝ) x * (w : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp w)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (f : ℝ → ℝ) x * ((w : ℝ → ℝ) x * Bsum x)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.aestronglyMeasurable f).mul
      ((Lp.aestronglyMeasurable w).mul hBcont.aestronglyMeasurable)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one eNorm_ne_top eNorm_ne_top]
  refine (hfw.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hBx := hM x (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at hBx ⊢
  calc |(f : ℝ → ℝ) x * ((w : ℝ → ℝ) x * Bsum x)|
      = |(f : ℝ → ℝ) x * (w : ℝ → ℝ) x| * |Bsum x| := by rw [← mul_assoc, abs_mul]
    _ ≤ |(f : ℝ → ℝ) x * (w : ℝ → ℝ) x| * M := mul_le_mul_of_nonneg_left hBx (abs_nonneg _)
    _ = M * ‖(f : ℝ → ℝ) x * (w : ℝ → ℝ) x‖ := by rw [mul_comm, Real.norm_eq_abs]

private lemma p1CellSlope_hatBasisH01 {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) (m : Fin n) :
    p1CellSlope n (hatBasisH01 n j) m =
      if m.1 = j.1 then (n : ℝ) else if m.1 = j.1 + 1 then -(n : ℝ) else 0 := by
  have ha0 := meshNode_nonneg n m.1
  have hb1 := meshNode_le_one hn m.isLt
  have hlt := meshNode_lt_succ hn m.1
  rw [p1CellSlope_def, h01Rep_hatBasisH01 n j ⟨ha0.trans hlt.le, hb1⟩,
    h01Rep_hatBasisH01 n j ⟨ha0, hlt.le.trans hb1⟩, hatFun_node hn, hatFun_node hn, meshStep_eq]
  split_ifs <;> first | omega | simp

private lemma integral_mul_bubbleSum_p1 {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2) {w_h : H01}
    (hw : w_h ∈ p1Subspace n) :
    ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x) =
      ∑ m : Fin n, p1CellSlope n w_h m * l2Forcing f (bubbleH01 n m) := by
  rw [← sum_intervalIntegral_mesh hn (intervalIntegrable_mul_bubbleSum n f (w_h : UnitIntervalL2))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcell_congr :
      (∫ x in meshNode n m.1..meshNode n (m.1 + 1),
          (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x)) =
        p1CellSlope n w_h m *
          ∫ x in meshNode n m.1..meshNode n (m.1 + 1), (f : ℝ → ℝ) x * bubbleFun n m x := by
    have h1 := integral_on_meshCell_sd hn m
      (f := fun x ↦ (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x))
      (g := fun x ↦ p1CellSlope n w_h m * ((f : ℝ → ℝ) x * bubbleFun n m x)) (by
        filter_upwards [p1Subspace_coe_ae_eq_slope hn hw m,
          ae_restrict_mem measurableSet_Ioo] with x hx hxm
        have hsum : ∑ i : Fin n, bubbleFun n i x = bubbleFun n m x := by
          rw [Finset.sum_eq_single m]
          · intro i _ him
            rw [bubbleFun_eq_indicator hn i x,
              Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne him.symm) hxm)]
          · exact fun h ↦ absurd (Finset.mem_univ m) h
        change (f : ℝ → ℝ) x * (((w_h : UnitIntervalL2) : ℝ → ℝ) x *
            ∑ i : Fin n, bubbleFun n i x) = _
        rw [show ((w_h : UnitIntervalL2) : ℝ → ℝ) x = p1CellSlope n w_h m from hx, hsum]
        ring)
    rw [h1, intervalIntegral.integral_const_mul]
  have hbm_int :
      ∫ x in meshNode n m.1..meshNode n (m.1 + 1), (f : ℝ → ℝ) x * bubbleFun n m x =
        l2Forcing f (bubbleH01 n m) := by
    have hint_bm : IntervalIntegrable (fun x ↦ (f : ℝ → ℝ) x * h01Rep (bubbleH01 n m) x)
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine (integrable_congr ?_).mp
        ((Lp.memLp f).integrable_mul (Lp.memLp (h01ValueL (bubbleH01 n m))))
      filter_upwards [h01ValueL_ae_eq_h01Rep (bubbleH01 n m)] with x hx
      rw [Pi.mul_apply, hx]
    rw [l2Forcing_eq_intervalIntegral, ← sum_intervalIntegral_mesh hn hint_bm,
      Finset.sum_eq_single m]
    · refine integral_on_meshCell_sd hn m ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [h01Rep_bubbleH01 n m (Ioo_subset_Icc_self (meshCell_subset_Ioo hn m hx))]
    · intro k _ hkm
      refine (integral_on_meshCell_sd hn k ?_).trans intervalIntegral.integral_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [h01Rep_bubbleH01 n m (Ioo_subset_Icc_self (meshCell_subset_Ioo hn k hx)),
        bubbleFun_eq_indicator hn m x,
        Set.indicator_of_notMem (meshCell_notMem_Icc (Fin.val_ne_of_ne hkm) hx), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ m) h
  rw [hcell_congr, hbm_int]

private lemma pgLoadVec_sub_standardLoadVec {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2)
    (j : Fin (n - 1)) :
    pgLoadVec n f j - standardLoadVec n f j =
      meshStep n * ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * ((hatBasisH01 n j : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x) := by
  have hj_lt := j.isLt
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let m0 : Fin n := ⟨j.1, by omega⟩
  let m1 : Fin n := ⟨j.1 + 1, by omega⟩
  have hmne : m0 ≠ m1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val h)
  rw [integral_mul_bubbleSum_p1 hn f (hatBasisH01_mem_p1Subspace n j),
    ← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset (Fin n)))]
  · rw [Finset.sum_pair hmne, p1CellSlope_hatBasisH01 hn j m0, p1CellSlope_hatBasisH01 hn j m1]
    simp only [m0, m1, ↓reduceIte, Nat.ne_of_gt (Nat.lt_succ_self j.1)]
    rw [pgLoadVec_apply, standardLoadVec_apply, pgTestBasis_def, map_sub, map_add,
      meshStep_eq]
    have hmul1 : (1 / (n : ℝ)) * ((n : ℝ) * l2Forcing f (bubbleH01 n m0) +
        -(n : ℝ) * l2Forcing f (bubbleH01 n m1)) =
        l2Forcing f (bubbleH01 n m0) - l2Forcing f (bubbleH01 n m1) := by
      field_simp [hn0]; ring
    rw [hmul1]
    change l2Forcing f (hatBasisH01 n j) + l2Forcing f (bubbleH01 n m0) -
        l2Forcing f (bubbleH01 n m1) - l2Forcing f (hatBasisH01 n j) = _
    ring
  · intro m _ hmn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmn
    have hm0 : m.1 ≠ j.1 := fun h ↦ hmn.1 (Fin.ext h)
    have hm1 : m.1 ≠ j.1 + 1 := fun h ↦ hmn.2 (Fin.ext h)
    rw [p1CellSlope_hatBasisH01 hn j m]
    simp [hm0, hm1]

/-- Equivalence condition `\eqref{eq:RHS=}` (`1 ≤ n`): the Petrov–Galerkin and streamline-diffusion
load vectors coincide iff `(f, w_h' ∑_i B_i) = (2/3) (f, w_h')` for all `w_h ∈ ℳ_h`. -/
theorem pgLoadVec_eq_sdLoadVec_iff {n : ℕ} (hn : 1 ≤ n) (f : UnitIntervalL2) :
    pgLoadVec n f = sdLoadVec n f ↔
      ∀ w_h ∈ p1Subspace n,
        (∫ x in (0 : ℝ)..1,
            (f : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x)) =
          (2 / 3 : ℝ) * ⟪f, (w_h : UnitIntervalL2)⟫_ℝ := by
  let L : H01 → ℝ := fun w ↦
    ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * ((w : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x)
  let R : H01 → ℝ := fun w ↦ (2 / 3 : ℝ) * ⟪f, (w : UnitIntervalL2)⟫_ℝ
  have hL_add : ∀ w₁ w₂ : H01, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ ↦ by
    dsimp only [L]
    rw [← intervalIntegral.integral_add
        (intervalIntegrable_mul_bubbleSum n f (w₁ : UnitIntervalL2))
        (intervalIntegrable_mul_bubbleSum n f (w₂ : UnitIntervalL2)),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (w₁ : UnitIntervalL2) (w₂ : UnitIntervalL2)] with x hx
    change (f : ℝ → ℝ) x * ((((w₁ : UnitIntervalL2) + (w₂ : UnitIntervalL2) : UnitIntervalL2) :
        ℝ → ℝ) x * _) = _
    rw [hx, Pi.add_apply]
    ring
  have hL_smul : ∀ (c : ℝ) (w : H01), L (c • w) = c * L w := fun c w ↦ by
    dsimp only [L]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (w : UnitIntervalL2)] with x hx
    change (f : ℝ → ℝ) x * (((c • (w : UnitIntervalL2) : UnitIntervalL2) : ℝ → ℝ) x * _) = _
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  have hL_zero : L 0 = 0 := by simpa using hL_smul 0 0
  have hbasis : pgLoadVec n f = sdLoadVec n f ↔
      ∀ j : Fin (n - 1), L (hatBasisH01 n j) = R (hatBasisH01 n j) := by
    have hh_pos : 0 < meshStep n := meshStep_pos hn
    refine ⟨fun h j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
    · have hj := congrFun h j
      rw [sdLoadVec_apply, sdForcing_uniform_eq hn] at hj
      have hsub := pgLoadVec_sub_standardLoadVec hn f j
      rw [hj, standardLoadVec_apply] at hsub
      have hmul : meshStep n * L (hatBasisH01 n j) = meshStep n * R (hatBasisH01 n j) := by
        dsimp only [L, R]; linarith
      exact mul_left_cancel₀ hh_pos.ne' hmul
    · rw [sdLoadVec_apply, sdForcing_uniform_eq hn, ← standardLoadVec_apply n f j]
      have hsub := pgLoadVec_sub_standardLoadVec hn f j
      have hmul : meshStep n * L (hatBasisH01 n j) = meshStep n * R (hatBasisH01 n j) :=
        congrArg (meshStep n * ·) (h j)
      dsimp only [L, R] at hmul
      linarith
  rw [hbasis]
  refine ⟨fun hj w_h hw_h ↦ ?_, fun hw j ↦ hw _ (hatBasisH01_mem_p1Subspace n j)⟩
  rw [p1Subspace_def] at hw_h
  induction hw_h using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨j, rfl⟩; exact hj j
  | zero =>
    change L 0 = R 0
    rw [hL_zero]
    simp [R]
  | add x y _ _ ihx ihy =>
    have hx' : L x = R x := ihx
    have hy' : L y = R y := ihy
    change L (x + y) = R (x + y)
    rw [hL_add, hx', hy']
    dsimp only [R]
    rw [← mul_add, ← inner_add_right]
    rfl
  | smul c x _ ihx =>
    have hx' : L x = R x := ihx
    change L (c • x) = R (c • x)
    rw [hL_smul, hx']
    dsimp only [R]
    rw [mul_left_comm, ← real_inner_smul_right]
    rfl

/-- For constant forcing `f = 1`, both sides of `\eqref{eq:RHS=}` vanish for all `w_h ∈ ℳ_h`. -/
theorem pg_sd_rhs_const_one {n : ℕ} (hn : 1 ≤ n) {w_h : H01} (hw : w_h ∈ p1Subspace n) :
    (∫ x in (0 : ℝ)..1,
        (constOneL2 : ℝ → ℝ) x * ((w_h : ℝ → ℝ) x * ∑ i : Fin n, bubbleFun n i x)) = 0 ∧
      (2 / 3 : ℝ) * ⟪constOneL2, (w_h : UnitIntervalL2)⟫_ℝ = 0 := by
  have hrhs : ⟪constOneL2, (w_h : UnitIntervalL2)⟫_ℝ = 0 := by
    rw [inner_unitIntervalL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, (constOneL2 : ℝ → ℝ) x * (w_h : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1, (w_h : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [constOneL2_coe_ae] with x hx
      rw [hx, one_mul]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.D1p0.intervalIntegral_eq_zero zero_le_one w_h
  refine ⟨?_, by rw [hrhs, mul_zero]⟩
  rw [integral_mul_bubbleSum_p1 hn constOneL2 hw]
  have hbubble_one : ∀ m : Fin n, l2Forcing constOneL2 (bubbleH01 n m) = 2 * meshStep n / 3 :=
    fun m ↦ by
      rw [l2Forcing_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (constOneL2 : ℝ → ℝ) x * h01Rep (bubbleH01 n m) x =
          ∫ x in Ioo (0 : ℝ) 1, bubbleFun n m x := by
        refine integral_congr_ae ?_
        filter_upwards [constOneL2_coe_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxm
        rw [hx, one_mul, h01Rep_bubbleH01 n m (Ioo_subset_Icc_self hxm)]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral_bubbleFun]
  simp_rw [hbubble_one, ← Finset.sum_mul]
  have hstep : ∑ m : Fin n, p1CellSlope n w_h m = 0 := by
    have hterm : ∀ m : Fin n,
        meshStep n * p1CellSlope n w_h m =
          h01Rep w_h (meshNode n (m.1 + 1)) - h01Rep w_h (meshNode n m.1) := fun m ↦ by
      rw [p1CellSlope_def, mul_div_cancel₀ _ (meshStep_pos hn).ne']
    have hmul : meshStep n * ∑ m : Fin n, p1CellSlope n w_h m = 0 := by
      rw [Finset.mul_sum]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range
        (fun m ↦ h01Rep w_h (meshNode n (m + 1)) - h01Rep w_h (meshNode n m)),
        Finset.sum_range_sub (fun m ↦ h01Rep w_h (meshNode n m)), meshNode_zero,
        meshNode_self hn, h01Rep_zero, h01Rep_one, sub_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (meshStep_pos hn).ne'
  rw [hstep, zero_mul]

/-- For constant forcing `f = 1`, the PG and SD load vectors agree: `F_{PG} = F_{SD}`. -/
theorem pgLoadVec_eq_sdLoadVec_const_one {n : ℕ} (hn : 1 ≤ n) :
    pgLoadVec n constOneL2 = sdLoadVec n constOneL2 :=
  (pgLoadVec_eq_sdLoadVec_iff hn constOneL2).mpr fun _ hw ↦
    (pg_sd_rhs_const_one hn hw).1.trans (pg_sd_rhs_const_one hn hw).2.symm

/-- Right-boundary hat evaluation `φ_n(1) = 1` (`1 ≤ n`), reflecting that `F_{SD}` uses interior
derivatives `φ_1', ..., φ_{n-1}'` rather than the boundary hat `φ_n`. -/
theorem hatFun_right_boundary_eq_one {n : ℕ} (hn : 1 ≤ n) : hatFun n n 1 = 1 := by
  simpa [meshNode_self hn] using hatFun_node hn n n

/-- For `f = 1`, `sdLoadVec n constOneL2 i = h = meshStep n` for every interior index `i`. -/
theorem sdLoadVec_const_one (n : ℕ) (i : Fin (n - 1)) :
    sdLoadVec n constOneL2 i = meshStep n := by
  have hi_lt := i.isLt
  have hn : 1 ≤ n := by omega
  rw [sdLoadVec_apply, sdForcing_uniform_eq hn, ← standardLoadVec_apply,
    standardLoadVec_const_one,
    show (2 * meshStep n / 3) * ⟪constOneL2, (hatBasisH01 n i : UnitIntervalL2)⟫_ℝ = 0 by
      have h0 := (pg_sd_rhs_const_one hn (hatBasisH01_mem_p1Subspace n i)).2
      have h1 : ⟪constOneL2, (hatBasisH01 n i : UnitIntervalL2)⟫_ℝ = 0 := by linarith
      rw [h1, mul_zero],
    add_zero]

/-! ### 3. Error Analysis `\eqref{eq:EE-sd}`: Counterexample, Unconditional Bound, and Repair -/

private lemma exists_sd1d_quadratic_witness :
    ∃ (u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (u_h01 : H01),
      W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01 ∧
      (u_h01 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ 1 - 2 * x) ∧
      (W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ ↦ (-2 : ℝ)) ∧
      ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ = 2 := by
  let uFun : ℝ → ℝ := fun x ↦ x * (1 - x)
  let u'Fun : ℝ → ℝ := fun x ↦ 1 - 2 * x
  have hu_cont : ContDiffOn ℝ 2 uFun (Ioo 0 1) := by
    have hc : ContDiff ℝ 2 uFun := by dsimp [uFun]; fun_prop
    exact hc.contDiffOn
  have hderiv : deriv uFun = u'Fun := by
    ext x
    have hd : HasDerivAt uFun (u'Fun x) x :=
      ((hasDerivAt_id' x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id' x))).congr_deriv
        (by dsimp [u'Fun]; ring)
    exact hd.deriv
  have hderiv2 : iteratedDeriv 2 uFun = fun _ ↦ (-2 : ℝ) := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have hd : HasDerivAt u'Fun (-2) x :=
      ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    exact hd.deriv
  have hm0 : MemLp uFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn (by dsimp [uFun]; fun_prop)
  have hm1 : MemLp u'Fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn (by dsimp [u'Fun]; fun_prop)
  have hm2 : MemLp (fun _ : ℝ ↦ (-2 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn continuousOn_const
  obtain ⟨u_wkp, hw0, _, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hu_cont hm0
    (hderiv ▸ hm1) (hderiv2 ▸ hm2)
  rw [hderiv2] at hw2
  have hu'_int0 : ∫ s in (0 : ℝ)..1, u'Fun s = 0 := by
    have hp : ∀ t, HasDerivAt uFun (u'Fun t) t := fun t ↦
      ((hasDerivAt_id' t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id' t))).congr_deriv
        (by dsimp [u'Fun]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
      ((by dsimp [u'Fun]; fun_prop : Continuous u'Fun).intervalIntegrable 0 1)]
    simp [uFun]
  let u_h01 : H01 := ⟨hm1.toLp u'Fun, by
    change hm1.toLp u'Fun ∈ TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae hm1.coeFn_toLp).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hu'_int0⟩
  have hu_ae : (u_h01 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u'Fun := hm1.coeFn_toLp
  have hval : W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01 := by
    apply Lp.ext
    rw [TauCeti.Wkp.value_lowerOrder_one]
    refine hw0.trans ?_
    refine (Filter.EventuallyEq.trans ?_ (h01ValueL_ae_eq_h01Rep u_h01).symm)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hrep : h01Rep u_h01 x = uFun x := by
      rw [h01Rep_eq_intervalIntegral (Ioo_subset_Icc_self hx),
        intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
          hu_ae),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
      have hp : ∀ t, HasDerivAt uFun (u'Fun t) t := fun t ↦
        ((hasDerivAt_id' t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id' t))).congr_deriv
          (by dsimp [u'Fun]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
        ((by dsimp [u'Fun]; fun_prop : Continuous u'Fun).intervalIntegrable 0 x)]
      simp [uFun]
    exact hrep.symm
  have hu''_ae : (W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ ↦ (-2 : ℝ)) :=
    (TauCeti.Wkp.gradient_derivW1pL_ae u_wkp).trans hw2
  have hu''_norm : ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ = 2 := by
    have hsq : ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_unitIntervalL2_eq_intervalIntegral,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1,
            (W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) : ℝ → ℝ) x *
              (W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) : ℝ → ℝ) x =
          ∫ _x in Ioo (0 : ℝ) 1, (4 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [hu''_ae] with x hx
        rw [hx]; norm_num
      rw [hcongr]
      simp; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  exact ⟨u_wkp, u_h01, hval, hu_ae, hu''_ae, hu''_norm⟩

private lemma quadratic_h01_sub_p1_norm_sq_ge {n : ℕ} (hn : 1 ≤ n) {u_h01 w_h : H01}
    (hu_ae : (u_h01 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ 1 - 2 * x))
    (hw : w_h ∈ p1Subspace n) :
    meshStep n ^ 2 / 3 ≤ ‖u_h01 - w_h‖ ^ 2 := by
  have hh_pos := meshStep_pos hn
  have hcell_ge : ∀ i : Fin n,
      meshStep n ^ 3 / 3 ≤
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
          (((u_h01 - w_h : H01) : ℝ → ℝ) x) ^ 2 := fun i ↦ by
    set a := meshNode n i.1
    set b := meshNode n (i.1 + 1)
    set c := p1CellSlope n w_h i
    set m := 1 - (a + b)
    have hab : a < b := meshNode_lt_succ hn i.1
    have hba : b - a = meshStep n := meshNode_succ_sub n i.1
    have hcell_eq :
        ∫ x in a..b, (((u_h01 - w_h : H01) : ℝ → ℝ) x) ^ 2 =
          ∫ x in a..b, (1 - 2 * x - c) ^ 2 := by
      refine integral_on_meshCell_sd hn i ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i)
          (Lp.coeFn_sub (u_h01 : UnitIntervalL2) (w_h : UnitIntervalL2)),
        ae_restrict_of_ae_restrict_of_subset (meshCell_subset_Ioo hn i) hu_ae,
        p1Subspace_coe_ae_eq_slope hn hw i] with x hsub hx1 hxw
      have hsub' : ((u_h01 - w_h : H01) : ℝ → ℝ) x = (u_h01 : ℝ → ℝ) x - (w_h : ℝ → ℝ) x := hsub
      have hx1' : (u_h01 : ℝ → ℝ) x = 1 - 2 * x := hx1
      have hxw' : (w_h : ℝ → ℝ) x = c := hxw
      rw [hsub', hx1', hxw']
    have hexp : ∫ x in a..b, (1 - 2 * x - c) ^ 2 =
        (∫ x in a..b, (a + b - 2 * x) ^ 2) +
          (m - c) ^ 2 * (b - a) := by
      have hi1 : IntervalIntegrable (fun x ↦ (a + b - 2 * x) ^ 2) volume a b :=
        (by fun_prop : Continuous fun x ↦ (a + b - 2 * x) ^ 2).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x ↦ 2 * (m - c) * (a + b - 2 * x)) volume a b :=
        (by fun_prop : Continuous fun x ↦ 2 * (m - c) * (a + b - 2 * x)).intervalIntegrable a b
      have hcongr : (fun x ↦ (1 - 2 * x - c) ^ 2) =
          fun x ↦ ((a + b - 2 * x) ^ 2 + 2 * (m - c) * (a + b - 2 * x)) + (m - c) ^ 2 := by
        ext x; dsimp only [m]; ring
      have hzero : ∫ x in a..b, 2 * (m - c) * (a + b - 2 * x) = 0 := by
        have hp : ∀ t, HasDerivAt (fun s ↦ -(a + b - 2 * s) ^ 2 / 4) (a + b - 2 * t) t :=
          fun t ↦
            ((((hasDerivAt_id' t).const_mul 2).const_sub (a + b)).pow 2).neg.div_const 4
              |>.congr_deriv (by ring)
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
            ((by fun_prop : Continuous fun x ↦ a + b - 2 * x).intervalIntegrable a b)]
        ring
      rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
        intervalIntegral.integral_add hi1 hi2, hzero, add_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm (b - a)]
    have hvar_eq : ∫ x in a..b, (a + b - 2 * x) ^ 2 = meshStep n ^ 3 / 3 := by
      have hp : ∀ t, HasDerivAt (fun s ↦ -(a + b - 2 * s) ^ 3 / 6) ((a + b - 2 * t) ^ 2) t :=
        fun t ↦
          ((((hasDerivAt_id' t).const_mul 2).const_sub (a + b)).pow 3).neg.div_const 6
            |>.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hp t)
        ((by fun_prop : Continuous fun x ↦ (a + b - 2 * x) ^ 2).intervalIntegrable a b),
        show a + b - 2 * b = -(b - a) by ring, show a + b - 2 * a = b - a by ring, hba]
      ring
    rw [hcell_eq, hexp, hvar_eq]
    have hnn : 0 ≤ (m - c) ^ 2 * (b - a) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
    linarith
  have hi : IntervalIntegrable (fun x ↦ (((u_h01 - w_h : H01) : ℝ → ℝ) x) ^ 2) volume 0 1 := by
    simpa only [sq] using
      intervalIntegrable_unitIntervalL2_mul_sd ((u_h01 - w_h : H01) : UnitIntervalL2)
        ((u_h01 - w_h : H01) : UnitIntervalL2)
  rw [TauCeti.D1p0.norm_sq_eq_intervalIntegral zero_le_one (u_h01 - w_h),
    ← sum_intervalIntegral_mesh hn hi]
  have hsum_le : ∑ _i : Fin n, meshStep n ^ 3 / 3 ≤
      ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (((u_h01 - w_h : H01) : ℝ → ℝ) x) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hcell_ge i
  have hnh : (n : ℝ) * meshStep n = 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [meshStep_eq]; field_simp [hn0]
  have hsum_eq : ∑ _i : Fin n, meshStep n ^ 3 / 3 = meshStep n ^ 2 / 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ) * (meshStep n ^ 3 / 3)
        = ((n : ℝ) * meshStep n) * meshStep n ^ 2 / 3 := by ring
      _ = meshStep n ^ 2 / 3 := by rw [hnh, one_mul]
  linarith

/-- **Counterexample to `\eqref{eq:EE-sd}` without `ε ≲ h`:** there is no universal constant
`c_sd` independent of `n` and `ε` satisfying `‖u - u_h‖_{sd} ≤ c_sd h^{3/2} ‖u''‖`. -/
theorem not_universal_sd_error_bound_without_eps_le_h :
    ¬ ∃ c_sd : ℝ, ∀ (n : ℕ) (_ : 2 ≤ n) (ε : ℝ) (_ : 0 < ε) (f : UnitIntervalL2)
      (u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (u_h01 u_h : H01),
      W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01 →
      -ε • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2) = f →
      IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f u_h →
      Real.sqrt (sdNormSq ε (2 * meshStep n / 3) (u_h01 - u_h)) ≤
        c_sd * (meshStep n) ^ (3 / 2 : ℝ) * ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ := by
  rintro ⟨c_sd, hc⟩
  obtain ⟨u_wkp, u_h01, hval, hu_ae, -, hu''_norm⟩ := exists_sd1d_quadratic_witness
  let f : UnitIntervalL2 :=
    -(1 : ℝ) • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2)
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * max c_sd 0 * Real.sqrt 3) ^ 2 + 2)
  let n : ℕ := max K 2
  have hn2 : 2 ≤ n := le_max_right K 2
  have hn1 : 1 ≤ n := by omega
  have hK_le : (K : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left K 2)
  obtain ⟨u_h, hsd, -⟩ := existsUnique_isDiscreteSD1D_of_pos hn1 zero_le_one
    (δ := fun _ ↦ 2 * meshStep n / 3) (fun _ ↦ by have := meshStep_pos hn1; positivity) f
  have hbound := hc n hn2 1 zero_lt_one f u_wkp u_h01 u_h hval rfl hsd
  have hh_pos : 0 < meshStep n := meshStep_pos hn1
  have hnorm_sq : meshStep n ^ 2 / 3 ≤ ‖u_h01 - u_h‖ ^ 2 :=
    quadratic_h01_sub_p1_norm_sq_ge hn1 hu_ae hsd.1
  have hsd_ge : meshStep n / Real.sqrt 3 ≤
      Real.sqrt (sdNormSq 1 (2 * meshStep n / 3) (u_h01 - u_h)) := by
    have h1 : meshStep n ^ 2 / 3 ≤ sdNormSq 1 (2 * meshStep n / 3) (u_h01 - u_h) := by
      rw [sdNormSq_def]
      calc meshStep n ^ 2 / 3 ≤ 1 * ‖u_h01 - u_h‖ ^ 2 := by rw [one_mul]; exact hnorm_sq
        _ ≤ (1 + 2 * meshStep n / 3) * ‖u_h01 - u_h‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : meshStep n / Real.sqrt 3 = Real.sqrt (meshStep n ^ 2 / 3) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hh_pos.le]
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  have hrpow : (meshStep n) ^ (3 / 2 : ℝ) = meshStep n * Real.sqrt (meshStep n) := by
    calc (meshStep n) ^ (3 / 2 : ℝ)
        = (meshStep n) ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = (meshStep n) ^ (1 : ℝ) * (meshStep n) ^ (1 / 2 : ℝ) := Real.rpow_add hh_pos 1 (1 / 2)
      _ = meshStep n * Real.sqrt (meshStep n) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hu''_norm, hrpow] at hbound
  have hcmp : meshStep n / Real.sqrt 3 ≤
      2 * max c_sd 0 * meshStep n * Real.sqrt (meshStep n) := by
    have h1 : c_sd * (meshStep n * Real.sqrt (meshStep n)) * 2 ≤
        max c_sd 0 * (meshStep n * Real.sqrt (meshStep n)) * 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left c_sd 0) (by positivity)) zero_le_two
    linarith [hsd_ge, hbound, h1]
  have hdiv : 1 / Real.sqrt 3 ≤ 2 * max c_sd 0 * Real.sqrt (meshStep n) := by
    refine le_of_mul_le_mul_left ?_ hh_pos
    calc meshStep n * (1 / Real.sqrt 3) = meshStep n / Real.sqrt 3 := by ring
      _ ≤ 2 * max c_sd 0 * meshStep n * Real.sqrt (meshStep n) := hcmp
      _ = meshStep n * (2 * max c_sd 0 * Real.sqrt (meshStep n)) := by ring
  have hmul_lt : 1 ≤ 2 * max c_sd 0 * Real.sqrt 3 * Real.sqrt (meshStep n) := by
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    calc (1 : ℝ) = Real.sqrt 3 * (1 / Real.sqrt 3) := by field_simp [hs3.ne']
      _ ≤ Real.sqrt 3 * (2 * max c_sd 0 * Real.sqrt (meshStep n)) :=
          mul_le_mul_of_nonneg_left hdiv hs3.le
      _ = 2 * max c_sd 0 * Real.sqrt 3 * Real.sqrt (meshStep n) := by ring
  have hsmall : 2 * max c_sd 0 * Real.sqrt 3 * Real.sqrt (meshStep n) < 1 := by
    have hC_nn : 0 ≤ 2 * max c_sd 0 * Real.sqrt 3 := by positivity
    have hsq_lt : (2 * max c_sd 0 * Real.sqrt 3 * Real.sqrt (meshStep n)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh_pos.le, meshStep_eq, one_div, mul_inv_lt_iff₀ (by positivity),
        one_pow, one_mul]
      have hn_pos : (4 * max c_sd 0 * Real.sqrt 3) ^ 2 < (n : ℝ) := by linarith
      calc (2 * max c_sd 0 * Real.sqrt 3) ^ 2
          ≤ (4 * max c_sd 0 * Real.sqrt 3) ^ 2 := by
            nlinarith [mul_nonneg (le_max_right c_sd 0) (Real.sqrt_nonneg 3)]
        _ < (n : ℝ) := hn_pos
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq_lt
  linarith

private lemma derivW1pL_value_eq_and_ibp
    {u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2}
    {u_h01 : H01} (hval : W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01) :
    W1p.value (Wkp.derivW1pL 0 1 2 u_wkp) = (u_h01 : UnitIntervalL2) ∧
      ∀ w_h : H01,
        ⟪W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp), h01ValueL w_h⟫_ℝ =
          -⟪(u_h01 : UnitIntervalL2), (w_h : UnitIntervalL2)⟫_ℝ := by
  let U0 := (TauCeti.W1p0.intervalGradientCLE
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm u_h01
  have hlo : Wkp.lowerOrder 1 u_wkp = (U0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) := by
    apply TauCeti.W1p.ext_value
    rw [hval, h01ValueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.W1p0.valueL_apply]
  have hval_u' : W1p.value (Wkp.derivW1pL 0 1 2 u_wkp) = (u_h01 : UnitIntervalL2) := by
    rw [TauCeti.Wkp.value_derivW1pL, hlo, TauCeti.W1p0.gradient_intervalGradientCLE_symm]
  refine ⟨hval_u', fun w_h ↦ ?_⟩
  let u' := Wkp.derivW1pL 0 1 2 u_wkp
  let W0 := (TauCeti.W1p0.intervalGradientCLE
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm w_h
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u'
    (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one W0.2
  rw [htr] at hibp
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hlhs :
      ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one u' (projIcc 0 1 zero_le_one t) *
            TauCeti.W1p.gradient (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) t =
        ⟪(u_h01 : UnitIntervalL2), (w_h : UnitIntervalL2)⟫_ℝ := by
    rw [inner_unitIntervalL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u'
    rw [hval_u'] at hae
    have hg : TauCeti.W1p.gradient (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
        (w_h : UnitIntervalL2) :=
      TauCeti.W1p0.gradient_intervalGradientCLE_symm (by norm_num) zero_lt_one w_h
    filter_upwards [hae] with x hx
    rw [← hx, hg]
  have hrhs :
      ∫ t in (0 : ℝ)..1,
          TauCeti.W1p.gradient u' t *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one
              (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
              (projIcc 0 1 zero_le_one t) =
        ⟪W1p.gradient u', h01ValueL w_h⟫_ℝ := by
    rw [inner_unitIntervalL2_eq_intervalIntegral, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    have hv : TauCeti.W1p.value (W0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =
        h01ValueL w_h := by
      rw [h01ValueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        TauCeti.W1p0.valueL_apply]
    rw [hv] at hae
    filter_upwards [hae] with x hx
    rw [← hx]
  linarith

private lemma cell_integral_h01_eq_sub {n : ℕ} (hn : 1 ≤ n) (e : H01) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (e : ℝ → ℝ) x =
      h01Rep e (meshNode n (i.1 + 1)) - h01Rep e (meshNode n i.1) := by
  have ha0 := meshNode_nonneg n i.1
  have hb1 := meshNode_le_one hn i.isLt
  have hlt := meshNode_lt_succ hn i.1
  have hsub := TauCeti.D1p0.intervalRepresentativeL_sub_eq zero_lt_one e
    ⟨meshNode n i.1, ⟨ha0, hlt.le.trans hb1⟩⟩ ⟨meshNode n (i.1 + 1), ⟨ha0.trans hlt.le, hb1⟩⟩
  rw [h01Rep_def, h01Rep_def, projIcc_of_mem zero_le_one ⟨ha0.trans hlt.le, hb1⟩,
    projIcc_of_mem zero_le_one ⟨ha0, hlt.le.trans hb1⟩, hsub]

private lemma p1_nodal_interpolant_prop {n : ℕ} (hn : 1 ≤ n)
    {u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2} {u_h01 : H01}
    (hval : W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01) :
    let u_I := ∑ j : Fin (n - 1), h01Rep u_h01 (meshNode n (j.1 + 1)) • hatBasisH01 n j
    u_I ∈ p1Subspace n ∧
      (∀ k ≤ n, h01Rep (u_h01 - u_I) (meshNode n k) = 0) ∧
      (∀ w_h ∈ p1Subspace n, ⟪u_h01 - u_I, w_h⟫_ℝ = 0) ∧
      ‖u_h01 - u_I‖ ≤ (meshStep n / Real.pi) * ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ ∧
      ‖h01ValueL (u_h01 - u_I)‖ ≤ meshStep n * ‖u_h01 - u_I‖ := by
  intro u_I
  have huI_mem : u_I ∈ p1Subspace n :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hatBasisH01_mem_p1Subspace n j)
  have hnode : ∀ k ≤ n, h01Rep (u_h01 - u_I) (meshNode n k) = 0 := fun k hk ↦ by
    rw [h01Rep_sub, sub_eq_zero]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
    · simp
    · rcases eq_or_lt_of_le hk with rfl | hkn
      · rw [meshNode_self hn, h01Rep_one, h01Rep_one]
      · let j : Fin (n - 1) := ⟨k - 1, by omega⟩
        have hjk : j.1 + 1 = k := by dsimp [j]; omega
        rw [← hjk, h01Rep_sum_hatBasisH01_node]
  have horth : ∀ w_h ∈ p1Subspace n, ⟪u_h01 - u_I, w_h⟫_ℝ = 0 := fun w_h hw_h ↦ by
    rw [← h01InnerForm_apply, h01InnerForm_eq_intervalIntegral,
      ← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_sd _ _)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hcell : ∫ x in meshNode n m.1..meshNode n (m.1 + 1),
          ((u_h01 - u_I : H01) : ℝ → ℝ) x * (w_h : ℝ → ℝ) x =
        p1CellSlope n w_h m *
          ∫ x in meshNode n m.1..meshNode n (m.1 + 1), ((u_h01 - u_I : H01) : ℝ → ℝ) x := by
      rw [integral_on_meshCell_sd hn m
          (g := fun x ↦ p1CellSlope n w_h m * ((u_h01 - u_I : H01) : ℝ → ℝ) x) (by
            filter_upwards [p1Subspace_coe_ae_eq_slope hn hw_h m] with x hx
            rw [show (w_h : ℝ → ℝ) x = p1CellSlope n w_h m from hx, mul_comm]),
        intervalIntegral.integral_const_mul]
    rw [hcell, cell_integral_h01_eq_sub hn (u_h01 - u_I) m, hnode (m.1 + 1) m.isLt,
      hnode m.1 (by omega), sub_self, mul_zero]
  have hval_u' := (derivW1pL_value_eq_and_ibp hval).1
  let u' := Wkp.derivW1pL 0 1 2 u_wkp
  let u'' := W1p.gradient u'
  have hH1 : ‖u_h01 - u_I‖ ≤ (meshStep n / Real.pi) * ‖u''‖ := by
    have hcell_sq : ∀ i : Fin n,
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (((u_h01 - u_I : H01) : ℝ → ℝ) x) ^ 2 ≤
          (meshStep n / Real.pi) ^ 2 *
            ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u'' : ℝ → ℝ) x ^ 2 := fun i ↦ by
      set a := meshNode n i.1
      set b := meshNode n (i.1 + 1)
      have hab : a < b := meshNode_lt_succ hn i.1
      have hsub : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 1, isOpen_Ioo⟩ :=
        meshCell_subset_Ioo hn i
      let u'_i := TauCeti.W1p.restrictL hsub u'
      have hval_ae : (TauCeti.W1p.value u'_i : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (u_h01 : ℝ → ℝ) := by
        refine (TauCeti.W1p.value_restrictL_ae hsub u').trans ?_
        rw [hval_u']
      have hint_eq : ∫ x in a..b, (TauCeti.W1p.value u'_i : ℝ → ℝ) x =
          (b - a) * p1CellSlope n u_I i := by
        have h1 : ∫ x in a..b, (TauCeti.W1p.value u'_i : ℝ → ℝ) x =
            ∫ x in a..b, (u_h01 : ℝ → ℝ) x := integral_on_meshCell_sd hn i hval_ae
        rw [h1, cell_integral_h01_eq_sub hn u_h01 i]
        have hsub0 : h01Rep (u_h01 - u_I) b = 0 := hnode (i.1 + 1) i.isLt
        have hsub1 : h01Rep (u_h01 - u_I) a = 0 := hnode i.1 (by omega)
        rw [h01Rep_sub, sub_eq_zero] at hsub0 hsub1
        rw [hsub0, hsub1, ← cell_integral_h01_eq_sub hn u_I i,
          integral_on_meshCell_sd hn i (p1Subspace_coe_ae_eq_slope hn huI_mem i),
          intervalIntegral.integral_const, smul_eq_mul]
      have hwirt := TauCeti.W1p.integral_sub_const_sq_le_wirtinger_of_integral_eq hab u'_i hint_eq
      have hlhs : ∫ x in a..b, (TauCeti.W1p.value u'_i x - p1CellSlope n u_I i) ^ 2 =
          ∫ x in a..b, (((u_h01 - u_I : H01) : ℝ → ℝ) x) ^ 2 := by
        refine integral_on_meshCell_sd hn i ?_
        filter_upwards [hval_ae, p1Subspace_coe_ae_eq_slope hn huI_mem i,
          ae_restrict_of_ae_restrict_of_subset hsub
            (Lp.coeFn_sub (u_h01 : UnitIntervalL2) (u_I : UnitIntervalL2))] with x hx1 hx2 hx3
        have hx3' : ((u_h01 - u_I : H01) : ℝ → ℝ) x = (u_h01 : ℝ → ℝ) x - (u_I : ℝ → ℝ) x := hx3
        have hx1' : (TauCeti.W1p.value u'_i : ℝ → ℝ) x = (u_h01 : ℝ → ℝ) x := hx1
        have hx2' : (u_I : ℝ → ℝ) x = p1CellSlope n u_I i := hx2
        rw [hx3', hx1', hx2']
      have hrhs : ∫ x in a..b, TauCeti.W1p.gradient u'_i x ^ 2 =
          ∫ x in a..b, (u'' : ℝ → ℝ) x ^ 2 := by
        refine integral_on_meshCell_sd hn i ?_
        filter_upwards [TauCeti.W1p.gradient_restrictL_ae hsub u'] with x hx
        exact congrArg (· ^ 2) hx
      rw [hlhs, hrhs, meshNode_succ_sub n i.1] at hwirt
      exact hwirt
    have hi1 : IntervalIntegrable (fun x ↦ (((u_h01 - u_I : H01) : ℝ → ℝ) x) ^ 2) volume 0 1 := by
      simpa only [sq] using
        intervalIntegrable_unitIntervalL2_mul_sd ((u_h01 - u_I : H01) : UnitIntervalL2)
          ((u_h01 - u_I : H01) : UnitIntervalL2)
    have hsq : ‖u_h01 - u_I‖ ^ 2 ≤ ((meshStep n / Real.pi) * ‖u''‖) ^ 2 := by
      rw [TauCeti.D1p0.norm_sq_eq_intervalIntegral zero_le_one (u_h01 - u_I),
        ← sum_intervalIntegral_mesh hn hi1, mul_pow,
        ← real_inner_self_eq_norm_sq u'', inner_unitIntervalL2_eq_intervalIntegral,
        ← sum_intervalIntegral_mesh hn (intervalIntegrable_unitIntervalL2_mul_sd u'' u'')]
      calc ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
              (((u_h01 - u_I : H01) : ℝ → ℝ) x) ^ 2
          ≤ ∑ i : Fin n, (meshStep n / Real.pi) ^ 2 *
              ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u'' : ℝ → ℝ) x ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcell_sq i
        _ = (meshStep n / Real.pi) ^ 2 * ∑ i : Fin n,
              ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (u'' : ℝ → ℝ) x * (u'' : ℝ → ℝ) x := by
            rw [← Finset.mul_sum]; simp_rw [sq]
    exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg (meshStep_pos hn).le Real.pi_pos.le)
      (norm_nonneg _))
  have hL2 : ‖h01ValueL (u_h01 - u_I)‖ ≤ meshStep n * ‖u_h01 - u_I‖ := by
    let e := u_h01 - u_I
    have he_int2 : IntervalIntegrable (fun t ↦ |(e : ℝ → ℝ) t| ^ 2) volume 0 1 := by
      simp_rw [sq_abs]
      simpa only [sq] using
        intervalIntegrable_unitIntervalL2_mul_sd (e : UnitIntervalL2) (e : UnitIntervalL2)
    have hcell_l2 : ∀ i : Fin n,
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (h01Rep e x) ^ 2 ≤
          meshStep n ^ 2 * ∫ t in meshNode n i.1..meshNode n (i.1 + 1), ((e : ℝ → ℝ) t) ^ 2 :=
      fun i ↦ by
        set a := meshNode n i.1
        set b := meshNode n (i.1 + 1)
        have ha0 := meshNode_nonneg n i.1
        have hb1 := meshNode_le_one hn i.isLt
        have hab : a < b := meshNode_lt_succ hn i.1
        have hba : b - a = meshStep n := meshNode_succ_sub n i.1
        have hpt : ∀ x ∈ Icc a b, (h01Rep e x) ^ 2 ≤
            meshStep n * ∫ t in a..b, ((e : ℝ → ℝ) t) ^ 2 := fun x hx ↦ by
          have hrep : h01Rep e x = ∫ t in a..x, (e : ℝ → ℝ) t := by
            have hsub := TauCeti.D1p0.intervalRepresentativeL_sub_eq zero_lt_one e
              ⟨a, ⟨ha0, hab.le.trans hb1⟩⟩ ⟨x, ⟨ha0.trans hx.1, hx.2.trans hb1⟩⟩
            have hea : h01Rep e a = 0 := hnode i.1 (by omega)
            rw [h01Rep_def, projIcc_of_mem (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one
              ⟨ha0, hab.le.trans hb1⟩] at hea
            rw [h01Rep_def, projIcc_of_mem (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one
              ⟨ha0.trans hx.1, hx.2.trans hb1⟩, ← hsub, hea, sub_zero]
          have hax2 : IntervalIntegrable (fun t ↦ |(e : ℝ → ℝ) t| ^ 2) volume a x :=
            he_int2.mono_set (uIcc_subset_uIcc
              (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨ha0, hab.le.trans hb1⟩)
              (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨ha0.trans hx.1, hx.2.trans hb1⟩))
          have hab2 : IntervalIntegrable (fun t ↦ ((e : ℝ → ℝ) t) ^ 2) volume a b := by
            simpa only [sq_abs] using he_int2.mono_set (uIcc_subset_uIcc
              (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨ha0, hab.le.trans hb1⟩)
              (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ⟨ha0.trans hab.le, hb1⟩))
          have hax_sub : IntervalIntegrable (fun t ↦ ((e : ℝ → ℝ) t) ^ 2) volume a x :=
            hab2.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
              (uIcc_of_le hab.le ▸ hx))
          have hxb_sub : IntervalIntegrable (fun t ↦ ((e : ℝ → ℝ) t) ^ 2) volume x b :=
            hab2.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hx) right_mem_uIcc)
          have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hx.1 hax2
          have hnorm : |h01Rep e x| ≤ ∫ t in a..x, |(e : ℝ → ℝ) t| := by
            rw [hrep, ← Real.norm_eq_abs]
            exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans_eq (by
              simp [Real.norm_eq_abs])
          have hle_int : ∫ t in a..x, ((e : ℝ → ℝ) t) ^ 2 ≤ ∫ t in a..b, ((e : ℝ → ℝ) t) ^ 2 := by
            have h0 : 0 ≤ ∫ t in x..b, ((e : ℝ → ℝ) t) ^ 2 :=
              intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
            linarith [intervalIntegral.integral_add_adjacent_intervals hax_sub hxb_sub]
          have hsq1 : (h01Rep e x) ^ 2 ≤ (√(x - a) * √(∫ t in a..x, |(e : ℝ → ℝ) t| ^ 2)) ^ 2 := by
            rw [← sq_abs (h01Rep e x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hnorm.trans hcs) 2
          have hnn_int : 0 ≤ ∫ t in a..x, ((e : ℝ → ℝ) t) ^ 2 :=
            intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
          rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx.1)] at hsq1
          simp_rw [sq_abs] at hsq1
          rw [Real.sq_sqrt hnn_int] at hsq1
          calc (h01Rep e x) ^ 2
              ≤ (x - a) * ∫ t in a..x, ((e : ℝ → ℝ) t) ^ 2 := hsq1
            _ ≤ (b - a) * ∫ t in a..b, ((e : ℝ → ℝ) t) ^ 2 :=
                mul_le_mul (by linarith [hx.2]) hle_int hnn_int (sub_nonneg.mpr hab.le)
            _ = meshStep n * ∫ t in a..b, ((e : ℝ → ℝ) t) ^ 2 := by rw [hba]
        have hint_lhs : IntervalIntegrable (fun x ↦ (h01Rep e x) ^ 2) volume a b :=
          ((continuous_h01Rep e).pow 2).intervalIntegrable a b
        have hmono := intervalIntegral.integral_mono_on hab.le hint_lhs intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
        linarith
    have hsq_eq : ‖h01ValueL e‖ ^ 2 = ∫ t in (0 : ℝ)..1, (h01Rep e t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_unitIntervalL2_eq_intervalIntegral]
      have hcongr : ∫ x in Ioo (0 : ℝ) 1, (h01ValueL e : ℝ → ℝ) x * (h01ValueL e : ℝ → ℝ) x =
          ∫ x in Ioo (0 : ℝ) 1, (h01Rep e x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h01ValueL_ae_eq_h01Rep e] with x hx
        rw [hx, sq]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hcongr,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hhi : IntervalIntegrable (fun x ↦ (h01Rep e x) ^ 2) volume 0 1 :=
      ((continuous_h01Rep e).pow 2).intervalIntegrable 0 1
    have hsq : ‖h01ValueL e‖ ^ 2 ≤ (meshStep n * ‖e‖) ^ 2 := by
      rw [hsq_eq, ← sum_intervalIntegral_mesh hn hhi, mul_pow,
        TauCeti.D1p0.norm_sq_eq_intervalIntegral zero_le_one e,
        ← sum_intervalIntegral_mesh hn (by
          simpa only [sq_abs] using he_int2)]
      calc ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (h01Rep e x) ^ 2
          ≤ ∑ i : Fin n, meshStep n ^ 2 *
              ∫ t in meshNode n i.1..meshNode n (i.1 + 1), ((e : ℝ → ℝ) t) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcell_l2 i
        _ = meshStep n ^ 2 * ∑ i : Fin n,
              ∫ t in meshNode n i.1..meshNode n (i.1 + 1), ((e : ℝ → ℝ) t) ^ 2 := by
            rw [← Finset.mul_sum]
    exact le_of_sq_le_sq hsq (mul_nonneg (meshStep_pos hn).le (norm_nonneg _))
  exact ⟨huI_mem, hnode, horth, hH1, hL2⟩

/-- **Unconditional streamline-diffusion error estimate** (generalizing `\eqref{eq:EE-sd}` without
requiring `ε ≲ h`). -/
theorem sdNorm_sub_le_unconditional {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {f : UnitIntervalL2}
    {u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2}
    {u_h01 u_h : H01}
    (hval : W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01)
    (hpde : -ε • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2) = f)
    (hsd : IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f u_h) :
    let d := 2 * meshStep n / 3
    let u'' := W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)
    Real.sqrt (sdNormSq ε d (u_h01 - u_h)) ≤
      (Real.sqrt (ε + d) * (meshStep n / Real.pi) + ε * Real.sqrt d +
        (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ := by
  intro d u''
  have hd_pos : 0 < d := by have := meshStep_pos hn; positivity
  have hα_pos : 0 < Real.sqrt (ε + d) := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : Real.sqrt (ε + d) ^ 2 = ε + d := Real.sq_sqrt (by linarith)
  have hsd_norm : ∀ v : H01, Real.sqrt (sdNormSq ε d v) = Real.sqrt (ε + d) * ‖v‖ := fun v ↦ by
    rw [sdNormSq_def, Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg v)]
  obtain ⟨huI_mem, _, horth, hH1, hL2⟩ := p1_nodal_interpolant_prop hn hval
  let u_I := ∑ j : Fin (n - 1), h01Rep u_h01 (meshNode n (j.1 + 1)) • hatBasisH01 n j
  let w_h : H01 := u_I - u_h
  have hw_mem : w_h ∈ p1Subspace n := Submodule.sub_mem _ huI_mem hsd.1
  have hibp := (derivW1pL_value_eq_and_ibp hval).2
  have hcons : sdBilinearForm n ε (fun _ ↦ d) w_h (u_h01 - u_h) =
      ε * d * ⟪u'', (w_h : UnitIntervalL2)⟫_ℝ := by
    have hF : sdForcing n (fun _ ↦ d) f w_h =
        sdBilinearForm n ε (fun _ ↦ d) w_h u_h01 - ε * d * ⟪u'', (w_h : UnitIntervalL2)⟫_ℝ := by
      rw [sdForcing_uniform_eq hn, l2Forcing_apply, ← hpde, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hibp w_h,
        sdBilinearForm_uniform_eq hn, convectionForm_apply, h01DerivL_apply]
      have hin : ⟪u_h01, w_h⟫_ℝ = ⟪(u_h01 : UnitIntervalL2), (w_h : UnitIntervalL2)⟫_ℝ := rfl
      rw [hin]; ring
    rw [map_sub, hsd.2 w_h hw_mem, hF]
    ring
  have hwh_bound : Real.sqrt (ε + d) * ‖w_h‖ ≤
      (ε * Real.sqrt d + (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ := by
    by_cases hw0 : ‖w_h‖ = 0
    · rw [hw0, mul_zero]; positivity
    · have hw_pos : 0 < ‖w_h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hsq_eq : (ε + d) * ‖w_h‖ ^ 2 =
          sdBilinearForm n ε (fun _ ↦ d) w_h (u_h01 - u_h) -
            sdBilinearForm n ε (fun _ ↦ d) w_h (u_h01 - u_I) := by
        have hself : (ε + d) * ‖w_h‖ ^ 2 = sdBilinearForm n ε (fun _ ↦ d) w_h w_h := by
          rw [sdBilinearForm_uniform_eq hn, convectionForm_self, add_zero,
            real_inner_self_eq_norm_sq]
        rw [hself, ← map_sub, show (u_h01 - u_h) - (u_h01 - u_I) = w_h by simp [w_h]]
      have hterm1 : |sdBilinearForm n ε (fun _ ↦ d) w_h (u_h01 - u_h)| ≤
          ε * d * ‖u''‖ * ‖w_h‖ := by
        rw [hcons, abs_mul, abs_mul, abs_of_nonneg hε, abs_of_pos hd_pos, mul_assoc (ε * d)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Submodule.norm_coe] using abs_real_inner_le_norm u'' (w_h : UnitIntervalL2)
      have hterm2 : |sdBilinearForm n ε (fun _ ↦ d) w_h (u_h01 - u_I)| ≤
          (meshStep n ^ 2 / Real.pi) * ‖u''‖ * ‖w_h‖ := by
        rw [sdBilinearForm_uniform_eq hn, horth w_h hw_mem, mul_zero, zero_add,
          convectionForm_skew, abs_neg, convectionForm_apply, h01DerivL_apply]
        calc |⟪(w_h : UnitIntervalL2), h01ValueL (u_h01 - u_I)⟫_ℝ|
            ≤ ‖(w_h : UnitIntervalL2)‖ * ‖h01ValueL (u_h01 - u_I)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w_h‖ * (meshStep n * ‖u_h01 - u_I‖) := by
              rw [Submodule.norm_coe]
              exact mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)
          _ ≤ ‖w_h‖ * (meshStep n * ((meshStep n / Real.pi) * ‖u''‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hH1 (meshStep_pos hn).le) (norm_nonneg _)
          _ = (meshStep n ^ 2 / Real.pi) * ‖u''‖ * ‖w_h‖ := by ring
      have hdiv_w : (ε + d) * ‖w_h‖ ≤ (ε * d + meshStep n ^ 2 / Real.pi) * ‖u''‖ := by
        have habs := (abs_sub _ _).trans (add_le_add hterm1 hterm2)
        have hle := (le_abs_self _).trans habs
        have h' : (ε + d) * ‖w_h‖ * ‖w_h‖ ≤
            ((ε * d + meshStep n ^ 2 / Real.pi) * ‖u''‖) * ‖w_h‖ := by
          linarith [show (ε + d) * ‖w_h‖ ^ 2 = (ε + d) * ‖w_h‖ * ‖w_h‖ by ring, hsq_eq]
        exact le_of_mul_le_mul_right h' hw_pos
      have hdiv_a : Real.sqrt (ε + d) * ‖w_h‖ ≤
          (ε * d + meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d) * ‖u''‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
        calc (Real.sqrt (ε + d) * ‖w_h‖) * Real.sqrt (ε + d)
            = Real.sqrt (ε + d) ^ 2 * ‖w_h‖ := by ring
          _ = (ε + d) * ‖w_h‖ := by rw [hα_sq]
          _ ≤ (ε * d + meshStep n ^ 2 / Real.pi) * ‖u''‖ := hdiv_w
      have hd_le_sqrt : d / Real.sqrt (ε + d) ≤ Real.sqrt d := by
        rw [div_le_iff₀ hα_pos]
        calc d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd_pos.le).symm
          _ ≤ Real.sqrt d * Real.sqrt (ε + d) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg d)
      calc Real.sqrt (ε + d) * ‖w_h‖
          ≤ (ε * d + meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d) * ‖u''‖ := hdiv_a
        _ = (ε * (d / Real.sqrt (ε + d)) +
              (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ := by ring
        _ ≤ (ε * Real.sqrt d + (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ :=
              mul_le_mul_of_nonneg_right
                (add_le_add (mul_le_mul_of_nonneg_left hd_le_sqrt hε) le_rfl) (norm_nonneg _)
  calc Real.sqrt (sdNormSq ε d (u_h01 - u_h))
      = Real.sqrt (ε + d) * ‖(u_h01 - u_I) + w_h‖ := by
        rw [hsd_norm, show (u_h01 - u_I) + w_h = u_h01 - u_h by simp [w_h]]
    _ ≤ Real.sqrt (ε + d) * (‖u_h01 - u_I‖ + ‖w_h‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hα_pos.le
    _ = Real.sqrt (ε + d) * ‖u_h01 - u_I‖ + Real.sqrt (ε + d) * ‖w_h‖ := by ring
    _ ≤ Real.sqrt (ε + d) * ((meshStep n / Real.pi) * ‖u''‖) +
          (ε * Real.sqrt d + (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hH1 hα_pos.le) hwh_bound
    _ = (Real.sqrt (ε + d) * (meshStep n / Real.pi) + ε * Real.sqrt d +
          (meshStep n ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ := by ring

/-- **Repaired streamline-diffusion `O(h^{3/2})` error estimate** `\eqref{eq:EE-sd}` under the
regime hypothesis `ε ≤ C₀ * meshStep n`. -/
theorem sdNorm_sub_le_of_eps_le {n : ℕ} (hn : 1 ≤ n) {ε C₀ : ℝ} (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀)
    (hreg : ε ≤ C₀ * meshStep n) {f : UnitIntervalL2}
    {u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2} {u_h01 u_h : H01}
    (hval : W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01)
    (hpde : -ε • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2) = f)
    (hsd : IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f u_h) :
    Real.sqrt (sdNormSq ε (2 * meshStep n / 3) (u_h01 - u_h)) ≤
      (Real.sqrt (C₀ + 2 / 3) / Real.pi + C₀ * Real.sqrt (2 / 3) +
        Real.sqrt (3 / 2) / Real.pi) * (meshStep n) ^ (3 / 2 : ℝ) *
        ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ := by
  set h := meshStep n
  set d := 2 * h / 3
  set u'' := W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)
  have hh_pos : 0 < h := meshStep_pos hn
  have hd_pos : 0 < d := by positivity
  have hrpow : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := by
    calc h * Real.sqrt h
        = h ^ (1 : ℝ) * h ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = h ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hh_pos 1 (1 / 2)).symm
      _ = h ^ (3 / 2 : ℝ) := by norm_num
  have h1 : Real.sqrt (ε + d) * (h / Real.pi) ≤
      (Real.sqrt (C₀ + 2 / 3) / Real.pi) * h ^ (3 / 2 : ℝ) := by
    have hle : ε + d ≤ (C₀ + 2 / 3) * h := by dsimp [d]; linarith
    calc Real.sqrt (ε + d) * (h / Real.pi)
        ≤ Real.sqrt ((C₀ + 2 / 3) * h) * (h / Real.pi) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (by positivity)
      _ = (Real.sqrt (C₀ + 2 / 3) * Real.sqrt h) * (h / Real.pi) := by
          rw [Real.sqrt_mul (by linarith)]
      _ = (Real.sqrt (C₀ + 2 / 3) / Real.pi) * (h * Real.sqrt h) := by ring
      _ = (Real.sqrt (C₀ + 2 / 3) / Real.pi) * h ^ (3 / 2 : ℝ) := by rw [hrpow]
  have h2 : ε * Real.sqrt d ≤ C₀ * Real.sqrt (2 / 3) * h ^ (3 / 2 : ℝ) := by
    calc ε * Real.sqrt d
        = ε * (Real.sqrt (2 / 3) * Real.sqrt h) := by
          rw [show d = (2 / 3) * h by dsimp [d]; ring, Real.sqrt_mul (by norm_num)]
      _ ≤ (C₀ * h) * (Real.sqrt (2 / 3) * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right hreg (by positivity)
      _ = C₀ * Real.sqrt (2 / 3) * (h * Real.sqrt h) := by ring
      _ = C₀ * Real.sqrt (2 / 3) * h ^ (3 / 2 : ℝ) := by rw [hrpow]
  have h3 : (h ^ 2 / Real.pi) / Real.sqrt (ε + d) ≤
      (Real.sqrt (3 / 2) / Real.pi) * h ^ (3 / 2 : ℝ) := by
    have hsqrt_d : Real.sqrt d = Real.sqrt (2 / 3) * Real.sqrt h := by
      rw [show d = (2 / 3) * h by dsimp [d]; ring, Real.sqrt_mul (by norm_num)]
    have hinv : 1 / Real.sqrt (2 / 3) = Real.sqrt (3 / 2) := by
      have hs23 : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
      rw [div_eq_iff hs23.ne', ← Real.sqrt_mul (by norm_num),
        show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.sqrt_one]
    have hsq_h : h ^ 2 = (h * Real.sqrt h) * Real.sqrt h := by
      calc h ^ 2 = h * h := by ring
        _ = h * (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hh_pos.le]
        _ = (h * Real.sqrt h) * Real.sqrt h := by ring
    calc (h ^ 2 / Real.pi) / Real.sqrt (ε + d)
        ≤ (h ^ 2 / Real.pi) / Real.sqrt d :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hd_pos)
            (Real.sqrt_le_sqrt (by linarith))
      _ = ((h * Real.sqrt h) * Real.sqrt h / Real.pi) /
            (Real.sqrt (2 / 3) * Real.sqrt h) := by rw [hsq_h, hsqrt_d]
      _ = (1 / Real.sqrt (2 / 3) / Real.pi) * (h * Real.sqrt h) := by
          have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
          have hs23 : Real.sqrt (2 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hsh, hs23]
      _ = (Real.sqrt (3 / 2) / Real.pi) * h ^ (3 / 2 : ℝ) := by rw [hinv, hrpow]
  have huncond := sdNorm_sub_le_unconditional hn hε hval hpde hsd
  dsimp only at huncond
  have hsum : Real.sqrt (ε + d) * (h / Real.pi) + ε * Real.sqrt d +
        (h ^ 2 / Real.pi) / Real.sqrt (ε + d) ≤
      (Real.sqrt (C₀ + 2 / 3) / Real.pi + C₀ * Real.sqrt (2 / 3) +
        Real.sqrt (3 / 2) / Real.pi) * h ^ (3 / 2 : ℝ) := by linarith
  calc Real.sqrt (sdNormSq ε d (u_h01 - u_h))
      ≤ (Real.sqrt (ε + d) * (h / Real.pi) + ε * Real.sqrt d +
          (h ^ 2 / Real.pi) / Real.sqrt (ε + d)) * ‖u''‖ := huncond
    _ ≤ ((Real.sqrt (C₀ + 2 / 3) / Real.pi + C₀ * Real.sqrt (2 / 3) +
          Real.sqrt (3 / 2) / Real.pi) * h ^ (3 / 2 : ℝ)) * ‖u''‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = (Real.sqrt (C₀ + 2 / 3) / Real.pi + C₀ * Real.sqrt (2 / 3) +
          Real.sqrt (3 / 2) / Real.pi) * h ^ (3 / 2 : ℝ) * ‖u''‖ := by ring

/-- Non-vacuity witness confirming the hypotheses of `sdNorm_sub_le_of_eps_le` hold jointly on a
genuine quadratic Sobolev solution with `u_h01 ≠ u_h` and `‖u''‖ > 0` (`2 ≤ n`). -/
theorem exists_sd1d_nonvacuity_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (ε C₀ : ℝ) (f : UnitIntervalL2)
      (u_wkp : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) (u_h01 u_h : H01),
      0 ≤ ε ∧ 0 ≤ C₀ ∧ ε ≤ C₀ * meshStep n ∧
      W1p.value (Wkp.lowerOrder 1 u_wkp) = h01ValueL u_h01 ∧
      -ε • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2) = f ∧
      IsDiscreteSD1D n ε (fun _ ↦ 2 * meshStep n / 3) f u_h ∧
      u_h01 ≠ u_h ∧ 0 < ‖W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp)‖ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨u_wkp, u_h01, hval, hu_ae, -, hu''_norm⟩ := exists_sd1d_quadratic_witness
  let ε := meshStep n
  let f : UnitIntervalL2 :=
    -ε • W1p.gradient (Wkp.derivW1pL 0 1 2 u_wkp) + (u_h01 : UnitIntervalL2)
  have hε : 0 ≤ ε := (meshStep_pos hn1).le
  obtain ⟨u_h, hsd, -⟩ := existsUnique_isDiscreteSD1D_of_pos hn1 hε
    (δ := fun _ ↦ 2 * meshStep n / 3) (fun _ ↦ by have := meshStep_pos hn1; positivity) f
  have hne : u_h01 ≠ u_h := by
    intro h
    have hge := quadratic_h01_sub_p1_norm_sq_ge hn1 hu_ae hsd.1
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero] at hge
    have hh : 0 < meshStep n ^ 2 / 3 := by have := meshStep_pos hn1; positivity
    linarith
  exact ⟨ε, 1, f, u_wkp, u_h01, u_h, hε, zero_le_one, by rw [one_mul], hval, rfl, hsd, hne,
    by rw [hu''_norm]; norm_num⟩

end Papers.arxiv_2302_07809

end
