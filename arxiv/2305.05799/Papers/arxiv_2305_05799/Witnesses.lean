module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.EchoState
public import Papers.arxiv_2305_05799.OrbitGeometry
public import Papers.arxiv_2305_05799.RidgeAndRC
public import Papers.arxiv_2305_05799.SeeingDouble

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2305_05799.FloquetAndSymmetry

/-!
# Non-Degenerate Seeing-Double Closed-Loop Bistable Witness

This module constructs the planar Euclidean helper `vec2`, $2 \times 2$ reservoir matrix
norm/spectral helpers (`realSpectralRadius_one_finTwo`, `opNorm_toEuclideanCLM_half_one`), and a
concrete, non-degenerate `N = 2`, `D = 2` bistable multifunctionality witness under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`):

1. **Planar vector helper (`vec2`)**: Euclidean planar state constructor and its coordinate, norm,
   continuity, and cube-membership API.
2. **Bistable `N = 2, D = 2` multifunctionality witness
   (`witness_bistable_multifunctional_finTwo`)**: explicit parameters `γ = 5`, `σ = 1 / 5`,
   `M = I₂` (`M ≠ 0`, `M.realSpectralRadius = 1`), `Win = (1 / 2) I₂`, `Wout = [10 I₂ | 0]`
   (`readoutSquare Wout = 0`) exhibiting two disjoint self-excited singletons
   `{±rPos} ⊂ openUnitCube 2` with distinct projections (`psiHat Wout rPos 0 > 15 / 2`), realizing
   `IsMultifunctionalRC` for `n = 2` and refuting `Flow.HasGlobalESP`.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. II.C (lines 241–269), Definition 1, Sec. IV.D (lines 534–559):
  `witness_bistable_multifunctional_finTwo`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal

/-! ### 1. Planar Euclidean Vector Helper and Matrix Helpers -/

section PlanarHelper

/-- Construct the planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)` (alias for `centerVec`). -/
noncomputable abbrev vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := centerVec x y

/-- Definitional equality for `vec2`. -/
lemma vec2_def (x y : ℝ) :
    vec2 x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then x else y) :=
  centerVec_def x y

/-- First coordinate of `vec2 x y`. -/
lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := centerVec_zero x y

/-- Second coordinate of `vec2 x y`. -/
lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := centerVec_one x y

/-- Coordinatewise evaluation of `vec2 x y`. -/
lemma vec2_apply (x y : ℝ) (i : Fin 2) : vec2 x y i = if i = 0 then x else y :=
  centerVec_apply x y i

/-- Negation formula for `vec2`. -/
lemma vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i; fin_cases i <;> simp

/-- Equality characterization for `vec2`. -/
lemma vec2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- Basis expansion of `vec2`. -/
lemma vec2_eq_smul_add_smul (x y : ℝ) : vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  ext i; fin_cases i <;> simp

/-- Differentiability of `t ↦ vec2 (x t) (y t)`. -/
lemma hasDerivAt_vec2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ vec2 (x s) (y s)) (vec2 x' y') t := by
  have heq : (fun s ↦ vec2 (x s) (y s)) = fun s ↦ x s • vec2 1 0 + y s • vec2 0 1 := by
    ext s i; fin_cases i <;> simp
  rw [heq, vec2_eq_smul_add_smul x' y']
  exact (hx.smul_const (vec2 1 0)).add (hy.smul_const (vec2 0 1))

/-- Squared Euclidean norm of `vec2 x y`. -/
lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Continuity of `(x, y) ↦ vec2 x y`. -/
theorem continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 := by
    funext p; exact vec2_eq_smul_add_smul p.1 p.2
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

/-- Agreement of `vec2` with `centerVec`. -/
lemma vec2_eq_centerVec (x y : ℝ) : vec2 x y = centerVec x y := by
  ext i; fin_cases i <;> simp [centerVec_apply]

/-- Membership characterization of `vec2 x y` in `unitCube 2`. -/
lemma vec2_mem_unitCube_iff {x y : ℝ} : vec2 x y ∈ unitCube 2 ↔ |x| ≤ 1 ∧ |y| ≤ 1 := by
  rw [mem_unitCube]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨hx, hy⟩ i ↦ by fin_cases i <;> simpa using ‹_›⟩

/-- Membership characterization of `vec2 x y` in `openUnitCube 2`. -/
lemma vec2_mem_openUnitCube_iff {x y : ℝ} : vec2 x y ∈ openUnitCube 2 ↔ |x| < 1 ∧ |y| < 1 := by
  rw [mem_openUnitCube]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨hx, hy⟩ i ↦ by fin_cases i <;> simpa using ‹_›⟩

end PlanarHelper

section Helpers

private lemma tanh_eq_one_sub_two_div_exp_add_one (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [Real.tanh_eq, h1, hexp]
  field_simp
  ring

private lemma abs_tanh_sub_tanh_le_local (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a)]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 / Real.cosh z ^ 2) hlt
      (fun z _ ↦ Real.continuous_tanh.continuousWithinAt) (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : |1 / Real.cosh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh c)
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a), hs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- Real spectral radius of the `2 × 2` identity matrix equals `1`. -/
theorem realSpectralRadius_one_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).realSpectralRadius = 1 := by
  have hpow := Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).linftyOpNorm = 1 := by
    rw [Matrix.linftyOpNorm_def]
    have hrow : ∀ i : Fin 2, (∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) i j‖₊) = 1 := by
      intro i; fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply]
    simp only [hrow]
    have hsup : Finset.univ.sup (fun _ : Fin 2 ↦ (1 : ℝ≥0)) = 1 := by
      refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin 2 ↦ (1 : ℝ≥0)) (Finset.mem_univ 0))
    rw [hsup, NNReal.coe_one]
  have hev : (fun k : ℕ ↦ (((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) =
      fun _ ↦ (1 : ℝ) := by
    ext k; rw [one_pow, h1, Real.one_rpow]
  rw [hev] at hpow
  exact tendsto_nhds_unique hpow tendsto_const_nhds

/-- Euclidean operator norm of `(1 / 2) • I₂` on `EuclideanSpace ℝ (Fin 2)` equals `1 / 2`. -/
theorem opNorm_toEuclideanCLM_half_one :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ = 1 / 2 := by
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v i; simp
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by norm_num), mul_one]

private lemma bistable5_root :
    ∃ r : ℝ, 3 / 4 < r ∧ r < 1 ∧ -r + Real.tanh (2 * r) = 0 ∧
      (∀ x ∈ Set.Ioo 0 r, 0 < -x + Real.tanh (2 * x)) ∧
      (∀ x ∈ Set.Ioc r 1, -x + Real.tanh (2 * x) < 0) := by
  let f : ℝ → ℝ := fun x ↦ -x + Real.tanh (2 * x)
  have hf_cont : Continuous f :=
    continuous_neg.add (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 - 2 * Real.tanh (2 * x) ^ 2) x := fun x ↦ by
    have hd := (hasDerivAt_id x).neg.add
      ((Real.hasDerivAt_tanh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
    refine hd.congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq (2 * x)
    linarith
  have hf34 : 0 < f (3 / 4) := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
    have hexp3 : (7 : ℝ) < Real.exp 3 := by linarith
    have htanh : 3 / 4 < Real.tanh (3 / 2) := by
      rw [tanh_eq_one_sub_two_div_exp_add_one]
      have hpos : (0 : ℝ) < Real.exp (2 * (3 / 2)) + 1 := by positivity
      rw [show (2 : ℝ) * (3 / 2) = 3 by ring] at hpos ⊢
      rw [lt_sub_comm, div_lt_iff₀ hpos]
      linarith
    dsimp [f]; linarith
  have hf1 : f 1 < 0 := by dsimp [f]; linarith [Real.tanh_lt_one (2 * 1)]
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr0⟩ := intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 1)
    hf_cont.continuousOn ⟨hf1.le, hf34.le⟩
  have hr_gt : 3 / 4 < r := lt_of_le_of_ne hr_lo fun h ↦ by
    have hpos := hf34; rw [h, hr0] at hpos; exact lt_irrefl 0 hpos
  have hr_lt : r < 1 := lt_of_le_of_ne hr_hi fun h ↦ by
    have hneg := hf1; rw [← h, hr0] at hneg; exact lt_irrefl 0 hneg
  have hanti_deriv : StrictAntiOn (fun x : ℝ ↦ 1 - 2 * Real.tanh (2 * x) ^ 2) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ Real.tanh (2 * a) := Real.tanh_nonneg (by linarith [Set.mem_Ici.mp ha])
    have hlt : Real.tanh (2 * a) < Real.tanh (2 * b) := Real.tanh_strictMono (by linarith)
    have : Real.tanh (2 * a) ^ 2 < Real.tanh (2 * b) ^ 2 := by nlinarith
    linarith
  have h_no_three : ∀ a b : ℝ, 0 < a → a < b → f a = 0 → f b = 0 → False :=
    fun a b ha hab ha0 hb0 ↦ by
      have h0 : f 0 = 0 := by simp [f]
      obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_eq_zero ha hf_cont.continuousOn
        (h0.trans ha0.symm) fun y _ ↦ hf_deriv y
      obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_eq_zero hab hf_cont.continuousOn
        (ha0.trans hb0.symm) fun y _ ↦ hf_deriv y
      have hlt := hanti_deriv hc₁.1.le (hc₁.1.le.trans (hc₁.2.trans hc₂.1).le)
        (hc₁.2.trans hc₂.1)
      dsimp only at hlt; rw [hc₁', hc₂'] at hlt; exact lt_irrefl 0 hlt
  have huniq : ∀ x : ℝ, 0 < x → f x = 0 → x = r := fun x hx hx0 ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hxr | hrx
    · exact h_no_three x r hx hxr hx0 hr0
    · exact h_no_three r x (by linarith) hrx hr0 hx0
  refine ⟨r, hr_gt, hr_lt, hr0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra hle; rcases lt_or_ge x (3 / 4) with hx34 | hx34
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx34.le hf_cont.continuousOn
        ⟨not_lt.mp hle, hf34.le⟩
      linarith [huniq y (hx.1.trans_le hy.1) hy0, hy.2]
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx34 hf_cont.continuousOn
        ⟨not_lt.mp hle, hf34.le⟩
      linarith [huniq y (by linarith [hy.1]) hy0, hy.2, hx.2]
  · by_contra hge
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.2 hf_cont.continuousOn
      ⟨hf1.le, not_lt.mp hge⟩
    linarith [huniq y (by linarith [hy.1, hx.1, hr_gt]) hy0, hy.1, hx.1]

private lemma tendsto_real_of_monotoneOn_bddAbove {g : ℝ → ℝ} {M : ℝ}
    (hmono : MonotoneOn g (Set.Ici 0)) (hbdd : ∀ t ≥ 0, g t ≤ M) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  have hmn : Monotone (fun n : ℕ ↦ g n) := fun a b hab ↦ hmono (Set.mem_Ici.mpr
    (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b)) (Nat.cast_le.mpr hab)
  have hbn : BddAbove (Set.range fun n : ℕ ↦ g n) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hbdd n (Nat.cast_nonneg n)⟩
  let L : ℝ := ⨆ n : ℕ, g n
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_atTop_ciSup hmn hbn) ε hε
  refine ⟨N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  have h1 : g N ≤ g t := hmono (Set.mem_Ici.mpr (Nat.cast_nonneg N)) (Set.mem_Ici.mpr ht0) ht
  let m : ℕ := Nat.ceil (max t 0)
  have h2 : g t ≤ L := (hmono (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (Nat.cast_nonneg m))
    ((le_max_left t 0).trans (Nat.le_ceil _))).trans (le_ciSup hbn m)
  have hN' := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hN' ⊢; constructor <;> linarith

private lemma tendsto_real_of_antitoneOn_bddBelow {g : ℝ → ℝ} {m : ℝ}
    (hanti : AntitoneOn g (Set.Ici 0)) (hbdd : ∀ t ≥ 0, m ≤ g t) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := tendsto_real_of_monotoneOn_bddAbove (g := fun t ↦ -g t) (M := -m)
    (fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)) (fun t ht ↦ neg_le_neg (hbdd t ht))
  exact ⟨-L, by simpa using hL.neg⟩

end Helpers

/-! ### 2. Bistable `N = 2, D = 2` Multifunctionality Witness -/

section BistableFinTwo

private noncomputable def bistable5Field (x : ℝ) : ℝ := 5 * (-x + Real.tanh (2 * x))

private lemma lipschitz_bistable5Field :
    ∀ (_ : ℝ) (x y : ℝ), ‖bistable5Field x - bistable5Field y‖ ≤ 15 * ‖x - y‖ := by
  intro _ x y
  rw [Real.norm_eq_abs, Real.norm_eq_abs, bistable5Field, bistable5Field]
  have hd : 5 * (-x + Real.tanh (2 * x)) - 5 * (-y + Real.tanh (2 * y)) =
      5 * (-(x - y) + (Real.tanh (2 * x) - Real.tanh (2 * y))) := by ring
  rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have htanh : |Real.tanh (2 * x) - Real.tanh (2 * y)| ≤ 2 * |x - y| := by
    calc |Real.tanh (2 * x) - Real.tanh (2 * y)| ≤ |2 * x - 2 * y| :=
          abs_tanh_sub_tanh_le_local _ _
      _ = 2 * |x - y| := by rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (-(x - y)) (Real.tanh (2 * x) - Real.tanh (2 * y))
  rw [abs_neg] at htri
  linarith

private noncomputable def bistable5Flow (x₀ t : ℝ) : ℝ :=
  ODE.nonautFlowGlobal (fun _ x ↦ bistable5Field x) 0 x₀ t

private lemma continuous_bistable5Field :
    Continuous (uncurry (fun (_ : ℝ) x ↦ bistable5Field x)) :=
  (continuous_const.mul (continuous_neg.add
    (Real.continuous_tanh.comp (continuous_const.mul continuous_id)))).comp continuous_snd

private lemma hasDerivAt_bistable5Flow (x₀ t : ℝ) :
    HasDerivAt (bistable5Flow x₀) (bistable5Field (bistable5Flow x₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal continuous_bistable5Field lipschitz_bistable5Field 0 x₀ t

private lemma bistable5Flow_zero (x₀ : ℝ) : bistable5Flow x₀ 0 = x₀ :=
  ODE.nonautFlowGlobal_init _ 0 x₀

private lemma bistable5Flow_eq_const_of_field_eq_zero {e : ℝ} (he : bistable5Field e = 0)
    (t : ℝ) : bistable5Flow e t = e :=
  (ODE.eq_nonautFlowGlobal_of_hasDerivAt continuous_bistable5Field lipschitz_bistable5Field
    (t₀ := 0) (x₀ := e) (γ := fun _ ↦ e) rfl
    (fun s ↦ by simpa [he] using hasDerivAt_const s e) t).symm

private lemma bistable5Flow_ne_of_field_eq_zero {x₀ e : ℝ} (he : bistable5Field e = 0)
    (hne : x₀ ≠ e) (t : ℝ) : bistable5Flow x₀ t ≠ e := by
  intro ht
  have h1 := ODE.eq_nonautFlowGlobal_of_hasDerivAt continuous_bistable5Field
    lipschitz_bistable5Field (t₀ := t) (x₀ := e) (γ := bistable5Flow x₀) ht
    (hasDerivAt_bistable5Flow x₀) 0
  have h2 := ODE.eq_nonautFlowGlobal_of_hasDerivAt continuous_bistable5Field
    lipschitz_bistable5Field (t₀ := t) (x₀ := e) (γ := fun _ ↦ e) rfl
    (fun s ↦ by simpa [he] using hasDerivAt_const s e) 0
  rw [bistable5Flow_zero] at h1
  exact hne (h1.trans h2.symm)

private lemma bistable5Flow_lt_of_lt {x₀ e : ℝ} (he : bistable5Field e = 0) (hx : x₀ < e)
    (t : ℝ) : bistable5Flow x₀ t < e := by
  by_contra hge
  have hcont : Continuous (bistable5Flow x₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bistable5Flow x₀ s).continuousAt
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
    (Set.mem_uIcc.mpr (Or.inl ⟨bistable5Flow_zero x₀ |>.symm ▸ hx.le, not_lt.mp hge⟩))
  exact bistable5Flow_ne_of_field_eq_zero he hx.ne s hs

private lemma bistable5Flow_gt_of_gt {x₀ e : ℝ} (he : bistable5Field e = 0) (hx : e < x₀)
    (t : ℝ) : e < bistable5Flow x₀ t := by
  by_contra hle
  have hcont : Continuous (bistable5Flow x₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bistable5Flow x₀ s).continuousAt
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨not_lt.mp hle, bistable5Flow_zero x₀ |>.symm ▸ hx.le⟩))
  exact bistable5Flow_ne_of_field_eq_zero he hx.ne' s hs

private lemma bistable5Flow_le_one {x₀ : ℝ} (hx : x₀ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    bistable5Flow x₀ t ≤ 1 := by
  have hcont : ContinuousOn (bistable5Flow x₀) (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr
      fun s ↦ (hasDerivAt_bistable5Flow x₀ s).continuousAt).continuousOn
  refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hcont
    (fun s _ ↦ (hasDerivAt_bistable5Flow x₀ s).hasDerivWithinAt)
    (by simpa [bistable5Flow_zero] using hx) (fun s _ hs ↦ ?_) t ht
  dsimp [bistable5Field]; linarith [Real.tanh_lt_one (2 * bistable5Flow x₀ s)]

private lemma bistable5Field_eq_zero_of_tendsto {x₀ L : ℝ}
    (hL : Tendsto (bistable5Flow x₀) atTop (𝓝 L)) : bistable5Field L = 0 := by
  have hcont_f : Continuous bistable5Field :=
    continuous_const.mul (continuous_neg.add (Real.continuous_tanh.comp
      (continuous_const.mul continuous_id)))
  have hmvt : ∀ n : ℕ, ∃ c : ℝ, (n : ℝ) < c ∧
      bistable5Flow x₀ ((n + 1 : ℕ) : ℝ) - bistable5Flow x₀ (n : ℝ) =
        bistable5Field (bistable5Flow x₀ c) := fun n ↦ by
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (bistable5Flow x₀)
      (fun t ↦ bistable5Field (bistable5Flow x₀ t)) hlt
      (continuous_iff_continuousAt.mpr
        fun s ↦ (hasDerivAt_bistable5Flow x₀ s).continuousAt).continuousOn
      (fun s _ ↦ hasDerivAt_bistable5Flow x₀ s)
    refine ⟨c, hc.1, ?_⟩
    have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub, div_one] at hslope
    exact hslope.symm
  choose c hc_gt hc_eq using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_gt n).le) tendsto_natCast_atTop_atTop
  have hlim_rhs : Tendsto (fun n : ℕ ↦ bistable5Field (bistable5Flow x₀ (c n)))
      atTop (𝓝 (bistable5Field L)) :=
    (hcont_f.continuousAt.tendsto).comp (hL.comp hc_top)
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      bistable5Flow x₀ ((n + 1 : ℕ) : ℝ) - bistable5Flow x₀ (n : ℝ)) atTop (𝓝 0) := by
    have h1 := hL.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 := hL.comp tendsto_natCast_atTop_atTop
    simpa [sub_self] using h1.sub h2
  exact tendsto_nhds_unique (hlim_rhs.congr fun n ↦ (hc_eq n).symm) hlim_lhs

private lemma tendsto_bistable5Flow {rStar : ℝ} (hr_lo : 3 / 4 < rStar) (hr_hi : rStar < 1)
    (hr0 : -rStar + Real.tanh (2 * rStar) = 0)
    (hpos : ∀ x ∈ Set.Ioo 0 rStar, 0 < -x + Real.tanh (2 * x))
    (hneg : ∀ x ∈ Set.Ioc rStar 1, -x + Real.tanh (2 * x) < 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioc 0 1) :
    Tendsto (bistable5Flow x₀) atTop (𝓝 rStar) := by
  have h0f : bistable5Field 0 = 0 := by simp [bistable5Field]
  have hrf : bistable5Field rStar = 0 := by dsimp [bistable5Field]; linarith
  have hpos_all : ∀ t : ℝ, 0 < bistable5Flow x₀ t := bistable5Flow_gt_of_gt h0f hx₀.1
  have hcont : ContinuousOn (bistable5Flow x₀) (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr
      fun s ↦ (hasDerivAt_bistable5Flow x₀ s).continuousAt).continuousOn
  have hlim_unique : ∀ {L : ℝ}, Tendsto (bistable5Flow x₀) atTop (𝓝 L) →
      0 < L → L ≤ 1 → L = rStar := fun {L} hL hL0 hL1 ↦ by
    have hf : bistable5Field L = 0 := bistable5Field_eq_zero_of_tendsto hL
    have hL_root : -L + Real.tanh (2 * L) = 0 := by dsimp [bistable5Field] at hf; linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (hpos L ⟨hL0, h1⟩).ne' hL_root
    · exact (hneg L ⟨h2, hL1⟩).ne hL_root
  rcases lt_trichotomy x₀ rStar with hlt | rfl | hgt
  · have hlt_all : ∀ t : ℝ, bistable5Flow x₀ t < rStar := bistable5Flow_lt_of_lt hrf hlt
    have hmono : MonotoneOn (bistable5Flow x₀) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
        (fun t _ ↦ (hasDerivAt_bistable5Flow x₀ t).differentiableAt.differentiableWithinAt)
        fun t _ ↦ ?_
      rw [(hasDerivAt_bistable5Flow x₀ t).deriv]
      dsimp [bistable5Field]
      linarith [hpos (bistable5Flow x₀ t) ⟨hpos_all t, hlt_all t⟩]
    obtain ⟨L, hL⟩ := tendsto_real_of_monotoneOn_bddAbove hmono fun t _ ↦ (hlt_all t).le
    have h0L : 0 < L := by
      have hle : x₀ ≤ L := ge_of_tendsto hL (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        simpa [bistable5Flow_zero] using
          hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
      linarith [hx₀.1]
    have hL1 : L ≤ 1 := le_of_tendsto hL
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ bistable5Flow_le_one hx₀.2 ht)
    rwa [hlim_unique hL h0L hL1] at hL
  · exact (tendsto_const_nhds (x := x₀)).congr fun t ↦
      (bistable5Flow_eq_const_of_field_eq_zero hrf t).symm
  · have hgt_all : ∀ t : ℝ, rStar < bistable5Flow x₀ t := bistable5Flow_gt_of_gt hrf hgt
    have hanti : AntitoneOn (bistable5Flow x₀) (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
        (fun t _ ↦ (hasDerivAt_bistable5Flow x₀ t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [(hasDerivAt_bistable5Flow x₀ t).deriv]
      dsimp [bistable5Field]
      have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici (0 : ℝ))
      linarith [hneg (bistable5Flow x₀ t) ⟨hgt_all t, bistable5Flow_le_one hx₀.2 ht0⟩]
    obtain ⟨L, hL⟩ := tendsto_real_of_antitoneOn_bddBelow hanti fun t _ ↦ (hgt_all t).le
    have hrL : rStar ≤ L := ge_of_tendsto hL (Filter.Eventually.of_forall fun t ↦ (hgt_all t).le)
    have hL1 : L ≤ 1 := le_of_tendsto hL (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
      have hle0 : bistable5Flow x₀ t ≤ x₀ := by
        simpa [bistable5Flow_zero] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      exact hle0.trans hx₀.2)
    rwa [hlim_unique hL (by linarith) hL1] at hL

private lemma bistable5_closedLoopField_apply (Wout : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hW : Wout = blockReadoutMatrix ((10 : ℝ) • 1) 0)
    (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    closedLoopField rcDecayRate (1 / 5) 1 ((1 / 2 : ℝ) • 1) Wout r i = bistable5Field (r i) := by
  have hlin : readoutLinear Wout = (10 : ℝ) • 1 := by
    rw [hW]; exact readoutLinear_blockReadoutMatrix _ _
  have hsq : readoutSquare Wout = 0 := by
    rw [hW]; exact readoutSquare_blockReadoutMatrix _ _
  have hpsi : psiHat Wout r = (10 : ℝ) • r := by
    ext j
    simp [psiHat_eq_add, hlin, hsq]
  rw [closedLoopField_apply, rcDecayRate_def, hpsi]
  simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.smul_mulVec, smul_eq_mul,
    Pi.smul_apply, PiLp.smul_apply]
  rw [show ((1 / 5 : ℝ) * ((1 / 2 : ℝ) * (10 * r i))) = r i by ring,
    show r i + r i = 2 * r i by ring]
  rfl

/-- Concrete `N = 2, D = 2` bistable multifunctionality witness (`γ = 5`, `σ = 1 / 5`, `M = I₂`,
`Win = (1 / 2) I₂`, `Wout = [10 I₂ | 0]`): satisfies Appendix A's single-nonzero-per-row
`Win` bound in `(-1, 1)`, exhibits two disjoint self-excited equilibrium attractors `{±rPos}` in
`openUnitCube 2` with distinct projections (`(psiHat Wout rPos) 0 > 15 / 2`), realizes
`IsMultifunctionalRC` for `n = 2`, and refutes `Flow.HasGlobalESP`. -/
theorem witness_bistable_multifunctional_finTwo :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 1 / 5
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Wout : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
    M ≠ 0 ∧ M.realSpectralRadius = 1 ∧ Win ≠ 0 ∧
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    Wout ≠ 0 ∧ readoutSquare Wout = 0 ∧
    ∃ (rStar : ℝ) (rPos rInitPos : EuclideanSpace ℝ (Fin 2)),
      3 / 4 < rStar ∧ rStar < 1 ∧ -rStar + Real.tanh (2 * rStar) = 0 ∧
      rPos = vec2 rStar rStar ∧ rInitPos = vec2 (1 / 2) (1 / 2) ∧
      rPos ∈ openUnitCube 2 ∧ rInitPos ∈ openUnitCube 2 ∧
      Disjoint ({rPos} : Set (EuclideanSpace ℝ (Fin 2)))
        ({-rPos} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor {rPos} ∧
      (closedLoopFlow γ σ M Win Wout).IsSelfExcitedAttractor {-rPos} ∧
      IsMultifunctionalRC γ σ M Win Wout
        ![psiHat Wout '' {rPos}, psiHat Wout '' {-rPos}]
        ![{rPos}, {-rPos}] ![rInitPos, -rInitPos] 0 ∧
      psiHat Wout rPos ≠ psiHat Wout (-rPos) ∧
      15 / 2 < psiHat Wout rPos 0 ∧
      ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP := by
  dsimp only
  have hM_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; simp at this
  have hWin_ne : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; simp at this
  have hWin_row : ∀ i : Fin 2, ∃! j : Fin 2,
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j ≠ 0 ∧
      |((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| < 1 := fun i ↦
    ⟨i, by fin_cases i <;> simp <;> norm_num,
      fun j hj ↦ by fin_cases i <;> fin_cases j <;> simp at hj ⊢⟩
  have hWout_ne : blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) (Sum.inl 0)
    simp [blockReadoutMatrix_apply_inl] at h0
  have hW2 : readoutSquare (blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0) = 0 :=
    readoutSquare_blockReadoutMatrix _ _
  refine ⟨hM_ne, realSpectralRadius_one_finTwo, hWin_ne, hWin_row, hWout_ne, hW2, ?_⟩
  obtain ⟨rStar, hr_lo, hr_hi, hr0, hpos_f, hneg_f⟩ := bistable5_root
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let Wout : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
  let φ := closedLoopFlow rcDecayRate (1 / 5) M Win Wout
  let rPos : EuclideanSpace ℝ (Fin 2) := vec2 rStar rStar
  let rInitPos : EuclideanSpace ℝ (Fin 2) := vec2 (1 / 2) (1 / 2)
  let SPos : Set (EuclideanSpace ℝ (Fin 2)) := {rPos}
  let SNeg : Set (EuclideanSpace ℝ (Fin 2)) := {-rPos}
  have hrPos_open : rPos ∈ openUnitCube 2 :=
    vec2_mem_openUnitCube_iff.mpr ⟨by rw [abs_of_pos (by linarith)]; exact hr_hi,
      by rw [abs_of_pos (by linarith)]; exact hr_hi⟩
  have hrInit_open : rInitPos ∈ openUnitCube 2 :=
    vec2_mem_openUnitCube_iff.mpr ⟨by norm_num, by norm_num⟩
  have hrPos_cube : rPos ∈ unitCube 2 := openUnitCube_subset_unitCube hrPos_open
  have hstat_rPos : φ.IsStationaryPt rPos := by
    rw [isStationaryPt_closedLoopFlow_iff]
    ext i
    rw [bistable5_closedLoopField_apply Wout rfl rPos i]
    fin_cases i <;> simpa [bistable5Field, rPos] using hr0
  have hdecouple : ∀ {x₀ y₀ : ℝ}, x₀ ∈ Set.Ioc 0 1 → y₀ ∈ Set.Ioc 0 1 → ∀ t ≥ 0,
      φ t (vec2 x₀ y₀) = vec2 (bistable5Flow x₀ t) (bistable5Flow y₀ t) := by
    intro x₀ y₀ hx₀ hy₀ t ht
    let γ_path : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 (bistable5Flow x₀ s)
      (bistable5Flow y₀ s)
    have hγ_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt γ_path (closedLoopField rcDecayRate (1 / 5) M Win Wout (γ_path s)) s := by
      intro s _
      have hvec := hasDerivAt_vec2 (hasDerivAt_bistable5Flow x₀ s) (hasDerivAt_bistable5Flow y₀ s)
      refine hvec.congr_deriv ?_
      ext i
      rw [bistable5_closedLoopField_apply Wout rfl (γ_path s) i]
      fin_cases i <;> simp [γ_path]
    have hx₀_cube : vec2 x₀ y₀ ∈ unitCube 2 :=
      vec2_mem_unitCube_iff.mpr ⟨abs_le.mpr ⟨by linarith [hx₀.1], hx₀.2⟩,
        abs_le.mpr ⟨by linarith [hy₀.1], hy₀.2⟩⟩
    have hflow_eq := closedLoopFlow_eq_closedLoopTrajectory rcDecayRate_pos
      (1 / 5) M Win Wout hx₀_cube ht
    have htraj_eq := eq_closedLoopTrajectory rcDecayRate_pos
      (1 / 5) M Win Wout hx₀_cube (δ := γ_path) (by simp [γ_path, bistable5Flow_zero])
      (fun s hs ↦ (hγ_deriv s hs).hasDerivWithinAt) ht
    exact hflow_eq.trans htraj_eq.symm
  have hbasin_Ioc : ∀ {x₀ y₀ : ℝ}, x₀ ∈ Set.Ioc 0 1 → y₀ ∈ Set.Ioc 0 1 →
      vec2 x₀ y₀ ∈ Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos := by
    intro x₀ y₀ hx₀ hy₀
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty _)]
    have hlim_pair : Tendsto (fun t : ℝ ↦ (bistable5Flow x₀ t, bistable5Flow y₀ t)) atTop
        (𝓝 (rStar, rStar)) :=
      (tendsto_bistable5Flow hr_lo hr_hi hr0 hpos_f hneg_f hx₀).prodMk_nhds
        (tendsto_bistable5Flow hr_lo hr_hi hr0 hpos_f hneg_f hy₀)
    have hlim_vec : Tendsto (fun t : ℝ ↦ vec2 (bistable5Flow x₀ t) (bistable5Flow y₀ t))
        atTop (𝓝 rPos) := (continuous_vec2.continuousAt.tendsto).comp hlim_pair
    have hev : (fun t : ℝ ↦ Metric.infDist (φ t (vec2 x₀ y₀)) SPos) =ᶠ[atTop]
        fun t : ℝ ↦ dist (vec2 (bistable5Flow x₀ t) (bistable5Flow y₀ t)) rPos := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [SPos]
      rw [hdecouple hx₀ hy₀ t ht, Metric.infDist_singleton]
    exact (tendsto_iff_dist_tendsto_zero.mp hlim_vec).congr' hev.symm
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | (0 < z 0 ∧ z 0 < 1) ∧ (0 < z 1 ∧ z 1 < 1)}
  have hU_open : IsOpen U :=
    ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const))
  have hU_sub : U ⊆ Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos := by
    intro z hz
    have hz_eq : vec2 (z 0) (z 1) = z := by ext i; fin_cases i <;> simp
    rw [← hz_eq]
    exact hbasin_Ioc ⟨hz.1.1, hz.1.2.le⟩ ⟨hz.2.1, hz.2.2.le⟩
  have hrPos_mem_U : rPos ∈ U := by
    dsimp [U, rPos]; simp only [vec2_zero, vec2_one]
    exact ⟨⟨by linarith, hr_hi⟩, ⟨by linarith, hr_hi⟩⟩
  have hSPos : φ.IsAttractingSet SPos :=
    ⟨Set.singleton_nonempty _, isClosed_singleton, fun t z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff]; exact hstat_rPos t,
      Set.singleton_subset_iff.mpr (mem_interior.mpr ⟨U, hU_sub, hU_open, hrPos_mem_U⟩)⟩
  have hSNeg : φ.IsAttractingSet SNeg := by
    have himg : Neg.neg '' SPos = SNeg := by simp [SPos, SNeg]
    rw [← himg]
    exact (isAttractingSet_neg_image_closedLoopFlow rcDecayRate (1 / 5) M Win hW2 SPos).mpr hSPos
  have hdisj : Disjoint SPos SNeg := Set.disjoint_singleton.mpr fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [rPos] at h0; linarith
  have h0_cl_pos : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure (Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    refine ⟨vec2 δ δ, hbasin_Ioc ⟨hδ_pos, by linarith⟩ ⟨hδ_pos, by linarith⟩, ?_⟩
    rw [dist_zero_left]
    have hsq : ‖vec2 δ δ‖ ^ 2 = 2 * δ ^ 2 := by rw [norm_sq_vec2]; ring
    have hlt_sq : ‖vec2 δ δ‖ ^ 2 < ε ^ 2 := by
      have hle4 : δ ≤ ε / 4 := min_le_right _ _
      nlinarith
    nlinarith [norm_nonneg (vec2 δ δ)]
  have h0_cl_neg : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure (Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SNeg) := by
    have himg : Neg.neg '' SPos = SNeg := by simp [SPos, SNeg]
    rw [← himg, basinOfAttraction_neg_image_closedLoopFlow rcDecayRate (1 / 5) M Win hW2 SPos]
    have hcl := (Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).image_closure
      (Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos)
    change (0 : EuclideanSpace ℝ (Fin 2)) ∈
      closure (Homeomorph.neg (EuclideanSpace ℝ (Fin 2)) ''
        Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos)
    rw [← hcl]
    exact ⟨0, h0_cl_pos, by simp⟩
  have hrInit_basin : rInitPos ∈
      Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos :=
    hbasin_Ioc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hnegInit_basin : -rInitPos ∈
      Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SNeg := by
    have himg : Neg.neg '' SPos = SNeg := by simp [SPos, SNeg]
    rw [← himg, basinOfAttraction_neg_image_closedLoopFlow rcDecayRate (1 / 5) M Win hW2 SPos]
    exact Set.mem_image_of_mem _ hrInit_basin
  have hMF : IsMultifunctionalRC rcDecayRate (1 / 5) M Win Wout
      ![psiHat Wout '' SPos, psiHat Wout '' SNeg] ![SPos, SNeg] ![rInitPos, -rInitPos] 0 := by
    rw [isMultifunctionalRC_fin_two_iff]
    simp_rw [isAttractorReconstruction_iff]
    exact ⟨hdisj, ⟨hSPos, Set.singleton_subset_iff.mpr hrPos_cube, hrInit_basin,
        Set.Nonempty.image _ (Set.singleton_nonempty _),
        by rw [Set.image_singleton]; exact Bornology.isBounded_singleton, by simp⟩,
      ⟨hSNeg, Set.singleton_subset_iff.mpr
          (mem_unitCube.mpr fun i ↦ by simpa [abs_neg] using mem_unitCube.mp hrPos_cube i),
        hnegInit_basin, Set.Nonempty.image _ (Set.singleton_nonempty _),
        by rw [Set.image_singleton]; exact Bornology.isBounded_singleton, by simp⟩⟩
  have hpsi_val : psiHat Wout rPos 0 = 10 * rStar := by
    have hlin : readoutLinear Wout = (10 : ℝ) • 1 := readoutLinear_blockReadoutMatrix _ _
    have hsq : readoutSquare Wout = 0 := hW2
    rw [psiHat_eq_add, hlin, hsq, map_zero, LinearMap.zero_apply, add_zero]
    simp [rPos]
  have hpsi_neg : psiHat Wout (-rPos) 0 = -(10 * rStar) := by
    rw [psiHat_neg_of_readoutSquare_eq_zero hW2 rPos, PiLp.neg_apply, hpsi_val]
  have hpsi_gt : 15 / 2 < psiHat Wout rPos 0 := by rw [hpsi_val]; linarith
  have hpsi_ne : psiHat Wout rPos ≠ psiHat Wout (-rPos) := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hpsi_val, hpsi_neg] at h0; linarith
  refine ⟨rStar, rPos, rInitPos, hr_lo, hr_hi, hr0, rfl, rfl, hrPos_open, hrInit_open, hdisj,
    isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin rcDecayRate (1 / 5) M Win Wout
      hSPos h0_cl_pos,
    isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin rcDecayRate (1 / 5) M Win Wout
      hSNeg h0_cl_neg,
    hMF, hpsi_ne, hpsi_gt,
    not_hasGlobalESP_closedLoopFlow_of_disjoint_attractingSets rcDecayRate (1 / 5) M Win Wout hSPos
      (Set.singleton_subset_iff.mpr hrPos_cube) hSNeg hdisj⟩

end BistableFinTwo

end Papers.arxiv_2305_05799
