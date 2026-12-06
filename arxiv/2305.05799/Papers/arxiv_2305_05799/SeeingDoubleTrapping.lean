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
public import Papers.arxiv_2305_05799.RidgeAndRC
public import Papers.arxiv_2305_05799.SeeingDouble
public import Papers.arxiv_2305_05799.Witnesses

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2305_05799.OrbitGeometry

/-!
# Bistable Multifunctionality Witness, Conley Trapping Lemma, and Three-Phase Reservoir Setup

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
three foundational building blocks for the concrete multifunctionality and seeing-double witnesses
of Flynn, Tsachouridis, and Amann, *Seeing double with a multifunctional reservoir computer*
(`arXiv:2305.05799`):

1. **Scalar bistable closed-loop multifunctionality witness (`witness_bistable_multifunctional`)**:
   proves existence and uniqueness of the positive root `sdBistableRoot ∈ (3 / 4, 1)` of
   `-s + tanh (2 s) = 0` and constructs two disjoint self-excited singleton attractors in
   `unitCube 1` realizing `IsMultifunctionalRC` for `n = 2` while refuting `Flow.HasGlobalESP`.
2. **Conley compact-trapping attractor lemma (`isAttractingSet_iInter_nat_image_of_trapping`)**:
   for any continuous-time flow `φ` on a metric space and nonempty compact forward-invariant set
   `K` with `φ 1 '' K ⊆ interior K`, the nested intersection `⋂ n : ℕ, φ n '' K` is a compact
   attracting set whose basin of attraction contains `K`, paired with a boundary-derivative
   inward-barrier criterion (`le_and_lt_of_hasDerivAt_neg_on_eq`).
3. **Seven-neuron three-phase reservoir architecture (`sdWin`, `sdW1`, `sdW2`, `sdWout`, `sdM`,
   `sdTau`)**: defines an explicit `N = 7`, `D = 2` reservoir computer with quadratic switch
   readout (`readoutSquare sdWout ≠ 0`), unit-entry-bounded sparse input weights `sdWin`, isotropic
   three-phase projections (`sdXA`, `sdYA`, `sdXB`, `sdYB`), and isometric involution symmetry
   `sdTau` conjugating counter-rotating closed-loop dynamics on `unitCube 7`.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. II.C (lines 241–269), Definition 1, Sec. IV.D (lines 534–559):
  `witness_bistable_multifunctional`, `isAttractingSet_iInter_nat_image_of_trapping`.
* Sec. III.A (lines 298–322), Appendix B.1 (lines 950–982):
  `sdWin`, `sdWout`, `sdM`, `sdM_ne_zero`, `realSpectralRadius_sdM_pos`, `sdTau`,
  `psiHat_sdWout_sdTau`, `closedLoopField_sd_sdTau`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal

/-! ### 1. Scalar Bistable Root and One-Neuron Multifunctionality Witness -/

section BistableWitness

private noncomputable def coord1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

private noncomputable def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

@[simp] private lemma vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := rfl
@[simp] private lemma vec1_zero : vec1 0 = 0 := by ext i; simp
@[simp] private lemma vec1_neg (x : ℝ) : vec1 (-x) = -vec1 x := by ext i; simp

private lemma continuous_vec1 : Continuous vec1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma vec1_mem_interior_of_Ioo {a b x : ℝ} (ha : a < x) (hb : x < b)
    {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hsub : {z : EuclideanSpace ℝ (Fin 1) | a < z 0 ∧ z 0 < b} ⊆ S) : vec1 x ∈ interior S :=
  mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    (((isOpen_lt continuous_const coord1.continuous).inter
      (isOpen_lt coord1.continuous continuous_const)).mem_nhds ⟨ha, hb⟩) hsub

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

/-- Scalar bistable rate function `f(x) = -x + tanh(2 x)`. -/
noncomputable def bistableScalar (x : ℝ) : ℝ := -x + Real.tanh (2 * x)

/-- Unfolding identity for `bistableScalar`. -/
lemma bistableScalar_def (x : ℝ) : bistableScalar x = -x + Real.tanh (2 * x) := by
  unfold bistableScalar; rfl

private lemma hasDerivAt_bistableScalar (x : ℝ) :
    HasDerivAt bistableScalar (1 - 2 * Real.tanh (2 * x) ^ 2) x := by
  have hd : HasDerivAt bistableScalar (-1 + 1 / Real.cosh (2 * x) ^ 2 * (2 * 1)) x :=
    ((hasDerivAt_id x).neg).add
      ((Real.hasDerivAt_tanh (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
  rw [show (-1 + 1 / Real.cosh (2 * x) ^ 2 * (2 * 1) : ℝ) =
    1 - 2 * Real.tanh (2 * x) ^ 2 from by have := Real.one_sub_tanh_sq (2 * x); linarith] at hd
  exact hd

private lemma strictAntiOn_bistableScalarDeriv :
    StrictAntiOn (fun x : ℝ ↦ 1 - 2 * Real.tanh (2 * x) ^ 2) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ Real.tanh (2 * a) := Real.tanh_nonneg (by linarith [Set.mem_Ici.mp ha])
  have hlt : Real.tanh (2 * a) < Real.tanh (2 * b) := Real.tanh_strictMono (by linarith)
  have : Real.tanh (2 * a) ^ 2 < Real.tanh (2 * b) ^ 2 := by nlinarith
  linarith

private lemma bistableScalar_three_fourths_pos : 0 < bistableScalar (3 / 4) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
  have hexp3 : (7 : ℝ) < Real.exp 3 := by linarith
  have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
  have hprod : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; ring_nf
  have h1 : 7 * Real.exp (-(3 / 2)) < Real.exp (3 / 2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  have htanh : 3 / 4 < Real.tanh (3 / 2) := by
    rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]; linarith
  dsimp [bistableScalar]; linarith

private lemma bistableScalar_one_neg : bistableScalar 1 < 0 := by
  dsimp [bistableScalar]; linarith [Real.tanh_lt_one (2 * 1)]

/-- Existence and sign-change characterization of the positive root of `bistableScalar` in
`(3 / 4, 1)`. -/
theorem exists_unique_pos_root_bistableScalar :
    ∃ r : ℝ, 3 / 4 < r ∧ r < 1 ∧ bistableScalar r = 0 ∧
      (∀ x ∈ Set.Ioo 0 r, 0 < bistableScalar x) ∧
      (∀ x ∈ Set.Ioc r 1, bistableScalar x < 0) := by
  have hcont : Continuous bistableScalar :=
    continuous_neg.add (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr0⟩ := intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 1)
    hcont.continuousOn ⟨bistableScalar_one_neg.le, bistableScalar_three_fourths_pos.le⟩
  have hr_gt : 3 / 4 < r := lt_of_le_of_ne hr_lo fun h ↦ by
    have hpos := bistableScalar_three_fourths_pos; rw [h, hr0] at hpos; exact lt_irrefl 0 hpos
  have hr_lt : r < 1 := lt_of_le_of_ne hr_hi fun h ↦ by
    have hneg := bistableScalar_one_neg; rw [← h, hr0] at hneg; exact lt_irrefl 0 hneg
  have h_no_three : ∀ a b : ℝ, 0 < a → a < b →
      bistableScalar a = 0 → bistableScalar b = 0 → False := fun a b ha hab ha0 hb0 ↦ by
    have h0 : bistableScalar 0 = 0 := by simp [bistableScalar]
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_eq_zero ha hcont.continuousOn (h0.trans ha0.symm)
      fun y _ ↦ hasDerivAt_bistableScalar y
    obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_eq_zero hab hcont.continuousOn (ha0.trans hb0.symm)
      fun y _ ↦ hasDerivAt_bistableScalar y
    have hlt := strictAntiOn_bistableScalarDeriv hc₁.1.le (hc₁.1.le.trans (hc₁.2.trans hc₂.1).le)
      (hc₁.2.trans hc₂.1)
    dsimp only at hlt; rw [hc₁', hc₂'] at hlt; exact lt_irrefl 0 hlt
  have huniq : ∀ x : ℝ, 0 < x → bistableScalar x = 0 → x = r := fun x hx hx0 ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hxr | hrx
    · exact h_no_three x r hx hxr hx0 hr0
    · exact h_no_three r x (by linarith) hrx hr0 hx0
  refine ⟨r, hr_gt, hr_lt, hr0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra hle; rcases lt_or_ge x (3 / 4) with hx34 | hx34
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx34.le hcont.continuousOn
        ⟨not_lt.mp hle, bistableScalar_three_fourths_pos.le⟩
      linarith [huniq y (hx.1.trans_le hy.1) hy0, hy.2]
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx34 hcont.continuousOn
        ⟨not_lt.mp hle, bistableScalar_three_fourths_pos.le⟩
      linarith [huniq y (by linarith [hy.1]) hy0, hy.2, hx.2]
  · by_contra hge
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.2 hcont.continuousOn
      ⟨bistableScalar_one_neg.le, not_lt.mp hge⟩
    linarith [huniq y (by linarith [hy.1, hx.1, hr_gt]) hy0, hy.1, hx.1]

/-- Unique positive fixed point `s_* ∈ (3 / 4, 1)` solving `-s + tanh(2 s) = 0`. -/
noncomputable def sdBistableRoot : ℝ :=
  Classical.choose exists_unique_pos_root_bistableScalar

/-- Bounds and sign-change properties of `sdBistableRoot`. -/
theorem sdBistableRoot_spec :
    3 / 4 < sdBistableRoot ∧ sdBistableRoot < 1 ∧ bistableScalar sdBistableRoot = 0 ∧
      (∀ x ∈ Set.Ioo 0 sdBistableRoot, 0 < bistableScalar x) ∧
      (∀ x ∈ Set.Ioc sdBistableRoot 1, bistableScalar x < 0) :=
  Classical.choose_spec exists_unique_pos_root_bistableScalar

/-- Global Lipschitz bound `|bistableScalar x - bistableScalar y| ≤ |x - y|`. -/
theorem abs_bistableScalar_sub_le (x y : ℝ) :
    |bistableScalar x - bistableScalar y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (bistableScalar x), abs_sub_comm x]; exact this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : Continuous bistableScalar :=
      continuous_neg.add (Real.continuous_tanh.comp (continuous_const.mul continuous_id))
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope bistableScalar
      (fun z ↦ 1 - 2 * Real.tanh (2 * z) ^ 2) hlt hcont.continuousOn
      (fun z _ ↦ hasDerivAt_bistableScalar z)
    have ht1 : Real.tanh (2 * c) ^ 2 ≤ 1 := by
      have habs : |Real.tanh (2 * c)| < 1 := abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      nlinarith [abs_lt.mp habs]
    have hd : |1 - 2 * Real.tanh (2 * c) ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (Real.tanh (2 * c))]⟩
    have hs : bistableScalar y - bistableScalar x =
        (1 - 2 * Real.tanh (2 * c) ^ 2) * (y - x) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm (bistableScalar x), abs_sub_comm x, hs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hd

private lemma bistable1_closedLoopField_apply (r : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    closedLoopField 1 (1 / 5) 1 ((1 / 2 : ℝ) • 1)
      (blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) r i =
      bistableScalar (r i) := by
  have hlin : readoutLinear (blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) =
      (10 : ℝ) • 1 := readoutLinear_blockReadoutMatrix _ _
  have hsq : readoutSquare (blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) = 0 :=
    readoutSquare_blockReadoutMatrix _ _
  have hpsi : psiHat (blockReadoutMatrix ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) r =
      (10 : ℝ) • r := by
    ext j; simp [psiHat_eq_add, hlin, hsq]
  rw [closedLoopField_apply, hpsi]
  simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, one_mul]
  rw [show (1 / 5 : ℝ) * ((1 / 2 : ℝ) * (10 * r i)) = r i by ring, show r i + r i = 2 * r i by ring]
  rfl

private lemma bistable_flow_neg_symm (t : ℝ) (r : EuclideanSpace ℝ (Fin 1)) :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Win : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Wout : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
    closedLoopFlow 1 (1 / 5) M Win Wout t (-r) = -(closedLoopFlow 1 (1 / 5) M Win Wout t r) := by
  dsimp only
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Win : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let Wout : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
  let δ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ -(closedLoopFlow 1 (1 / 5) M Win Wout s r)
  have hderiv : ∀ s : ℝ, HasDerivAt δ (closedLoopField 1 (1 / 5) M Win Wout (δ s)) s := fun s ↦ by
    have hfield : closedLoopField 1 (1 / 5) M Win Wout (δ s) =
        -(closedLoopField 1 (1 / 5) M Win Wout (closedLoopFlow 1 (1 / 5) M Win Wout s r)) := by
      ext i
      rw [PiLp.neg_apply, bistable1_closedLoopField_apply, bistable1_closedLoopField_apply]
      simp [δ, bistableScalar, Real.tanh_neg]; ring
    rw [hfield]; exact (hasDerivAt_closedLoopFlow 1 (1 / 5) M Win Wout r s).neg
  have heq := eq_closedLoopFlow_of_hasDerivAt 1 (1 / 5) M Win Wout hderiv t
  have hδ0 : δ 0 = -r := by simp [δ]
  rw [hδ0] at heq; exact heq.symm

/-- Genuinely coupled bistable one-neuron closed-loop witness (`γ = 1`, `σ = 1/5`, `M = I₁`,
`Win = (1/2) I₁`, `Wout = [10 I₁ | 0]`): satisfies Appendix A's single-nonzero-per-row `Win` bound
in `(-1, 1)`, exhibits two disjoint self-excited singleton attracting sets `SPos = {rPos}` and
`SNeg = {-rPos}` inside `unitCube 1` with distinct projections
`psiHat Wout rPos ≠ psiHat Wout (-rPos)`, realizing `IsMultifunctionalRC` for `n = 2` and refuting
`Flow.HasGlobalESP`. -/
theorem witness_bistable_multifunctional :
    let γ : ℝ := 1
    let σ : ℝ := 1 / 5
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Win : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Wout : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
    M ≠ 0 ∧ Win ≠ 0 ∧ Wout ≠ 0 ∧ readoutSquare Wout = 0 ∧
    (∀ i : Fin 1, ∃! j : Fin 1, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    ∃ (rStar : ℝ) (rPos rInitPos : EuclideanSpace ℝ (Fin 1)),
      3 / 4 < rStar ∧ rStar < 1 ∧ rPos 0 = rStar ∧ rInitPos 0 = 1 / 2 ∧
      let SPos : Set (EuclideanSpace ℝ (Fin 1)) := {rPos}
      let SNeg : Set (EuclideanSpace ℝ (Fin 1)) := {-rPos}
      let φ := closedLoopFlow γ σ M Win Wout
      Disjoint SPos SNeg ∧ φ.IsSelfExcitedAttractor SPos ∧ φ.IsSelfExcitedAttractor SNeg ∧
      IsMultifunctionalRC γ σ M Win Wout
        ![psiHat Wout '' SPos, psiHat Wout '' SNeg] ![SPos, SNeg]
        ![rInitPos, -rInitPos] 0 ∧
      psiHat Wout rPos ≠ psiHat Wout (-rPos) ∧ ¬ φ.HasGlobalESP := by
  dsimp only
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Win : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let Wout : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := blockReadoutMatrix ((10 : ℝ) • 1) 0
  have hM_ne : M ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [M] at h0
  have hWin_ne : Win ≠ 0 := fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [Win] at h0
  have hWout_ne : Wout ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inl 0)
    simp [Wout, blockReadoutMatrix_apply_inl] at h0
  have hW2 : readoutSquare Wout = 0 := readoutSquare_blockReadoutMatrix _ _
  have hWin_row : ∀ i : Fin 1, ∃! j : Fin 1, Win i j ≠ 0 ∧ |Win i j| < 1 := fun i ↦
    ⟨0, by fin_cases i; simp [Win]; norm_num, fun j _ ↦ Subsingleton.elim j 0⟩
  refine ⟨hM_ne, hWin_ne, hWout_ne, hW2, hWin_row, ?_⟩
  obtain ⟨r, hr_lo, hr_hi, hr0, hpos_f, hneg_f⟩ := exists_unique_pos_root_bistableScalar
  let φ := closedLoopFlow 1 (1 / 5) M Win Wout
  let SPos : Set (EuclideanSpace ℝ (Fin 1)) := {vec1 r}
  let SNeg : Set (EuclideanSpace ℝ (Fin 1)) := {-vec1 r}
  have hr_cube : vec1 r ∈ unitCube 1 := mem_unitCube.mpr fun _ ↦ by
    simpa [abs_of_pos (by linarith : 0 < r)] using hr_hi.le
  have hstat_r : φ.IsStationaryPt (vec1 r) := by
    rw [isStationaryPt_closedLoopFlow_iff]; ext i
    change closedLoopField 1 (1 / 5) M Win Wout (vec1 r) i = 0
    rw [bistable1_closedLoopField_apply]
    simpa using hr0
  have hcoord_deriv : ∀ {x₀ : ℝ}, x₀ ∈ Set.Ioc 0 1 → ∀ t ≥ 0,
      HasDerivAt (fun s : ℝ ↦ (φ s (vec1 x₀)) 0) (bistableScalar ((φ t (vec1 x₀)) 0)) t := by
    intro x₀ _ t _
    have hp := coord1.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_closedLoopFlow 1 (1 / 5) M Win Wout (vec1 x₀) t)
    change HasDerivAt (fun s : ℝ ↦ (φ s (vec1 x₀)) 0)
      (coord1 (closedLoopField 1 (1 / 5) M Win Wout (φ t (vec1 x₀)))) t at hp
    convert hp using 1
    exact (bistable1_closedLoopField_apply (φ t (vec1 x₀)) 0).symm
  have h_order : ∀ {a b : ℝ}, (∀ s : ℝ, φ s (vec1 b) = vec1 b) → a ≠ b →
      (a < b → ∀ t : ℝ, (φ t (vec1 a)) 0 < b) ∧ (b < a → ∀ t : ℝ, b < (φ t (vec1 a)) 0) := by
    intro a b hfix hab
    have hcont : Continuous fun s : ℝ ↦ (φ s (vec1 a)) 0 :=
      coord1.continuous.comp (φ.continuous continuous_id continuous_const)
    have hne_s : ∀ s : ℝ, (φ s (vec1 a)) 0 ≠ b := fun s hs ↦ hab <| by
      have hs_vec : φ s (vec1 a) = vec1 b := by ext i; fin_cases i; exact hs
      simpa using congrArg (fun v ↦ v 0) ((φ.toHomeomorph s).injective (hs_vec.trans (hfix s).symm))
    have h0a : (φ 0 (vec1 a)) 0 = a := by simp [φ]
    refine ⟨fun hlt t ↦ by_contra fun hge ↦ ?_, fun hgt t ↦ by_contra fun hle ↦ ?_⟩
    · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨h0a.symm ▸ hlt.le, not_lt.mp hge⟩)); exact hne_s s hs
    · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
        (Set.mem_uIcc.mpr (Or.inr ⟨not_lt.mp hle, h0a.symm ▸ hgt.le⟩)); exact hne_s s hs
  have h_le_one : ∀ {x₀ : ℝ}, x₀ ∈ Set.Ioc 0 1 → ∀ t ≥ 0, (φ t (vec1 x₀)) 0 ≤ 1 := fun hx₀ t ht ↦
    (abs_le.mp (mem_unitCube.mp (closedLoopFlow_mem_unitCube zero_lt_one (1 / 5) M Win Wout
      (mem_unitCube.mpr fun _ ↦ by simpa [abs_of_pos hx₀.1] using hx₀.2) ht) 0)).2
  have hbasin_Ioc : ∀ {x₀ : ℝ}, x₀ ∈ Set.Ioc 0 1 →
      vec1 x₀ ∈ Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos := by
    intro x₀ hx₀
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty _)]
    have hφ_vec1 : (fun t : ℝ ↦ φ t (vec1 x₀)) = fun t : ℝ ↦ vec1 ((φ t (vec1 x₀)) 0) := by
      ext t i; fin_cases i; rfl
    have hpos_coord : ∀ t : ℝ, 0 < (φ t (vec1 x₀)) 0 :=
      (h_order (fun s ↦ by
          simpa [φ, vec1_zero] using isStationaryPt_closedLoopFlow_zero 1 (1 / 5) M Win Wout s)
        hx₀.1.ne').2 hx₀.1
    have hlim_of_L : ∀ {L : ℝ}, Tendsto (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) atTop (𝓝 L) →
        0 < L → L ≤ 1 → L = r := fun {L} hL hL_pos hL_le1 ↦ by
      have hL_vec : Tendsto (fun t : ℝ ↦ φ t (vec1 x₀)) atTop (𝓝 (vec1 L)) := by
        rw [hφ_vec1]; exact continuous_vec1.continuousAt.tendsto.comp hL
      have hf := (isStationaryPt_closedLoopFlow_iff 1 (1 / 5) M Win Wout (vec1 L)).mp
        (Flow.isStationaryPt_of_tendsto_atTop hL_vec)
      have hL_f : bistableScalar L = 0 := by
        have h0 := congrArg (fun v ↦ v 0) hf
        rw [bistable1_closedLoopField_apply] at h0
        simpa using h0
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (hpos_f L ⟨hL_pos, h1⟩).ne' hL_f
      · exact (hneg_f L ⟨h2, hL_le1⟩).ne hL_f
    have hlim_coord : Tendsto (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) atTop (𝓝 r) := by
      have hcont_g : ContinuousOn (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) (Set.Ici 0) :=
        (coord1.continuous.comp (φ.continuous continuous_id continuous_const)).continuousOn
      rcases lt_trichotomy x₀ r with hlt | rfl | hgt
      · have hlt_all : ∀ t : ℝ, (φ t (vec1 x₀)) 0 < r := (h_order hstat_r hlt.ne).1 hlt
        have hmono : MonotoneOn (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_g (fun t ht ↦
            (hcoord_deriv hx₀ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [(hcoord_deriv hx₀ t (interior_subset ht)).deriv]
              exact (hpos_f ((φ t (vec1 x₀)) 0) ⟨hpos_coord t, hlt_all t⟩).le)
        obtain ⟨L, hL⟩ := tendsto_real_of_monotoneOn_bddAbove hmono fun t _ ↦ (hlt_all t).le
        have h0L : 0 < L := by
          have hle0 := ge_of_tendsto hL (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
            hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
          simp only [φ, closedLoopFlow_zero, vec1_apply] at hle0; linarith [hx₀.1]
        have hL1 := le_of_tendsto hL
          (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ h_le_one hx₀ t ht)
        rwa [hlim_of_L hL h0L hL1] at hL
      · have hconst : (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) = fun _ ↦ x₀ := by
          funext t
          have ht : φ t (vec1 x₀) = vec1 x₀ := hstat_r t
          rw [ht, vec1_apply]
        rw [hconst]
        exact tendsto_const_nhds
      · have hgt_all : ∀ t : ℝ, r < (φ t (vec1 x₀)) 0 := (h_order hstat_r hgt.ne').2 hgt
        have hanti : AntitoneOn (fun t : ℝ ↦ (φ t (vec1 x₀)) 0) (Set.Ici 0) :=
          antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont_g (fun t ht ↦
            (hcoord_deriv hx₀ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [(hcoord_deriv hx₀ t (interior_subset ht)).deriv]
              exact (hneg_f ((φ t (vec1 x₀)) 0)
                ⟨hgt_all t, h_le_one hx₀ t (by simpa using (le_of_lt (by simpa using ht)))⟩).le)
        obtain ⟨L, hL⟩ := tendsto_real_of_antitoneOn_bddBelow hanti fun t _ ↦ (hgt_all t).le
        have hrL : r ≤ L := ge_of_tendsto hL (Filter.Eventually.of_forall fun t ↦ (hgt_all t).le)
        have hL1 : L ≤ 1 := by
          have hle0 := le_of_tendsto hL (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
            hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
          simp only [φ, closedLoopFlow_zero, vec1_apply] at hle0; linarith [hx₀.2]
        rwa [hlim_of_L hL (by linarith) hL1] at hL
    have hlim_vec : Tendsto (fun t : ℝ ↦ φ t (vec1 x₀)) atTop (𝓝 (vec1 r)) := by
      rw [hφ_vec1]; exact continuous_vec1.continuousAt.tendsto.comp hlim_coord
    simpa [Metric.infDist_singleton] using tendsto_iff_dist_tendsto_zero.mp hlim_vec
  have hopen_sub : {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} ⊆
      Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SPos := fun z ⟨hz0, hz1⟩ ↦ by
    have hz_eq : vec1 (z 0) = z := by ext i; fin_cases i; rfl
    rw [← hz_eq]; exact hbasin_Ioc ⟨hz0, hz1.le⟩
  have hSPos : φ.IsAttractingSet SPos :=
    ⟨Set.singleton_nonempty _, isClosed_singleton, fun t z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff]; exact hstat_r t,
      Set.singleton_subset_iff.mpr (vec1_mem_interior_of_Ioo (by linarith) hr_hi hopen_sub)⟩
  have hbasin_neg_symm : ∀ z : EuclideanSpace ℝ (Fin 1),
      z ∈ Dynamics.Semigroup.basinOfAttraction (fun t w ↦ φ t w) SPos →
      -z ∈ Dynamics.Semigroup.basinOfAttraction (fun t w ↦ φ t w) SNeg := fun z hz ↦ by
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty _)]
      at hz ⊢
    refine hz.congr fun t ↦ ?_
    simp only [Metric.infDist_singleton, dist_eq_norm, φ]
    rw [bistable_flow_neg_symm, show -closedLoopFlow 1 (1 / 5) M Win Wout t z - -vec1 r =
      -(closedLoopFlow 1 (1 / 5) M Win Wout t z - vec1 r) by abel, norm_neg]
  have hopen_neg_sub : {z : EuclideanSpace ℝ (Fin 1) | -1 < z 0 ∧ z 0 < 0} ⊆
      Dynamics.Semigroup.basinOfAttraction (fun t z ↦ φ t z) SNeg := fun z ⟨hz0, hz1⟩ ↦ by
    simpa using hbasin_neg_symm (-z) (hopen_sub ⟨by simp; linarith, by simp; linarith⟩)
  have hSNeg : φ.IsAttractingSet SNeg :=
    ⟨Set.singleton_nonempty _, isClosed_singleton, fun t z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff,
        show φ t (-vec1 r) = -(φ t (vec1 r)) from bistable_flow_neg_symm t (vec1 r),
        hstat_r t],
      Set.singleton_subset_iff.mpr
        (vec1_neg r ▸ vec1_mem_interior_of_Ioo (by linarith) (by linarith) hopen_neg_sub)⟩
  have h0_cl_of : ∀ (B : Set (EuclideanSpace ℝ (Fin 1))) (s : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → s δ ∈ B) → (∀ δ : ℝ, 0 < δ → dist 0 (s δ) = δ) →
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure B := fun B s hsB hdist ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 2); have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
    exact ⟨s δ, hsB δ hδ (min_le_left _ _),
      (hdist δ hδ).symm ▸ (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  have hdist_vec1 : ∀ δ : ℝ, 0 < δ → dist 0 (vec1 δ) = δ := fun δ hδ ↦ by
    rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq hδ.le, abs_of_pos hδ]
  have h0_cl_pos := h0_cl_of _ vec1 (fun δ hδ hle ↦ hbasin_Ioc ⟨hδ, hle.trans (by norm_num)⟩)
    hdist_vec1
  have h0_cl_neg := h0_cl_of _ (fun δ ↦ -vec1 δ)
    (fun δ hδ hle ↦ hbasin_neg_symm _ (hbasin_Ioc ⟨hδ, hle.trans (by norm_num)⟩))
    fun δ hδ ↦ by rw [dist_zero_left, norm_neg, ← dist_zero_left]; exact hdist_vec1 δ hδ
  have hdisj : Disjoint SPos SNeg := Set.disjoint_singleton.mpr fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp at h0; linarith
  have hrNeg_cube : -vec1 r ∈ unitCube 1 :=
    mem_unitCube.mpr fun i ↦ by simpa [abs_neg] using mem_unitCube.mp hr_cube i
  have hMF : IsMultifunctionalRC 1 (1 / 5) M Win Wout ![psiHat Wout '' SPos, psiHat Wout '' SNeg]
      ![SPos, SNeg] ![vec1 (1 / 2), -vec1 (1 / 2)] 0 := by
    rw [isMultifunctionalRC_fin_two_iff]
    simp_rw [isAttractorReconstruction_iff]
    refine ⟨hdisj,
      ⟨hSPos, Set.singleton_subset_iff.mpr hr_cube, hbasin_Ioc ⟨by norm_num, by norm_num⟩,
      Set.Nonempty.image _ (Set.singleton_nonempty _),
      by rw [Set.image_singleton]; exact Bornology.isBounded_singleton, by simp⟩,
      ⟨hSNeg, Set.singleton_subset_iff.mpr hrNeg_cube,
      hbasin_neg_symm (vec1 (1 / 2)) (hbasin_Ioc ⟨by norm_num, by norm_num⟩),
      Set.Nonempty.image _ (Set.singleton_nonempty _),
      by rw [Set.image_singleton]; exact Bornology.isBounded_singleton, by simp⟩⟩
  have hpsi_ne : psiHat Wout (vec1 r) ≠ psiHat Wout (-vec1 r) := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hlin : readoutLinear Wout = (10 : ℝ) • 1 := readoutLinear_blockReadoutMatrix _ _
    simp only [psiHat_eq_add, hlin, hW2, map_zero, LinearMap.zero_apply, add_zero,
      Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, PiLp.neg_apply,
      vec1_apply, smul_eq_mul] at h0
    linarith
  refine ⟨r, vec1 r, vec1 (1 / 2), hr_lo, hr_hi, rfl, rfl, hdisj,
    isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin 1 (1 / 5) M Win Wout
      hSPos h0_cl_pos,
    isSelfExcitedAttractor_closedLoopFlow_of_zero_mem_closure_basin 1 (1 / 5) M Win Wout
      hSNeg h0_cl_neg,
    hMF, hpsi_ne, not_hasGlobalESP_closedLoopFlow_of_disjoint_attractingSets 1 (1 / 5) M Win Wout
      hSPos (Set.singleton_subset_iff.mpr hr_cube) hSNeg hdisj⟩

end BistableWitness

/-! ### 2. Boundary Inward-Barrier Criterion and Conley Compact-Trapping Attractor Lemma -/

section ConleyTrapping

/-- If a globally continuous scalar function `y` has `y 0 ≤ B` and strictly negative derivative
whenever `y s = B` for `s ≥ 0`, then `y t ≤ B` for all `t ≥ 0` and `y t < B` for all `t > 0`. -/
theorem le_and_lt_of_hasDerivAt_neg_on_eq {y y' : ℝ → ℝ} {B : ℝ} (hy_cont : Continuous y)
    (hyd : ∀ s ≥ 0, HasDerivAt y (y' s) s) (hy0 : y 0 ≤ B)
    (hdec : ∀ s ≥ 0, y s = B → y' s < 0) :
    (∀ t ≥ 0, y t ≤ B) ∧ (∀ t > 0, y t < B) := by
  have hlt : ∀ T > 0, y T < B := by
    intro T hT
    by_contra hge
    have hBT : B ≤ y T := not_lt.mp hge
    have hex_t1 : ∃ t₁ ∈ Set.Ioo 0 T, y t₁ < B := by
      rcases lt_or_eq_of_le hy0 with hlt0 | heq0
      · have hev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), y s < B :=
          (hy_cont.continuousAt.eventually (Iio_mem_nhds hlt0)).filter_mono nhdsWithin_le_nhds
        obtain ⟨t₁, ht₁_lt, ht₁_Ioo⟩ := (hev0.and (Ioo_mem_nhdsGT hT)).exists
        exact ⟨t₁, ht₁_Ioo, ht₁_lt⟩
      · have hneg0 : y' 0 < 0 := hdec 0 le_rfl heq0
        have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
          ((hyd 0 le_rfl).hasDerivWithinAt (s := Set.Ioi 0))
        have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope y 0 s < 0 := by
          have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi 0 \ {0} := fun x hx ↦ ⟨hx, ne_of_gt hx⟩
          exact (hslope.mono_left (nhdsWithin_mono 0 hsub)).eventually (Iio_mem_nhds hneg0)
        obtain ⟨t₁, ht₁_sl, ht₁_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hT)).exists
        refine ⟨t₁, ht₁_Ioo, ?_⟩
        rw [slope_def_field, heq0, div_lt_iff₀ (sub_pos.mpr ht₁_Ioo.1), zero_mul] at ht₁_sl
        linarith
    obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := hex_t1
    let S : Set ℝ := Set.Icc t₁ T ∩ {s | B ≤ y s}
    have hS_cpt : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hy_cont)
    have hS_ne : S.Nonempty := ⟨T, ⟨ht₁_mem.2.le, le_rfl⟩, hBT⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_cpt.isClosed.csInf_mem hS_ne hS_cpt.bddBelow
    have ht₁_lt_s₀ : t₁ < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h ↦ by
      rw [← h] at hs₀_mem
      have hBt₁ : B ≤ y t₁ := hs₀_mem.2
      linarith
    have hs₀_pos : 0 < s₀ := ht₁_mem.1.trans ht₁_lt_s₀
    have heq_s₀ : y s₀ = B := by
      refine le_antisymm ?_ hs₀_mem.2
      by_contra hgt
      have hev_gt : ∀ᶠ u in 𝓝[<] s₀, B < y u :=
        (hy_cont.continuousAt.eventually (Ioi_mem_nhds (not_le.mp hgt))).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨u, hu_gt, hu_Ioo⟩ := (hev_gt.and (Ioo_mem_nhdsLT ht₁_lt_s₀)).exists
      have hu_S : u ∈ S := ⟨⟨hu_Ioo.1.le, hu_Ioo.2.le.trans hs₀_mem.1.2⟩, hu_gt.le⟩
      exact absurd (csInf_le hS_cpt.bddBelow hu_S) (by linarith [hu_Ioo.2])
    have hneg_s₀ : y' s₀ < 0 := hdec s₀ hs₀_pos.le heq_s₀
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
      ((hyd s₀ hs₀_pos.le).hasDerivWithinAt (s := Set.Iio s₀))
    have hev : ∀ᶠ u in 𝓝[<] s₀, slope y s₀ u < 0 := by
      have hsub : Set.Iio s₀ ⊆ Set.Iio s₀ \ {s₀} := fun x hx ↦ ⟨hx, ne_of_lt hx⟩
      exact (hslope.mono_left (nhdsWithin_mono s₀ hsub)).eventually (Iio_mem_nhds hneg_s₀)
    obtain ⟨u, hu_sl, hu_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT ht₁_lt_s₀)).exists
    have hu_gt : B < y u := by
      rw [slope_def_field, heq_s₀, div_lt_iff_of_neg (sub_neg.mpr hu_Ioo.2), zero_mul] at hu_sl
      linarith
    have hu_S : u ∈ S := ⟨⟨hu_Ioo.1.le, hu_Ioo.2.le.trans hs₀_mem.1.2⟩, hu_gt.le⟩
    exact absurd (csInf_le hS_cpt.bddBelow hu_S) (by linarith [hu_Ioo.2])
  refine ⟨fun t ht ↦ ?_, hlt⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact hy0
  · exact (hlt t hpos).le

/-- **Conley compact-trapping attractor theorem**: for any continuous-time flow `φ` on a metric
space `X` and nonempty compact forward-invariant set `K` satisfying `φ 1 '' K ⊆ interior K`, the
nested intersection `Λ = ⋂ n : ℕ, (φ n '' K)` is a compact attracting set contained in `K`, and
`K` lies inside `basinOfAttraction φ Λ`. -/
theorem isAttractingSet_iInter_nat_image_of_trapping {X : Type*} [MetricSpace X] (φ : Flow ℝ X)
    {K : Set X} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    (hK_fwd : ∀ t ≥ 0, ∀ x ∈ K, φ t x ∈ K) (hK_int : ∀ x ∈ K, φ 1 x ∈ interior K) :
    let Λ : Set X := ⋂ n : ℕ, (fun x ↦ φ (n : ℝ) x) '' K
    φ.IsAttractingSet Λ ∧ Λ ⊆ K ∧
      K ⊆ Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) Λ := by
  intro Λ
  let C : ℕ → Set X := fun n ↦ (fun x ↦ φ (n : ℝ) x) '' K
  have hC_cpt : ∀ n : ℕ, IsCompact (C n) := fun n ↦
    hK_cpt.image (φ.continuous continuous_const continuous_id)
  have hC_step : ∀ n : ℕ, C (n + 1) ⊆ C n := by
    rintro n _ ⟨x, hx, rfl⟩
    refine ⟨φ 1 x, hK_fwd 1 zero_le_one x hx, ?_⟩
    dsimp only; rw [← Flow.map_add, Nat.cast_add, Nat.cast_one]
  have hΛ_ne : Λ.Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    hC_step (fun n ↦ hK_ne.image _) (hC_cpt 0) (fun n ↦ (hC_cpt n).isClosed)
  have hΛ_closed : IsClosed Λ := isClosed_iInter fun n ↦ (hC_cpt n).isClosed
  have hΛ_sub_K : Λ ⊆ K := by
    intro y hy
    have hy0 : y ∈ C 0 := Set.mem_iInter.mp hy 0
    rcases hy0 with ⟨x, hx, rfl⟩; simpa using hx
  have hΛ_sub_int : Λ ⊆ interior K := by
    intro y hy
    have hy1 : y ∈ C 1 := Set.mem_iInter.mp hy 1
    rcases hy1 with ⟨x, hx, rfl⟩; simpa using hK_int x hx
  have hΛ_iff : ∀ y : X, y ∈ Λ ↔ ∀ t ≥ 0, φ (-t) y ∈ K := by
    intro y; constructor
    · intro hy t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      rcases Set.mem_iInter.mp hy n with ⟨x, hx, rfl⟩
      dsimp only; rw [← Flow.map_add, show -(t : ℝ) + (n : ℝ) = (n : ℝ) - t by ring]
      exact hK_fwd ((n : ℝ) - t) (sub_nonneg.mpr hn) x hx
    · intro hall
      refine Set.mem_iInter.mpr fun n ↦ ⟨φ (-(n : ℝ)) y, hall n (Nat.cast_nonneg n), ?_⟩
      dsimp only; rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hΛ_inv : IsInvariant φ Λ := by
    intro s y hy; rw [hΛ_iff] at hy ⊢; intro t ht
    rw [← Flow.map_add]
    rcases le_or_gt 0 (-t + s) with hge | hlt
    · exact hK_fwd (-t + s) hge y (hΛ_sub_K ((hΛ_iff y).mpr hy))
    · rw [show -t + s = -(t - s) by ring]; exact hy (t - s) (by linarith)
  have hbasin : K ⊆ Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) Λ := by
    have hunif : ∀ ε > 0, ∃ N : ℕ, C N ⊆ {z : X | Metric.infDist z Λ < ε} := by
      intro ε hε; by_contra hall
      simp only [not_exists, Set.not_subset] at hall
      let U : Set X := {z : X | Metric.infDist z Λ < ε}
      have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt Λ) continuous_const
      let D : ℕ → Set X := fun n ↦ C n ∩ Uᶜ
      have hD_step : ∀ n : ℕ, D (n + 1) ⊆ D n := fun n z hz ↦ ⟨hC_step n hz.1, hz.2⟩
      have hD_ne : ∀ n : ℕ, (D n).Nonempty := fun n ↦ by
        obtain ⟨z, hzC, hzU⟩ := hall n; exact ⟨z, hzC, hzU⟩
      have hD_cpt0 : IsCompact (D 0) := (hC_cpt 0).inter_right hU_open.isClosed_compl
      have hD_cl : ∀ n : ℕ, IsClosed (D n) := fun n ↦
        (hC_cpt n).isClosed.inter hU_open.isClosed_compl
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
        hD_step hD_ne hD_cpt0 hD_cl
      have hzΛ : z ∈ Λ := Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hz n).1
      have hzU : z ∉ U := (Set.mem_iInter.mp hz 0).2
      exact hzU (show Metric.infDist z Λ < ε by
        have := Metric.infDist_zero_of_mem hzΛ; linarith)
    intro x hx
    rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist hΛ_ne, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    refine ⟨N, fun t ht ↦ ?_⟩
    have hmemC : φ t x ∈ C N := ⟨φ (t - N) x, hK_fwd (t - N) (sub_nonneg.mpr ht) x hx, by
      dsimp only; rw [← Flow.map_add, add_sub_cancel]⟩
    have hlt := hN hmemC
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  have hint_sub : interior K ⊆ interior
      (Dynamics.Semigroup.basinOfAttraction (fun t x ↦ φ t x) Λ) := interior_mono hbasin
  exact ⟨⟨hΛ_ne, hΛ_closed, hΛ_inv, hΛ_sub_int.trans hint_sub⟩, hΛ_sub_K, hbasin⟩

end ConleyTrapping

/-! ### 3. Seven-Neuron Three-Phase Reservoir Architecture and Symmetry -/

section ThreePhaseArchitecture

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ j : Fin 7, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

/-- First coordinate of the counterclockwise three-phase projection on neurons `0, 1, 2`. -/
noncomputable def sdXA (r : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (2 * r 0 - r 1 - r 2) / 3

/-- Unfolding identity for `sdXA`. -/
lemma sdXA_def (r : EuclideanSpace ℝ (Fin 7)) : sdXA r = (2 * r 0 - r 1 - r 2) / 3 := by
  unfold sdXA; rfl

/-- Second coordinate of the counterclockwise three-phase projection on neurons `0, 1, 2`. -/
noncomputable def sdYA (r : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (r 1 - r 2) / Real.sqrt 3

/-- Unfolding identity for `sdYA`. -/
lemma sdYA_def (r : EuclideanSpace ℝ (Fin 7)) : sdYA r = (r 1 - r 2) / Real.sqrt 3 := by
  unfold sdYA; rfl

/-- First coordinate of the clockwise three-phase projection on neurons `3, 4, 5`. -/
noncomputable def sdXB (r : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (2 * r 3 - r 4 - r 5) / 3

/-- Unfolding identity for `sdXB`. -/
lemma sdXB_def (r : EuclideanSpace ℝ (Fin 7)) : sdXB r = (2 * r 3 - r 4 - r 5) / 3 := by
  unfold sdXB; rfl

/-- Second coordinate of the clockwise three-phase projection on neurons `3, 4, 5`. -/
noncomputable def sdYB (r : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (r 5 - r 4) / Real.sqrt 3

/-- Unfolding identity for `sdYB`. -/
lemma sdYB_def (r : EuclideanSpace ℝ (Fin 7)) : sdYB r = (r 5 - r 4) / Real.sqrt 3 := by
  unfold sdYB; rfl

/-- Three-phase linear lifting coordinate `k ∈ {0, 1, 2}` for a planar vector `(U, V)`. -/
noncomputable def sdLiftCCW (U V : ℝ) : Fin 3 → ℝ
  | 0 => U
  | 1 => -(1 / 2 : ℝ) * U + (Real.sqrt 3 / 2) * V
  | 2 => -(1 / 2 : ℝ) * U - (Real.sqrt 3 / 2) * V

/-- Reflected three-phase linear lifting coordinate `k ∈ {0, 1, 2}` for `(U, V)`. -/
noncomputable def sdLiftCW (U V : ℝ) (k : Fin 3) : ℝ := sdLiftCCW U (-V) k

/-- Unfolding identity for `sdLiftCW`. -/
lemma sdLiftCW_def (U V : ℝ) (k : Fin 3) : sdLiftCW U V k = sdLiftCCW U (-V) k := by
  unfold sdLiftCW; rfl

/-- Exact Bessel-type norm identity for the three-phase projection `(2 z₀ - z₁ - z₂)/3` and
`(z₁ - z₂)/√3`. -/
theorem sd_threePhase_bessel (z₀ z₁ z₂ : ℝ) :
    ((2 * z₀ - z₁ - z₂) / 3) ^ 2 + ((z₁ - z₂) / Real.sqrt 3) ^ 2 +
      (2 / 9 : ℝ) * (z₀ + z₁ + z₂) ^ 2 = (2 / 3 : ℝ) * (z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, hsq3]; ring

/-- Exact fourth-moment rotational isotropy of the three-phase frame: projecting `(u₀³, u₁³, u₂³)`
for `u = sdLiftCCW U V` yields `(3 / 4) * (U² + V²) * (U, V)`. -/
theorem sd_threePhase_cubic_isotropy (U V : ℝ) :
    (2 * sdLiftCCW U V 0 ^ 3 - sdLiftCCW U V 1 ^ 3 - sdLiftCCW U V 2 ^ 3) / 3 =
      (3 / 4 : ℝ) * (U ^ 2 + V ^ 2) * U ∧
    (sdLiftCCW U V 1 ^ 3 - sdLiftCCW U V 2 ^ 3) / Real.sqrt 3 =
      (3 / 4 : ℝ) * (U ^ 2 + V ^ 2) * V := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcub3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  constructor
  · dsimp [sdLiftCCW]; ring_nf; rw [hsq3]; ring
  · rw [div_eq_iff h3ne]; dsimp [sdLiftCCW]; ring_nf; rw [hcub3]; ring

/-- Exact first-moment reconstruction of `(U, V)` from `sdLiftCCW U V`. -/
theorem sd_threePhase_linear_reconstruct (U V : ℝ) :
    (2 * sdLiftCCW U V 0 - sdLiftCCW U V 1 - sdLiftCCW U V 2) / 3 = U ∧
    (sdLiftCCW U V 1 - sdLiftCCW U V 2) / Real.sqrt 3 = V := by
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨by dsimp [sdLiftCCW]; ring, ?_⟩
  rw [div_eq_iff h3ne]; dsimp [sdLiftCCW]; ring

/-- Each coordinate of `sdLiftCCW U V` has square at most `U² + V²`. -/
theorem sdLiftCCW_sq_le (U V : ℝ) (k : Fin 3) :
    sdLiftCCW U V k ^ 2 ≤ U ^ 2 + V ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k
  · dsimp [sdLiftCCW]; nlinarith [sq_nonneg V]
  · dsimp [sdLiftCCW]
    have hid : (-(1 / 2 : ℝ) * U + Real.sqrt 3 / 2 * V) ^ 2 +
        (Real.sqrt 3 / 2 * U + (1 / 2 : ℝ) * V) ^ 2 = U ^ 2 + V ^ 2 := by
      linear_combination ((1 / 4 : ℝ) * (U ^ 2 + V ^ 2)) * hsq3
    nlinarith [sq_nonneg (Real.sqrt 3 / 2 * U + (1 / 2 : ℝ) * V)]
  · dsimp [sdLiftCCW]
    have hid : (-(1 / 2 : ℝ) * U - Real.sqrt 3 / 2 * V) ^ 2 +
        (Real.sqrt 3 / 2 * U - (1 / 2 : ℝ) * V) ^ 2 = U ^ 2 + V ^ 2 := by
      linear_combination ((1 / 4 : ℝ) * (U ^ 2 + V ^ 2)) * hsq3
    nlinarith [sq_nonneg (Real.sqrt 3 / 2 * U - (1 / 2 : ℝ) * V)]

/-- Input matrix `sdWin : Matrix (Fin 7) (Fin 2) ℝ` with a unique nonzero entry `1 / 2` per row. -/
noncomputable def sdWin : Matrix (Fin 7) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val < 6 then (if j = 0 then 1 / 2 else 0)
    else (if j = 1 then 1 / 2 else 0)

/-- Every row of `sdWin` has a unique nonzero entry, and its magnitude is strictly below `1`. -/
theorem sdWin_row_spec (i : Fin 7) :
    ∃! j : Fin 2, sdWin i j ≠ 0 ∧ |sdWin i j| < 1 := by
  by_cases hi : i.val < 6
  · refine ⟨0, ⟨by simp [sdWin, hi], by simp [sdWin, hi]; norm_num⟩, fun j ⟨hj, _⟩ ↦ ?_⟩
    fin_cases j
    · rfl
    · simp [sdWin, hi] at hj
  · refine ⟨1, ⟨by simp [sdWin, hi], by simp [sdWin, hi]; norm_num⟩, fun j ⟨hj, _⟩ ↦ ?_⟩
    fin_cases j
    · simp [sdWin, hi] at hj
    · rfl

/-- Linear readout block `sdW1 : Matrix (Fin 2) (Fin 7) ℝ` summing `50 • (sdXA, sdYA)` and
`50 • (sdXB, sdYB)`. -/
noncomputable def sdW1 : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun d j ↦
    if d = 0 then
      match j.val with
      | 0 => 100 / 3
      | 1 => -(50 / 3)
      | 2 => -(50 / 3)
      | 3 => 100 / 3
      | 4 => -(50 / 3)
      | 5 => -(50 / 3)
      | _ => 0
    else
      match j.val with
      | 0 => 0
      | 1 => 50 / Real.sqrt 3
      | 2 => -(50 / Real.sqrt 3)
      | 3 => 0
      | 4 => -(50 / Real.sqrt 3)
      | 5 => 50 / Real.sqrt 3
      | _ => 0

/-- Quadratic readout block `sdW2 : Matrix (Fin 2) (Fin 7) ℝ` with single nonzero entry
`-(1 / (8 * sdBistableRoot ^ 2))` at `(0, 6)`. -/
noncomputable def sdW2 : Matrix (Fin 2) (Fin 7) ℝ :=
  Matrix.of fun d j ↦ if d = 0 ∧ j = 6 then -(1 / (8 * sdBistableRoot ^ 2)) else 0

/-- Full seeing-double readout matrix `sdWout = [sdW1 | sdW2]`. -/
noncomputable def sdWout : Matrix (Fin 2) (Fin 7 ⊕ Fin 7) ℝ :=
  blockReadoutMatrix sdW1 sdW2

/-- The quadratic readout block of `sdWout` is nonzero. -/
theorem readoutSquare_sdWout_ne_zero : readoutSquare sdWout ≠ 0 := by
  rw [sdWout, readoutSquare_blockReadoutMatrix]
  intro h0
  have h60 : sdW2 0 6 = 0 := by rw [h0]; rfl
  have hs : 0 < sdBistableRoot := by linarith [sdBistableRoot_spec.1]
  have hpos : 0 < 1 / (8 * sdBistableRoot ^ 2) := by positivity
  have hne : -(1 / (8 * sdBistableRoot ^ 2)) ≠ 0 := ne_of_lt (neg_neg_of_pos hpos)
  exact hne (by simpa [sdW2] using h60)

/-- Desired linear part of the pre-activation input on neuron `i : Fin 7`. -/
noncomputable def sdLinPart (r : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) : ℝ :=
  let a : ℝ := 401 / 400
  let ω : ℝ := 1 / 20
  if i = 0 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 0 +
      2 * r 6 / sdBistableRoot
  else if i = 1 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 1 +
      2 * r 6 / sdBistableRoot
  else if i = 2 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 2 +
      2 * r 6 / sdBistableRoot
  else if i = 3 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 0 -
      2 * r 6 / sdBistableRoot
  else if i = 4 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 1 -
      2 * r 6 / sdBistableRoot
  else if i = 5 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 2 -
      2 * r 6 / sdBistableRoot
  else 2 * r 6

/-- Desired pre-feedback linear dynamics matrix `sdAdes : Matrix (Fin 7) (Fin 7) ℝ` representing
`sdLinPart` in the standard basis. -/
noncomputable def sdAdes : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦ sdLinPart ((EuclideanSpace.equiv (Fin 7) ℝ).symm (Pi.single j 1)) i

/-- Reservoir adjacency matrix `sdM = sdAdes - 32 • (sdWin * sdW1)`. -/
noncomputable def sdM : Matrix (Fin 7) (Fin 7) ℝ :=
  sdAdes - (32 : ℝ) • (sdWin * sdW1)

/-- The seven-neuron seeing-double reservoir adjacency matrix `sdM` is nonzero (`sdM 6 6 = 2`). -/
theorem sdM_ne_zero : sdM ≠ 0 := by
  intro h0
  have h66 : sdM 6 6 = 0 := by rw [h0]; rfl
  have hval : sdM 6 6 = 2 := by
    simp [sdM, sdAdes, sdLinPart, sdWin, sdW1, Matrix.mul_apply]
  linarith

/-- The seven-neuron seeing-double reservoir adjacency matrix `sdM` has strictly positive spectral
radius (`2 ≤ sdM.realSpectralRadius`, hence `0 < sdM.realSpectralRadius`). -/
theorem realSpectralRadius_sdM_pos : 0 < sdM.realSpectralRadius := by
  let w : Fin 7 → ℝ := fun i ↦ if i.val < 3 then 1 else if i.val < 6 then -1 else sdBistableRoot
  have hs_pos : 0 < sdBistableRoot := by linarith [sdBistableRoot_spec.1]
  have hs_le : sdBistableRoot ≤ 1 := by linarith [sdBistableRoot_spec.2.1]
  have hw_abs : ∀ j : Fin 7, |w j| ≤ 1 := by
    intro j
    by_cases h3 : j.val < 3
    · simp [w, h3]
    · by_cases h6 : j.val < 6
      · simp [w, h3, h6]
      · simp only [w, h3, h6, ↓reduceIte]
        exact abs_le.mpr ⟨by linarith, hs_le⟩
  have hw_eig : sdM *ᵥ w = (2 : ℝ) • w := by
    have hW1 : sdW1 *ᵥ w = 0 := by
      ext d
      simp only [Matrix.mulVec, dotProduct, sum_fin7, Pi.zero_apply]
      fin_cases d
      · simp [sdW1, w]; ring
      · simp [sdW1, w]
    have hAdes : ∀ i : Fin 7, (sdAdes *ᵥ w) i = 2 * w i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, sum_fin7, sdAdes, Matrix.of_apply]
      fin_cases i <;>
        simp [sdLinPart, sdLiftCCW, sdLiftCW, sdXA, sdYA, sdXB, sdYB, w] <;>
        field_simp [hs_pos.ne'] <;> ring
    ext i
    have hmul : ((sdWin * sdW1) *ᵥ w) i = 0 := by
      rw [← Matrix.mulVec_mulVec, hW1, Matrix.mulVec_zero, Pi.zero_apply]
    simp [sdM, Matrix.sub_mulVec, Matrix.smul_mulVec, hmul, hAdes i]
  have hpow_eig : ∀ k : ℕ, (sdM ^ k) *ᵥ w = ((2 : ℝ) ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw_eig, smul_smul, pow_succ]
  have hnorm_ge : ∀ k : ℕ, (2 : ℝ) ^ k ≤ (sdM ^ k).linftyOpNorm := by
    intro k
    have h0 : ((sdM ^ k) *ᵥ w) 0 = (2 : ℝ) ^ k := by
      rw [hpow_eig k]; simp [w]
    have hle_sum : (2 : ℝ) ^ k ≤ ∑ j : Fin 7, |(sdM ^ k) 0 j| := by
      calc (2 : ℝ) ^ k = |((sdM ^ k) *ᵥ w) 0| := by
            rw [h0, abs_of_nonneg (by positivity)]
        _ = |∑ j : Fin 7, (sdM ^ k) 0 j * w j| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : Fin 7, |(sdM ^ k) 0 j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 7, |(sdM ^ k) 0 j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hw_abs j)
    rw [Matrix.linftyOpNorm_def]
    have hsup : (∑ j : Fin 7, ‖(sdM ^ k) 0 j‖₊) ≤
        Finset.univ.sup (fun i : Fin 7 ↦ ∑ j : Fin 7, ‖(sdM ^ k) i j‖₊) :=
      Finset.le_sup (f := fun i : Fin 7 ↦ ∑ j : Fin 7, ‖(sdM ^ k) i j‖₊)
        (Finset.mem_univ (0 : Fin 7))
    have hsup_real : (∑ j : Fin 7, |(sdM ^ k) 0 j|) ≤
        ↑(Finset.univ.sup (fun i : Fin 7 ↦ ∑ j : Fin 7, ‖(sdM ^ k) i j‖₊)) := by
      exact_mod_cast hsup
    exact hle_sum.trans hsup_real
  have h2_le : (2 : ℝ) ≤ sdM.realSpectralRadius := by
    have hlim := Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius sdM
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hrpow : (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      simp [hk_pos.ne']
    rw [hrpow]
    exact Real.rpow_le_rpow (by positivity) (hnorm_ge k) (by positivity)
  linarith

/-- Linear evaluation of `sdW1` in terms of `sdXA, sdYA, sdXB, sdYB`. -/
theorem sdW1_toEuclideanLin_eq (r : EuclideanSpace ℝ (Fin 7)) :
    sdW1.toEuclideanLin r = vec2 (50 * (sdXA r + sdXB r)) (50 * (sdYA r + sdYB r)) := by
  ext d
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin7]
  fin_cases d <;> simp [sdW1, sdXA, sdXB, sdYA, sdYB] <;> ring

/-- Explicit readout formula for `psiHat sdWout r`. -/
theorem psiHat_sdWout_eq (r : EuclideanSpace ℝ (Fin 7)) :
    psiHat sdWout r =
      vec2 (50 * (sdXA r + sdXB r) - r 6 ^ 2 / (8 * sdBistableRoot ^ 2))
        (50 * (sdYA r + sdYB r)) := by
  have hlin : readoutLinear sdWout = sdW1 := readoutLinear_blockReadoutMatrix _ _
  have hsq : readoutSquare sdWout = sdW2 := readoutSquare_blockReadoutMatrix _ _
  have hsq_eval : sdW2.toEuclideanLin (sqVec r) =
      vec2 (-(r 6 ^ 2 / (8 * sdBistableRoot ^ 2))) 0 := by
    ext d
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin7, sqVec_apply]
    fin_cases d
    · simp [sdW2]; ring
    · simp [sdW2]
  rw [psiHat_eq_add, hlin, hsq, sdW1_toEuclideanLin_eq, hsq_eval]
  ext d; fin_cases d
  · simp; ring
  · simp

/-- Explicit Fréchet derivative evaluation `fderiv ℝ (psiHat sdWout) r v`. -/
theorem fderiv_psiHat_sdWout_apply (r v : EuclideanSpace ℝ (Fin 7)) :
    fderiv ℝ (psiHat sdWout) r v =
      vec2 (50 * (sdXA v + sdXB v) - r 6 * v 6 / (4 * sdBistableRoot ^ 2))
        (50 * (sdYA v + sdYB v)) := by
  let L1 : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (sdW1.toEuclideanLin).toContinuousLinearMap
  let p6 : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ := EuclideanSpace.proj (6 : Fin 7)
  let L2 : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((-r 6 / (4 * sdBistableRoot ^ 2)) • p6).smulRight (vec2 1 0)
  have hfun : psiHat sdWout = fun x : EuclideanSpace ℝ (Fin 7) ↦
      L1 x + (-(x 6 ^ 2 / (8 * sdBistableRoot ^ 2))) • vec2 1 0 := by
    ext x d
    rw [psiHat_sdWout_eq]
    have hL1 : L1 x = sdW1.toEuclideanLin x := rfl
    rw [PiLp.add_apply, hL1, sdW1_toEuclideanLin_eq]
    fin_cases d
    · simp; ring
    · simp
  have hd_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 7) ↦
      -(x 6 ^ 2 / (8 * sdBistableRoot ^ 2))) ((-r 6 / (4 * sdBistableRoot ^ 2)) • p6) r := by
    have hp := ((hasDerivAt_pow 2 (r 6)).comp_hasFDerivAt r
      (p6.hasFDerivAt (x := r))).const_mul (-1 / (8 * sdBistableRoot ^ 2))
    convert hp using 1
    · ext x; simp [p6]; ring
    · ext h; simp [p6]; ring
  have hd : HasFDerivAt (psiHat sdWout) (L1 + L2) r := by
    rw [hfun]; exact L1.hasFDerivAt.add (hd_sq.smul_const (vec2 1 0))
  rw [hd.fderiv]
  change L1 v + L2 v = _
  have hL1 : L1 v = sdW1.toEuclideanLin v := rfl
  rw [hL1, sdW1_toEuclideanLin_eq]
  ext d; fin_cases d
  · simp [L2, p6]; ring
  · simp [L2]

/-- Pre-activation affine-quadratic input on neuron `i : Fin 7` in closed loop. -/
noncomputable def sdPreTanh (r : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) : ℝ :=
  let a : ℝ := 401 / 400
  let ω : ℝ := 1 / 20
  let bA : ℝ := 2 * (r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
  let bB : ℝ := 2 * (-r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
  if i = 0 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 0 + bA
  else if i = 1 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 1 + bA
  else if i = 2 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 2 + bA
  else if i = 3 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 0 + bB
  else if i = 4 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 1 + bB
  else if i = 5 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 2 + bB
  else 2 * r 6

/-- Unfolding identity for `sdPreTanh`. -/
lemma sdPreTanh_def (r : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    sdPreTanh r i =
      let a : ℝ := 401 / 400
      let ω : ℝ := 1 / 20
      let bA : ℝ := 2 * (r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
      let bB : ℝ := 2 * (-r 6 / sdBistableRoot - r 6 ^ 2 / sdBistableRoot ^ 2)
      if i = 0 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 0 + bA
      else if i = 1 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 1 + bA
      else if i = 2 then sdLiftCCW (a * sdXA r - ω * sdYA r) (ω * sdXA r + a * sdYA r) 2 + bA
      else if i = 3 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 0 + bB
      else if i = 4 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 1 + bB
      else if i = 5 then sdLiftCW (a * sdXB r + ω * sdYB r) (-ω * sdXB r + a * sdYB r) 2 + bB
      else 2 * r 6 := by
  unfold sdPreTanh; rfl

/-- Exact closed-loop vector field coordinate formula for `(rcDecayRate, 32, sdM, sdWin, sdWout)`.
-/
theorem closedLoopField_sd_apply (r : EuclideanSpace ℝ (Fin 7)) (i : Fin 7) :
    closedLoopField rcDecayRate 32 sdM sdWin sdWout r i =
      5 * (-r i + Real.tanh (sdPreTanh r i)) := by
  rw [closedLoopField_apply, rcDecayRate_def]
  congr 3
  have hlin : readoutLinear sdWout = sdW1 := readoutLinear_blockReadoutMatrix _ _
  have hsq : readoutSquare sdWout = sdW2 := readoutSquare_blockReadoutMatrix _ _
  have hcancel : (sdM.toEuclideanLin r) i + 32 * (sdWin.toEuclideanLin (psiHat sdWout r)) i =
      (sdAdes.toEuclideanLin r) i +
        32 * (sdWin.toEuclideanLin (sdW2.toEuclideanLin (sqVec r))) i := by
    rw [psiHat_eq_add, hlin, hsq, map_add]
    have hmul : (sdWin.toEuclideanLin (sdW1.toEuclideanLin r)) i =
        ((sdWin * sdW1).toEuclideanLin r) i := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hM : (sdM.toEuclideanLin r) i =
        (sdAdes.toEuclideanLin r) i - 32 * ((sdWin * sdW1).toEuclideanLin r) i := by
      simp [sdM, Matrix.toLpLin_apply]
    rw [PiLp.add_apply, hM, hmul]; ring
  rw [hcancel]
  have hsq_vec : sdW2.toEuclideanLin (sqVec r) =
      vec2 (-(r 6 ^ 2 / (8 * sdBistableRoot ^ 2))) 0 := by
    ext d; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin7, sqVec_apply]
    fin_cases d
    · simp [sdW2]; ring
    · simp [sdW2]
  rw [hsq_vec]
  have hWin_q : (sdWin.toEuclideanLin (vec2 (-(r 6 ^ 2 / (8 * sdBistableRoot ^ 2))) 0)) i =
      if i.val < 6 then -(r 6 ^ 2 / (16 * sdBistableRoot ^ 2)) else 0 := by
    by_cases hi : i.val < 6
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sdWin, hi]; ring
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sdWin, hi]
  rw [hWin_q]
  have hAdes : (sdAdes.toEuclideanLin r) i = sdLinPart r i := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sum_fin7, sdAdes, Matrix.of_apply]
    fin_cases i <;> simp [sdLinPart, sdLiftCW, sdLiftCCW, sdXA, sdYA, sdXB, sdYB] <;> ring
  rw [hAdes]
  fin_cases i <;> simp [sdLinPart, sdPreTanh] <;> ring

/-- Block-swap and switch-flip involution `τ(r₀..r₂, r₃..r₅, r₆) = (r₃..r₅, r₀..r₂, -r₆)`. -/
noncomputable def sdTau (r : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  (EuclideanSpace.equiv (Fin 7) ℝ).symm fun i ↦
    match i.val with
    | 0 => r 3
    | 1 => r 4
    | 2 => r 5
    | 3 => r 0
    | 4 => r 1
    | 5 => r 2
    | _ => -r 6

/-- Switch-neuron evaluation `sdTau r 6 = -r 6`. -/
@[simp] theorem sdTau_six (r : EuclideanSpace ℝ (Fin 7)) : sdTau r 6 = -r 6 := by
  simp [sdTau]

/-- Planar vertical reflection `(x, y) ↦ (x, -y)`. -/
noncomputable def sdReflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (p 0) (-p 1)

/-- Unfolding identity for `sdReflectY`. -/
lemma sdReflectY_def (p : EuclideanSpace ℝ (Fin 2)) : sdReflectY p = vec2 (p 0) (-p 1) := by
  unfold sdReflectY; rfl

/-- Involution identity `sdTau (sdTau r) = r`. -/
@[simp] theorem sdTau_sdTau (r : EuclideanSpace ℝ (Fin 7)) : sdTau (sdTau r) = r := by
  ext i; fin_cases i <;> simp [sdTau]

/-- `sdTau` is a global Euclidean isometry. -/
theorem isometry_sdTau : Isometry sdTau := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    sum_fin7, sum_fin7]
  simp only [sdTau, PiLp.continuousLinearEquiv_symm_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl, Real.dist_eq, sq_abs]
  ring

/-- `sdTau` as a topological homeomorphism of `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def sdTauHomeomorph : EuclideanSpace ℝ (Fin 7) ≃ₜ EuclideanSpace ℝ (Fin 7) where
  toFun := sdTau
  invFun := sdTau
  left_inv := sdTau_sdTau
  right_inv := sdTau_sdTau
  continuous_toFun := isometry_sdTau.continuous
  continuous_invFun := isometry_sdTau.continuous

/-- Coercion of `sdTauHomeomorph` to a function is `sdTau`. -/
@[simp] theorem coe_sdTauHomeomorph :
    (sdTauHomeomorph : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)) = sdTau := by
  rfl

/-- `sdTau` preserves `unitCube 7`. -/
theorem sdTau_mem_unitCube_iff {r : EuclideanSpace ℝ (Fin 7)} :
    sdTau r ∈ unitCube 7 ↔ r ∈ unitCube 7 := by
  rw [mem_unitCube, mem_unitCube]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (match i.val with
      | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | _ => 6)
    fin_cases i <;> simpa [sdTau] using hi
  · fin_cases i <;> simpa [sdTau] using h _

/-- Effect of `sdTau` on the three-phase projections `(sdXA, sdYA, sdXB, sdYB)`. -/
theorem sdProj_sdTau (r : EuclideanSpace ℝ (Fin 7)) :
    sdXA (sdTau r) = sdXB r ∧ sdYA (sdTau r) = -sdYB r ∧
    sdXB (sdTau r) = sdXA r ∧ sdYB (sdTau r) = -sdYA r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sdXA, sdYA, sdXB, sdYB, sdTau] <;> ring

/-- `psiHat sdWout` intertwines `sdTau` with planar reflection `sdReflectY`. -/
theorem psiHat_sdWout_sdTau (r : EuclideanSpace ℝ (Fin 7)) :
    psiHat sdWout (sdTau r) = sdReflectY (psiHat sdWout r) := by
  obtain ⟨h1, h2, h3, h4⟩ := sdProj_sdTau r
  have h6 : sdTau r 6 = -r 6 := rfl
  rw [psiHat_sdWout_eq, psiHat_sdWout_eq, h1, h2, h3, h4, h6]
  ext d; fin_cases d <;> simp [sdReflectY] <;> ring

/-- `fderiv ℝ (psiHat sdWout)` intertwines `sdTau` with `sdReflectY`. -/
theorem fderiv_psiHat_sdWout_sdTau (r v : EuclideanSpace ℝ (Fin 7)) :
    fderiv ℝ (psiHat sdWout) (sdTau r) (sdTau v) =
      sdReflectY (fderiv ℝ (psiHat sdWout) r v) := by
  obtain ⟨hv1, hv2, hv3, hv4⟩ := sdProj_sdTau v
  have hr6 : sdTau r 6 = -r 6 := rfl
  have hv6 : sdTau v 6 = -v 6 := rfl
  rw [fderiv_psiHat_sdWout_apply, fderiv_psiHat_sdWout_apply, hv1, hv2, hv3, hv4, hr6, hv6]
  ext d; fin_cases d <;> simp [sdReflectY] <;> ring

/-- Equivariance of `sdPreTanh` under `sdTau`. -/
private lemma sdPreTanh_sdTau (r : EuclideanSpace ℝ (Fin 7)) :
    sdPreTanh (sdTau r) 0 = sdPreTanh r 3 ∧ sdPreTanh (sdTau r) 1 = sdPreTanh r 4 ∧
    sdPreTanh (sdTau r) 2 = sdPreTanh r 5 ∧ sdPreTanh (sdTau r) 3 = sdPreTanh r 0 ∧
    sdPreTanh (sdTau r) 4 = sdPreTanh r 1 ∧ sdPreTanh (sdTau r) 5 = sdPreTanh r 2 ∧
    sdPreTanh (sdTau r) 6 = -sdPreTanh r 6 := by
  obtain ⟨h1, h2, h3, h4⟩ := sdProj_sdTau r
  have h6 : sdTau r 6 = -r 6 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sdPreTanh, h1, h2, h3, h4, h6, sdLiftCW, sdLiftCCW, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] <;> ring

/-- Equivariance of `closedLoopField` under the involution `sdTau`. -/
theorem closedLoopField_sd_sdTau (r : EuclideanSpace ℝ (Fin 7)) :
    closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) =
      sdTau (closedLoopField rcDecayRate 32 sdM sdWin sdWout r) := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩ := sdPreTanh_sdTau r
  ext i
  fin_cases i
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 0 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 3
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp0]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 1 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 4
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp1]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 2 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 5
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp2]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 3 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 0
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp3]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 4 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 1
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp4]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 5 =
      closedLoopField rcDecayRate 32 sdM sdWin sdWout r 2
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp5]; rfl
  · change closedLoopField rcDecayRate 32 sdM sdWin sdWout (sdTau r) 6 =
      -(closedLoopField rcDecayRate 32 sdM sdWin sdWout r 6)
    rw [closedLoopField_sd_apply, closedLoopField_sd_apply, hp6, Real.tanh_neg]
    have h6 : sdTau r 6 = -r 6 := rfl
    rw [h6]; ring

/-- Global equivariance of `closedLoopFlow` under `sdTau` for all states `r₀` and times `t : ℝ`. -/
theorem closedLoopFlow_sd_sdTau (r₀ : EuclideanSpace ℝ (Fin 7)) (t : ℝ) :
    closedLoopFlow rcDecayRate 32 sdM sdWin sdWout t (sdTau r₀) =
      sdTau (closedLoopFlow rcDecayRate 32 sdM sdWin sdWout t r₀) := by
  let φ := closedLoopFlow rcDecayRate 32 sdM sdWin sdWout
  let L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
    (EuclideanSpace.equiv (Fin 7) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        match i.val with
        | 0 => EuclideanSpace.proj 3
        | 1 => EuclideanSpace.proj 4
        | 2 => EuclideanSpace.proj 5
        | 3 => EuclideanSpace.proj 0
        | 4 => EuclideanSpace.proj 1
        | 5 => EuclideanSpace.proj 2
        | _ => -EuclideanSpace.proj 6)
  have hL_eq : ∀ x, L x = sdTau x := fun x ↦ by ext i; fin_cases i <;> rfl
  let δ : ℝ → EuclideanSpace ℝ (Fin 7) := fun s ↦ L (φ s r₀)
  have hderiv : ∀ s : ℝ,
      HasDerivAt δ (closedLoopField rcDecayRate 32 sdM sdWin sdWout (δ s)) s := by
    intro s
    have hd := L.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_closedLoopFlow rcDecayRate 32 sdM sdWin sdWout r₀ s)
    have hfield : closedLoopField rcDecayRate 32 sdM sdWin sdWout (δ s) =
        L (closedLoopField rcDecayRate 32 sdM sdWin sdWout (φ s r₀)) := by
      dsimp [δ]; rw [hL_eq, hL_eq, closedLoopField_sd_sdTau]
    rw [hfield]; exact hd
  have heq := eq_closedLoopFlow_of_hasDerivAt rcDecayRate 32 sdM sdWin sdWout hderiv t
  have hδ0 : δ 0 = sdTau r₀ := by dsimp [δ, φ]; rw [closedLoopFlow_zero, hL_eq]
  rw [hδ0] at heq
  dsimp [δ, φ] at heq; rw [hL_eq] at heq; exact heq.symm

end ThreePhaseArchitecture

end Papers.arxiv_2305_05799
