module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.MomentsAndBounds
import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra Equation, Spherical Constraint & Laplace Identity (`arXiv:2305.18155v2`)

Formalization of Section 2 and Appendix Part 3 of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Diagonal reduction of `twoTimeCorr` to `singleTimeCorr` (`eqs. (7), (11)`).
2. Global existence, uniqueness, and bounds $A(t) \le g(t) \le e^{2Tt}$ for `IsVolterraSol`
   (`eq. (8)`).
3. Equivalence between the momentum-space spherical constraint and `IsVolterraSol` (`eq. (10)`).
4. Algebraic Laplace identity $\bar{g}(p) = \bar{A}(p)/(1 - 2T\bar{f}(p))$ (`eq. (A.1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology Convolution

section VolterraAndLaplace

/-- Diagonal reduction of the two-time correlator $\widehat{C}(t, t; \vec{q}) =
\widehat{C}(t, \vec{q})$ for $g(t) \ge 0$ (eqs. (7), (11)). -/
theorem twoTimeCorr_diag {d : ℕ} (v : Fin d → ℝ) (T : ℝ) (g : ℝ → ℝ)
    (initC : (Fin d → ℝ) → ℝ) {t : ℝ} (ht : 0 ≤ g t) (q : Fin d → ℝ) :
    twoTimeCorr v T g initC t t q = (singleTimeCorr T g initC t q : ℂ) := by
  rw [twoTimeCorr_def, singleTimeCorr_def, show -dispOmega v q * (t : ℂ) -
      dispOmega v (-q) * (t : ℂ) = -(dispOmega v q + dispOmega v (-q)) * (t : ℂ) by ring,
    dispOmega_add_neg, show -(2 * (dispOmegaSymm q : ℂ)) * (t : ℂ) =
      ((-2 * dispOmegaSymm q * t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.sqrt_mul_self ht]
  push_cast; ring

private lemma integral_mul_exp_mul (a s : ℝ) :
    ∫ τ in (0 : ℝ)..s, a * Real.exp (a * τ) = Real.exp (a * s) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => Real.exp (a * τ))
    (fun τ _ => ((Real.hasDerivAt_exp (a * τ)).comp τ ((hasDerivAt_id τ).const_mul a)).congr_deriv
      (by simp; ring)) (Continuous.intervalIntegrable (by fun_prop) 0 s), mul_zero, Real.exp_zero]

private lemma exp_neg_mul_volterra_diff_le {d T L t M : ℝ} {δ : ℝ → ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hL : 0 < L) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hδ_int : IntervalIntegrable (fun τ => auxF d (t - τ) * δ τ) volume 0 t)
    (hδ_bd : ∀ τ ∈ Set.Icc 0 t, |δ τ| ≤ M * Real.exp (L * τ)) :
    Real.exp (-L * t) * (2 * T * |∫ τ in (0 : ℝ)..t, auxF d (t - τ) * δ τ|) ≤
      (2 * T / L) * M := by
  have hexp : ∫ τ in (0 : ℝ)..t, Real.exp (L * τ) ≤ Real.exp (L * t) / L :=
    (le_div_iff₀ hL).mpr (by rw [mul_comm, ← intervalIntegral.integral_const_mul,
      integral_mul_exp_mul]; linarith)
  have hbd : |∫ τ in (0 : ℝ)..t, auxF d (t - τ) * δ τ| ≤ M * (Real.exp (L * t) / L) :=
    (intervalIntegral.abs_integral_le_integral_abs ht).trans <|
      (intervalIntegral.integral_mono_on ht hδ_int.abs
        ((by fun_prop : Continuous fun τ : ℝ => M * Real.exp (L * τ)).intervalIntegrable 0 t)
        fun τ hτ => by
          rw [abs_mul, abs_of_nonneg (auxF_pos d _).le]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (auxF_le_one hd (by linarith [hτ.2]))).trans (hδ_bd τ hτ)).trans
        (by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left hexp hM)
  calc Real.exp (-L * t) * (2 * T * |∫ τ in (0 : ℝ)..t, auxF d (t - τ) * δ τ|)
    _ ≤ Real.exp (-L * t) * (2 * T * (M * (Real.exp (L * t) / L))) := by gcongr
    _ = (2 * T / L) * M * (Real.exp (-L * t) * Real.exp (L * t)) := by ring
    _ = (2 * T / L) * M := by rw [← Real.exp_add]; simp

private lemma volterra_unique_Icc {d α T M : ℝ} {g₁ g₂ : ℝ → ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hc₁ : ContinuousOn g₁ (Set.Icc 0 M)) (hc₂ : ContinuousOn g₂ (Set.Icc 0 M))
    (hs₁ : ∀ t ∈ Set.Icc 0 M,
      g₁ t = auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g₁ τ)
    (hs₂ : ∀ t ∈ Set.Icc 0 M,
      g₂ t = auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g₂ τ) :
    Set.EqOn g₁ g₂ (Set.Icc 0 M) := by
  let L : ℝ := 4 * T + 1; have hL : 0 < L := by linarith
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hM⟩
    ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-L * τ)).continuousOn.mul
      (hc₁.sub hc₂).abs : ContinuousOn (fun τ => Real.exp (-L * τ) * |g₁ τ - g₂ τ|) _)
  have hi {g} (hc : ContinuousOn g (Set.Icc 0 M)) :
      IntervalIntegrable (fun τ => auxF d (s - τ) * g τ) volume 0 s :=
    (((continuous_auxF d).comp (continuous_const.sub continuous_id)).continuousOn.mul
      (hc.mono (Set.Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
  let m : ℝ := Real.exp (-L * s) * |g₁ s - g₂ s|
  have hm_le : m ≤ (2 * T / L) * m := by
    conv_lhs =>
      dsimp only [m]; rw [hs₁ s hs, hs₂ s hs, add_sub_add_left_eq_sub, ← mul_sub,
        ← intervalIntegral.integral_sub (hi hc₁) (hi hc₂),
        intervalIntegral.integral_congr (fun _ _ => (mul_sub _ _ _).symm),
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * T)]
    refine exp_neg_mul_volterra_diff_le hd hT hL hs.1 (by positivity)
      (((hi hc₁).sub (hi hc₂)).congr fun _ _ => by ring) fun τ hτ =>
      (mul_le_mul_of_nonneg_right (hsmax (Set.Icc_subset_Icc_right hs.2 hτ))
        (Real.exp_pos _).le).trans_eq' (by dsimp; rw [mul_right_comm, ← Real.exp_add]; simp)
  have hm0 : m = 0 := by
    have : 2 * T / L ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by dsimp [L]; linarith)
    nlinarith [show 0 ≤ m by positivity]
  exact fun t ht => sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp (le_antisymm
    ((hsmax ht).trans_eq hm0) (by positivity))).resolve_left (Real.exp_pos _).ne'))

/-- Uniqueness of solutions to the Volterra equation (eq. (8)) on $[0, \infty)$ for $d \ge 0$
and $T \ge 0$. -/
theorem volterraSol_eqOn {d α T : ℝ} {g₁ g₂ : ℝ → ℝ} (hd : 0 ≤ d) (hT : 0 ≤ T)
    (h₁ : IsVolterraSol d α T g₁) (h₂ : IsVolterraSol d α T g₂) : Set.EqOn g₁ g₂ (Set.Ici 0) := by
  rw [isVolterraSol_def] at h₁ h₂
  exact fun t ht => volterra_unique_Icc hd hT ht (h₁.1.mono Set.Icc_subset_Ici_self)
    (h₂.1.mono Set.Icc_subset_Ici_self) (fun s hs => h₁.2 s hs.1) (fun s hs => h₂.2 s hs.1)
    ⟨ht, le_rfl⟩

private lemma exists_volterra_on_Icc {d α T M : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0)
    (hT : 0 ≤ T) (hM : 0 ≤ M) : ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 M) ∧
      (∀ t ∈ Set.Icc 0 M,
        g t = auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g τ) ∧
      (∀ t ∈ Set.Icc 0 M, auxA d α t ≤ g t ∧ g t ≤ Real.exp (2 * T * t)) := by
  let L : ℝ := 4 * T + 1; have hL : 0 < L := by linarith
  let X := BoundedContinuousFunction (Set.Icc 0 M) ℝ
  let uExt : X → ℝ → ℝ := fun u τ => Real.exp (L * τ) * u (Set.projIcc 0 M hM τ)
  have huExt (u : X) : Continuous (uExt u) := (by fun_prop : Continuous fun τ : ℝ =>
    Real.exp (L * τ)).mul (u.continuous.comp continuous_projIcc)
  let Φ : X → X := fun u => BoundedContinuousFunction.mkOfCompact
    ⟨fun t => Real.exp (-L * t.1) * (auxA d α t.1 +
        2 * T * posConvolution (auxF d) (uExt u) (ContinuousLinearMap.mul ℝ ℝ) volume t.1),
      ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-L * τ)).continuousOn.mul
        ((continuous_auxA d hα1).continuousOn.add (continuousOn_const.mul
          (continuousOn_posConvolution_Icc (continuous_auxF d).continuousOn
            (huExt u).continuousOn (T := M))))).comp_continuous continuous_subtype_val
        fun t => t.2⟩
  have hΦ (u : X) (t) : Φ u t = Real.exp (-L * t.1) * (auxA d α t.1 +
      2 * T * ∫ τ in (0 : ℝ)..t.1, auxF d (t.1 - τ) * uExt u τ) := by
    dsimp only [Φ]; rw [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ t.2.1]
  have hcontract : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v =>
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_⟩
    have hi (w : X) : IntervalIntegrable (fun τ => auxF d (t.1 - τ) * uExt w τ) volume 0 t.1 :=
      (((continuous_auxF d).comp (continuous_const.sub continuous_id)).mul
        (huExt w)).intervalIntegrable 0 t.1
    rw [Real.dist_eq, hΦ, hΦ, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub,
      ← intervalIntegral.integral_sub (hi u) (hi v),
      intervalIntegral.integral_congr (fun _ _ => (mul_sub _ _ _).symm),
      abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * T)]
    refine (exp_neg_mul_volterra_diff_le (by linarith) hT hL t.2.1 dist_nonneg
      (((hi u).sub (hi v)).congr fun _ _ => by ring) fun τ _ => ?_).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr (by dsimp [L]; norm_num; linarith))
        dist_nonneg)
    dsimp only [uExt]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist _)
      (Real.exp_pos _).le
  let S : Set X := {u : X | ∀ t : Set.Icc 0 M, Real.exp (-L * t.1) * auxA d α t.1 ≤ u t ∧
    u t ≤ Real.exp (-L * t.1) * Real.exp (2 * T * t.1)}
  have hS_closed : IsClosed S := by
    dsimp only [S]; rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => (isClosed_le continuous_const ((continuous_apply t).comp
      BoundedContinuousFunction.continuous_coe)).inter (isClosed_le ((continuous_apply t).comp
      BoundedContinuousFunction.continuous_coe) continuous_const)
  have hmem : ∀ u ∈ S, ∀ τ ∈ Set.Icc 0 M,
      auxA d α τ ≤ uExt u τ ∧ uExt u τ ≤ Real.exp (2 * T * τ) := fun u hu τ hτ => by
    have hbd := hu ⟨τ, hτ⟩; dsimp only [uExt]; rw [Set.projIcc_of_mem hM hτ]
    exact ⟨(mul_le_mul_of_nonneg_left hbd.1 (Real.exp_pos _).le).trans_eq'
        (by rw [← mul_assoc, ← Real.exp_add]; simp),
      (mul_le_mul_of_nonneg_left hbd.2 (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; simp)⟩
  let u₀ : X := BoundedContinuousFunction.mkOfCompact ⟨fun t => Real.exp (-L * t.1) * auxA d α t.1,
    ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-L * τ)).mul
      (continuous_auxA d hα1)).comp continuous_subtype_val⟩
  have hS_inv : ∀ u ∈ S, Φ u ∈ S := fun u hu t => by
    rw [hΦ u t]
    have hu_nn : ∀ τ ∈ Set.Icc 0 t.1, 0 ≤ uExt u τ := fun τ hτ =>
      (auxA_pos d hα1 hα0 τ).le.trans (hmem u hu τ ⟨hτ.1, hτ.2.trans t.2.2⟩).1
    have hmono : 2 * T * ∫ τ in (0 : ℝ)..t.1, auxF d (t.1 - τ) * uExt u τ ≤
        Real.exp (2 * T * t.1) - 1 := by
      rw [← integral_mul_exp_mul (2 * T) t.1, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t.2.1
        (((continuous_auxF d).comp (continuous_const.sub continuous_id) |>.mul
          (huExt u)).intervalIntegrable 0 t.1) (Continuous.intervalIntegrable (by fun_prop) 0 t.1)
        fun τ hτ => (mul_le_of_le_one_left (hu_nn τ hτ) (auxF_le_one (by linarith)
          (by linarith [hτ.2]))).trans (hmem u hu τ ⟨hτ.1, hτ.2.trans t.2.2⟩).2) (by positivity)
    exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg t.2.1 fun τ hτ =>
        mul_nonneg (auxF_pos d _).le (hu_nn τ hτ)))) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left (by linarith [auxA_le_one hd hα1 hα0 t.2.1]) (Real.exp_pos _).le⟩
  have huStar : ContractingWith.fixedPoint Φ hcontract ∈ S := hS_closed.mem_of_tendsto
    (ContractingWith.tendsto_iterate_fixedPoint hcontract u₀) (Eventually.of_forall (Nat.rec
      (fun t => ⟨le_rfl, mul_le_mul_of_nonneg_left ((auxA_le_one hd hα1 hα0 t.2.1).trans
        (Real.one_le_exp (mul_nonneg (by positivity) t.2.1))) (Real.exp_pos _).le⟩)
      fun _ ih => by rw [Function.iterate_succ_apply']; exact hS_inv _ ih))
  refine ⟨uExt _, (huExt _).continuousOn, fun t ht => ?_, hmem _ huStar⟩
  have hfix := congr_arg (fun w : X => Real.exp (L * t) * w ⟨t, ht⟩)
    (ContractingWith.fixedPoint_isFixedPt hcontract)
  rw [hΦ] at hfix; dsimp only [uExt] at hfix ⊢
  rw [← mul_assoc, ← Real.exp_add, show L * t + -L * t = 0 by ring, Real.exp_zero, one_mul]
    at hfix; rw [Set.projIcc_of_mem hM ht]; exact hfix.symm

/-- Global existence and uniqueness of a solution $g$ (normalized by $g(t) = 0$ for $t < 0$)
to the Volterra integral equation (eq. (8)) for $d \ge 1$, $-1 < \alpha < 0$, and $T \ge 0$. -/
theorem existsUnique_volterraSol {d α T : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0)
    (hT : 0 ≤ T) : ∃! g : ℝ → ℝ, (∀ t : ℝ, t < 0 → g t = 0) ∧ IsVolterraSol d α T g := by
  let ex (N : ℕ) := exists_volterra_on_Icc (d := d) (α := α) (T := T) (M := N)
    hd hα1 hα0 hT (Nat.cast_nonneg N)
  let gN (N : ℕ) := Classical.choose (ex N)
  have hgN (N : ℕ) := Classical.choose_spec (ex N)
  have hagree (N M : ℕ) : ∀ t ∈ Set.Icc 0 (min (N : ℝ) M), gN N t = gN M t :=
    volterra_unique_Icc (by linarith) hT (le_min (Nat.cast_nonneg N) (Nat.cast_nonneg M))
      ((hgN N).1.mono (Set.Icc_subset_Icc_right (min_le_left _ _)))
      ((hgN M).1.mono (Set.Icc_subset_Icc_right (min_le_right _ _)))
      (fun s hs => (hgN N).2.1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      (fun s hs => (hgN M).2.1 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
  let g : ℝ → ℝ := fun t => if 0 ≤ t then gN (Nat.floor t + 1) t else 0
  have hg_eq (N : ℕ) : ∀ t ∈ Set.Icc 0 (N : ℝ), g t = gN N t := fun t ht => by
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd ht.1 h]
    exact hagree _ N t ⟨ht.1, le_min (by push_cast; exact (Nat.lt_floor_add_one t).le) ht.2⟩
  have hg_vol : IsVolterraSol d α T g := (isVolterraSol_def d α T g).mpr ⟨fun t ht => by
    have ht1 : t < ((Nat.floor t + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one t]
    have hIcc : Set.Icc 0 ((Nat.floor t + 2 : ℕ) : ℝ) ∈ 𝓝[Set.Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio _, isOpen_Iio, ht1, fun _ hx => ⟨hx.2, hx.1.le⟩⟩
    exact ((hgN (Nat.floor t + 2)).1 t ⟨ht, ht1.le⟩).mono_of_mem_nhdsWithin hIcc
      |>.congr_of_eventuallyEq (Eventually.mono (Filter.mem_of_superset hIcc fun _ hx =>
        hg_eq _ _ hx) fun _ h => h) (hg_eq _ t ⟨ht, ht1.le⟩), fun t ht => by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    rw [hg_eq N t ⟨ht, hN⟩, show gN N t = _ from (hgN N).2.1 t ⟨ht, hN⟩]; congr 2
    exact intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le ht] at hτ; congr 1; exact (hg_eq N τ ⟨hτ.1, hτ.2.trans hN⟩).symm⟩
  refine ⟨g, ⟨fun t ht => ite_eq_right_iff.mpr fun h => absurd ht (not_lt.mpr h), hg_vol⟩,
    fun g' ⟨hg'0, hg'vol⟩ => funext fun t => if ht : 0 ≤ t then
      volterraSol_eqOn (by linarith) hT hg'vol hg_vol ht else ?_⟩
  dsimp only [g]; rw [hg'0 t (not_le.mp ht), ite_eq_right_iff.mpr fun h => absurd h ht]

/-- Pointwise lower and exponential upper bounds $A(t) \le g(t) \le e^{2Tt}$ for any
Volterra solution $g$ on $t \ge 0$. -/
theorem volterraSol_bounds {d α T : ℝ} {g : ℝ → ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0)
    (hT : 0 ≤ T) (hg : IsVolterraSol d α T g) {t : ℝ} (ht : 0 ≤ t) :
    auxA d α t ≤ g t ∧ g t ≤ Real.exp (2 * T * t) := by
  rw [isVolterraSol_def] at hg
  obtain ⟨g₀, hg₀_cont, hg₀_eq, hg₀_bd⟩ := exists_volterra_on_Icc hd hα1 hα0 hT ht
  rw [volterra_unique_Icc (by linarith) hT ht (hg.1.mono Set.Icc_subset_Ici_self) hg₀_cont
    (fun s hs => hg.2 s hs.1) hg₀_eq ⟨ht, le_rfl⟩]
  exact hg₀_bd t ⟨ht, le_rfl⟩

/-- Equivalence between the momentum-space spherical constraint (eq. (A.1) / (10)) and the
Volterra integral equation (eq. (8)) for $d \ge 1$, $-1 < \alpha < 0$, continuous $g > 0$. -/
theorem sphericalConstraint_iff_volterra {d : ℕ} [NeZero d] {α T : ℝ} (hα1 : -1 < α)
    (hα0 : α < 0) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) :
    (∀ t : ℝ, 0 ≤ t →
        (2 * Real.pi)⁻¹ ^ d *
          ∫ q in Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi),
            singleTimeCorr T g (fun q => initCorrFourier1D α (q 0)) t q = 1) ↔
      IsVolterraSol d α T g := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Set.Icc (-Real.pi) Real.pi
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hid : ∀ t : ℝ, 0 ≤ t → (2 * Real.pi)⁻¹ ^ d * ∫ q in B,
        singleTimeCorr T g (fun q => initCorrFourier1D α (q 0)) t q =
      (g t)⁻¹ * (auxA d α t + 2 * T * ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g τ) := fun t ht => by
    let F₂ : (Fin d → ℝ) × ℝ → ℝ := fun z => Real.exp (-2 * dispOmegaSymm z.1 * (t - z.2)) * g z.2
    have hF₂_int : IntegrableOn F₂ (B ×ˢ Set.Icc 0 t) (volume.prod volume) := by
      have hdisp : Continuous (dispOmegaSymm : (Fin d → ℝ) → ℝ) := by
        rw [show (dispOmegaSymm : (Fin d → ℝ) → ℝ) = fun q => 2 * ∑ a : Fin d, (1 - Real.cos (q a))
          from funext dispOmegaSymm_def]; fun_prop
      rw [← Measure.volume_eq_prod]
      exact ((Real.continuous_exp.comp ((continuous_const.mul (hdisp.comp continuous_fst)).mul
        (continuous_const.sub continuous_snd))).continuousOn.mul (hg_cont.comp
        (s := B ×ˢ Set.Icc 0 t) continuousOn_snd fun _ hz => hz.2.1)).integrableOn_compact
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
    have hF₂_prod : Integrable F₂ ((volume.restrict B).prod (volume.restrict (Set.Icc 0 t))) := by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hF₂_int
    have hFubini : ∫ q in B, (∫ τ in (0 : ℝ)..t, F₂ (q, τ)) =
        ∫ τ in (0 : ℝ)..t, (∫ q in B, Real.exp (-2 * dispOmegaSymm q * (t - τ))) * g τ := by
      rw [setIntegral_congr_fun hB (fun _ _ => by
          rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]),
        ← setIntegral_prod F₂ hF₂_int, ← setIntegral_prod_swap B (Set.Icc 0 t) F₂,
        setIntegral_prod (fun z => F₂ z.swap) (by
          rw [IntegrableOn, ← Measure.prod_restrict]; exact hF₂_prod.swap),
        intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by
        dsimp only [F₂, Prod.swap_prod_mk]; rw [← integral_mul_const]
    have hcongr : ∫ q in B, singleTimeCorr T g (fun q => initCorrFourier1D α (q 0)) t q =
        ∫ q in B, (g t)⁻¹ * (initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t) +
          2 * T * ∫ τ in (0 : ℝ)..t, F₂ (q, τ)) :=
      setIntegral_congr_fun hB fun q _ => by
        rw [singleTimeCorr_def, div_eq_mul_inv, mul_comm _ (g t)⁻¹, mul_assoc]; congr 1
        rw [mul_add, ← mul_assoc (Real.exp (-2 * dispOmegaSymm q * t)),
          mul_comm (Real.exp (-2 * dispOmegaSymm q * t)) (2 * T), mul_assoc (2 * T),
          ← intervalIntegral.integral_const_mul, mul_comm (Real.exp (-2 * dispOmegaSymm q * t))]
        congr 2; exact intervalIntegral.integral_congr fun τ _ => by
          dsimp only [F₂]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hcongr, integral_const_mul, integral_add (integrableOn_initCorrFourier1D_mul_exp hα1 t)
        (IntegrableOn.congr_fun (hF₂_prod.integral_prod_left.const_mul (2 * T)) (fun _ _ => by
          rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]) hB),
      integral_const_mul, hFubini]
    have hA : (2 * Real.pi)⁻¹ ^ d * ∫ q in B,
        initCorrFourier1D α (q 0) * Real.exp (-2 * dispOmegaSymm q * t) = auxA d α t := by
      dsimp only [B]; rw [← brillouinAuxA_def, brillouinAuxA_eq_auxA d hα1 hα0 t]
    have hF : (2 * Real.pi)⁻¹ ^ d * ∫ τ in (0 : ℝ)..t,
        (∫ q in B, Real.exp (-2 * dispOmegaSymm q * (t - τ))) * g τ =
        ∫ τ in (0 : ℝ)..t, auxF d (t - τ) * g τ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by
        dsimp only [B]; rw [← mul_assoc, ← brillouinAuxF_def, brillouinAuxF_eq_auxF]
    linear_combination (g t)⁻¹ * hA + (g t)⁻¹ * (2 * T * hF)
  rw [isVolterraSol_def]
  refine ⟨fun h => ⟨hg_cont, fun t ht => ?_⟩, fun h t ht => ?_⟩
  · have h1 := h t ht; change (2 * Real.pi)⁻¹ ^ d * ∫ q in B, _ = 1 at h1
    rwa [hid t ht, inv_mul_eq_one₀ (hg_pos t ht).ne'] at h1
  · change (2 * Real.pi)⁻¹ ^ d * ∫ q in B, _ = 1
    rw [hid t ht, ← h.2 t ht, inv_mul_cancel₀ (hg_pos t ht).ne']

/-- Laplace integrability of $f(t)$ for $d \ge 0$ and $p > 0$. -/
theorem integrableOn_exp_neg_mul_auxF {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => Real.exp (-p * t) * auxF d t) (Set.Ioi 0) :=
  LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := 1) (σ := 0)
    ((continuous_auxF d).continuousOn.aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => by simpa [abs_of_pos (auxF_pos d t)] using auxF_le_one hd ht.le) hp

/-- Laplace integrability of $A(t)$ for $d \ge 1$, $-1 < \alpha < 0$, and $p > 0$. -/
theorem integrableOn_exp_neg_mul_auxA {d α p : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0)
    (hp : 0 < p) : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * auxA d α t) (Set.Ioi 0) :=
  LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := 1) (σ := 0)
    ((continuous_auxA d hα1).continuousOn.aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => by
      simpa [abs_of_pos (auxA_pos d hα1 hα0 t)] using auxA_le_one hd hα1 hα0 ht.le) hp

private lemma setIntegral_Ioi_pos_of_pos {φ : ℝ → ℝ} (hint : IntegrableOn φ (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < φ t) : 0 < ∫ t in Set.Ioi (0 : ℝ), φ t :=
  (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    (hpos t ht).le) hint).mpr <|
    lt_of_lt_of_le (by simp) (measure_mono fun t ht => ⟨(hpos t ht).ne', ht⟩)

/-- Strict monotonicity $\bar{f}(p) < A_0$ for $d > 2$ and $p > 0$. -/
theorem realLaplaceTransform_auxF_lt_momentF {d p : ℝ} (hd : 2 < d) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (auxF d) p < momentF d 0 := by
  rw [LaplaceTransform.realLaplaceTransform_def, momentF_def, ← sub_pos]
  have hf0 : IntegrableOn (auxF d) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_auxF (d := d) (i := 0) (by norm_num; linarith)
  have hfp := integrableOn_exp_neg_mul_auxF (d := d) (by linarith) hp
  rw [show (∫ t in Set.Ioi (0 : ℝ), (t : ℝ) ^ 0 * auxF d t) = ∫ t in Set.Ioi 0, auxF d t by simp,
    ← integral_sub hf0 hfp]
  exact setIntegral_Ioi_pos_of_pos (hf0.sub hfp) fun t ht => by
    linarith [mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr
      (by nlinarith [Set.mem_Ioi.mp ht] : -p * t < 0)) (auxF_pos d t)]

/-- Laplace integrability of any Volterra solution $g$ whenever $2T\bar{f}(p) < 1$ and $p > 0$. -/
theorem integrableOn_exp_neg_mul_of_volterraSol {d α T p : ℝ} {g : ℝ → ℝ} (hd : 1 ≤ d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT : 0 ≤ T) (hg : IsVolterraSol d α T g) (hp : 0 < p)
    (hθ : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1) :
    IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0) := by
  have hg' := (isVolterraSol_def d α T g).mp hg
  have hfi (M : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioc 0 (M : ℝ)) :=
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).continuousOn.mul
      (hg'.1.mono Set.Icc_subset_Ici_self)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p)⁻¹ *
      LaplaceTransform.realLaplaceTransform (auxA d α) p) 0 hfi
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun M : ℕ => ?_)
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := fun t ht =>
    (auxA_pos d hα1 hα0 t).le.trans (volterraSol_bounds hd hα1 hα0 hT hg ht).1
  let F := (Set.Ioo 0 (M : ℝ)).indicator (fun t => Real.exp (-p * t) * auxF d t)
  let G := (Set.Ioo 0 (M : ℝ)).indicator (fun t => Real.exp (-p * t) * g t)
  have hF_nn (t : ℝ) : 0 ≤ F t := Set.indicator_nonneg
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (auxF_pos d _).le) _
  have hG_nn (t : ℝ) : 0 ≤ G t := Set.indicator_nonneg
    (fun _ (h : _ ∈ Set.Ioo 0 (M : ℝ)) => mul_nonneg (Real.exp_pos _).le (hg_nn _ h.1.le)) _
  have hF_int : Integrable F volume := (integrable_and_bdd_indicator_Ioo_of_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).mul
      (continuous_auxF d)).continuousOn).1
  have hG_int : Integrable G volume := (integrable_and_bdd_indicator_Ioo_of_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-p * t)).continuousOn.mul
      (hg'.1.mono Set.Icc_subset_Ici_self))).1
  have hconv_le : ∫ t in Set.Ioo 0 (M : ℝ), (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t ≤
      LaplaceTransform.realLaplaceTransform (auxF d) p * ∫ t in Set.Ioo 0 (M : ℝ), G t := by
    refine (setIntegral_le_integral (hF_int.integrable_convolution _ hG_int)
      (Eventually.of_forall fun t => by
        rw [convolution_def]; exact integral_nonneg fun _ => mul_nonneg (hF_nn _) (hG_nn _))).trans
      ?_
    rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hF_int hG_int,
      ContinuousLinearMap.mul_apply',
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => Set.indicator_of_notMem h _]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hG_nn)
    rw [integral_indicator measurableSet_Ioo, LaplaceTransform.realLaplaceTransform_def]
    exact setIntegral_mono_set (integrableOn_exp_neg_mul_auxF (by linarith) hp)
      (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (auxF_pos d _).le)
      (ae_of_all _ fun _ hx => Set.Ioo_subset_Ioi_self hx)
  have hA_int := integrableOn_exp_neg_mul_auxA hd hα1 hα0 hp
  have hI_eq : ∫ t in Set.Ioo 0 (M : ℝ), G t =
      (∫ t in Set.Ioo 0 (M : ℝ), Real.exp (-p * t) * auxA d α t) +
        2 * T * ∫ t in Set.Ioo 0 (M : ℝ), (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t := by
    have hpt : Set.EqOn G (fun t => Real.exp (-p * t) * auxA d α t +
        2 * T * (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t) (Set.Ioo 0 (M : ℝ)) :=
      fun t ht => by
        dsimp only [G]
        rw [Set.indicator_of_mem ht, hg'.2 t ht.1.le, mul_add, mul_left_comm (Real.exp (-p * t)),
          ← posConvolution_mul_eq_convolution_indicator_Ioo _ _ ht.1.le ht.2.le,
          posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ ht.1.le,
          ← intervalIntegral.integral_const_mul]
        congr 2; exact intervalIntegral.integral_congr fun τ _ => by
          rw [show -p * t = -p * (t - τ) + -p * τ by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add (hA_int.mono_set Set.Ioo_subset_Ioi_self)
        ((hF_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG_int).const_mul
          (2 * T)).integrableOn, integral_const_mul]
  have hA_le : ∫ t in Set.Ioo 0 (M : ℝ), Real.exp (-p * t) * auxA d α t ≤
      LaplaceTransform.realLaplaceTransform (auxA d α) p := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    exact setIntegral_mono_set hA_int (ae_of_all _ fun _ =>
      mul_nonneg (Real.exp_pos _).le (auxA_pos d hα1 hα0 _).le)
      (ae_of_all _ fun _ hx => Set.Ioo_subset_Ioi_self hx)
  have hG_eq : (∫ t in (0 : ℝ)..(M : ℝ), ‖Real.exp (-p * t) * g t‖) =
      ∫ t in Set.Ioo 0 (M : ℝ), G t := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      dsimp only [G]; rw [Set.indicator_of_mem ht, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn t ht.1.le))]
  rw [hG_eq]; exact (le_inv_mul_iff₀ (sub_pos.mpr hθ)).mpr
    (by linarith [mul_le_mul_of_nonneg_left hconv_le (by positivity : 0 ≤ 2 * T)])

/-- Algebraic Laplace identity $\bar{g}(p) = \bar{A}(p) / (1 - 2T\bar{f}(p))$ (eq. (A.1)). -/
theorem realLaplaceTransform_volterra {d α T p : ℝ} {g : ℝ → ℝ} (hg : IsVolterraSol d α T g)
    (hf_int : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * auxF d t) (Set.Ioi 0))
    (hA_int : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * auxA d α t) (Set.Ioi 0))
    (hg_int : IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0))
    (hden : 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p ≠ 0) :
    LaplaceTransform.realLaplaceTransform g p =
      LaplaceTransform.realLaplaceTransform (auxA d α) p /
        (1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p) := by
  have hg' := (isVolterraSol_def d α T g).mp hg
  have hconv := LaplaceTransform.realLaplaceTransform_posConvolution
    ((continuous_auxF d).continuousOn.aestronglyMeasurable measurableSet_Ioi)
    ((hg'.1.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hf_int hg_int
  have hEq : LaplaceTransform.realLaplaceTransform g p =
      LaplaceTransform.realLaplaceTransform (auxA d α) p + 2 * T *
        (LaplaceTransform.realLaplaceTransform (auxF d) p *
          LaplaceTransform.realLaplaceTransform g p) := by
    conv_lhs => rw [LaplaceTransform.realLaplaceTransform_congr (fun t ht => by
      dsimp only
      rw [hg'.2 t ht.le, posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ ht.le]
      : Set.EqOn g (fun t => auxA d α t + 2 * T *
        posConvolution (auxF d) g (ContinuousLinearMap.mul ℝ ℝ) volume t) (Set.Ioi 0)) p]
    rw [show (fun t => auxA d α t + 2 * T * posConvolution (auxF d) g
        (ContinuousLinearMap.mul ℝ ℝ) volume t) = auxA d α + fun t =>
        2 * T * posConvolution (auxF d) g (ContinuousLinearMap.mul ℝ ℝ) volume t from rfl,
      LaplaceTransform.realLaplaceTransform_add hA_int (IntegrableOn.congr_fun
        (hconv.1.const_mul (2 * T)) (fun _ _ => by ring) measurableSet_Ioi),
      LaplaceTransform.realLaplaceTransform_const_mul, hconv.2]
  exact eq_div_of_mul_eq hden (by linarith)

/-- Unconditional Laplace identity for all $p > 0$ when $0 \le T \le T_c(d)$ and $d > 2$. -/
theorem realLaplaceTransform_volterra_of_le_criticalTemp {d α T p : ℝ} {g : ℝ → ℝ} (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hT0 : 0 ≤ T) (hTc : T ≤ criticalTemp d)
    (hg : IsVolterraSol d α T g) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform g p =
      LaplaceTransform.realLaplaceTransform (auxA d α) p /
        (1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p) := by
  have hnn : 0 ≤ LaplaceTransform.realLaplaceTransform (auxF d) p :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (Real.exp_pos _).le (auxF_pos d t).le
  have hTc_eq : 2 * criticalTemp d * momentF d 0 = 1 := by
    rw [criticalTemp_def]; field_simp [(momentF_pos (d := d) (i := 0) (by norm_num; linarith)).ne']
  have hθ : 2 * T * LaplaceTransform.realLaplaceTransform (auxF d) p < 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hnn).trans_lt <|
      (mul_lt_mul_of_pos_left (realLaplaceTransform_auxF_lt_momentF hd hp)
        (mul_pos two_pos (criticalTemp_pos hd))).trans_eq hTc_eq
  exact realLaplaceTransform_volterra hg (integrableOn_exp_neg_mul_auxF (d := d) (by linarith) hp)
    (integrableOn_exp_neg_mul_auxA (d := d) (by linarith) hα1 hα0 hp)
    (integrableOn_exp_neg_mul_of_volterraSol (d := d) (by linarith) hα1 hα0 hT0 hg hp hθ)
    (by linarith)

end VolterraAndLaplace

end Papers.arxiv_2305_18155

end
