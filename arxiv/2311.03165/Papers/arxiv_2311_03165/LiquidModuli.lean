module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.SimilarityModel
public import Papers.arxiv_2311_03165.SpecialFun

/-!
# Liquid-Phase Integral Operator and Contraction Moduli

Domain extension, fixed-point integral operator `StefanJoule.liquidOp`, Lipschitz moduli
`StefanJoule.tildeE1`, `StefanJoule.tildeChi1`, `StefanJoule.tildePhi1Rep`, and the contraction
threshold `StefanJoule.xiBar1Rep` for the liquid phase of Section 3 of Julieta Bollati,
Adriana C. Briozzo, Stanislav N. Kharin, and Targyn A. Nauryz, *Mathematical model of thermal
phenomena of closure electrical contact with Joule heat source and nonlinear thermal coefficients*
(`arXiv:2311.03165`, `BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`,
lines 371–382, 400–445, 524–540, 599–615, and 729–736).

## Main declarations

* **Continuity and algebraic helpers**: `StefanJoule.continuous_of_abs_sub_le`,
  `StefanJoule.continuousOn_intervalIntegral_Ioi`,
  `StefanJoule.continuous_integE1_of_continuous`,
  `StefanJoule.continuousOn_chi1_of_continuous`,
  `StefanJoule.continuousOn_auxI_of_continuous`,
  `StefanJoule.continuousOn_phi1_of_continuous`,
  `StefanJoule.abs_div_sub_div_le`, `StefanJoule.phiTerm1_cont`,
  `StefanJoule.phiTerm3_cont`.
* **Domain extension and contraction operator**: `StefanJoule.liquidExt`,
  `StefanJoule.liquidExt_def`, `StefanJoule.liquidExt_of_mem`, `StefanJoule.continuous_liquidExt`,
  `StefanJoule.abs_liquidExt_sub_le`, `StefanJoule.liquidOp`, `StefanJoule.liquidOp_def`,
  `StefanJoule.liquidOp_apply`, `StefanJoule.liquidOp_right`.
* **Lipschitz moduli and contraction threshold**: `StefanJoule.tildeE1`, `StefanJoule.tildeChi1`,
  `StefanJoule.tildePhi1Rep`, `StefanJoule.epsilon1Rep`, `StefanJoule.xiBar1Rep` (with `_def`,
  `_self`, nonnegativity, continuity, monotonicity, asymptotics, and threshold characterization
  `StefanJoule.existsUnique_epsilon1Rep_eq_one`, `StefanJoule.xiBar1Rep_gt`,
  `StefanJoule.epsilon1Rep_xiBar1Rep`, `StefanJoule.epsilon1Rep_lt_one`,
  `StefanJoule.xiBar1Rep_eq_of`).

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\eqref{40}`: `StefanJoule.liquidOp`.
* `\label{lem2}` (`\eqref{tildeE1}`, `\eqref{tildechi1}`): `StefanJoule.tildeE1`,
  `StefanJoule.tildeChi1`.
* `\label{lem3}` (`\eqref{tildePhi}`): `StefanJoule.tildePhi1Rep`.
* `\label{th1}` (`\eqref{64}`): `StefanJoule.epsilon1Rep`, `StefanJoule.xiBar1Rep`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Continuity and algebraic helpers -/

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C * |x - y|) : 0 ≤ C := by
  simpa using (abs_nonneg (f 1 - f 0)).trans (hf 1 0)

/-- Any globally Lipschitz real function is continuous. -/
theorem continuous_of_abs_sub_le {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ C * |x - y|) : Continuous f := by
  have hC := lip_nonneg hf
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h3 : C * (ε / (C + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  exact ((hf y x).trans (mul_le_mul_of_nonneg_left hy.le hC)).trans_lt h3

/-- Continuity on `(0, ∞)` of the indefinite integral `η ↦ ∫ v in α₀..η, f v` when `f` is
continuous on `(0, ∞)`. -/
theorem continuousOn_intervalIntegral_Ioi {α₀ : ℝ} (hα₀ : 0 < α₀) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : ContinuousOn (fun η ↦ ∫ v in α₀..η, f v) (Set.Ioi 0) := by
  intro η hη
  have hu : Set.uIcc α₀ η ⊆ Set.Ioi 0 := fun _ hv ↦ lt_of_lt_of_le (lt_min hα₀ hη) hv.1
  exact (intervalIntegral.integral_hasDerivAt_right (hf.mono hu).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Ioi η hη)
    (hf.continuousAt (Ioi_mem_nhds hη))).continuousAt.continuousWithinAt

/-- Global continuity of `StefanJoule.integE1` when `u`, `N₁`, and `L₁` are continuous with
`0 < L₁`. -/
theorem continuous_integE1_of_continuous (a α₀ : ℝ) {N₁ L₁ u : ℝ → ℝ}
    (hu : Continuous u) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hL₁pos : ∀ x, 0 < L₁ x) :
    Continuous (integE1 a N₁ L₁ α₀ u) := by
  rw [funext fun η ↦ integE1_def a N₁ L₁ α₀ u η]
  have hf : Continuous (fun v ↦ v * (N₁ (u v) / L₁ (u v))) :=
    continuous_id.mul ((hcN₁.comp hu).div (hcL₁.comp hu) fun v ↦ (hL₁pos (u v)).ne')
  exact Real.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun p q ↦ hf.intervalIntegrable p q) α₀))

/-- Continuity of `StefanJoule.chi1` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_chi1_of_continuous {a α₀ : ℝ} {N₁ L₁ u : ℝ → ℝ} (hα₀ : 0 < α₀)
    (hu : Continuous u) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hL₁pos : ∀ x, 0 < L₁ x) :
    ContinuousOn (chi1 a N₁ L₁ α₀ u) (Set.Ioi 0) := by
  rw [funext fun η ↦ chi1_def a N₁ L₁ α₀ u η]
  exact continuousOn_intervalIntegral_Ioi hα₀
    ((continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hL₁pos).continuousOn.div
      ((continuousOn_pow 2).mul (hcL₁.comp hu).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hL₁pos (u v)).ne')

/-- Continuity of `StefanJoule.auxI` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_auxI_of_continuous {a α₀ : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ} (hα₀ : 0 < α₀)
    (hu : Continuous u) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁pos : ∀ x, 0 < L₁ x) :
    ContinuousOn (fun η ↦ auxI a N₁ L₁ K₁ α₀ η u) (Set.Ioi 0) := by
  rw [funext fun η ↦ auxI_def a N₁ L₁ K₁ α₀ η u]
  exact continuousOn_intervalIntegral_Ioi hα₀
    ((hcK₁.comp hu).continuousOn.div
      ((continuousOn_pow 2).mul (continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁
        hL₁pos).continuousOn)
      fun s hs ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs)) (integE1_pos _ _ _ _ _ _).ne')

/-- Continuity of `StefanJoule.phi1` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_phi1_of_continuous {a k α₀ : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ} (hα₀ : 0 < α₀)
    (hu : Continuous u) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hL₁pos : ∀ x, 0 < L₁ x) :
    ContinuousOn (phi1 a k N₁ L₁ K₁ α₀ u) (Set.Ioi 0) := by
  rw [funext fun η ↦ phi1_def a k N₁ L₁ K₁ α₀ u η]
  refine continuousOn_const.mul (continuousOn_intervalIntegral_Ioi hα₀ ?_)
  have hcDiv : ContinuousOn (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) (Set.Ioi 0) :=
    (continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hL₁pos).continuousOn.div
      ((continuousOn_pow 2).mul (hcL₁.comp hu).continuousOn)
      fun v hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hL₁pos (u v)).ne'
  have hprod : ContinuousOn (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) *
      auxI a N₁ L₁ K₁ α₀ v u) (Set.Ioi 0) :=
    hcDiv.mul (continuousOn_auxI_of_continuous (a := a) hα₀ hu hcN₁ hcL₁ hcK₁ hL₁pos)
  simpa only [auxI_def] using hprod

/-- Quotient perturbation bound `|a₁ / b₁ - a₂ / b₂| ≤ da / bm + M * db / bm ^ 2`. -/
theorem abs_div_sub_div_le {a₁ a₂ b₁ b₂ da db M bm : ℝ}
    (hbm : 0 < bm) (hb₁ : bm ≤ b₁) (hb₂ : bm ≤ b₂)
    (ha₂ : |a₂| ≤ M) (hda : |a₁ - a₂| ≤ da) (hdb : |b₁ - b₂| ≤ db) :
    |a₁ / b₁ - a₂ / b₂| ≤ da / bm + M * db / bm ^ 2 := by
  have hb₁_pos : 0 < b₁ := hbm.trans_le hb₁
  have hb₂_pos : 0 < b₂ := hbm.trans_le hb₂
  have hM : 0 ≤ M := (abs_nonneg a₂).trans ha₂
  have hdb' : |b₂ - b₁| ≤ db := by rwa [abs_sub_comm]
  rw [show a₁ / b₁ - a₂ / b₂ = (a₁ - a₂) / b₁ + a₂ * (b₂ - b₁) / (b₁ * b₂) by
    field_simp [hb₁_pos.ne', hb₂_pos.ne']; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hb₁_pos]; exact div_le_div₀ (hda.trans' (abs_nonneg _)) hda hbm hb₁
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hb₁_pos hb₂_pos), sq]
    exact div_le_div₀ (mul_nonneg hM ((abs_nonneg _).trans hdb))
      (mul_le_mul ha₂ hdb' (abs_nonneg _) hM) (mul_pos hbm hbm)
      (mul_le_mul hb₁ hb₂ hbm.le hb₁_pos.le)

private lemma monotoneOn_integral_of_nonneg {α₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici α₀)) (hf0 : ∀ v ∈ Set.Ici α₀, 0 ≤ f v) :
    MonotoneOn (fun η ↦ ∫ v in α₀..η, f v) (Set.Ici α₀) := by
  intro η₁ hη₁ η₂ hη₂ hle
  have h1 : IntervalIntegrable f volume α₀ η₁ :=
    (hf.mono (fun _ hx ↦ hx.1 : Set.Icc α₀ η₁ ⊆ Set.Ici α₀)).intervalIntegrable_of_Icc hη₁
  have h2 : IntervalIntegrable f volume η₁ η₂ :=
    (hf.mono (fun _ hx ↦ hη₁.trans hx.1 :
      Set.Icc η₁ η₂ ⊆ Set.Ici α₀)).intervalIntegrable_of_Icc hle
  have hnon : 0 ≤ ∫ v in η₁..η₂, f v :=
    intervalIntegral.integral_nonneg hle fun v hv ↦ hf0 v (hη₁.trans hv.1)
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-! ### Domain extension and liquid-phase integral operator -/

/-- Extension of a continuous function on `[α₀, ξ]` to `ℝ` via projection onto `[α₀, ξ]`. -/
def liquidExt (α₀ ξ : ℝ) (hαξ : α₀ ≤ ξ) (u : C(Set.Icc α₀ ξ, ℝ)) : ℝ → ℝ :=
  fun η ↦ u (Set.projIcc α₀ ξ hαξ η)

/-- Defining formula for `StefanJoule.liquidExt`. -/
theorem liquidExt_def (α₀ ξ : ℝ) (hαξ : α₀ ≤ ξ) (u : C(Set.Icc α₀ ξ, ℝ)) (η : ℝ) :
    liquidExt α₀ ξ hαξ u η = u (Set.projIcc α₀ ξ hαξ η) := rfl

/-- On `[α₀, ξ]`, `StefanJoule.liquidExt` agrees with evaluation of the bundled continuous map. -/
@[simp, grind =]
theorem liquidExt_of_mem {α₀ ξ : ℝ} (hαξ : α₀ ≤ ξ) (u : C(Set.Icc α₀ ξ, ℝ))
    {η : ℝ} (hη : η ∈ Set.Icc α₀ ξ) : liquidExt α₀ ξ hαξ u η = u ⟨η, hη⟩ := by
  rw [liquidExt_def, Set.projIcc_of_mem hαξ hη]

/-- `StefanJoule.liquidExt` is globally continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_liquidExt (α₀ ξ : ℝ) (hαξ : α₀ ≤ ξ) (u : C(Set.Icc α₀ ξ, ℝ)) :
    Continuous (liquidExt α₀ ξ hαξ u) := by
  rw [funext fun η ↦ liquidExt_def α₀ ξ hαξ u η]; exact u.continuous.comp continuous_projIcc

/-- Pointwise uniform control of `StefanJoule.liquidExt` by the supremum metric on
`C(Set.Icc α₀ ξ, ℝ)`. -/
theorem abs_liquidExt_sub_le (α₀ ξ : ℝ) (hαξ : α₀ ≤ ξ) (u v : C(Set.Icc α₀ ξ, ℝ)) (η : ℝ) :
    |liquidExt α₀ ξ hαξ u η - liquidExt α₀ ξ hαξ v η| ≤ dist u v := by
  rw [liquidExt_def, liquidExt_def, ← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _

/-- Liquid-phase integral operator $V$ in the dimensionless flux parameter `Pstar`. -/
def liquidOp (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ)
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x)
    (u : C(Set.Icc α₀ ξ, ℝ)) : C(Set.Icc α₀ ξ, ℝ) where
  toFun η :=
    α₀ ^ 2 * Pstar *
        (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) η.1) +
      (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) η.1)
  continuous_toFun := by
    have hu := continuous_liquidExt α₀ ξ hαξ u
    have hchi := (continuousOn_chi1_of_continuous (a := a) hα₀ hu hcN₁ hcL₁ hL₁pos).comp_continuous
      continuous_subtype_val fun η : Set.Icc α₀ ξ ↦ hα₀.trans_le η.2.1
    have hphi := (continuousOn_phi1_of_continuous (a := a) (k := k) hα₀ hu hcN₁ hcL₁ hcK₁
      hL₁pos).comp_continuous continuous_subtype_val fun η : Set.Icc α₀ ξ ↦ hα₀.trans_le η.2.1
    exact (continuous_const.mul (continuous_const.sub hchi)).add (continuous_const.sub hphi)

/-- Defining formula for `StefanJoule.liquidOp`. -/
theorem liquidOp_def (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ)
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x) (u : C(Set.Icc α₀ ξ, ℝ)) :
    liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u =
      ⟨fun η ↦ α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
            chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) η.1) +
          (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
            phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) η.1),
        (liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u).continuous⟩ := rfl

/-- Pointwise evaluation formula for `StefanJoule.liquidOp`. -/
theorem liquidOp_apply (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ)
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x)
    (u : C(Set.Icc α₀ ξ, ℝ)) (η : Set.Icc α₀ ξ) :
    liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u η =
      α₀ ^ 2 * Pstar * (chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
          chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u) η.1) +
        (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) ξ -
          phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u) η.1) := rfl

/-- At the right endpoint `ξ`, `StefanJoule.liquidOp` vanishes identically. -/
@[simp, grind =]
theorem liquidOp_right (a k Pstar : ℝ) (N₁ L₁ K₁ : ℝ → ℝ) (α₀ ξ : ℝ)
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁)
    (hcK₁ : Continuous K₁) (hL₁pos : ∀ x, 0 < L₁ x) (u : C(Set.Icc α₀ ξ, ℝ)) :
    liquidOp a k Pstar N₁ L₁ K₁ α₀ ξ hα₀ hαξ hcN₁ hcL₁ hcK₁ hL₁pos u ⟨ξ, hαξ, le_rfl⟩ = 0 := by
  simp [liquidOp_apply]

/-! ### Moduli and contraction threshold -/

/-- Modulus function $\widetilde{E}_1(\eta, \alpha_0)$ controlling differences of `integE1`. -/
def tildeE1 (a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ) : ℝ :=
  a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * (η ^ 2 - α₀ ^ 2)

/-- Defining formula for `StefanJoule.tildeE1`. -/
theorem tildeE1_def (a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ) :
    tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η =
      a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * (η ^ 2 - α₀ ^ 2) := rfl

/-- `StefanJoule.tildeE1` vanishes at `η = α₀`. -/
@[simp, grind =]
theorem tildeE1_self (a N_M L_m Ntilde₁ Ltilde₁ α₀ : ℝ) :
    tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ α₀ = 0 := by simp [tildeE1_def]

/-- Nonnegativity of `StefanJoule.tildeE1` for `0 ≤ α₀ ≤ η`. -/
theorem tildeE1_nonneg {a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ}
    (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₁) (hLt : 0 ≤ Ltilde₁)
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) :
    0 ≤ tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η := by
  rw [tildeE1_def]
  have hsq : 0 ≤ η ^ 2 - α₀ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hα₀ hαη 2)
  positivity

/-- Modulus function $\widetilde{\chi}_1(\eta, \alpha_0)$ controlling differences of `chi1`. -/
def tildeChi1 (a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ) : ℝ :=
  (a ^ 2 / L_m) * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * (η + α₀ ^ 2 / η - 2 * α₀) +
    (Ltilde₁ / L_m ^ 2) * (1 / α₀ - 1 / η)

/-- Defining formula for `StefanJoule.tildeChi1`. -/
theorem tildeChi1_def (a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ) :
    tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η =
      (a ^ 2 / L_m) * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * (η + α₀ ^ 2 / η - 2 * α₀) +
        (Ltilde₁ / L_m ^ 2) * (1 / α₀ - 1 / η) := rfl

/-- `StefanJoule.tildeChi1` vanishes at `η = α₀`. -/
@[simp, grind =]
theorem tildeChi1_self (a N_M L_m Ntilde₁ Ltilde₁ α₀ : ℝ) :
    tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ α₀ = 0 := by
  by_cases h : α₀ = 0
  · simp [tildeChi1_def, h]
  · rw [tildeChi1_def]; field_simp [h]; ring

/-- Nonnegativity of `StefanJoule.tildeChi1` on `[α₀, ∞)`. -/
theorem tildeChi1_nonneg {a N_M L_m Ntilde₁ Ltilde₁ α₀ η : ℝ}
    (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₁) (hLt : 0 ≤ Ltilde₁)
    (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) :
    0 ≤ tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η := by
  have hη : 0 < η := hα₀.trans_le hαη
  have h1 : 0 ≤ η + α₀ ^ 2 / η - 2 * α₀ := by
    rw [show η + α₀ ^ 2 / η - 2 * α₀ = (η - α₀) ^ 2 / η by field_simp [hη.ne']; ring]; positivity
  have h2 : 0 ≤ 1 / α₀ - 1 / η := sub_nonneg.mpr (one_div_le_one_div_of_le hα₀ hαη)
  rw [tildeChi1_def]; positivity

/-- Continuity of `StefanJoule.tildeChi1` on `[α₀, ∞)`. -/
theorem continuousOn_tildeChi1 (a N_M L_m Ntilde₁ Ltilde₁ : ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀) (Set.Ici α₀) := by
  rw [funext fun η ↦ tildeChi1_def a N_M L_m Ntilde₁ Ltilde₁ α₀ η]
  refine (((continuousOn_id.add (continuousOn_const.div continuousOn_id
    fun η hη ↦ (hα₀.trans_le hη).ne')).sub continuousOn_const).const_mul _).add
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun η hη ↦ (hα₀.trans_le hη).ne')).const_mul _)

/-- Strict monotonicity of `StefanJoule.tildeChi1` on `[α₀, ∞)`. -/
theorem strictMonoOn_tildeChi1 (a : ℝ) {N_M L_m Ntilde₁ Ltilde₁ α₀ : ℝ}
    (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hα₀ : 0 < α₀) :
    StrictMonoOn (tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀) (Set.Ici α₀) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1 : 0 < η₁ := hα₀.trans_le hη₁
  have h2 : 0 < η₂ := hα₀.trans_le hη₂
  have hmono1 : η₁ + α₀ ^ 2 / η₁ - 2 * α₀ ≤ η₂ + α₀ ^ 2 / η₂ - 2 * α₀ := by
    rw [← sub_nonneg, show η₂ + α₀ ^ 2 / η₂ - 2 * α₀ - (η₁ + α₀ ^ 2 / η₁ - 2 * α₀) =
        (η₂ - η₁) * (η₁ * η₂ - α₀ ^ 2) / (η₁ * η₂) by field_simp [h1.ne', h2.ne']; ring]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le)
      (sub_nonneg.mpr (by rw [sq]; exact mul_le_mul hη₁ hη₂ hα₀.le h1.le))) (mul_pos h1 h2).le
  rw [tildeChi1_def, tildeChi1_def]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hmono1 (by positivity))
    (mul_lt_mul_of_pos_left (sub_lt_sub_left (one_div_lt_one_div_of_lt h1 hlt) (1 / α₀))
      (div_pos hLt (sq_pos_of_pos hLm)))

/-- Divergence of `StefanJoule.tildeChi1` to `+∞` as `η → +∞`. -/
theorem tendsto_tildeChi1_atTop {a N_M L_m Ntilde₁ Ltilde₁ : ℝ}
    (ha : 0 < a) (hLm : 0 < L_m) (hNM : 0 < N_M) (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁)
    (α₀ : ℝ) :
    Filter.Tendsto (tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀) Filter.atTop Filter.atTop := by
  rw [funext fun η ↦ tildeChi1_def a N_M L_m Ntilde₁ Ltilde₁ α₀ η]
  have h1 : Tendsto (fun η : ℝ ↦ η + α₀ ^ 2 / η - 2 * α₀) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds.div_atTop tendsto_id)).atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun η : ℝ ↦ (Ltilde₁ / L_m ^ 2) * (1 / α₀ - 1 / η)) atTop
      (𝓝 ((Ltilde₁ / L_m ^ 2) * (1 / α₀ - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _
  exact (h1.const_mul_atTop (by positivity)).atTop_add h2

/-- Repaired modulus function $\widetilde{\Phi}_1^{\mathrm{rep}}(\eta, \alpha_0)$ controlling
differences of `phi1`, using the sharp exponential $N_M / L_m$ in the first term and attaching
$\widetilde{L}_1$ to $K_M / L_m^2$ in the second term. -/
def tildePhi1Rep (a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η : ℝ) : ℝ :=
  (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
      Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
      (Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2) +
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M * Ltilde₁ / L_m ^ 2 + Ktilde₁ / L_m) *
      Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
      (1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) +
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
      Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ^ 2 *
      (Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η)

/-- Defining formula for `StefanJoule.tildePhi1Rep`. -/
theorem tildePhi1Rep_def (a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η : ℝ) :
    tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η =
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
          (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
          (Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2) +
        (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M * Ltilde₁ / L_m ^ 2 + Ktilde₁ / L_m) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) *
          (1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) +
        (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
          (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ^ 2 *
          (Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η) := rfl

/-- For `α₀ ≠ 0`, `StefanJoule.tildePhi1Rep` vanishes at `η = α₀`. -/
@[simp, grind =]
theorem tildePhi1Rep_self {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ} (hα₀ : α₀ ≠ 0) :
    tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ α₀ = 0 := by
  rw [tildePhi1Rep_def, div_self hα₀, Real.log_one]; field_simp [hα₀]; ring

/-- Continuity on `[α₀, ∞)` of the first outer integrand for `StefanJoule.tildePhi1Rep`. -/
theorem phiTerm1_cont {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (fun v ↦ ((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹) (Set.Ici α₀) :=
  (((continuousOn_pow 2).sub continuousOn_const).div (continuousOn_pow 2)
    fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le hv).ne').mul
    ((continuousOn_intervalIntegral_Ioi hα₀ ((continuousOn_pow 2).inv₀
      fun _ hs ↦ pow_ne_zero 2 hs.ne')).mono fun _ hv ↦ hα₀.trans_le hv)

private lemma phiTerm1_nonneg {α₀ η : ℝ} (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) :
    0 ≤ Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 := by
  rw [← integral_double_inv_sq_mul hα₀ (hα₀.trans_le hαη)]
  exact intervalIntegral.integral_nonneg hαη fun _ hv ↦ mul_nonneg
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hv.1 2)) (sq_nonneg _))
    (intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))

private lemma phiTerm1_monotoneOn {α₀ : ℝ} (hα₀ : 0 < α₀) :
    MonotoneOn (fun η ↦ Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2)
      (Set.Ici α₀) := by
  have hm := monotoneOn_integral_of_nonneg (phiTerm1_cont hα₀) fun _ hv ↦ mul_nonneg
    (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hv 2)) (sq_nonneg _))
    (intervalIntegral.integral_nonneg hv fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
  intro η₁ hη₁ η₂ hη₂ hle; dsimp only
  rw [← integral_double_inv_sq_mul hα₀ (hα₀.trans_le hη₁),
    ← integral_double_inv_sq_mul hα₀ (hα₀.trans_le hη₂)]
  exact hm hη₁ hη₂ hle

private lemma phiTerm2_eq {α₀ η : ℝ} (hα₀ : 0 < α₀) (hη : 0 < η) :
    1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η) = (1 / α₀ - 1 / η) ^ 2 / 2 := by
  field_simp [hα₀.ne', hη.ne']; ring

private lemma phiTerm2_nonneg {α₀ η : ℝ} (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) :
    0 ≤ 1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η) := by
  rw [phiTerm2_eq hα₀ (hα₀.trans_le hαη)]; positivity

private lemma phiTerm2_monotoneOn {α₀ : ℝ} (hα₀ : 0 < α₀) :
    MonotoneOn (fun η ↦ 1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) (Set.Ici α₀) := by
  intro η₁ hη₁ η₂ hη₂ hle; dsimp only
  have h1 : 0 < η₁ := hα₀.trans_le hη₁
  rw [phiTerm2_eq hα₀ h1, phiTerm2_eq hα₀ (hα₀.trans_le hη₂)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀
    (sub_nonneg.mpr (one_div_le_one_div_of_le hα₀ hη₁))
    (sub_le_sub_left (one_div_le_one_div_of_le h1 hle) (1 / α₀)) 2) two_pos.le

/-- Continuity on `[α₀, ∞)` of the third outer integrand for `StefanJoule.tildePhi1Rep`. -/
theorem phiTerm3_cont {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (fun v ↦ (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2) (Set.Ici α₀) :=
  ((continuousOn_pow 2).inv₀ fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le hv).ne').mul
    ((continuousOn_intervalIntegral_Ioi hα₀ (((continuousOn_pow 2).sub
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ α₀ ^ 2) _)).div (continuousOn_pow 2)
      fun _ hs ↦ pow_ne_zero 2 hs.ne')).mono fun _ hv ↦ hα₀.trans_le hv)

private lemma phiTerm3_nonneg {α₀ η : ℝ} (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) :
    0 ≤ Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η := by
  rw [← integral_inv_sq_mul_integral_one_sub_sq_div_sq hα₀ (hα₀.trans_le hαη)]
  exact intervalIntegral.integral_nonneg hαη fun _ hv ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (intervalIntegral.integral_nonneg hv.1 fun _ hs ↦
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hs.1 2)) (sq_nonneg _))

private lemma phiTerm3_monotoneOn {α₀ : ℝ} (hα₀ : 0 < α₀) :
    MonotoneOn (fun η ↦ Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η)
      (Set.Ici α₀) := by
  have hm := monotoneOn_integral_of_nonneg (phiTerm3_cont hα₀) fun _ hv ↦ mul_nonneg
    (inv_nonneg.mpr (sq_nonneg _)) (intervalIntegral.integral_nonneg hv fun _ hs ↦
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hs.1 2)) (sq_nonneg _))
  intro η₁ hη₁ η₂ hη₂ hle; dsimp only
  rw [← integral_inv_sq_mul_integral_one_sub_sq_div_sq hα₀ (hα₀.trans_le hη₁),
    ← integral_inv_sq_mul_integral_one_sub_sq_div_sq hα₀ (hα₀.trans_le hη₂)]
  exact hm hη₁ hη₂ hle

/-- Nonnegativity of `StefanJoule.tildePhi1Rep` on `[α₀, ∞)`. -/
theorem tildePhi1Rep_nonneg {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η : ℝ}
    (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 ≤ Ltilde₁) (hKt : 0 ≤ Ktilde₁)
    (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) :
    0 ≤ tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η := by
  have h1 := phiTerm1_nonneg hα₀ hαη
  have h2 := phiTerm2_nonneg hα₀ hαη
  have h3 := phiTerm3_nonneg hα₀ hαη
  rw [tildePhi1Rep_def]; positivity

/-- Continuity of `StefanJoule.tildePhi1Rep` on `[α₀, ∞)`. -/
theorem continuousOn_tildePhi1Rep (a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ : ℝ)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) (Set.Ici α₀) := by
  rw [funext fun η ↦ tildePhi1Rep_def a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η]
  have hne : ∀ η ∈ Set.Ici α₀, η ≠ 0 := fun η hη ↦ (hα₀.trans_le hη).ne'
  have hexp : ContinuousOn (fun η ↦ Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)))
      (Set.Ici α₀) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_pow 2).sub continuous_const))).continuousOn
  have h2sq : ContinuousOn (fun η : ℝ ↦ α₀ ^ 2 / (2 * η ^ 2)) (Set.Ici α₀) :=
    continuousOn_const.div ((continuousOn_pow 2).const_mul 2)
      fun η hη ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne η hη))
  have ht1 : ContinuousOn
      (fun η ↦ Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2) (Set.Ici α₀) :=
    ((((Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id hne)
      fun η hη ↦ div_ne_zero hα₀.ne' (hne η hη)).add (continuousOn_id.div_const α₀)).add
      (continuousOn_const.div continuousOn_id hne)).sub h2sq).sub continuousOn_const
  have ht2 : ContinuousOn
      (fun η ↦ 1 / (2 * α₀ ^ 2) + 1 / (2 * η ^ 2) - 1 / (α₀ * η)) (Set.Ici α₀) :=
    (continuousOn_const.add (continuousOn_const.div ((continuousOn_pow 2).const_mul 2)
      fun η hη ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne η hη)))).sub
      (continuousOn_const.div (continuousOn_id.const_mul α₀)
        fun η hη ↦ mul_ne_zero hα₀.ne' (hne η hη))
  have ht3 : ContinuousOn
      (fun η ↦ Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η) (Set.Ici α₀) :=
    (((Real.continuousOn_log.comp (continuousOn_id.div_const α₀)
      fun η hη ↦ div_ne_zero (hne η hη) hα₀.ne').sub h2sq).sub continuousOn_const).add
      (continuousOn_const.div continuousOn_id hne)
  exact (((continuousOn_const.mul hexp).mul ht1).add
    ((continuousOn_const.mul hexp).mul ht2)).add ((continuousOn_const.mul (hexp.pow 2)).mul ht3)

/-- Monotonicity of `StefanJoule.tildePhi1Rep` on `[α₀, ∞)`. -/
theorem monotoneOn_tildePhi1Rep {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 ≤ Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    MonotoneOn (tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) (Set.Ici α₀) := by
  have hexp_mono : MonotoneOn (fun η ↦ Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)))
      (Set.Ici α₀) := fun η₁ hη₁ _ _ hle ↦ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ (hα₀.trans_le hη₁).le hle 2) _)
      (by positivity))
  have hexp_sq_mono : MonotoneOn
      (fun η ↦ Real.exp (a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ^ 2) (Set.Ici α₀) :=
    fun η₁ hη₁ η₂ hη₂ hle ↦ pow_le_pow_left₀ (Real.exp_pos _).le (hexp_mono hη₁ hη₂ hle) 2
  have hm1 := hexp_mono.mul (phiTerm1_monotoneOn hα₀) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ hη ↦ phiTerm1_nonneg hα₀ hη)
  have hm2 := hexp_mono.mul (phiTerm2_monotoneOn hα₀) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ hη ↦ phiTerm2_nonneg hα₀ hη)
  have hm3 := hexp_sq_mono.mul (phiTerm3_monotoneOn hα₀) (fun _ _ ↦ sq_nonneg _)
    (fun _ hη ↦ phiTerm3_nonneg hα₀ hη)
  rw [funext fun η ↦ tildePhi1Rep_def a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η]
  intro η₁ hη₁ η₂ hη₂ hle
  have h1 := mul_le_mul_of_nonneg_left (hm1 hη₁ hη₂ hle)
    (show 0 ≤ (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (hm2 hη₁ hη₂ hle)
    (show 0 ≤ (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M * Ltilde₁ / L_m ^ 2 + Ktilde₁ / L_m)
      by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hm3 hη₁ hη₂ hle)
    (show 0 ≤ (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) * (K_M / L_m) * a ^ 2 *
      (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) by positivity)
  dsimp only [Pi.mul_apply] at h1 h2 h3
  simp only [← mul_assoc] at h1 h2 h3
  exact add_le_add (add_le_add h1 h2) h3

/-- Repaired liquid-phase contraction factor $\varepsilon_1^{\mathrm{rep}}(z)$. -/
def epsilon1Rep (a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ) : ℝ :=
  2 * α₀ ^ 2 * Pstar * tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ z +
    tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z

/-- Defining formula for `StefanJoule.epsilon1Rep`. -/
theorem epsilon1Rep_def (a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ) :
    epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z =
      2 * α₀ ^ 2 * Pstar * tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ z +
        tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z := rfl

/-- For `α₀ ≠ 0`, `StefanJoule.epsilon1Rep` vanishes at `z = α₀`. -/
@[simp, grind =]
theorem epsilon1Rep_self {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ} (hα₀ : α₀ ≠ 0) :
    epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ α₀ = 0 := by
  simp [epsilon1Rep_def, tildePhi1Rep_self hα₀]

/-- Nonnegativity of `StefanJoule.epsilon1Rep` on `[α₀, ∞)`. -/
theorem epsilon1Rep_nonneg {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ}
    (hP : 0 ≤ Pstar) (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 ≤ Ltilde₁) (hKt : 0 ≤ Ktilde₁)
    (hα₀ : 0 < α₀) (hαz : α₀ ≤ z) :
    0 ≤ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z := by
  rw [epsilon1Rep_def]
  have h1 := tildeChi1_nonneg (a := a) hLm hNM hNt hLt hα₀ hαz
  have h2 := tildePhi1Rep_nonneg (a := a) (k := k) hLm hNM hKM hNt hLt hKt hα₀ hαz
  positivity

/-- Continuity of `StefanJoule.epsilon1Rep` on `[α₀, ∞)`. -/
theorem continuousOn_epsilon1Rep (a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ : ℝ)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) (Set.Ici α₀) := by
  rw [funext fun z ↦ epsilon1Rep_def a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z]
  exact ((continuousOn_tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ hα₀).const_mul _).add
    (continuousOn_tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ hα₀)

/-- Strict monotonicity of `StefanJoule.epsilon1Rep` on `[α₀, ∞)`. -/
theorem strictMonoOn_epsilon1Rep {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 ≤ N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    StrictMonoOn (epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) (Set.Ici α₀) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [epsilon1Rep_def, epsilon1Rep_def]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (strictMonoOn_tildeChi1 a hLm hNM hNt hLt hα₀ hz₁ hz₂ hlt)
      (by positivity))
    (monotoneOn_tildePhi1Rep (a := a) (k := k) hLm hNM hKM hNt hLt.le hKt hα₀ hz₁ hz₂ hlt.le)

/-- Divergence of `StefanJoule.epsilon1Rep` to `+∞` as `z → +∞`. -/
theorem tendsto_epsilon1Rep_atTop {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    Filter.Tendsto (epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀)
      Filter.atTop Filter.atTop := by
  have h1 := (tendsto_tildeChi1_atTop ha hLm hNM hNt hLt α₀).const_mul_atTop
    (show 0 < 2 * α₀ ^ 2 * Pstar by positivity)
  rw [funext fun z ↦ epsilon1Rep_def a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z]
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop α₀] with z hz
  have hphi := tildePhi1Rep_nonneg (a := a) (k := k) hLm hNM.le hKM hNt hLt.le hKt hα₀ hz
  linarith

/-- Unique existence of the liquid-phase contraction threshold $z > \alpha_0$ solving
$\varepsilon_1^{\mathrm{rep}}(z) = 1$. -/
theorem existsUnique_epsilon1Rep_eq_one {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    ∃! z, α₀ < z ∧ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z = 1 :=
  existsUnique_eq_one_of_strictMonoOn_tendsto
    (continuousOn_epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ hα₀)
    (strictMonoOn_epsilon1Rep hP hLm hNM.le hKM hNt hLt hKt hα₀)
    (by rw [epsilon1Rep_self hα₀.ne']; norm_num)
    (tendsto_epsilon1Rep_atTop ha hP hLm hNM hKM hNt hLt hKt hα₀)

/-- Unique contraction threshold $\bar{\xi}_1 > \alpha_0$ solving
$\varepsilon_1^{\mathrm{rep}}(\bar{\xi}_1) = 1$. -/
def xiBar1Rep (a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ) : ℝ :=
  Classical.epsilon fun z ↦
    α₀ < z ∧ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z = 1

/-- Defining formula for `StefanJoule.xiBar1Rep`. -/
theorem xiBar1Rep_def (a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ) :
    xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ =
      Classical.epsilon fun z ↦
        α₀ < z ∧ epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z = 1 := rfl

private lemma xiBar1Rep_spec {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    α₀ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ∧
      epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀
        (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) = 1 :=
  Classical.epsilon_spec
    (existsUnique_epsilon1Rep_eq_one ha hP hLm hNM hKM hNt hLt hKt hα₀).exists

/-- Strict positivity gap `α₀ < StefanJoule.xiBar1Rep`. -/
theorem xiBar1Rep_gt {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    α₀ < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ :=
  (xiBar1Rep_spec ha hP hLm hNM hKM hNt hLt hKt hα₀).1

/-- Defining equation `epsilon1Rep ... (xiBar1Rep ...) = 1`. -/
theorem epsilon1Rep_xiBar1Rep {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀) :
    epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀
      (xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) = 1 :=
  (xiBar1Rep_spec ha hP hLm hNM hKM hNt hLt hKt hα₀).2

/-- Below `StefanJoule.xiBar1Rep`, `StefanJoule.epsilon1Rep` is strictly less than `1`. -/
theorem epsilon1Rep_lt_one {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀)
    (hαz : α₀ ≤ z) (hz : z < xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀) :
    epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z < 1 := by
  have hgt := xiBar1Rep_gt (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀
  have h1 := epsilon1Rep_xiBar1Rep (k := k) ha hP hLm hNM hKM hNt hLt hKt hα₀
  exact (strictMonoOn_epsilon1Rep hP hLm hNM.le hKM hNt hLt hKt hα₀ hαz hgt.le hz).trans_eq h1

/-- Uniqueness characterization of `StefanJoule.xiBar1Rep`. -/
theorem xiBar1Rep_eq_of {a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z : ℝ}
    (ha : 0 < a) (hP : 0 < Pstar) (hLm : 0 < L_m) (hNM : 0 < N_M) (hKM : 0 ≤ K_M)
    (hNt : 0 ≤ Ntilde₁) (hLt : 0 < Ltilde₁) (hKt : 0 ≤ Ktilde₁) (hα₀ : 0 < α₀)
    (hαz : α₀ < z)
    (hz : epsilon1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ z = 1) :
    z = xiBar1Rep a k Pstar N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ :=
  (existsUnique_epsilon1Rep_eq_one ha hP hLm hNM hKM hNt hLt hKt hα₀).unique ⟨hαz, hz⟩
    (xiBar1Rep_spec ha hP hLm hNM hKM hNt hLt hKt hα₀)

end StefanJoule
end Papers.arxiv_2311_03165

end
