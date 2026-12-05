module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01781.FiniteSteepestDescent
public import Papers.arxiv_2305_01781.Superdifferential
public import Papers.arxiv_2305_01781.VariationalReduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Surrogate Branch Families and Steepest-Descent Slopes (`arXiv:2305.01781v1`, Section 8)

Steepest-descent slopes $\Psi(x, z)$ and $\Psi_P(x, z)$, pure-branch family
$\mathcal{I}$ (`template.tex:904`), Errata #3 counterexamples on $\{h_i = 0\}$ and $P_n[0, T]$
iterates (`errata_sec8_pureBranch_and_cn_counterexample`), and convexified surrogate family
$\mathcal{I}^*$ (`convBranchSurrogateTotal`, `convBranchSurrogateGrad`) with universal
majorization `totalGeneral_le_convBranchSurrogateTotal`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781


/-! ### $L^2$ pairing, steepest-descent slopes $\Psi(x, z)$ and $\Psi_P(x, z)$ -/

theorem memLp_piecewisePair {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    MemLp (fun t ↦ mkPhasePair (g.fst t) (g.snd t)) 2 (volume.restrict (Icc 0 T)) :=
  (isPiecewiseContinuousOn_mkPhasePair g.isPiecewiseContinuousOn_fst
    g.isPiecewiseContinuousOn_snd).memLp_two

/-- Canonical $L^2_n[0, T] \times L^2_n[0, T]$ representative of `g : PiecewisePairSpace n T`. -/
noncomputable def PiecewisePairSpace.l2Map {n : ℕ} {T : ℝ} :
    PiecewisePairSpace n T →ₗ[ℝ] IntervalL2 n T where
  toFun g := (memLp_piecewisePair g).toLp fun t ↦ mkPhasePair (g.fst t) (g.snd t)
  map_add' u v := by
    ext1
    filter_upwards [(memLp_piecewisePair u).coeFn_toLp, (memLp_piecewisePair v).coeFn_toLp,
      (memLp_piecewisePair (u + v)).coeFn_toLp,
      Lp.coeFn_add ((memLp_piecewisePair u).toLp _) ((memLp_piecewisePair v).toLp _)]
      with t hu hv huv hadd
    rw [huv, hadd, Pi.add_apply, hu, hv]
    simp [PiecewisePairSpace.fst_add, PiecewisePairSpace.snd_add]
  map_smul' c u := by
    ext1
    filter_upwards [(memLp_piecewisePair u).coeFn_toLp,
      (memLp_piecewisePair (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_piecewisePair u).toLp _)] with t hu hcu hsmul
    rw [RingHom.id_apply, hcu, hsmul, Pi.smul_apply, hu]
    simp [PiecewisePairSpace.fst_smul, PiecewisePairSpace.snd_smul]

theorem PiecewisePairSpace.l2Map_eq_toLp {n : ℕ} {T : ℝ} (g : PiecewisePairSpace n T) :
    g.l2Map = (memLp_piecewisePair g).toLp fun t ↦ mkPhasePair (g.fst t) (g.snd t) := by
  rfl

theorem inner_toLp_l2Map {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : ℝ → PhasePair n}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) (g : PiecewisePairSpace n T) :
    ⟪hw.toLp w, g.l2Map⟫ =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  rw [g.l2Map_eq_toLp]
  filter_upwards [hw.coeFn_toLp, (memLp_piecewisePair g).coeFn_toLp] with t hwt hgt
  rw [hwt, hgt, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]

/-- Canonical inclusion $C_n[0, T] \times P_n[0, T] \hookrightarrow
P_n[0, T] \times P_n[0, T]$. -/
noncomputable def StateControlSpace.toPiecewisePairSpace {n : ℕ} {T : ℝ}
    (g : StateControlSpace n T) : PiecewisePairSpace n T :=
  PiecewisePairSpace.mkPair g.fst g.snd
    (isPiecewiseContinuousOn_of_continuousOn g.continuousOn_fst) g.isPiecewiseContinuousOn_snd

@[simp] theorem StateControlSpace.fst_toPiecewisePairSpace {n : ℕ} {T : ℝ}
    (g : StateControlSpace n T) : g.toPiecewisePairSpace.fst = g.fst :=
  PiecewisePairSpace.fst_mkPair _ _ _ _

@[simp] theorem StateControlSpace.snd_toPiecewisePairSpace {n : ℕ} {T : ℝ}
    (g : StateControlSpace n T) : g.toPiecewisePairSpace.snd = g.snd :=
  PiecewisePairSpace.snd_mkPair _ _ _ _

/-- Compatibility of the $L^2$ representatives on `StateControlSpace` and
`PiecewisePairSpace`. -/
theorem StateControlSpace.l2Map_toPiecewisePairSpace {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (g : StateControlSpace n T) : g.toPiecewisePairSpace.l2Map = g.toLp2CLM := by
  let u : IntervalL2 n T := g.toLp2CLM
  let gp : IntervalL2 n T := g.toPiecewisePairSpace.l2Map
  have hu : MemLp (u : ℝ → PhasePair n) 2 (volume.restrict (Icc 0 T)) := Lp.memLp u
  have hu_eq : u = hu.toLp u := (Lp.toLp_coeFn u hu).symm
  have h1 : ⟪u, u⟫ =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫) := by
    conv_lhs => rw [← l2ToWeakDual_apply, hu_eq]
    exact l2ToWeakDual_apply_integral hT hu g
  have h2 : ⟪u, gp⟫ =
      ∫ t in (0 : ℝ)..T, (⟪phaseFst (u t), g.fst t⟫ + ⟪phaseSnd (u t), g.snd t⟫) := by
    calc ⟪u, gp⟫ = ⟪hu.toLp u, g.toPiecewisePairSpace.l2Map⟫ := by rw [← hu_eq]
      _ = _ := by rw [inner_toLp_l2Map hT hu g.toPiecewisePairSpace]; simp
  have h3 : ⟪gp, u⟫ = ⟪gp, gp⟫ := by
    have hA : l2ToWeakDual gp g =
        ∫ t in (0 : ℝ)..T, (⟪g.fst t, g.fst t⟫ + ⟪g.snd t, g.snd t⟫) := by
      have hl2 : gp = (memLp_piecewisePair g.toPiecewisePairSpace).toLp _ := rfl
      rw [hl2, l2ToWeakDual_apply_integral hT _ g]; simp
    have hB : ⟪gp, gp⟫ = ∫ t in (0 : ℝ)..T, (⟪g.fst t, g.fst t⟫ + ⟪g.snd t, g.snd t⟫) := by
      have hb := inner_toLp_l2Map hT (memLp_piecewisePair g.toPiecewisePairSpace)
        g.toPiecewisePairSpace
      change ⟪gp, gp⟫ = _ at hb
      simpa only [StateControlSpace.fst_toPiecewisePairSpace,
        StateControlSpace.snd_toPiecewisePairSpace, phaseFst_mkPhasePair,
        phaseSnd_mkPhasePair] using hb
    rw [← l2ToWeakDual_apply, hA, hB]
  have hsq : ‖gp - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith [real_inner_comm u gp]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- $L^2$ norm preservation along `StateControlSpace.toPiecewisePairSpace`. -/
theorem StateControlSpace.norm_l2Map_toPiecewisePairSpace {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (g : StateControlSpace n T) : ‖g.toPiecewisePairSpace.l2Map‖ = ‖g‖ := by
  rw [g.l2Map_toPiecewisePairSpace hT, g.norm_toLp2CLM]

/-- Right-hand directional derivative $\frac{\partial I(x, z)}{\partial g}$ on
$C_n[0, T] \times P_n[0, T]$. -/
noncomputable def functionalRightDirDeriv {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (g : StateControlSpace n T) : ℝ :=
  rightDirDeriv
    (fun u : StateControlSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t)) 0 g

theorem functionalRightDirDeriv_def {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (g : StateControlSpace n T) :
    functionalRightDirDeriv I x z g =
      rightDirDeriv
        (fun u : StateControlSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
        0 g := by rfl

/-- Right-hand directional derivative $\frac{\partial I(x, z)}{\partial g}$ on
$P_n[0, T] \times P_n[0, T]$. -/
noncomputable def piecewiseRightDirDeriv {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (g : PiecewisePairSpace n T) : ℝ :=
  rightDirDeriv
    (fun u : PiecewisePairSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t)) 0 g

theorem piecewiseRightDirDeriv_def {n : ℕ} {T : ℝ}
    (I : (ℝ → PhaseVec n) → (ℝ → PhaseVec n) → ℝ) (x z : ℝ → PhaseVec n)
    (g : PiecewisePairSpace n T) :
    piecewiseRightDirDeriv I x z g =
      rightDirDeriv
        (fun u : PiecewisePairSpace n T ↦ I (fun t ↦ x t + u.fst t) (fun t ↦ z t + u.snd t))
        0 g := by rfl

/-- Steepest-descent directional slope $\Psi(x, z)$ on $C_n[0, T] \times P_n[0, T]$. -/
noncomputable def totalGeneralSteepestSlope {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : ℝ :=
  sInf ((functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
    Metric.sphere (0 : StateControlSpace n T) 1)

theorem totalGeneralSteepestSlope_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalGeneralSteepestSlope T A k aBar f x₀ J xT s x z =
      sInf ((functionalRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
        Metric.sphere (0 : StateControlSpace n T) 1) := by rfl

/-- Steepest-descent directional slope $\Psi_P(x, z)$ on $P_n[0, T] \times P_n[0, T]$. -/
noncomputable def totalGeneralPiecewiseSteepestSlope {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : ℝ :=
  sInf ((piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
    {g : PiecewisePairSpace n T | ‖g.l2Map‖ = 1})

theorem totalGeneralPiecewiseSteepestSlope_def {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    totalGeneralPiecewiseSteepestSlope T A k aBar f x₀ J xT s x z =
      sInf ((piecewiseRightDirDeriv (totalGeneral T A k aBar f x₀ J xT s) x z) ''
        {g : PiecewisePairSpace n T | ‖g.l2Map‖ = 1}) := by rfl

theorem unit_sphere_stateControl_nonempty {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T) :
    (Metric.sphere (0 : StateControlSpace n T) 1).Nonempty := by
  let e₀ : PhaseVec n := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let g_raw : StateControlSpace n T := StateControlSpace.mkPair (fun _ ↦ e₀) 0
    continuousOn_const (isPiecewiseContinuousOn_const 0 0 T)
  have hnorm_ne : ‖g_raw‖ ≠ 0 := fun h0 ↦ by
    have hclm0 : g_raw.toLp2CLM = 0 := norm_eq_zero.mp (by rwa [StateControlSpace.norm_toLp2CLM])
    have hin := l2ToWeakDual_apply_integral hT.le
      ((isPiecewiseContinuousOn_const (mkPhasePair e₀ 0) 0 T).memLp_two) g_raw
    rw [l2ToWeakDual_apply, hclm0, inner_zero_right] at hin
    have hcongr : (fun t ↦ ⟪phaseFst (mkPhasePair e₀ 0), g_raw.fst t⟫ +
        ⟪phaseSnd (mkPhasePair e₀ 0), g_raw.snd t⟫) = fun _ ↦ (n : ℝ) := by
      ext t; simp [g_raw, e₀, EuclideanSpace.norm_sq_eq]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hin
    linarith [mul_pos hT (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)]
  refine ⟨‖g_raw‖⁻¹ • g_raw, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ hnorm_ne]

theorem unit_l2Map_piecewisePair_nonempty {n : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T) :
    {g : PiecewisePairSpace n T | ‖g.l2Map‖ = 1}.Nonempty := by
  obtain ⟨g, hg⟩ := unit_sphere_stateControl_nonempty (n := n) hT
  exact ⟨g.toPiecewisePairSpace, by
    simpa [Metric.mem_sphere, dist_zero_right, g.norm_l2Map_toPiecewisePairSpace hT.le] using hg⟩

/-- Necessary minimum condition $\Psi(x^*, z^*) \ge 0$ (`template.tex:891`) on
$C_n[0, T] \times P_n[0, T]$. -/
theorem totalGeneralSteepestSlope_nonneg_of_isMin {n m r : ℕ} [NeZero n] {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {xStar zStar : ℝ → PhaseVec n} (hx : ContinuousOn xStar (Icc 0 T))
    (hz : IsPiecewiseContinuousOn zStar 0 T)
    (hmin : ∀ x' z' : ℝ → PhaseVec n, ContinuousOn x' (Icc 0 T) →
      IsPiecewiseContinuousOn z' 0 T →
      totalGeneral T A k aBar f x₀ J xT s xStar zStar ≤
        totalGeneral T A k aBar f x₀ J xT s x' z') :
    0 ≤ totalGeneralSteepestSlope T A k aBar f x₀ J xT s xStar zStar := by
  have hsup := hasFunctionalSuperdiffAt_totalGeneral hT.le A k ha hf x₀ J xT hs hx hz
  rw [hasFunctionalSuperdiffAt_def] at hsup; rw [totalGeneralSteepestSlope]
  refine le_csInf ((unit_sphere_stateControl_nonempty (n := n) hT).image _) ?_
  rintro _ ⟨g, _, rfl⟩; obtain ⟨_, hd, _⟩ := hsup.2.2.2 g
  rw [functionalRightDirDeriv, hd.rightDirDeriv_eq]
  refine nonneg_of_isMin_of_hasRightDirDerivAt (fun α _ ↦ ?_) hd
  simpa only [zero_add, StateControlSpace.fst_zero, StateControlSpace.snd_zero, Pi.zero_apply,
    add_zero] using hmin _ _
    (by rw [StateControlSpace.fst_smul]
        exact hx.add (continuousOn_const.smul g.continuousOn_fst))
    (by rw [StateControlSpace.snd_smul]; exact hz.add (g.isPiecewiseContinuousOn_snd.smul α))

/-! ### Pure-branch family $\mathcal{I}$, Errata #3, and convexified $\mathcal{I}^*$ -/

/-- Single-branch coordinate support expression (`template.tex:904`). -/
noncomputable def pureBranchSupportCoord {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : (i : Fin n) → (j : Fin r) → Fin (k j)) (i : Fin n) (x : PhaseVec n) (ψ : ℝ) : ℝ :=
  ψ * matrixRowDot A i x + ∑ j : Fin r, aBar i j * (f i j (b i j) x * ψ)

/-- Single-branch directional excess $\ell_{i, b}(\psi, x, z)$ (`template.tex:904`). -/
noncomputable def pureBranchEll {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : (i : Fin n) → (j : Fin r) → Fin (k j)) (i : Fin n) (ψ : ℝ) (x z : PhaseVec n) : ℝ :=
  z i * ψ - pureBranchSupportCoord A aBar f b i x ψ

/-- Single-branch coordinate violation $h_{i, b}(x, z)$ (`template.tex:904`). -/
noncomputable def pureBranchHCoord {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : (i : Fin n) → (j : Fin r) → Fin (k j)) (i : Fin n) (x z : PhaseVec n) : ℝ :=
  max 0 (max (pureBranchEll A aBar f b i 1 x z) (pureBranchEll A aBar f b i (-1) x z))

/-- Single-branch vector violation $h_b(x, z) \in \mathbb{R}^n$ (`template.tex:904`). -/
noncomputable def pureBranchHVec {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : (i : Fin n) → (j : Fin r) → Fin (k j)) (x z : PhaseVec n) : PhaseVec n :=
  WithLp.toLp 2 fun i ↦ pureBranchHCoord A aBar f b i x z

@[simp] theorem pureBranchHVec_apply {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : (i : Fin n) → (j : Fin r) → Fin (k j)) (x z : PhaseVec n) (i : Fin n) :
    pureBranchHVec A aBar f b x z i = pureBranchHCoord A aBar f b i x z := by rfl

/-- Piecewise pure-branch inclusion penalty over $t_0, \dots, t_m$ (`template.tex:904`). -/
noncomputable def pureBranchPhi {n r : ℕ} (m : ℕ) (t : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : ℕ → (i : Fin n) → (j : Fin r) → Fin (k j)) (x z : ℝ → PhaseVec n) : ℝ :=
  ∑ s ∈ Finset.range m,
    2⁻¹ * ∫ τ in t s..t (s + 1), ‖pureBranchHVec A aBar f (b s) (x τ) (z τ)‖ ^ 2

/-- Pure-branch total functional $\hat I \in \mathcal{I}$ (`template.tex:904`). -/
noncomputable def pureBranchTotal {n m_surf r : ℕ} (T : ℝ) (m : ℕ) (t : ℕ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (b : ℕ → (i : Fin n) → (j : Fin r) → Fin (k j)) (x₀ : PhaseVec n) (J : Finset (Fin n))
    (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m_surf) (x z : ℝ → PhaseVec n) : ℝ :=
  pureBranchPhi m t A aBar f b x z + chiFunctional T x₀ J xT z +
    omegaFunctional T s x + upsilonFunctional T x₀ x z

private lemma bounded_closedBall_image {E F : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [SeminormedAddCommGroup F] {G : E → F} (hG : Continuous G) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (0 : E) R, ‖G y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp
    ((isCompact_closedBall (0 : E) R).image hG).isBounded
  exact ⟨max C 0, le_max_right C 0, fun y hy ↦
    (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left C 0)⟩

private lemma cont_phaseFst {n : ℕ} : Continuous (phaseFst : PhasePair n → PhaseVec n) :=
  (ContinuousLinearMap.fst ℝ _ _).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous

private lemma cont_phaseSnd {n : ℕ} : Continuous (phaseSnd : PhasePair n → PhaseVec n) :=
  (ContinuousLinearMap.snd ℝ _ _).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PhaseVec n) (PhaseVec n)).continuous

private lemma cont_finset_sum_loc {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cont_ellGeneral {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, Continuous (f i j p)) (i : Fin n) (ψ : ℝ) :
    Continuous fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p) := by
  have h1 : (fun p : PhasePair n ↦ ellGeneral A k aBar f i ψ (phaseFst p) (phaseSnd p)) =
      fun p ↦ phaseSnd p i * ψ - (ψ * ⟪matrixRowVec A i, phaseFst p⟫ +
        ∑ j : Fin r, aBar i j * Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (k j) ↦ f i j q (phaseFst p) * ψ) := by
    ext p; rw [ellGeneral_def, generalSupportCoord_def, inner_matrixRowVec]
  rw [h1]; exact (((EuclideanSpace.proj i).continuous.comp cont_phaseSnd).mul continuous_const).sub
    ((continuous_const.mul (continuous_const.inner cont_phaseFst)).add
      (cont_finset_sum_loc Finset.univ fun j _ ↦ continuous_const.mul
        (Continuous.finset_sup'_apply Finset.univ_nonempty fun q _ ↦
          ((hf i j q).comp cont_phaseFst).mul continuous_const)))

private lemma cont_hGeneralVec_norm_sq {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    [∀ j, NeZero (k j)] (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, Continuous (f i j p)) :
    Continuous fun p : PhasePair n ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2 := by
  have heq : (fun p : PhasePair n ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2) =
      fun p ↦ ∑ i : Fin n, max 0 (max (ellGeneral A k aBar f i 1 (phaseFst p) (phaseSnd p))
        (ellGeneral A k aBar f i (-1) (phaseFst p) (phaseSnd p))) ^ 2 := by
    ext p; simp [EuclideanSpace.norm_sq_eq, hGeneralCoord_def]
  rw [heq]; exact cont_finset_sum_loc Finset.univ fun i _ ↦ (continuous_const.max
    ((cont_ellGeneral A k aBar hf i 1).max (cont_ellGeneral A k aBar hf i (-1)))).pow 2

private lemma ii_piecewise_comp {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {T a b : ℝ} (Q : E → ℝ) (hQ : Continuous Q) (y : ℝ → E)
    (hy : IsPiecewiseContinuousOn y 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    IntervalIntegrable (fun τ ↦ Q (y τ)) volume a b := by
  obtain ⟨M, _, hM⟩ := hy.exists_norm_le
  obtain ⟨C, _, hC⟩ := bounded_closedBall_image hQ M
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  refine (memLp_top_of_bound ((hQ.comp_aestronglyMeasurable hy.aestronglyMeasurable).mono_measure
    (Measure.restrict_mono hsub le_rfl)) C ?_).integrable le_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact hC (y τ) (mem_closedBall_zero_iff.mpr (hM τ (hsub hτ)))

/-- Majorization $I(x, z) \le \hat I(x, z)$ for every pure-branch functional
$\hat I \in \mathcal{I}$ (`template.tex:904, 990`). -/
theorem totalGeneral_le_pureBranchTotal {n m_surf r : ℕ} {T : ℝ} (m : ℕ) {t : ℕ → ℝ}
    (ht0 : t 0 = 0) (htT : t m = T) (ht_mono : Monotone t) (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, Continuous (f i j p)) (b : ℕ → (i : Fin n) → (j : Fin r) → Fin (k j))
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m_surf)
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    totalGeneral T A k aBar f x₀ J xT s x z ≤
      pureBranchTotal T m t A aBar f b x₀ J xT s x z := by
  have hphi : phiGeneral T A k aBar f x z ≤ pureBranchPhi m t A aBar f b x z := by
    rw [phiGeneral_def, pureBranchPhi, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let p_fn : ℝ → PhasePair n := fun τ ↦ mkPhasePair (x τ) (z τ)
    have hp_pc := isPiecewiseContinuousOn_mkPhasePair hx hz
    let Qh : PhasePair n → ℝ := fun p ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2
    have hQh := cont_hGeneralVec_norm_sq A k aBar hf
    have ht_mem : ∀ s : ℕ, s ≤ m → t s ∈ Icc 0 T := fun s hs ↦
      ⟨ht0 ▸ ht_mono (Nat.zero_le s), htT ▸ ht_mono hs⟩
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun τ ↦ Qh (p_fn τ)) (a := t) (n := m) fun s hs ↦
        ii_piecewise_comp Qh hQh p_fn hp_pc (ht_mem s hs.le) (ht_mem (s + 1) hs)
          (ht_mono (Nat.le_succ s))
    rw [ht0, htT] at hadj; change (∫ τ in (0 : ℝ)..T, Qh (p_fn τ)) ≤ _; rw [← hadj]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs_lt : s < m := Finset.mem_range.mp hs
    let Qb : PhasePair n → ℝ :=
      fun p ↦ ‖pureBranchHVec A aBar f (b s) (phaseFst p) (phaseSnd p)‖ ^ 2
    have hQb : Continuous Qb := by
      have heq : Qb = fun p ↦ ∑ i : Fin n, max 0 (max (pureBranchEll A aBar f (b s) i 1
          (phaseFst p) (phaseSnd p)) (pureBranchEll A aBar f (b s) i (-1) (phaseFst p)
            (phaseSnd p))) ^ 2 := by
        ext p; simp [Qb, EuclideanSpace.norm_sq_eq, pureBranchHCoord, pureBranchHVec]
      rw [heq]; refine cont_finset_sum_loc Finset.univ fun i _ ↦ (continuous_const.max ?_).pow 2
      have hell : ∀ ψ : ℝ, Continuous fun p : PhasePair n ↦
          pureBranchEll A aBar f (b s) i ψ (phaseFst p) (phaseSnd p) := fun ψ ↦ by
        have h1 : (fun p : PhasePair n ↦
            pureBranchEll A aBar f (b s) i ψ (phaseFst p) (phaseSnd p)) = fun p ↦
            phaseSnd p i * ψ - (ψ * ⟪matrixRowVec A i, phaseFst p⟫ +
              ∑ j : Fin r, aBar i j * (f i j (b s i j) (phaseFst p) * ψ)) := by
          ext p; simp [pureBranchEll, pureBranchSupportCoord]
        rw [h1]; exact (((EuclideanSpace.proj i).continuous.comp cont_phaseSnd).mul
          continuous_const).sub ((continuous_const.mul (continuous_const.inner cont_phaseFst)).add
            (cont_finset_sum_loc Finset.univ fun j _ ↦ continuous_const.mul
              (((hf i j (b s i j)).comp cont_phaseFst).mul continuous_const)))
      exact (hell 1).max (hell (-1))
    refine intervalIntegral.integral_mono_on (ht_mono (Nat.le_succ s))
      (ii_piecewise_comp Qh hQh p_fn hp_pc (ht_mem s hs_lt.le) (ht_mem (s + 1) hs_lt)
        (ht_mono (Nat.le_succ s)))
      (ii_piecewise_comp Qb hQb p_fn hp_pc (ht_mem s hs_lt.le) (ht_mem (s + 1) hs_lt)
        (ht_mono (Nat.le_succ s))) fun τ _ ↦ ?_
    simp only [Qh, p_fn, phaseFst_mkPhasePair, phaseSnd_mkPhasePair, EuclideanSpace.norm_sq_eq,
      hGeneralVec_apply, pureBranchHVec_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hell : ∀ ψ : ℝ, ellGeneral A k aBar f i ψ (x τ) (z τ) ≤
        pureBranchEll A aBar f (b s) i ψ (x τ) (z τ) := fun ψ ↦ by
      rw [ellGeneral_def, generalSupportCoord_def]
      dsimp only [pureBranchEll, pureBranchSupportCoord]
      linarith [Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup'
          (f := fun p : Fin (k j) ↦ f i j p (x τ) * ψ) (Finset.mem_univ (b s i j))) (ha i j)]
    have hcoord : hGeneralCoord A k aBar f i (x τ) (z τ) ≤
        pureBranchHCoord A aBar f (b s) i (x τ) (z τ) := by
      rw [hGeneralCoord_def]; exact max_le_max_left 0 (max_le_max (hell 1) (hell (-1)))
    have hnn : 0 ≤ hGeneralCoord A k aBar f i (x τ) (z τ) := by
      rw [hGeneralCoord_def]; exact le_max_left 0 _
    nlinarith
  rw [totalGeneral_def, pureBranchTotal]; linarith

/-- Errata #3 counterexamples (`template.tex:904, 987` and `template.tex:893–896`). -/
theorem errata_sec8_pureBranch_and_cn_counterexample :
    let k₂ : Fin 1 → ℕ := fun _ ↦ 2
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let aBar₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let f₂ : (i : Fin 1) → (j : Fin 1) → Fin (k₂ j) → PhaseVec 1 → ℝ :=
      fun _ _ p _ ↦ if p = 0 then 1 else -1
    let s₀ : PhaseVec 1 → PhaseVec 1 := 0
    totalGeneral 1 A₀ k₂ aBar₁ f₂ 0 ∅ 0 s₀ 0 0 = 0 ∧
      (∀ (m : ℕ) (t : ℕ → ℝ) (b : ℕ → (i : Fin 1) → (j : Fin 1) → Fin (k₂ j)),
        t 0 = 0 → t m = 1 → pureBranchTotal 1 m t A₀ aBar₁ f₂ b 0 ∅ 0 s₀ 0 0 = 2⁻¹) ∧
      (ContinuousOn (0 : ℝ → ℝ) (Icc 0 1) ∧ IsPiecewiseContinuousOn toyNextIter 0 1 ∧
        ¬ ContinuousOn toyNextIter (Icc 0 1)) := by
  refine ⟨?_, ?_, continuousOn_const, ?_, ?_⟩
  · have hh0 : hGeneralVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (r := 1) (fun _ ↦ 2) (fun _ _ ↦ 1)
        (fun _ _ (p : Fin 2) _ ↦ if p = 0 then (1 : ℝ) else -1) 0 0 = 0 := by
      ext i; fin_cases i
      simp only [hGeneralVec_apply, hGeneralCoord_def, ellGeneral_def, generalSupportCoord_def,
        matrixRowDot_zero, mul_zero, one_mul, Finset.univ_unique, Finset.sum_singleton]
      have hs : ∀ σ : ℝ, |σ| = 1 → (Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin 2 ↦ (if p = 0 then (1 : ℝ) else -1) * σ) = 1 := fun σ hσ ↦ le_antisymm
        (Finset.sup'_le _ _ fun p _ ↦ by
          fin_cases p <;> rcases abs_eq (zero_le_one' ℝ) |>.mp hσ with rfl | rfl <;> norm_num)
        (by rcases abs_eq (zero_le_one' ℝ) |>.mp hσ with rfl | rfl
            · exact le_trans (by norm_num) (Finset.le_sup' (f := fun p : Fin 2 ↦
                (if p = 0 then (1 : ℝ) else -1) * 1) (Finset.mem_univ 0))
            · exact le_trans (by norm_num) (Finset.le_sup' (f := fun p : Fin 2 ↦
                (if p = 0 then (1 : ℝ) else -1) * (-1)) (Finset.mem_univ 1)))
      rw [hs 1 (by norm_num), hs (-1) (by norm_num)]; norm_num
    rw [totalGeneral_def, phiGeneral_def, chiFunctional_def, omegaFunctional_def,
      upsilonFunctional_def]; simp [hh0]
  · intro m t b ht0 ht1
    have hnorm1 : ∀ s : ℕ, ‖pureBranchHVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (r := 1)
        (k := fun _ ↦ 2) (fun _ _ ↦ 1) (fun _ _ (p : Fin 2) _ ↦ if p = 0 then (1 : ℝ) else -1)
        (b s) 0 0‖ ^ 2 = 1 := fun s ↦ by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique]
      simp only [Finset.sum_singleton, pureBranchHVec_apply, pureBranchHCoord, pureBranchEll,
        pureBranchSupportCoord, matrixRowDot_zero, mul_zero, one_mul, Finset.univ_unique,
        Real.norm_eq_abs, sq_abs]
      match b s 0 0 with | ⟨0, _⟩ => norm_num | ⟨1, _⟩ => norm_num
    have hphi : pureBranchPhi m t (0 : Matrix (Fin 1) (Fin 1) ℝ) (r := 1) (k := fun _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ (p : Fin 2) _ ↦ if p = 0 then (1 : ℝ) else -1) b 0 0 = 2⁻¹ := by
      rw [pureBranchPhi, ← Finset.mul_sum]; simp only [Pi.zero_apply]
      have hsum : ∑ s ∈ Finset.range m, ∫ τ in t s..t (s + 1),
          ‖pureBranchHVec (0 : Matrix (Fin 1) (Fin 1) ℝ) (r := 1) (k := fun _ ↦ 2) (fun _ _ ↦ 1)
            (fun _ _ (p : Fin 2) _ ↦ if p = 0 then (1 : ℝ) else -1) (b s) 0 0‖ ^ 2 =
          ∑ s ∈ Finset.range m, (t (s + 1) - t s) :=
        Finset.sum_congr rfl fun s _ ↦ by
          simp_rw [hnorm1]; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [hsum, Finset.sum_range_sub, ht1, ht0, sub_zero, mul_one]
    rw [pureBranchTotal, hphi]
    simp [chiFunctional_def, omegaFunctional_def, upsilonFunctional_def]
  · rw [toyNextIter_def]; exact isPiecewiseContinuousOn_toyDirG
  · rw [toyNextIter_def]; exact not_continuousOn_toyDirG

/-! ### Repaired convexified surrogate family $\mathcal{I}^*$ and Lemma 8.3 -/

/-- Valid measurable sign curve $\psi_i(t) \in \{-1, 1\}$ for convexified surrogate branches. -/
def IsBranchSignCurve (n : ℕ) (ψ : Fin n → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, Measurable (ψ i) ∧ ∀ t : ℝ, ψ i t = 1 ∨ ψ i t = -1

theorem isBranchSignCurve_def (n : ℕ) (ψ : Fin n → ℝ → ℝ) :
    IsBranchSignCurve n ψ ↔ ∀ i : Fin n, Measurable (ψ i) ∧ ∀ t : ℝ, ψ i t = 1 ∨ ψ i t = -1 :=
  Iff.rfl

/-- Valid measurable simplex weights $\lambda_{i, j, p}(t) \ge 0$,
$\sum_p \lambda_{i, j, p}(t) = 1$. -/
def IsSimplexBranchWeights {n r : ℕ} (k : Fin r → ℕ)
    (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ) : Prop :=
  (∀ i j p, Measurable (lam i j p)) ∧ (∀ i j p t, 0 ≤ lam i j p t) ∧
    (∀ i j t, ∑ p : Fin (k j), lam i j p t = 1)

theorem isSimplexBranchWeights_def {n r : ℕ} (k : Fin r → ℕ)
    (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ) :
    IsSimplexBranchWeights k lam ↔
      (∀ i j p, Measurable (lam i j p)) ∧ (∀ i j p t, 0 ≤ lam i j p t) ∧
        (∀ i j t, ∑ p : Fin (k j), lam i j p t = 1) :=
  Iff.rfl

/-- Convexified surrogate excess $\tilde\ell_{i, \psi, \lambda}(t, x, z)$. -/
noncomputable def convBranchEll {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (i : Fin n) (t : ℝ) (y w : PhaseVec n) : ℝ :=
  w i * ψ i t - (ψ i t * matrixRowDot A i y +
    ∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p y * ψ i t)

theorem convBranchEll_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (i : Fin n) (t : ℝ) (y w : PhaseVec n) :
    convBranchEll A aBar f ψ lam i t y w = w i * ψ i t - (ψ i t * matrixRowDot A i y +
      ∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p y * ψ i t) := by rfl

/-- Convexified surrogate inclusion penalty $\hat\varphi_{\psi, \lambda}(x, z)$. -/
noncomputable def convBranchSurrogatePhi {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x z : ℝ → PhaseVec n) : ℝ :=
  2⁻¹ * ∫ t in (0 : ℝ)..T, ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) ^ 2

theorem convBranchSurrogatePhi_def {n r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x z : ℝ → PhaseVec n) :
    convBranchSurrogatePhi T A aBar f ψ lam x z =
      2⁻¹ * ∫ t in (0 : ℝ)..T, ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) ^ 2 := by
  rfl

/-- Convexified surrogate total functional $\hat I_{\psi, \lambda} \in \mathcal{I}^*$. -/
noncomputable def convBranchSurrogateTotal {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : ℝ :=
  convBranchSurrogatePhi T A aBar f ψ lam x z + chiFunctional T x₀ J xT z +
    omegaFunctional T s x + upsilonFunctional T x₀ x z

theorem convBranchSurrogateTotal_def {n m r : ℕ} (T : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) :
    convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s x z =
      convBranchSurrogatePhi T A aBar f ψ lam x z + chiFunctional T x₀ J xT z +
        omegaFunctional T s x + upsilonFunctional T x₀ x z := by rfl

/-- Pointwise gradient curve of $\hat\varphi_{\psi, \lambda}$ in
$\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def convBranchPhiGradCurve {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x z : ℝ → PhaseVec n) (t : ℝ) : PhasePair n :=
  ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) •
    mkPhasePair (-(ψ i t • matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j),
        (-aBar i j * ψ i t * lam i j p t) •
          (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)))
      (ψ i t • phaseBasis i)

theorem convBranchPhiGradCurve_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x z : ℝ → PhaseVec n) (t : ℝ) :
    convBranchPhiGradCurve A aBar f ψ lam x z t =
      ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) •
        mkPhasePair (-(ψ i t • matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j),
            (-aBar i j * ψ i t * lam i j p t) •
              (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t)))
          (ψ i t • phaseBasis i) := by rfl

/-- Pointwise gradient curve of $\hat I_{\psi, \lambda} \in \mathcal{I}^*$. -/
noncomputable def convBranchSurrogateGradCurve {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) (t : ℝ) : PhasePair n :=
  convBranchPhiGradCurve A aBar f ψ lam x z t +
    chiGradCurve T x₀ J xT z t + omegaGradCurve s x t + upsilonGradCurve T x₀ x z t

theorem convBranchSurrogateGradCurve_def {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) (t : ℝ) :
    convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z t =
      convBranchPhiGradCurve A aBar f ψ lam x z t +
        chiGradCurve T x₀ J xT z t + omegaGradCurve s x t +
        upsilonGradCurve T x₀ x z t := by rfl

/-- $L^2_n[0, T] \times L^2_n[0, T]$ gradient $\nabla \hat I_{\psi, \lambda}(x, z)$ in
$\mathcal{I}^*$. -/
noncomputable def convBranchSurrogateGrad {n m r : ℕ} (T : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    (f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ)
    (ψ : Fin n → ℝ → ℝ) (lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) (x z : ℝ → PhaseVec n) : IntervalL2 n T := by
  classical
  exact if h : MemLp (convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z) 2
      (volume.restrict (Icc 0 T))
    then h.toLp (convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z) else 0

theorem convBranchSurrogateGrad_eq_toLp {n m r : ℕ} {T : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {k : Fin r → ℕ} (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ}
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    (s : PhaseVec n → PhaseVec m) {x z : ℝ → PhaseVec n}
    (h : MemLp (convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z) 2
      (volume.restrict (Icc 0 T))) :
    convBranchSurrogateGrad T A aBar f ψ lam x₀ J xT s x z =
      h.toLp (convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z) := by
  classical
  simp only [convBranchSurrogateGrad, h, ↓reduceDIte]

private lemma norm_phaseFst_le {n : ℕ} (p : PhasePair n) : ‖phaseFst p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_phasePair p, norm_nonneg (phaseFst p), norm_nonneg p, sq_nonneg ‖phaseSnd p‖]

private lemma norm_phaseSnd_le {n : ℕ} (p : PhasePair n) : ‖phaseSnd p‖ ≤ ‖p‖ := by
  nlinarith [norm_sq_phasePair p, norm_nonneg (phaseSnd p), norm_nonneg p, sq_nonneg ‖phaseFst p‖]

private lemma norm_mkPhasePair_le {n : ℕ} (a b : PhaseVec n) : ‖mkPhasePair a b‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq := norm_sq_phasePair (mkPhasePair a b); simp at hsq
  nlinarith [norm_nonneg (mkPhasePair a b), norm_nonneg a, norm_nonneg b]

private lemma inner_toDual_symm {n : ℕ} (L : PhaseVec n →L[ℝ] ℝ) (v : PhaseVec n) :
    ⟪(InnerProductSpace.toDual ℝ (PhaseVec n)).symm L, v⟫ = L v := by
  change (InnerProductSpace.toDual ℝ (PhaseVec n)
    ((InnerProductSpace.toDual ℝ (PhaseVec n)).symm L)) v = L v
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma phaseFst_sum {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → PhasePair n) :
    phaseFst (∑ i ∈ s, v i) = ∑ i ∈ s, phaseFst (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma phaseSnd_sum {ι : Type*} {n : ℕ} (s : Finset ι) (v : ι → PhasePair n) :
    phaseSnd (∑ i ∈ s, v i) = ∑ i ∈ s, phaseSnd (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his, ih]

private lemma pp_fst_sub {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u - v).fst = u.fst - v.fst := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, PiecewisePairSpace.fst_add,
    PiecewisePairSpace.fst_smul, neg_one_smul, sub_eq_add_neg]

private lemma pp_snd_sub {n : ℕ} {T : ℝ} (u v : PiecewisePairSpace n T) :
    (u - v).snd = u.snd - v.snd := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, PiecewisePairSpace.snd_add,
    PiecewisePairSpace.snd_smul, neg_one_smul, sub_eq_add_neg]

private lemma ii_inner_memLp {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : ℝ → PhasePair n}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) (g : PiecewisePairSpace n T) :
    IntervalIntegrable (fun t ↦ ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫)
      volume 0 T := by
  have hli : Integrable (fun t ↦ ⟪(hw.toLp w) t, g.l2Map t⟫) (volume.restrict (Icc 0 T)) :=
    L2.integrable_inner (hw.toLp w) g.l2Map
  have hl2 : g.l2Map = (memLp_piecewisePair g).toLp fun t ↦ mkPhasePair (g.fst t) (g.snd t) := rfl
  have hae : (fun t ↦ ⟪(hw.toLp w) t, g.l2Map t⟫) =ᵐ[volume.restrict (Icc 0 T)]
      fun t ↦ ⟪phaseFst (w t), g.fst t⟫ + ⟪phaseSnd (w t), g.snd t⟫ := by
    rw [hl2]
    filter_upwards [hw.coeFn_toLp, (memLp_piecewisePair g).coeFn_toLp] with t hwt hgt
    rw [hwt, hgt, inner_phasePair, phaseFst_mkPhasePair, phaseSnd_mkPhasePair]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (hli.congr hae).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

theorem convBranch_uniform_bounds {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ)
    (aBar : Fin n → Fin r → ℝ) {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {Rx Rz : ℝ} (hRx : 0 ≤ Rx) (hRz : 0 ≤ Rz) :
    ∃ (Me Mv : ℝ), 0 ≤ Me ∧ 0 ≤ Mv ∧
      ∀ {ψ : Fin n → ℝ → ℝ} {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ},
        IsBranchSignCurve n ψ → IsSimplexBranchWeights k lam →
        (∀ i t y w, ‖y‖ ≤ Rx → ‖w‖ ≤ Rz → |convBranchEll A aBar f ψ lam i t y w| ≤ Me) ∧
        (∀ t x z, ‖x t‖ ≤ Rx → ‖z t‖ ≤ Rz →
          ‖convBranchPhiGradCurve A aBar f ψ lam x z t‖ ≤ (n : ℝ) * (Me * Mv)) := by
  have hf_bdd : ∀ i j (p : Fin (k j)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ closedBall (0 : PhaseVec n) Rx, |f i j p y| ≤ C ∧ ‖fderiv ℝ (f i j p) y‖ ≤ C :=
    fun i j p ↦ by
      obtain ⟨C1, hC10, hC1⟩ := bounded_closedBall_image (hf i j p).continuous Rx
      obtain ⟨C2, _, hC2⟩ := bounded_closedBall_image
        ((hf i j p).continuous_fderiv one_ne_zero) Rx
      exact ⟨max C1 C2, le_max_of_le_left hC10, fun y hy ↦
        ⟨(hC1 y hy).trans (le_max_left _ _), (hC2 y hy).trans (le_max_right _ _)⟩⟩
  choose Cf hCf0 hCf using hf_bdd
  have hCf_nn : ∀ i j p, 0 ≤ |aBar i j| * Cf i j p :=
    fun i j p ↦ mul_nonneg (abs_nonneg _) (hCf0 i j p)
  let C₁ : Fin n → ℝ := fun i ↦
    Rz + ‖matrixRowVec A i‖ * Rx + ∑ j : Fin r, |aBar i j| * ∑ p : Fin (k j), Cf i j p
  let C₂ : Fin n → ℝ := fun i ↦
    ‖matrixRowVec A i‖ + (∑ j : Fin r, ∑ p : Fin (k j), |aBar i j| * Cf i j p) + ‖phaseBasis i‖
  have hC₁0 : ∀ i, 0 ≤ C₁ i := fun i ↦ add_nonneg (add_nonneg hRz (mul_nonneg (norm_nonneg _) hRx))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun p _ ↦ hCf0 i j p))
  have hC₂0 : ∀ i, 0 ≤ C₂ i := fun i ↦ add_nonneg (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦ hCf_nn i j p)) (norm_nonneg _)
  let Me : ℝ := ∑ i : Fin n, C₁ i
  let Mv : ℝ := ∑ i : Fin n, C₂ i
  have hMe0 : 0 ≤ Me := Finset.sum_nonneg fun i _ ↦ hC₁0 i
  have hMv0 : 0 ≤ Mv := Finset.sum_nonneg fun i _ ↦ hC₂0 i
  refine ⟨Me, Mv, hMe0, hMv0, fun {ψ lam} hψ hlam ↦ ?_⟩
  have hψ_abs : ∀ i t, |ψ i t| = 1 := fun i t ↦ by rcases (hψ i).2 t with h | h <;> simp [h]
  have hlam_le : ∀ i j p t, |lam i j p t| ≤ 1 := fun i j p t ↦ by
    rw [abs_of_nonneg (hlam.2.1 i j p t)]
    exact (hlam.2.2 i j t) ▸ Finset.single_le_sum (fun q _ ↦ hlam.2.1 i j q t) (Finset.mem_univ p)
  have hell : ∀ i t y w, ‖y‖ ≤ Rx → ‖w‖ ≤ Rz → |convBranchEll A aBar f ψ lam i t y w| ≤ Me :=
    fun i t y w hy hw ↦ by
      have h1 : |w i * ψ i t| ≤ Rz := by
        rw [abs_mul, hψ_abs, mul_one]; exact (PiLp.norm_apply_le w i).trans hw
      have h2 : |ψ i t * matrixRowDot A i y| ≤ ‖matrixRowVec A i‖ * Rx := by
        rw [abs_mul, hψ_abs, one_mul, ← inner_matrixRowVec, ← Real.norm_eq_abs]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      have h3 : |∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p y * ψ i t| ≤
          ∑ j : Fin r, |aBar i j| * ∑ p : Fin (k j), Cf i j p :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ ↦ ?_)) (abs_nonneg _)
          rw [abs_mul, abs_mul, hψ_abs, mul_one]
          simpa using mul_le_mul (hlam_le i j p t)
            (hCf i j p y (mem_closedBall_zero_iff.mpr hy)).1 (abs_nonneg _) zero_le_one)
      have hsub := abs_sub (w i * ψ i t) (ψ i t * matrixRowDot A i y +
        ∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p y * ψ i t)
      have hadd := abs_add_le (ψ i t * matrixRowDot A i y)
        (∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p y * ψ i t)
      have hcell : |convBranchEll A aBar f ψ lam i t y w| ≤ C₁ i := by
        rw [convBranchEll]; dsimp only [C₁]; linarith
      exact hcell.trans (Finset.single_le_sum (fun i' _ ↦ hC₁0 i') (Finset.mem_univ i))
  refine ⟨hell, fun t x z hx hz ↦ (norm_sum_le _ _).trans ?_⟩
  calc ∑ i : Fin n, ‖convBranchEll A aBar f ψ lam i t (x t) (z t) • _‖
      ≤ ∑ _ : Fin n, Me * Mv := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hfst : ‖-(ψ i t • matrixRowVec A i) + ∑ j : Fin r, ∑ p : Fin (k j),
              (-aBar i j * ψ i t * lam i j p t) •
                (InnerProductSpace.toDual ℝ (PhaseVec n)).symm (fderiv ℝ (f i j p) (x t))‖ ≤
            ‖matrixRowVec A i‖ + ∑ j : Fin r, ∑ p : Fin (k j), |aBar i j| * Cf i j p := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun p _ ↦ ?_))))
          · rw [norm_neg, norm_smul, Real.norm_eq_abs, hψ_abs, one_mul]
          · rw [norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, abs_mul, abs_mul,
              abs_neg, hψ_abs, mul_one]
            exact mul_le_mul ((mul_le_mul_of_nonneg_left (hlam_le i j p t) (abs_nonneg _)).trans_eq
                (mul_one _)) (hCf i j p (x t) (mem_closedBall_zero_iff.mpr hx)).2
              (norm_nonneg _) (abs_nonneg _)
        have hsnd : ‖ψ i t • phaseBasis i‖ ≤ ‖phaseBasis i‖ := by
          rw [norm_smul, Real.norm_eq_abs, hψ_abs, one_mul]
        have hpair : ‖mkPhasePair _ (ψ i t • phaseBasis i)‖ ≤ Mv :=
          ((norm_mkPhasePair_le _ _).trans (add_le_add hfst hsnd)).trans
            (Finset.single_le_sum (fun i' _ ↦ hC₂0 i') (Finset.mem_univ i))
        exact mul_le_mul (hell i t (x t) (z t) hx hz) hpair (norm_nonneg _) hMe0
    _ = (n : ℝ) * (Me * Mv) := by simp

private lemma aestronglyMeasurable_convBranchEll {n r : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, Continuous (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ}
    (hlam : IsSimplexBranchWeights k lam) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) (i : Fin n) :
    AEStronglyMeasurable (fun t ↦ convBranchEll A aBar f ψ lam i t (x t) (z t))
      (volume.restrict (Icc 0 T)) := by
  simp_rw [convBranchEll, ← inner_matrixRowVec]
  exact (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
    hz.aestronglyMeasurable).mul (hψ i).1.aestronglyMeasurable).sub
    (((hψ i).1.aestronglyMeasurable.mul ((continuous_const.inner
      continuous_id).comp_aestronglyMeasurable hx.aestronglyMeasurable)).add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ AEStronglyMeasurable.const_mul
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ ↦
          ((hlam.1 i j p).aestronglyMeasurable.mul ((hf i j p).comp_aestronglyMeasurable
            hx.aestronglyMeasurable)).mul (hψ i).1.aestronglyMeasurable) _))

theorem convBranchSurrogate_integrand_integrable {n r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ}
    (hlam : IsSimplexBranchWeights k lam) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) :
    IntervalIntegrable
      (fun t ↦ ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) ^ 2) volume 0 T := by
  obtain ⟨Mx, hMx0, hMx⟩ := hx.exists_norm_le
  obtain ⟨Mz, hMz0, hMz⟩ := hz.exists_norm_le
  obtain ⟨Me, _, _, _, hbdd⟩ := convBranch_uniform_bounds A k aBar hf hMx0 hMz0
  obtain ⟨hMe, _⟩ := hbdd hψ hlam
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (memLp_top_of_bound (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (aestronglyMeasurable_convBranchEll A k aBar (fun i j p ↦ (hf i j p).continuous)
      hψ hlam hx hz i).pow 2) ((n : ℝ) * Me ^ 2) ?_).integrable le_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∑ i : Fin n, convBranchEll A aBar f ψ lam i t (x t) (z t) ^ 2
      ≤ ∑ _ : Fin n, Me ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [abs_nonneg (convBranchEll A aBar f ψ lam i t (x t) (z t)),
          sq_abs (convBranchEll A aBar f ψ lam i t (x t) (z t)),
          hMe i t (x t) (z t) (hMx t ht) (hMz t ht)]
    _ = (n : ℝ) * Me ^ 2 := by simp

theorem memLp_convBranchPhiGradCurve {n r : ℕ} {T : ℝ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin r → ℕ) (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ}
    (hlam : IsSimplexBranchWeights k lam) {x z : ℝ → PhaseVec n}
    (hx : IsPiecewiseContinuousOn x 0 T) (hz : IsPiecewiseContinuousOn z 0 T) :
    MemLp (convBranchPhiGradCurve A aBar f ψ lam x z) 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨Mx, hMx0, hMx⟩ := hx.exists_norm_le
  obtain ⟨Mz, hMz0, hMz⟩ := hz.exists_norm_le
  obtain ⟨Me, Mv, _, _, hbdd⟩ := convBranch_uniform_bounds A k aBar hf hMx0 hMz0
  have haesm : AEStronglyMeasurable (convBranchPhiGradCurve A aBar f ψ lam x z)
      (volume.restrict (Icc 0 T)) := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (aestronglyMeasurable_convBranchEll A k aBar (fun i j p ↦ (hf i j p).continuous)
      hψ hlam hx hz i).smul ((WithLp.prod_continuous_toLp 2 (PhaseVec n)
        (PhaseVec n)).comp_aestronglyMeasurable ((((hψ i).1.aestronglyMeasurable.smul_const
          _).neg.add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ ↦
              ((AEStronglyMeasurable.const_mul (hψ i).1.aestronglyMeasurable _).mul
                (hlam.1 i j p).aestronglyMeasurable).smul
                (((InnerProductSpace.toDual ℝ (PhaseVec n)).symm.continuous.comp
                  ((hf i j p).continuous_fderiv one_ne_zero)).comp_aestronglyMeasurable
                    hx.aestronglyMeasurable))).prodMk
          ((hψ i).1.aestronglyMeasurable.smul_const _)))
  refine (memLp_top_of_bound haesm ((n : ℝ) * (Me * Mv)) ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hbdd hψ hlam).2 t x z (hMx t ht) (hMz t ht)

theorem memLp_convBranchSurrogateGradCurve {n m r : ℕ} {T : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) (aBar : Fin n → Fin r → ℝ)
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ}
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ}
    (hlam : IsSimplexBranchWeights k lam) (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ)
    {s : PhaseVec n → PhaseVec m} (hs : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ s y i))
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    MemLp (convBranchSurrogateGradCurve T A aBar f ψ lam x₀ J xT s x z) 2
      (volume.restrict (Icc 0 T)) :=
  (((memLp_convBranchPhiGradCurve A k aBar hf hψ hlam hx hz).add
    (memLp_chiGradCurve T x₀ J xT z)).add (memLp_omegaGradCurve hs hx)).add
      (memLp_upsilonGradCurve x₀ hx hz)

/-- Universal majorization $I(x, z) \le \hat I_{\psi, \lambda}(x, z)$ for every convexified
surrogate $\hat I_{\psi, \lambda} \in \mathcal{I}^*$. -/
theorem totalGeneral_le_convBranchSurrogateTotal {n m r : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin r → ℕ) [∀ j, NeZero (k j)] {aBar : Fin n → Fin r → ℝ}
    {f : (i : Fin n) → (j : Fin r) → Fin (k j) → PhaseVec n → ℝ} (ha : ∀ i j, 0 ≤ aBar i j)
    (hf : ∀ i j p, ContDiff ℝ 1 (f i j p)) {ψ : Fin n → ℝ → ℝ} (hψ : IsBranchSignCurve n ψ)
    {lam : (i : Fin n) → (j : Fin r) → Fin (k j) → ℝ → ℝ} (hlam : IsSimplexBranchWeights k lam)
    (x₀ : PhaseVec n) (J : Finset (Fin n)) (xT : Fin n → ℝ) (s : PhaseVec n → PhaseVec m)
    {x z : ℝ → PhaseVec n} (hx : IsPiecewiseContinuousOn x 0 T)
    (hz : IsPiecewiseContinuousOn z 0 T) :
    totalGeneral T A k aBar f x₀ J xT s x z ≤
      convBranchSurrogateTotal T A aBar f ψ lam x₀ J xT s x z := by
  have hphi : phiGeneral T A k aBar f x z ≤ convBranchSurrogatePhi T A aBar f ψ lam x z := by
    rw [phiGeneral_def, convBranchSurrogatePhi]
    let Qh : PhasePair n → ℝ := fun p ↦ ‖hGeneralVec A k aBar f (phaseFst p) (phaseSnd p)‖ ^ 2
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hT
      (ii_piecewise_comp Qh (cont_hGeneralVec_norm_sq A k aBar fun i j p ↦ (hf i j p).continuous)
        (fun t ↦ mkPhasePair (x t) (z t)) (isPiecewiseContinuousOn_mkPhasePair hx hz)
        ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
      (convBranchSurrogate_integrand_integrable hT A k aBar hf hψ hlam hx hz) fun t _ ↦ ?_)
      (by positivity)
    simp only [EuclideanSpace.norm_sq_eq, hGeneralVec_apply, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hψ_abs : |ψ i t| = 1 := by rcases (hψ i).2 t with h | h <;> simp [h]
    let V : ℝ := ∑ j : Fin r, aBar i j * ∑ p : Fin (k j), lam i j p t * f i j p (x t)
    let d : ℝ := z t i - matrixRowDot A i (x t)
    have hconv_eq : convBranchEll A aBar f ψ lam i t (x t) (z t) = ψ i t * (d - V) := by
      have hV : ψ i t * V = ∑ j : Fin r, aBar i j * ∑ p : Fin (k j),
          lam i j p t * f i j p (x t) * ψ i t := by
        simp only [V, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      rw [convBranchEll]; dsimp only [d]; linarith
    have havg : ∀ σ : ℝ, σ * V ≤ ∑ j : Fin r, aBar i j *
        Finset.univ.sup' Finset.univ_nonempty fun p : Fin (k j) ↦ f i j p (x t) * σ := fun σ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm σ (aBar i j), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (ha i j)
      calc σ * ∑ p : Fin (k j), lam i j p t * f i j p (x t)
          = ∑ p : Fin (k j), lam i j p t * (f i j p (x t) * σ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ ∑ p : Fin (k j), lam i j p t * Finset.univ.sup' Finset.univ_nonempty
              fun q : Fin (k j) ↦ f i j q (x t) * σ :=
            Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (Finset.le_sup'
              (f := fun q : Fin (k j) ↦ f i j q (x t) * σ) (Finset.mem_univ p)) (hlam.2.1 i j p t)
        _ = _ := by rw [← Finset.sum_mul, hlam.2.2 i j t, one_mul]
    have h1 : ellGeneral A k aBar f i 1 (x t) (z t) ≤ d - V := by
      rw [ellGeneral_def, generalSupportCoord_def]; dsimp only [d]; linarith [havg 1]
    have hm1 : ellGeneral A k aBar f i (-1) (x t) (z t) ≤ -(d - V) := by
      rw [ellGeneral_def, generalSupportCoord_def]; dsimp only [d]; linarith [havg (-1)]
    have hcoord_le : hGeneralCoord A k aBar f i (x t) (z t) ≤
        |convBranchEll A aBar f ψ lam i t (x t) (z t)| := by
      rw [hconv_eq, abs_mul, hψ_abs, one_mul, hGeneralCoord_def]
      exact max_le (abs_nonneg _) (max_le (h1.trans (le_abs_self _)) (hm1.trans (neg_le_abs _)))
    have hnn : 0 ≤ hGeneralCoord A k aBar f i (x t) (z t) := by
      rw [hGeneralCoord_def]; exact le_max_left 0 _
    nlinarith [sq_abs (convBranchEll A aBar f ψ lam i t (x t) (z t))]
  rw [totalGeneral_def, convBranchSurrogateTotal]; linarith


end Papers.arxiv_2305_01781
