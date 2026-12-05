module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Elesedy, Marcus Hutter, "U-Clip:
   On-Average Unbiased Stochastic Gradient Clipping", arXiv:2302.02971 (v1),
   https://arxiv.org/abs/2302.02971. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Probability.Martingale.MaximalAzuma
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Core Definitions and Basic Properties for U-Clip (`arXiv:2302.02971v1`)

Core clipping operators, 1-indexed U-Clip carry and update recursions, unrolled carry and
on-average unbiasedness identities, online average regret, carry tail constants, and conditional
sub-Gaussian noise predicates for *U-Clip: On-Average Unbiased Stochastic Gradient Clipping*
by Bryn Elesedy and Marcus Hutter (`arXiv:2302.02971v1`).

## Main declarations

- **Clipping operators**: `Papers.«arxiv-2302.02971».coordClip`,
  `Papers.«arxiv-2302.02971».vecCoordClip`, `Papers.«arxiv-2302.02971».vecCoordClipConst`,
  `Papers.«arxiv-2302.02971».normClip`, together with symmetry, interval bounds, Euclidean norm
  bounds, and residual sign trichotomy lemmas.
- **U-Clip recursion & SGD rollout**: `Papers.«arxiv-2302.02971».scalarUClipCarry`,
  `Papers.«arxiv-2302.02971».scalarUClipUpdate`, `Papers.«arxiv-2302.02971».uClipCarry`,
  `Papers.«arxiv-2302.02971».uClipUpdate`, `Papers.«arxiv-2302.02971».uClipSGDIterate`,
  `Papers.«arxiv-2302.02971».IsGradTransformTraj`.
- **Carry unrolling & on-average unbiasedness**:
  `Papers.«arxiv-2302.02971».gradTransform_carry_eq_sum`,
  `Papers.«arxiv-2302.02971».uClipCarry_eq_sum`,
  `Papers.«arxiv-2302.02971».avgBias`, `Papers.«arxiv-2302.02971».avgBias_eq_sum_integral_sub`,
  `Papers.«arxiv-2302.02971».norm_avgBias_le`,
  `Papers.«arxiv-2302.02971».tendsto_norm_avgBias_zero`.
- **Regret, carry constant, and conditional sub-Gaussianity**:
  `Papers.«arxiv-2302.02971».avgRegret`, `Papers.«arxiv-2302.02971».carryConst`,
  `Papers.«arxiv-2302.02971».adaptiveCarryMin`, `Papers.«arxiv-2302.02971».IsCondSubgaussian`,
  `Papers.«arxiv-2302.02971».IsCondSubgaussianVec`.

## Source correspondence

- Coordinate and norm clipping (`main.tex:165-174`, `684`): `coordClip`, `vecCoordClip`,
  `vecCoordClipConst`, `normClip`.
- Carry recursion `\label{eq:deltarec}` (`main.tex:197-202`), unrolling & average bias
  (`main.tex:220-232`), and Algorithm 1 `\label{alg:uclip-sgd}` (`main.tex:234-256`):
  `scalarUClipCarry`, `uClipCarry`, `uClipSGDIterate`, `avgBias`, `tendsto_norm_avgBias_zero`.
- General assumptions, average regret, and conditional sub-Gaussianity (`main.tex:410-440`,
  `591-594`, `699-700`, `753`): `avgRegret`, `carryConst`, `adaptiveCarryMin`,
  `IsCondSubgaussian`, `IsCondSubgaussianVec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_02971

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Scalar, coordinate-wise, and Euclidean norm clipping -/

/-- Scalar symmetric coordinate clipping `max (min x γ) (-γ)` projecting `x ∈ ℝ` onto `[-γ, γ]`
when `0 ≤ γ`. -/
def coordClip (x γ : ℝ) : ℝ :=
  max (min x γ) (-γ)

theorem coordClip_def (x γ : ℝ) : coordClip x γ = max (min x γ) (-γ) := by rfl

/-- Equivalent `min (max x (-γ)) γ` formulation of `coordClip` for `0 ≤ γ`. -/
theorem coordClip_eq_min_max {x γ : ℝ} (hγ : 0 ≤ γ) :
    coordClip x γ = min (max x (-γ)) γ := by
  rw [coordClip_def]
  rcases le_total x (-γ) with hx | hx
  · have hxγ : x ≤ γ := hx.trans (by linarith)
    rw [min_eq_left hxγ, max_eq_right hx]
    exact (min_eq_left (by linarith)).symm
  · rcases le_total x γ with hx' | hx'
    · rw [min_eq_left hx', max_eq_left hx]
      exact (min_eq_left hx').symm
    · rw [min_eq_right hx', max_eq_left (by linarith), max_eq_left hx, min_eq_right hx']

@[simp]
theorem coordClip_zero_left {γ : ℝ} (hγ : 0 ≤ γ) : coordClip 0 γ = 0 := by
  rw [coordClip_def, min_eq_left hγ, max_eq_left (neg_nonpos.mpr hγ)]

@[simp]
theorem coordClip_zero_right (x : ℝ) : coordClip x 0 = 0 := by
  rw [coordClip_def, neg_zero]
  rcases le_total x 0 with hx | hx
  · rw [min_eq_left hx, max_eq_right hx]
  · rw [min_eq_right hx, max_eq_left le_rfl]

/-- Odd symmetry of `coordClip` in its first argument when `0 ≤ γ`. -/
theorem coordClip_neg {x γ : ℝ} (hγ : 0 ≤ γ) : coordClip (-x) γ = -coordClip x γ := by
  rw [coordClip_def, coordClip_eq_min_max hγ]
  have h1 : min (-x) γ = -max x (-γ) := by
    rcases le_total x (-γ) with hx | hx
    · rw [max_eq_right hx, neg_neg, min_eq_right (by linarith)]
    · rw [max_eq_left hx, min_eq_left (by linarith)]
  rw [h1]
  rcases le_total (max x (-γ)) γ with hm | hm
  · rw [min_eq_left hm, max_eq_left (neg_le_neg hm)]
  · rw [min_eq_right hm, max_eq_right (neg_le_neg hm)]

theorem coordClip_eq_self {x γ : ℝ} (hlo : -γ ≤ x) (hhi : x ≤ γ) : coordClip x γ = x := by
  rw [coordClip_def, min_eq_left hhi, max_eq_left hlo]

theorem coordClip_eq_self_of_abs_le {x γ : ℝ} (h : |x| ≤ γ) : coordClip x γ = x :=
  coordClip_eq_self (abs_le.mp h).1 (abs_le.mp h).2

theorem coordClip_of_ge {x γ : ℝ} (hγ : 0 ≤ γ) (hx : γ ≤ x) : coordClip x γ = γ := by
  rw [coordClip_def, min_eq_right hx, max_eq_left (by linarith)]

theorem coordClip_of_le_neg {x γ : ℝ} (hγ : 0 ≤ γ) (hx : x ≤ -γ) : coordClip x γ = -γ := by
  rw [coordClip_def, min_eq_left (by linarith), max_eq_right hx]

theorem neg_le_coordClip {x γ : ℝ} : -γ ≤ coordClip x γ :=
  le_max_right _ _

theorem coordClip_le {x γ : ℝ} (hγ : 0 ≤ γ) : coordClip x γ ≤ γ := by
  rw [coordClip_eq_min_max hγ]
  exact min_le_right _ _

/-- Magnitude bound `|coordClip x γ| ≤ γ` for `0 ≤ γ`. -/
theorem abs_coordClip_le {x γ : ℝ} (hγ : 0 ≤ γ) : |coordClip x γ| ≤ γ :=
  abs_le.mpr ⟨neg_le_coordClip, coordClip_le hγ⟩

/-- If the clipping residual `x - coordClip x γ` is strictly positive (with `0 ≤ γ`), then
`x > γ` and `coordClip x γ = γ`. -/
theorem coordClip_eq_of_sub_pos {x γ : ℝ} (hγ : 0 ≤ γ) (hpos : 0 < x - coordClip x γ) :
    coordClip x γ = γ ∧ γ < x := by
  by_contra hnot
  rcases le_or_gt x γ with hx | hx
  · rcases lt_or_ge x (-γ) with hlt | hge
    · have hc := coordClip_of_le_neg hγ hlt.le
      linarith
    · have hc := coordClip_eq_self hge hx
      linarith
  · exact hnot ⟨coordClip_of_ge hγ hx.le, hx⟩

/-- If the clipping residual `x - coordClip x γ` is strictly negative (with `0 ≤ γ`), then
`x < -γ` and `coordClip x γ = -γ`. -/
theorem coordClip_eq_of_sub_neg {x γ : ℝ} (hγ : 0 ≤ γ) (hneg : x - coordClip x γ < 0) :
    coordClip x γ = -γ ∧ x < -γ := by
  have hpos : 0 < (-x) - coordClip (-x) γ := by
    rw [coordClip_neg hγ]; linarith
  obtain ⟨hc, hlt⟩ := coordClip_eq_of_sub_pos hγ hpos
  refine ⟨?_, by linarith⟩
  linarith [coordClip_neg (x := x) hγ]

/-- Coordinate-wise clipping on `EuclideanSpace ℝ (Fin d)` with per-coordinate thresholds
`γ : EuclideanSpace ℝ (Fin d)`. -/
def vecCoordClip {d : ℕ} (x γ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ coordClip (x i) (γ i)

theorem vecCoordClip_def {d : ℕ} (x γ : EuclideanSpace ℝ (Fin d)) :
    vecCoordClip x γ = WithLp.toLp 2 fun i ↦ coordClip (x i) (γ i) := by rfl

@[simp]
theorem vecCoordClip_apply {d : ℕ} (x γ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecCoordClip x γ i = coordClip (x i) (γ i) := by rfl

/-- Coordinate-wise clipping on `EuclideanSpace ℝ (Fin d)` with a uniform scalar threshold
`γ : ℝ`. -/
def vecCoordClipConst {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  vecCoordClip x (WithLp.toLp 2 fun _ ↦ γ)

theorem vecCoordClipConst_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    vecCoordClipConst x γ = vecCoordClip x (WithLp.toLp 2 fun _ ↦ γ) := by rfl

@[simp]
theorem vecCoordClipConst_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (i : Fin d) :
    vecCoordClipConst x γ i = coordClip (x i) γ := by rfl

/-- Euclidean norm bound `‖vecCoordClip x γ‖ ≤ ‖γ‖` when `0 ≤ γ i` for all coordinates `i`. -/
theorem norm_vecCoordClip_le {d : ℕ} {x γ : EuclideanSpace ℝ (Fin d)} (hγ : ∀ i, 0 ≤ γ i) :
    ‖vecCoordClip x γ‖ ≤ ‖γ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [vecCoordClip_apply, ← sq_abs, ← sq_abs (γ i)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coordClip_le (hγ i)).trans (le_abs_self _)) 2

/-- Euclidean norm bound `‖vecCoordClipConst x γ‖ ≤ √d * γ` when `0 ≤ γ`. -/
theorem norm_vecCoordClipConst_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖vecCoordClipConst x γ‖ ≤ Real.sqrt d * γ := by
  have hsq : ‖vecCoordClipConst x γ‖ ^ 2 ≤ (Real.sqrt d * γ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, (vecCoordClipConst x γ i) ^ 2
          = ∑ i : Fin d, |coordClip (x i) γ| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _i : Fin d, γ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_coordClip_le hγ) 2
      _ = (d : ℝ) * γ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hγ)

/-- Euclidean norm clipping `min(1, γ / ‖x‖) • x` (returning `0` at `x = 0`). -/
def normClip {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (x : E) (γ : ℝ) : E :=
  if ‖x‖ = 0 then 0 else min 1 (γ / ‖x‖) • x

theorem normClip_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (x : E) (γ : ℝ) :
    normClip x γ = if ‖x‖ = 0 then 0 else min 1 (γ / ‖x‖) • x := by rfl

@[simp]
theorem normClip_zero {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] (γ : ℝ) :
    normClip (0 : E) γ = 0 := by
  simp [normClip_def]

theorem normClip_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {γ : ℝ}
    (hx : ‖x‖ ≤ γ) : normClip x γ = x := by
  rw [normClip_def]
  split_ifs with h0
  · exact (norm_eq_zero.mp h0).symm
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
    have h1 : 1 ≤ γ / ‖x‖ := (one_le_div hpos).mpr hx
    rw [min_eq_left h1, one_smul]

theorem norm_normClip_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) {γ : ℝ}
    (hγ : 0 ≤ γ) : ‖normClip x γ‖ ≤ γ := by
  rw [normClip_def]
  split_ifs with h0
  · simpa using hγ
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
    have hc_nn : 0 ≤ min 1 (γ / ‖x‖) := le_min zero_le_one (div_nonneg hγ hpos.le)
    rw [norm_smul, Real.norm_of_nonneg hc_nn]
    calc
      min 1 (γ / ‖x‖) * ‖x‖ ≤ (γ / ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = γ := div_mul_cancel₀ γ h0

theorem inner_normClip_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E)
    {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ ⟪normClip x γ, x⟫_ℝ := by
  rw [normClip_def]
  split_ifs with h0
  · simp
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
    have hc_nn : 0 ≤ min 1 (γ / ‖x‖) := le_min zero_le_one (div_nonneg hγ hpos.le)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hc_nn (sq_nonneg _)

/-! ### 2. 1-indexed U-Clip carry/update recursions and SGD rollout -/

/-- 1-indexed scalar U-Clip carry buffer `Δ_t`, initialized at `Δ_1 = 0` (`Δ_0 = 0`) and updated by
`Δ_{t+1} = g_t + Δ_t - coordClip (g_t + Δ_t) γ_t` for `t ≥ 1`. -/
def scalarUClipCarry (g γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | t + 2 =>
    let d := scalarUClipCarry g γ (t + 1)
    g (t + 1) + d - coordClip (g (t + 1) + d) (γ (t + 1))

/-- 1-indexed scalar U-Clip clipped update `u_t = coordClip (g_t + Δ_t) γ_t`. -/
def scalarUClipUpdate (g γ : ℕ → ℝ) (t : ℕ) : ℝ :=
  coordClip (g t + scalarUClipCarry g γ t) (γ t)

theorem scalarUClipUpdate_def (g γ : ℕ → ℝ) (t : ℕ) :
    scalarUClipUpdate g γ t = coordClip (g t + scalarUClipCarry g γ t) (γ t) := by rfl

@[simp]
theorem scalarUClipCarry_zero (g γ : ℕ → ℝ) : scalarUClipCarry g γ 0 = 0 := by rfl

@[simp]
theorem scalarUClipCarry_one (g γ : ℕ → ℝ) : scalarUClipCarry g γ 1 = 0 := by rfl

/-- One-step scalar carry recurrence `Δ_{t+1} = g_t + Δ_t - u_t` for all `t ≥ 1`. -/
theorem scalarUClipCarry_succ (g γ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    scalarUClipCarry g γ (t + 1) =
      g t + scalarUClipCarry g γ t - scalarUClipUpdate g γ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Odd symmetry of `scalarUClipCarry` under sign negation `g ↦ -g` when `0 ≤ γ s` for all `s`. -/
theorem scalarUClipCarry_neg (g γ : ℕ → ℝ) (hγ : ∀ s, 0 ≤ γ s) :
    ∀ t, scalarUClipCarry (fun s ↦ -g s) γ t = -scalarUClipCarry g γ t
  | 0 => by simp
  | 1 => by simp
  | t + 2 => by
    have ih := scalarUClipCarry_neg g γ hγ (t + 1)
    have hstep1 := scalarUClipCarry_succ (fun s ↦ -g s) γ (t := t + 1) (by omega)
    have hstep2 := scalarUClipCarry_succ g γ (t := t + 1) (by omega)
    rw [hstep1, hstep2, scalarUClipUpdate_def, scalarUClipUpdate_def, ih]
    have hsum : -g (t + 1) + -scalarUClipCarry g γ (t + 1) =
        -(g (t + 1) + scalarUClipCarry g γ (t + 1)) := by ring
    rw [hsum, coordClip_neg (hγ (t + 1))]
    ring

/-- 1-indexed vector U-Clip carry buffer `Δ_t ∈ EuclideanSpace ℝ (Fin d)`, initialized at `Δ_1 = 0`
and updated coordinate-wise by `Δ_{t+1} = g_t + Δ_t - vecCoordClip (g_t + Δ_t) γ_t`. -/
def uClipCarry {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | 1 => 0
  | t + 2 =>
    let Δ := uClipCarry g γ (t + 1)
    g (t + 1) + Δ - vecCoordClip (g (t + 1) + Δ) (γ (t + 1))

/-- 1-indexed vector U-Clip clipped update `u_t = vecCoordClip (g_t + Δ_t) γ_t`. -/
def uClipUpdate {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  vecCoordClip (g t + uClipCarry g γ t) (γ t)

theorem uClipUpdate_def {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    uClipUpdate g γ t = vecCoordClip (g t + uClipCarry g γ t) (γ t) := by rfl

@[simp]
theorem uClipCarry_zero {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) :
    uClipCarry g γ 0 = 0 := by rfl

@[simp]
theorem uClipCarry_one {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) :
    uClipCarry g γ 1 = 0 := by rfl

/-- One-step vector carry recurrence `Δ_{t+1} = g_t + Δ_t - u_t` for all `t ≥ 1`. -/
theorem uClipCarry_succ {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    uClipCarry g γ (t + 1) = g t + uClipCarry g γ t - uClipUpdate g γ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Each coordinate of `uClipCarry` evolves identically to `scalarUClipCarry`. -/
@[simp]
theorem uClipCarry_apply {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    uClipCarry g γ t i = scalarUClipCarry (fun s ↦ g s i) (fun s ↦ γ s i) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      rw [uClipCarry_succ g γ ht1, scalarUClipCarry_succ _ _ ht1, uClipUpdate_def,
        scalarUClipUpdate_def]
      simp [ih]

@[simp]
theorem uClipUpdate_apply {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    uClipUpdate g γ t i = scalarUClipUpdate (fun s ↦ g s i) (fun s ↦ γ s i) t := by
  simp [uClipUpdate_def, scalarUClipUpdate_def]

/-- 1-indexed SGD iterate sequence `θ_t` driven by U-Clip updates (`\label{alg:uclip-sgd}`):
`θ_1 = θ₁` and `θ_{t+1} = θ_t - η • u_t` for `t ≥ 1`. -/
def uClipSGDIterate {d : ℕ} (θ₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (g γ : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₁
  | 1 => θ₁
  | t + 2 => uClipSGDIterate θ₁ η g γ (t + 1) - η • uClipUpdate g γ (t + 1)

@[simp]
theorem uClipSGDIterate_one {d : ℕ} (θ₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (g γ : ℕ → EuclideanSpace ℝ (Fin d)) :
    uClipSGDIterate θ₁ η g γ 1 = θ₁ := by rfl

theorem uClipSGDIterate_succ {d : ℕ} (θ₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (g γ : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    uClipSGDIterate θ₁ η g γ (t + 1) =
      uClipSGDIterate θ₁ η g γ t - η • uClipUpdate g γ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-! ### 3. General additive gradient-transformation trajectories, unrolling, and average bias -/

/-- General 1-indexed additive iterate and carry update equations (`main.tex:551-560`):
`x_{t+1} = x_t - η • u_t`, `Δ_1 = 0`, and `Δ_{t+1} = Δ_t + g_t - u_t` for `1 ≤ t ≤ T`. -/
def IsGradTransformTraj {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (T : ℕ)
    (x g u Δ : ℕ → E) : Prop :=
  Δ 1 = 0 ∧
    (∀ t ∈ Finset.Icc 1 T, x (t + 1) = x t - η • u t) ∧
    (∀ t ∈ Finset.Icc 1 T, Δ (t + 1) = Δ t + g t - u t)

theorem isGradTransformTraj_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (T : ℕ)
    (x g u Δ : ℕ → E) :
    IsGradTransformTraj η T x g u Δ =
      (Δ 1 = 0 ∧
        (∀ t ∈ Finset.Icc 1 T, x (t + 1) = x t - η • u t) ∧
        (∀ t ∈ Finset.Icc 1 T, Δ (t + 1) = Δ t + g t - u t)) := by rfl

@[simp]
theorem isGradTransformTraj_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {η : ℝ} {T : ℕ}
    {x g u Δ : ℕ → E} :
    IsGradTransformTraj η T x g u Δ ↔
      Δ 1 = 0 ∧
        (∀ t ∈ Finset.Icc 1 T, x (t + 1) = x t - η • u t) ∧
        (∀ t ∈ Finset.Icc 1 T, Δ (t + 1) = Δ t + g t - u t) := by rfl

/-- Closed-loop U-Clip SGD automatically satisfies `IsGradTransformTraj` for every horizon `T`. -/
theorem isGradTransformTraj_uClipSGD {d : ℕ} (θ₁ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (T : ℕ)
    (g γ : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsGradTransformTraj η T (uClipSGDIterate θ₁ η g γ) g (uClipUpdate g γ) (uClipCarry g γ) := by
  rw [isGradTransformTraj_iff]
  refine ⟨uClipCarry_one g γ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact uClipSGDIterate_succ θ₁ η g γ (Finset.mem_Icc.mp ht).1
  · rw [uClipCarry_succ g γ (Finset.mem_Icc.mp ht).1, add_comm (g t)]

/-- Unrolling the carry recurrence gives `Δ_t = ∑_{i=1}^{t-1} (g_i - u_i)` (`main.tex:220`). -/
theorem gradTransform_carry_eq_sum {E : Type*} [AddCommGroup E] (g u Δ : ℕ → E) (hΔ₁ : Δ 1 = 0)
    (hrec : ∀ i, 1 ≤ i → Δ (i + 1) = Δ i + g i - u i) :
    ∀ {t : ℕ}, 1 ≤ t → Δ t = ∑ i ∈ Finset.Ico 1 t, (g i - u i) := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simp [hΔ₁]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hrec (k + 1) hk1, ih hk1,
      Finset.sum_Ico_succ_top hk1]
    abel

/-- Unrolled identity `uClipCarry g γ t = ∑_{i=1}^{t-1} (g_i - u_i)` for all `t ≥ 1`. -/
theorem uClipCarry_eq_sum {d : ℕ} (g γ : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    uClipCarry g γ t = ∑ i ∈ Finset.Ico 1 t, (g i - uClipUpdate g γ i) :=
  gradTransform_carry_eq_sum g (uClipUpdate g γ) (uClipCarry g γ) (uClipCarry_one g γ)
    (fun i hi ↦ by rw [uClipCarry_succ g γ hi, add_comm (g i)]) ht

/-- Unrolled identity `scalarUClipCarry g γ t = ∑_{i=1}^{t-1} (g_i - u_i)` for all `t ≥ 1`. -/
theorem scalarUClipCarry_eq_sum (g γ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    scalarUClipCarry g γ t = ∑ i ∈ Finset.Ico 1 t, (g i - scalarUClipUpdate g γ i) :=
  gradTransform_carry_eq_sum g (scalarUClipUpdate g γ) (scalarUClipCarry g γ)
    (scalarUClipCarry_one g γ)
    (fun i hi ↦ by rw [scalarUClipCarry_succ g γ hi, add_comm (g i)]) ht

/-- Unrolling the iterate recurrence gives `x_t = x_1 - η • ∑_{i=1}^{t-1} u_i`. -/
theorem gradTransform_iterate_eq_sub_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {η : ℝ}
    {T : ℕ} {x g u Δ : ℕ → E} (h : IsGradTransformTraj η T x g u Δ) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T + 1) :
    x t = x 1 - η • ∑ i ∈ Finset.Ico 1 t, u i := by
  obtain ⟨_, hx, _⟩ := isGradTransformTraj_iff.mp h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hkT : k + 1 ≤ T := by omega
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hx (k + 1) (Finset.mem_Icc.mpr ⟨hk1, hkT⟩),
      ih hk1 (by omega), Finset.sum_Ico_succ_top hk1, smul_add, sub_sub]

/-- Average cumulative bias `β_t = (1 / t) • 𝔼[Δ_t]` (`main.tex:223`). -/
def avgBias {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (Δ : ℕ → Ω → E) (t : ℕ) : E :=
  (t : ℝ)⁻¹ • ∫ ω, Δ t ω ∂μ

theorem avgBias_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (Δ : ℕ → Ω → E) (t : ℕ) :
    avgBias μ Δ t = (t : ℝ)⁻¹ • ∫ ω, Δ t ω ∂μ := by rfl

/-- Average bias unrolls to `(1 / t) • ∑_{i=1}^{t-1} (𝔼[g_i] - 𝔼[u_i])` (`main.tex:223`). -/
theorem avgBias_eq_sum_integral_sub {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (g u Δ : ℕ → Ω → E) (hΔ₁ : ∀ ω, Δ 1 ω = 0)
    (hrec : ∀ i, 1 ≤ i → ∀ ω, Δ (i + 1) ω = Δ i ω + g i ω - u i ω) {t : ℕ} (ht : 1 ≤ t)
    (hg : ∀ i ∈ Finset.Ico 1 t, Integrable (g i) μ)
    (hu : ∀ i ∈ Finset.Ico 1 t, Integrable (u i) μ) :
    avgBias μ Δ t =
      (t : ℝ)⁻¹ • ∑ i ∈ Finset.Ico 1 t, ((∫ ω, g i ω ∂μ) - ∫ ω, u i ω ∂μ) := by
  rw [avgBias_def]
  have hunroll : (fun ω ↦ Δ t ω) = fun ω ↦ ∑ i ∈ Finset.Ico 1 t, (g i ω - u i ω) := by
    ext ω
    exact gradTransform_carry_eq_sum (fun i ↦ g i ω) (fun i ↦ u i ω) (fun i ↦ Δ i ω) (hΔ₁ ω)
      (fun i hi ↦ hrec i hi ω) ht
  have hint_sum : ∀ (s : Finset ℕ), (∀ i ∈ s, Integrable (g i) μ) →
      (∀ i ∈ s, Integrable (u i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ s, (g i ω - u i ω)) μ ∧
        (∫ ω, ∑ i ∈ s, (g i ω - u i ω) ∂μ) =
          ∑ i ∈ s, ((∫ ω, g i ω ∂μ) - ∫ ω, u i ω ∂μ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simp
    | cons a s _ ih =>
      intro hgs hus
      have hga : Integrable (g a) μ := hgs a (Finset.mem_cons_self a s)
      have hua : Integrable (u a) μ := hus a (Finset.mem_cons_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hgs i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hus i (Finset.mem_cons_of_mem hi))
      have ha_sub : Integrable (fun ω ↦ g a ω - u a ω) μ := hga.sub hua
      simp_rw [Finset.sum_cons]
      refine ⟨ha_sub.add hs_int, ?_⟩
      calc
        (∫ ω, (g a ω - u a ω) + ∑ i ∈ s, (g i ω - u i ω) ∂μ)
            = (∫ ω, (g a ω - u a ω) ∂μ) + ∫ ω, ∑ i ∈ s, (g i ω - u i ω) ∂μ :=
          integral_add ha_sub hs_int
        _ = ((∫ ω, g a ω ∂μ) - ∫ ω, u a ω ∂μ) +
              ∑ i ∈ s, ((∫ ω, g i ω ∂μ) - ∫ ω, u i ω ∂μ) := by
          rw [hs_eq]
          congr 1
          exact integral_sub hga hua
  rw [hunroll, (hint_sum (Finset.Ico 1 t) hg hu).2]

/-- Pointwise Jensen bound `‖β_t‖ = (1 / t) ‖𝔼[Δ_t]‖ ≤ (1 / t) 𝔼[‖Δ_t‖]` (`main.tex:228-230`). -/
theorem norm_avgBias_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (Δ : ℕ → Ω → E) (t : ℕ) :
    ‖avgBias μ Δ t‖ ≤ (∫ ω, ‖Δ t ω‖ ∂μ) / (t : ℝ) := by
  rw [avgBias_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t)),
    div_eq_inv_mul]
  gcongr
  exact norm_integral_le_integral_norm (Δ t)

/-- **On-average unbiasedness** (`main.tex:225-232`): if `𝔼[‖Δ_t‖] / t → 0` as `t → ∞`, then
`‖β_t‖ → 0` as `t → ∞`. -/
theorem tendsto_norm_avgBias_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (Δ : ℕ → Ω → E)
    (ho : Tendsto (fun t : ℕ ↦ (∫ ω, ‖Δ t ω‖ ∂μ) / (t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ ‖avgBias μ Δ t‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (norm_avgBias_le μ Δ) ho

/-! ### 4. Average regret, carry constants, and conditional sub-Gaussian predicates -/

/-- Online average regret `R_T = (1 / T) ∑_{t=1}^T (f_t(x_t) - f_t(x_*))` (`main.tex:438`). -/
def avgRegret {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xStar : E) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t xStar)

theorem avgRegret_def {E : Type*} (f : ℕ → E → ℝ) (x : ℕ → E) (xStar : E) (T : ℕ) :
    avgRegret f x xStar T = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t xStar) := by rfl

/-- Tail constant `c_α = (exp(α² / (2 G²)) - 1)⁻¹` from Proposition 2.4 (`main.tex:699-700`). -/
def carryConst (α G : ℝ) : ℝ :=
  (Real.exp (α ^ 2 / (2 * G ^ 2)) - 1)⁻¹

theorem carryConst_def (α G : ℝ) :
    carryConst α G = (Real.exp (α ^ 2 / (2 * G ^ 2)) - 1)⁻¹ := by rfl

theorem carryConst_pos {α G : ℝ} (hα : 0 < α) (hG : 0 < G) : 0 < carryConst α G := by
  rw [carryConst_def, inv_pos, sub_pos, Real.one_lt_exp_iff]
  positivity

/-- Elementary inequality `c_α ≤ 2 G² / α²` (`main.tex:700`). -/
theorem carryConst_le {α G : ℝ} (hα : 0 < α) (hG : 0 < G) :
    carryConst α G ≤ 2 * G ^ 2 / α ^ 2 := by
  rw [carryConst_def]
  have hr : 0 < α ^ 2 / (2 * G ^ 2) := by positivity
  have hexp : α ^ 2 / (2 * G ^ 2) ≤ Real.exp (α ^ 2 / (2 * G ^ 2)) - 1 := by
    linarith [Real.add_one_le_exp (α ^ 2 / (2 * G ^ 2))]
  calc
    (Real.exp (α ^ 2 / (2 * G ^ 2)) - 1)⁻¹ ≤ (α ^ 2 / (2 * G ^ 2))⁻¹ :=
      inv_anti₀ hr hexp
    _ = 2 * G ^ 2 / α ^ 2 := by rw [inv_div]

/-- Effective horizon `m_t = min(t, β⁻² σ_min⁻² / 2)` in Proposition 2.6 (`main.tex:753`). -/
def adaptiveCarryMin (β σMin : ℝ) (t : ℕ) : ℝ :=
  min (t : ℝ) (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / 2)

theorem adaptiveCarryMin_def (β σMin : ℝ) (t : ℕ) :
    adaptiveCarryMin β σMin t = min (t : ℝ) (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / 2) := by rfl

/-- Scalar conditional sub-Gaussianity of `ξ` given sub-σ-algebra `m` with `m`-measurable scale
proxy `σ : Ω → ℝ` (`main.tex:420-423`): for all `λ ∈ ℝ`, `exp (λ * ξ)` is integrable and
`μ[exp (λ * ξ) | m] ≤ᵐ[μ] exp (σ² * λ² / 2)`. -/
def IsCondSubgaussian {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ σ : Ω → ℝ) : Prop :=
  StronglyMeasurable[m] σ ∧
    (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * ξ ω)) μ) ∧
    (∀ lam : ℝ, μ[fun ω ↦ Real.exp (lam * ξ ω) | m] ≤ᵐ[μ]
      fun ω ↦ Real.exp (σ ω ^ 2 * lam ^ 2 / 2))

theorem isCondSubgaussian_def {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (μ : Measure Ω) (ξ σ : Ω → ℝ) :
    IsCondSubgaussian m μ ξ σ =
      (StronglyMeasurable[m] σ ∧
        (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * ξ ω)) μ) ∧
        (∀ lam : ℝ, μ[fun ω ↦ Real.exp (lam * ξ ω) | m] ≤ᵐ[μ]
          fun ω ↦ Real.exp (σ ω ^ 2 * lam ^ 2 / 2))) := by rfl

@[simp]
theorem isCondSubgaussian_iff {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ σ : Ω → ℝ} :
    IsCondSubgaussian m μ ξ σ ↔
      StronglyMeasurable[m] σ ∧
        (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * ξ ω)) μ) ∧
        (∀ lam : ℝ, μ[fun ω ↦ Real.exp (lam * ξ ω) | m] ≤ᵐ[μ]
          fun ω ↦ Real.exp (σ ω ^ 2 * lam ^ 2 / 2)) := by rfl

/-- Mathlib's `ProbabilityTheory.HasCondSubgaussianMGF` implies `IsCondSubgaussian` with constant
proxy `σ`. -/
theorem isCondSubgaussian_of_hasCondSubgaussianMGF {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {ξ : Ω → ℝ} (σ : ℝ)
    (h : HasCondSubgaussianMGF m hm ξ (.mk (σ ^ 2) (sq_nonneg σ)) μ) :
    IsCondSubgaussian m μ ξ (fun _ ↦ σ) := by
  rw [isCondSubgaussian_iff]
  refine ⟨stronglyMeasurable_const, h.integrable_exp_mul, fun lam ↦ ?_⟩
  filter_upwards [h.ae_condExp_le lam] with ω hω
  exact hω

/-- Bounded scalar gradients `|g| ≤ G` a.s. automatically yield `IsCondSubgaussian` for the
centered noise `ξ = g - μ[g | m]` with variance proxy `G²` (`main.tex:421-422`). -/
theorem isCondSubgaussian_of_abs_le {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {g : Ω → ℝ} {G : ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_bdd : ∀ᵐ ω ∂μ, |g ω| ≤ G) :
    IsCondSubgaussian m μ (fun ω ↦ g ω - (μ[g | m]) ω) (fun _ ↦ G) := by
  rw [isCondSubgaussian_iff]
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas G (by
    filter_upwards [hg_bdd] with ω hω; rwa [Real.norm_eq_abs])
  have hgbar_sm : StronglyMeasurable[m] (μ[g | m]) := stronglyMeasurable_condExp
  have hgbar_int : Integrable (μ[g | m]) μ := integrable_condExp
  have hgbar_bdd : ∀ᵐ ω ∂μ, |(μ[g | m]) ω| ≤ G := by
    have hlo : (fun _ : Ω ↦ -G) ≤ᵐ[μ] μ[g | m] := by
      rw [← condExp_const (μ := μ) hm (-G)]
      exact condExp_mono (integrable_const _) hg_int (hg_bdd.mono fun _ h ↦ (abs_le.mp h).1)
    have hhi : μ[g | m] ≤ᵐ[μ] fun _ : Ω ↦ G := by
      rw [← condExp_const (μ := μ) hm G]
      exact condExp_mono hg_int (integrable_const _) (hg_bdd.mono fun _ h ↦ (abs_le.mp h).2)
    filter_upwards [hlo, hhi] with ω h1 h2 using abs_le.mpr ⟨h1, h2⟩
  let ξ : Ω → ℝ := g - μ[g | m]
  have hξ_int : Integrable ξ μ := hg_int.sub hgbar_int
  have hξ_mean : μ[ξ | m] =ᵐ[μ] 0 := by
    have hsub : μ[ξ | m] =ᵐ[μ] μ[g | m] - μ[μ[g | m] | m] := condExp_sub hg_int hgbar_int m
    have hidem : μ[μ[g | m] | m] = μ[g | m] :=
      condExp_of_stronglyMeasurable hm hgbar_sm hgbar_int
    filter_upwards [hsub] with ω hω
    rw [hω, Pi.sub_apply, hidem, sub_self, Pi.zero_apply]
  have hξ_Icc : ∀ᵐ ω ∂μ, ξ ω ∈ Set.Icc (-G - (μ[g | m]) ω) (G - (μ[g | m]) ω) := by
    filter_upwards [hg_bdd] with ω hω
    obtain ⟨h1, h2⟩ := abs_le.mp hω
    exact ⟨by change -G - (μ[g | m]) ω ≤ g ω - (μ[g | m]) ω; linarith,
      by change g ω - (μ[g | m]) ω ≤ G - (μ[g | m]) ω; linarith⟩
  have hξ_exp_int : ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * ξ ω)) μ := fun lam ↦ by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hξ_int.aestronglyMeasurable.const_mul lam))
      (Real.exp (2 * G * |lam|)) ?_
    filter_upwards [hg_bdd, hgbar_bdd] with ω hgω hgbω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc lam * ξ ω ≤ |lam * ξ ω| := le_abs_self _
      _ = |lam| * |g ω - (μ[g | m]) ω| := abs_mul _ _
      _ ≤ |lam| * (|g ω| + |(μ[g | m]) ω|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |lam| * (G + G) :=
          mul_le_mul_of_nonneg_left (add_le_add hgω hgbω) (abs_nonneg _)
      _ = 2 * G * |lam| := by ring
  refine ⟨stronglyMeasurable_const, hξ_exp_int, fun lam ↦ ?_⟩
  have hhoeff := ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc_measurable hm
    ((stronglyMeasurable_const.neg).sub hgbar_sm) (stronglyMeasurable_const.sub hgbar_sm)
    hξ_int hξ_Icc
    (Filter.Eventually.of_forall fun ω ↦ by
      change (G - (μ[g | m]) ω) - (-G - (μ[g | m]) ω) ≤ 2 * G
      linarith)
    hξ_mean lam (hξ_exp_int lam)
  filter_upwards [hhoeff] with ω hω
  exact hω.trans_eq (by ring_nf)

/-- Standard directional conditional sub-Gaussianity of a vector-valued random variable
`ξ : Ω → E` given sub-σ-algebra `m` with variance proxy `σ²` (`main.tex:591-594`):
every deterministic 1D projection `⟪ξ, v⟫_ℝ` (`v ∈ E`) has integrable exponential moments and
conditional MGF bounded almost surely by `exp (σ² * ‖v‖² / 2)`. -/
def IsCondSubgaussianVec {Ω E : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) (ξ : Ω → E) (σ : ℝ) : Prop :=
  (∀ v : E, Integrable (fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ) μ) ∧
    (∀ v : E, μ[fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ | m] ≤ᵐ[μ]
      fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2))

theorem isCondSubgaussianVec_def {Ω E : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure Ω) (ξ : Ω → E) (σ : ℝ) :
    IsCondSubgaussianVec m μ ξ σ =
      ((∀ v : E, Integrable (fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ) μ) ∧
        (∀ v : E, μ[fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ | m] ≤ᵐ[μ]
          fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2))) := by rfl

@[simp]
theorem isCondSubgaussianVec_iff {Ω E : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} {ξ : Ω → E} {σ : ℝ} :
    IsCondSubgaussianVec m μ ξ σ ↔
      (∀ v : E, Integrable (fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ) μ) ∧
        (∀ v : E, μ[fun ω ↦ Real.exp ⟪ξ ω, v⟫_ℝ | m] ≤ᵐ[μ]
          fun _ ↦ Real.exp (σ ^ 2 * ‖v‖ ^ 2 / 2)) := by rfl

end Papers.arxiv_2302_02971
