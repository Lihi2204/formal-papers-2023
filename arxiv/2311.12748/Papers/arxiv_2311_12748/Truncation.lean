module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Truncation of Closed Sets, Big-Piece Estimates, and Holefilling

Set truncation construction, big-piece ball selection, persistence of the local upper Aikawa
condition on truncated sets, fractional Poincaré inequality on balls, and holefilling estimate
for *Characterization of the upper Assouad codimension*.

## Main declarations

- `Papers.arxiv_2311_12748.truncationLevel`: Recursive levels $F_j$ of the dyadic ball
  truncation of a closed set $E$ around $z$ at scale $r$.
- `Papers.arxiv_2311_12748.truncationSet`: Closed truncated set $F = \overline{\bigcup_j F_j}$.
- `Papers.arxiv_2311_12748.truncationSet_mem_and_subset`: Basic inclusion and monotonicity
  properties of the truncation levels and truncated set.
- `Papers.arxiv_2311_12748.exists_big_piece_ball`: Existence of a ball $B(y_{x,m}, r_m)$
  inside $B(x, 8r_m)$ on whose half-ball $E$ and $F$ coincide.
- `Papers.arxiv_2311_12748.truncationSet_local_upperAikawa`: Local upper Aikawa estimate on
  balls near the truncated set $F$.
- `Papers.arxiv_2311_12748.fractional_poincare_ball`: Fractional $(s, 1, q, p)$-Poincaré
  inequality on open balls for Lipschitz functions.
- `Papers.arxiv_2311_12748.holefilling_inequality`: Fractional Hardy holefilling estimate on
  concentric balls $B(z, \kappa r) \subset B(z, \sigma \kappa r)$.

## Source correspondence

- Section 3, Lemma 3.1 (`\label{l.truncation}`): `truncationLevel`, `truncationSet`,
  `truncationSet_mem_and_subset`.
- Section 3, Lemma 3.2 (`\label{l.pallot}`, `\label{e.bubble}`): `exists_big_piece_ball`.
- Section 3, Lemma 3.3 (`\label{l.bigpiece}`): `truncationSet_local_upperAikawa`.
- Section 3 / Section 4 (`\cite[Lemma 2.2]{DLV2021}`): `fractional_poincare_ball`.
- Section 3, Lemma 3.4 (`\label{l.absorb}`, `\label{e.holefill}`): `holefilling_inequality`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section TruncationSets

variable {X : Type*} [PseudoMetricSpace X]

/-- Recursive levels $F_j$ ($j \in \mathbb{N}_0$) of the dyadic ball truncation of `E` centered
at `z` of scale `r`: `F_0 = E ∩ closedBall z (r / 2)` and
`F_{j+1} = ⋃ x ∈ F_j, E ∩ closedBall x (2 ^ (-j - 2) * r)`. -/
@[expose] noncomputable def truncationLevel (E : Set X) (z : X) (r : ℝ) : ℕ → Set X
  | 0 => E ∩ Metric.closedBall z (r / 2)
  | j + 1 => ⋃ x ∈ truncationLevel E z r j, E ∩ Metric.closedBall x ((2 : ℝ) ^ (-(j : ℝ) - 2) * r)

/-- Zero-th truncation level `F_0 = E ∩ closedBall z (r / 2)`. -/
@[simp]
theorem truncationLevel_zero (E : Set X) (z : X) (r : ℝ) :
    truncationLevel E z r 0 = E ∩ Metric.closedBall z (r / 2) :=
  rfl

/-- Successor truncation level `F_{j+1}`. -/
@[simp]
theorem truncationLevel_succ (E : Set X) (z : X) (r : ℝ) (j : ℕ) :
    truncationLevel E z r (j + 1) =
      ⋃ x ∈ truncationLevel E z r j, E ∩ Metric.closedBall x ((2 : ℝ) ^ (-(j : ℝ) - 2) * r) :=
  rfl

/-- Closed truncated set $F = \overline{\bigcup_{j \in \mathbb{N}_0} F_j}$. -/
@[expose] noncomputable def truncationSet (E : Set X) (z : X) (r : ℝ) : Set X :=
  closure (⋃ j : ℕ, truncationLevel E z r j)

/-- Definitional unfolding of `truncationSet`. -/
theorem truncationSet_def (E : Set X) (z : X) (r : ℝ) :
    truncationSet E z r = closure (⋃ j : ℕ, truncationLevel E z r j) :=
  rfl

private theorem truncationLevel_subset_self (E : Set X) (z : X) (r : ℝ) (j : ℕ) :
    truncationLevel E z r j ⊆ E := by
  induction j with
  | zero => exact inter_subset_left
  | succ j _ =>
    simp only [truncationLevel_succ, iUnion_subset_iff]
    exact fun _ _ ↦ inter_subset_left

private theorem truncationLevel_subset_closedBall (E : Set X) (z : X) (r : ℝ) (j : ℕ) :
    truncationLevel E z r j ⊆ Metric.closedBall z ((1 - (2 : ℝ) ^ (-(j : ℝ) - 1)) * r) := by
  induction j with
  | zero =>
    intro x hx
    rw [truncationLevel_zero, mem_inter_iff, Metric.mem_closedBall] at hx
    rw [Metric.mem_closedBall]
    have hpow : (2 : ℝ) ^ (-((0 : ℕ) : ℝ) - 1) = 1 / 2 := by
      simp only [CharP.cast_eq_zero]; norm_num
    rw [hpow]; linarith [hx.2]
  | succ j ih =>
    intro y hy
    rw [truncationLevel_succ, mem_iUnion] at hy
    obtain ⟨x, hx⟩ := hy; rw [mem_iUnion] at hx; obtain ⟨hxj, _, hyx⟩ := hx
    rw [Metric.mem_closedBall] at hyx ⊢
    have hxz : dist x z ≤ (1 - (2 : ℝ) ^ (-(j : ℝ) - 1)) * r := Metric.mem_closedBall.mp (ih hxj)
    have hpow1 : (2 : ℝ) ^ (-(j : ℝ) - 1) = 2 * (2 : ℝ) ^ (-(j : ℝ) - 2) := by
      have harg : -(j : ℝ) - 1 = (-(j : ℝ) - 2) + 1 := by ring
      rw [harg, Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
    have hpow2 : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) - 1) = (2 : ℝ) ^ (-(j : ℝ) - 2) := by
      congr 1; push_cast; ring
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ ≤ (2 : ℝ) ^ (-(j : ℝ) - 2) * r + (1 - (2 : ℝ) ^ (-(j : ℝ) - 1)) * r :=
        add_le_add hyx hxz
      _ = (1 - (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) - 1)) * r := by rw [hpow1, hpow2]; ring

/-- Basic properties of the truncation levels and truncated set: `z ∈ F ⊆ E ∩ closedBall z r`,
and `F_j ⊆ F_{j+1} ⊆ F` for every `j`. -/
theorem truncationSet_mem_and_subset {E : Set X} (hE : IsClosed E) {z : X} (hz : z ∈ E)
    {r : ℝ} (hr : 0 < r) :
    z ∈ truncationSet E z r ∧
      truncationSet E z r ⊆ E ∩ Metric.closedBall z r ∧
      ∀ j : ℕ, truncationLevel E z r j ⊆ truncationLevel E z r (j + 1) ∧
        truncationLevel E z r (j + 1) ⊆ truncationSet E z r := by
  have hz0 : z ∈ truncationLevel E z r 0 := by
    rw [truncationLevel_zero, mem_inter_iff, Metric.mem_closedBall, dist_self]
    exact ⟨hz, by linarith⟩
  have hzF : z ∈ truncationSet E z r := subset_closure (mem_iUnion.mpr ⟨0, hz0⟩)
  have hunion_sub : (⋃ j : ℕ, truncationLevel E z r j) ⊆ E ∩ Metric.closedBall z r := by
    rw [iUnion_subset_iff]
    intro j x hx
    refine ⟨truncationLevel_subset_self E z r j hx, ?_⟩
    have hx' := Metric.mem_closedBall.mp (truncationLevel_subset_closedBall E z r j hx)
    have hpos : 0 < (2 : ℝ) ^ (-(j : ℝ) - 1) := Real.rpow_pos_of_pos zero_lt_two _
    rw [Metric.mem_closedBall]; nlinarith
  have hF_sub : truncationSet E z r ⊆ E ∩ Metric.closedBall z r :=
    (hE.inter Metric.isClosed_closedBall).closure_subset_iff.mpr hunion_sub
  refine ⟨hzF, hF_sub, fun j ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    rw [truncationLevel_succ, mem_iUnion]
    refine ⟨x, mem_iUnion.mpr ⟨hx, truncationLevel_subset_self E z r j hx, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_self]
    exact mul_nonneg (Real.rpow_nonneg zero_lt_two.le _) hr.le
  · exact subset_trans (subset_iUnion _ (j + 1)) subset_closure

private theorem truncationLevel_mono (E : Set X) (z : X) {r : ℝ} (hr : 0 < r)
    {i j : ℕ} (hij : i ≤ j) :
    truncationLevel E z r i ⊆ truncationLevel E z r j := by
  induction hij with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    intro x hx
    have hxk := ih hx
    rw [truncationLevel_succ, mem_iUnion]
    refine ⟨x, mem_iUnion.mpr ⟨hxk, truncationLevel_subset_self E z r k hxk, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_self]
    exact mul_nonneg (Real.rpow_nonneg zero_lt_two.le _) hr.le

private theorem exists_truncationLevel_ancestor (E : Set X) (z : X) (r : ℝ)
    {m j : ℕ} (hmj : m ≤ j) {w : X} (hw : w ∈ truncationLevel E z r j) :
    ∃ y ∈ truncationLevel E z r m,
      dist w y ≤ (1 - (2 : ℝ) ^ (-((j - m : ℕ) : ℝ))) * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r) := by
  induction hmj generalizing w with
  | refl => exact ⟨w, hw, by simp⟩
  | @step k hmk ih =>
    rw [truncationLevel_succ, mem_iUnion] at hw
    obtain ⟨u, hu⟩ := hw; rw [mem_iUnion] at hu; obtain ⟨huk, _, hwu⟩ := hu
    rw [Metric.mem_closedBall] at hwu
    obtain ⟨y, hym, huy⟩ := ih huk
    refine ⟨y, hym, ?_⟩
    set r_m : ℝ := (2 : ℝ) ^ (-(m : ℝ) - 1) * r
    have hstep_eq : (2 : ℝ) ^ (-(k : ℝ) - 2) * r =
        (2 : ℝ) ^ (-((k + 1 - m : ℕ) : ℝ)) * r_m := by
      dsimp [r_m]; rw [← mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2
      have hsub : ((k + 1 - m : ℕ) : ℝ) = (k : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (Nat.le_succ_of_le hmk), Nat.cast_succ]
      rw [hsub]; ring
    have hprev_eq : (2 : ℝ) ^ (-((k - m : ℕ) : ℝ)) =
        2 * (2 : ℝ) ^ (-((k + 1 - m : ℕ) : ℝ)) := by
      have hsub1 : ((k + 1 - m : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) + 1 := by
        rw [Nat.succ_sub hmk, Nat.cast_succ]
      rw [hsub1]
      have harg : -(((k - m : ℕ) : ℝ) + 1) + 1 = -((k - m : ℕ) : ℝ) := by ring
      calc (2 : ℝ) ^ (-((k - m : ℕ) : ℝ))
        _ = (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) + 1) + 1) := by rw [harg]
        _ = (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add zero_lt_two _ _
        _ = 2 * (2 : ℝ) ^ (-(((k - m : ℕ) : ℝ) + 1)) := by rw [Real.rpow_one, mul_comm]
    calc dist w y ≤ dist w u + dist u y := dist_triangle w u y
      _ ≤ (2 : ℝ) ^ (-(k : ℝ) - 2) * r + (1 - (2 : ℝ) ^ (-((k - m : ℕ) : ℝ))) * r_m :=
        add_le_add hwu huy
      _ = ((2 : ℝ) ^ (-((k + 1 - m : ℕ) : ℝ)) + (1 - (2 : ℝ) ^ (-((k - m : ℕ) : ℝ)))) * r_m := by
        rw [hstep_eq]; ring
      _ = (1 - (2 : ℝ) ^ (-((k + 1 - m : ℕ) : ℝ))) * r_m := by rw [hprev_eq]; ring

/-- Existence of big-piece balls for the truncated set `F = truncationSet E z r`: whenever
`infDist x F < 2 ^ (-m + 1) * r`, there is `y ∈ E` with `ball y r_m ⊆ ball x (8 * r_m)` and
`E ∩ closedBall y (r_m / 2) = F ∩ closedBall y (r_m / 2)`. -/
theorem exists_big_piece_ball {E : Set X} (hE : IsClosed E) {z : X} (hz : z ∈ E)
    {r : ℝ} (hr : 0 < r) (m : ℕ) {x : X}
    (hx : Metric.infDist x (truncationSet E z r) < (2 : ℝ) ^ (-(m : ℝ) + 1) * r) :
    ∃ y ∈ E,
      Metric.ball y ((2 : ℝ) ^ (-(m : ℝ) - 1) * r) ⊆
        Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)) ∧
      E ∩ Metric.closedBall y (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) / 2) =
        truncationSet E z r ∩ Metric.closedBall y (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) / 2) := by
  obtain ⟨_, hF_sub, hF_step⟩ := truncationSet_mem_and_subset hE hz hr
  set S : Set X := ⋃ j : ℕ, truncationLevel E z r j
  have hS_ne : S.Nonempty := by
    refine ⟨z, mem_iUnion.mpr ⟨0, ?_⟩⟩
    rw [truncationLevel_zero, mem_inter_iff, Metric.mem_closedBall, dist_self]
    exact ⟨hz, by linarith⟩
  have hxS : Metric.infDist x S < (2 : ℝ) ^ (-(m : ℝ) + 1) * r := by rwa [← Metric.infDist_closure]
  obtain ⟨w, hwS, hxw⟩ := (Metric.infDist_lt_iff hS_ne).mp hxS
  obtain ⟨j, hwj⟩ := mem_iUnion.mp hwS
  set r_m : ℝ := (2 : ℝ) ^ (-(m : ℝ) - 1) * r
  have hrm_pos : 0 < r_m := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hr
  have h4rm : (2 : ℝ) ^ (-(m : ℝ) + 1) * r = 4 * r_m := by
    dsimp [r_m]
    have harg : -(m : ℝ) + 1 = (-(m : ℝ) - 1) + 2 := by ring
    rw [harg, Real.rpow_add zero_lt_two]; norm_num; ring
  have hrm_half : r_m / 2 = (2 : ℝ) ^ (-(m : ℝ) - 2) * r := by
    dsimp [r_m]
    have harg : -(m : ℝ) - 1 = (-(m : ℝ) - 2) + 1 := by ring
    rw [harg, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have h_from_level : ∀ y ∈ truncationLevel E z r m, dist y x < 5 * r_m →
      ∃ y' ∈ E, Metric.ball y' r_m ⊆ Metric.ball x (8 * r_m) ∧
        E ∩ Metric.closedBall y' (r_m / 2) =
          truncationSet E z r ∩ Metric.closedBall y' (r_m / 2) := by
    intro y hym hyx
    refine ⟨y, truncationLevel_subset_self E z r m hym, ?_, ?_⟩
    · intro u hu; rw [Metric.mem_ball] at hu ⊢
      calc dist u x ≤ dist u y + dist y x := dist_triangle u y x
        _ < r_m + 5 * r_m := add_lt_add hu hyx
        _ < 8 * r_m := by linarith
    · apply Subset.antisymm
      · intro u ⟨huE, huy⟩
        refine ⟨(hF_step m).2 ?_, huy⟩
        rw [truncationLevel_succ, mem_iUnion]
        refine ⟨y, mem_iUnion.mpr ⟨hym, huE, ?_⟩⟩
        rwa [← hrm_half]
      · exact inter_subset_inter_left _ (hF_sub.trans inter_subset_left)
  rcases lt_or_ge m j with hmj | hjm
  · obtain ⟨y, hym, hwy⟩ := exists_truncationLevel_ancestor E z r hmj.le hwj
    have hpow_pos : 0 < (2 : ℝ) ^ (-((j - m : ℕ) : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hwy_lt : dist w y < r_m := by nlinarith
    have hyx : dist y x < 5 * r_m := by
      calc dist y x ≤ dist y w + dist w x := dist_triangle y w x
        _ = dist w y + dist x w := by rw [dist_comm y w, dist_comm w x]
        _ < r_m + (2 : ℝ) ^ (-(m : ℝ) + 1) * r := add_lt_add hwy_lt hxw
        _ = 5 * r_m := by rw [h4rm]; ring
    exact h_from_level y hym hyx
  · have hwm : w ∈ truncationLevel E z r m := truncationLevel_mono E z hr hjm hwj
    have hwx : dist w x < 5 * r_m := by rw [dist_comm]; linarith [hxw, h4rm]
    exact h_from_level w hwm hwx

/-- Local upper Aikawa estimate on balls near the truncated set `F = truncationSet E z r`. -/
theorem truncationSet_local_upperAikawa [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {α : ℝ} (hα : 0 < α) {E : Set X} (hE : IsClosed E)
    (hAik : SatisfiesUpperAikawa μ E α) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {z : X}, z ∈ E → ∀ {r : ℝ}, 0 < r →
        ∀ (m : ℕ) {x : X},
          Metric.infDist x (truncationSet E z r) < (2 : ℝ) ^ (-(m : ℝ) + 1) * r →
          ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) / 4) < scaleBound E →
          ∀ K : Set X, MeasurableSet[borel X] K →
            (⨍⁻ y in Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)),
              (Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)) \ K).indicator 1 y ∂μ) ≤
              ENNReal.ofReal δ →
            ENNReal.ofReal (((2 : ℝ) ^ (-(m : ℝ) - 1) * r) ^ (-α)) ≤
              ENNReal.ofReal ε *
                ⨍⁻ y in Metric.ball x (8 * ((2 : ℝ) ^ (-(m : ℝ) - 1) * r)),
                  K.indicator
                    (fun y ↦ (ENNReal.ofReal (Metric.infDist y (truncationSet E z r)))⁻¹ ^ α) y
                  ∂μ := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hc6_pos : 0 < c_μ ^ 6 := by positivity
  intro ε hε
  obtain ⟨δ', hδ', hE_δ⟩ := hAik (ε / c_μ ^ 6) (by positivity)
  refine ⟨δ' / c_μ ^ 6, by positivity, ?_⟩
  intro z hz r hr m x hx hscale K hK hK_avg
  set F : Set X := truncationSet E z r
  set r_m : ℝ := (2 : ℝ) ^ (-(m : ℝ) - 1) * r
  have hrm_pos : 0 < r_m := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hr
  have hrm4_pos : 0 < r_m / 4 := by positivity
  have h8rm_pos : 0 < 8 * r_m := by positivity
  obtain ⟨y, hyE, hball_sub, hbubble⟩ := exists_big_piece_ball hE hz hr m hx
  set B : Set X := Metric.ball x (8 * r_m)
  set B' : Set X := Metric.ball y (r_m / 4)
  have hB'_sub_B : B' ⊆ B :=
    (Metric.ball_subset_ball (by linarith)).trans hball_sub
  have hB_sub_y : B ⊆ Metric.ball y ((2 : ℝ) ^ (6 : ℕ) * (r_m / 4)) := by
    intro w hw
    have hyB : y ∈ B := hB'_sub_B (Metric.mem_ball_self hrm4_pos)
    rw [Metric.mem_ball] at hw hyB ⊢
    calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
      _ = dist w x + dist y x := by rw [dist_comm x y]
      _ < 8 * r_m + 8 * r_m := add_lt_add hw hyB
      _ = (2 : ℝ) ^ (6 : ℕ) * (r_m / 4) := by ring
  have hμB_le : μ B ≤ ENNReal.ofReal (c_μ ^ 6) * μ B' :=
    (measure_mono hB_sub_y).trans (measure_ball_two_pow_mul_le hc0.le hdoub 6 y hrm4_pos)
  have hK_meas_set : MeasurableSet K := OpensMeasurableSpace.borel_le K hK
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hμB_ne0 : μ B ≠ 0 := (hball_pos x h8rm_pos).ne'
  have hμB_top : μ B ≠ ⊤ := (hball_fin x h8rm_pos).ne
  have hμB'_ne0 : μ B' ≠ 0 := (hball_pos y hrm4_pos).ne'
  have hμB'_top : μ B' ≠ ⊤ := (hball_fin y hrm4_pos).ne
  have hBK_meas : μ (B \ K) ≤ ENNReal.ofReal (δ' / c_μ ^ 6) * μ B := by
    rw [setLAverage_eq, lintegral_indicator_one (hB_meas.diff hK_meas_set),
      Measure.restrict_apply (hB_meas.diff hK_meas_set), inter_eq_left.mpr sdiff_subset] at hK_avg
    exact (ENNReal.div_le_iff_le_mul (Or.inl hμB_ne0) (Or.inl hμB_top)).mp hK_avg
  have hB'K_meas : μ (B' \ K) ≤ ENNReal.ofReal δ' * μ B' := by
    calc μ (B' \ K) ≤ μ (B \ K) := measure_mono (sdiff_subset_sdiff_left hB'_sub_B)
      _ ≤ ENNReal.ofReal (δ' / c_μ ^ 6) * μ B := hBK_meas
      _ ≤ ENNReal.ofReal (δ' / c_μ ^ 6) * (ENNReal.ofReal (c_μ ^ 6) * μ B') :=
        mul_le_mul_right hμB_le _
      _ = ENNReal.ofReal (δ' / c_μ ^ 6 * c_μ ^ 6) * μ B' := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal δ' * μ B' := by rw [div_mul_cancel₀ _ hc6_pos.ne']
  have hE_app := hE_δ y hyE (r_m / 4) hrm4_pos hscale K hK hB'K_meas
  have hyF : y ∈ F := by
    have : y ∈ E ∩ Metric.closedBall y (r_m / 2) :=
      ⟨hyE, Metric.mem_closedBall_self (by positivity)⟩
    rw [hbubble] at this; exact this.1
  have hdist_le : ∀ w ∈ B', Metric.infDist w F ≤ Metric.infDist w E := by
    intro w hw; rw [Metric.mem_ball] at hw
    refine (Metric.le_infDist ⟨z, hz⟩).mpr fun e heE ↦ ?_
    by_cases hey : e ∈ Metric.closedBall y (r_m / 2)
    · have heF : e ∈ F := by
        have : e ∈ E ∩ Metric.closedBall y (r_m / 2) := ⟨heE, hey⟩
        rw [hbubble] at this; exact this.1
      exact Metric.infDist_le_dist_of_mem heF
    · rw [Metric.mem_closedBall, not_le] at hey
      refine le_of_lt ?_
      calc Metric.infDist w F ≤ dist w y := Metric.infDist_le_dist_of_mem hyF
        _ < r_m / 4 := hw
        _ ≤ dist e y - dist w y := by linarith
        _ ≤ dist w e := by
          have := dist_triangle e w y; rw [dist_comm e w] at this; linarith
  set fE : X → ℝ≥0∞ := fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α
  set fF : X → ℝ≥0∞ := fun w ↦ (ENNReal.ofReal (Metric.infDist w F))⁻¹ ^ α
  have h_integrand_le : ∀ w ∈ B', K.indicator fE w ≤ K.indicator fF w := by
    intro w hw
    by_cases hwK : w ∈ K
    · simp only [Set.indicator_of_mem hwK, fE, fF]; gcongr; exact hdist_le w hw
    · simp [hwK]
  have hint_B'_le_B : (⨍⁻ w in B', K.indicator fE w ∂μ) ≤
      ENNReal.ofReal (c_μ ^ 6) * ⨍⁻ w in B, K.indicator fF w ∂μ := by
    rw [setLAverage_eq, setLAverage_eq]
    have h1 : (∫⁻ w in B', K.indicator fE w ∂μ) ≤ ∫⁻ w in B, K.indicator fF w ∂μ :=
      (setLIntegral_mono' Metric.isOpen_ball.measurableSet h_integrand_le).trans
        (lintegral_mono_set hB'_sub_B)
    have hinv : (μ B')⁻¹ ≤ ENNReal.ofReal (c_μ ^ 6) * (μ B)⁻¹ := by
      calc (μ B')⁻¹ = (μ B')⁻¹ * (μ B * (μ B)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hμB_ne0 hμB_top, mul_one]
        _ ≤ (μ B')⁻¹ * ((ENNReal.ofReal (c_μ ^ 6) * μ B') * (μ B)⁻¹) := by gcongr
        _ = ((μ B')⁻¹ * μ B') * (ENNReal.ofReal (c_μ ^ 6) * (μ B)⁻¹) := by ring
        _ = ENNReal.ofReal (c_μ ^ 6) * (μ B)⁻¹ := by
            rw [ENNReal.inv_mul_cancel hμB'_ne0 hμB'_top, one_mul]
    calc (∫⁻ w in B', K.indicator fE w ∂μ) / μ B'
      _ = (μ B')⁻¹ * ∫⁻ w in B', K.indicator fE w ∂μ := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (μ B')⁻¹ * ∫⁻ w in B, K.indicator fF w ∂μ := mul_le_mul_right h1 _
      _ ≤ (ENNReal.ofReal (c_μ ^ 6) * (μ B)⁻¹) * ∫⁻ w in B, K.indicator fF w ∂μ :=
        mul_le_mul_left hinv _
      _ = ENNReal.ofReal (c_μ ^ 6) * ((∫⁻ w in B, K.indicator fF w ∂μ) / μ B) := by
        rw [div_eq_mul_inv]; ring
  have hrpow_le : r_m ^ (-α) ≤ (r_m / 4) ^ (-α) := by
    rw [Real.rpow_neg hrm_pos.le, Real.rpow_neg hrm4_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hrm4_pos α)
      (Real.rpow_le_rpow hrm4_pos.le (by linarith) hα.le)
  have h_lhs : ENNReal.ofReal (r_m ^ (-α)) ≤
      ENNReal.ofReal (ε / c_μ ^ 6) * ENNReal.ofReal ((r_m / 4) ^ (-α) / (ε / c_μ ^ 6)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc r_m ^ (-α) ≤ (r_m / 4) ^ (-α) := hrpow_le
      _ = (ε / c_μ ^ 6) * ((r_m / 4) ^ (-α) / (ε / c_μ ^ 6)) := by
        rw [mul_div_cancel₀ _ (by positivity)]
  calc ENNReal.ofReal (r_m ^ (-α))
    _ ≤ ENNReal.ofReal (ε / c_μ ^ 6) * ENNReal.ofReal ((r_m / 4) ^ (-α) / (ε / c_μ ^ 6)) := h_lhs
    _ ≤ ENNReal.ofReal (ε / c_μ ^ 6) * ⨍⁻ w in B', K.indicator fE w ∂μ :=
      mul_le_mul_right hE_app _
    _ ≤ ENNReal.ofReal (ε / c_μ ^ 6) *
          (ENNReal.ofReal (c_μ ^ 6) * ⨍⁻ w in B, K.indicator fF w ∂μ) :=
      mul_le_mul_right hint_B'_le_B _
    _ = ENNReal.ofReal (ε / c_μ ^ 6 * c_μ ^ 6) * ⨍⁻ w in B, K.indicator fF w ∂μ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ε * ⨍⁻ w in B, K.indicator fF w ∂μ := by
      rw [div_mul_cancel₀ _ hc6_pos.ne']

end TruncationSets

section PoincareAndHolefilling

variable {X : Type*} [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
private theorem setLAverage_le_rpow_setLAverage [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hμ0 : 0 < μ B) (hμfin : μ B < ⊤)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict B)) {p : ℝ} (hp : 1 ≤ p) :
    ⨍⁻ x in B, f x ∂μ ≤ (⨍⁻ x in B, f x ^ p ∂μ) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp [ENNReal.rpow_one]
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq
    (f := f) (g := fun _ ↦ (1 : ℝ≥0∞)) hf aemeasurable_const
  simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at hholder
  have hμq_ne0 : μ B ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos_of_nonneg hμ0 (by positivity)).ne'
  have hμq_top : μ B ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hμfin.ne
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
  calc (∫⁻ x in B, f x ∂μ) / μ B
    _ ≤ ((∫⁻ x in B, f x ^ p ∂μ) ^ (1 / p) * μ B ^ (1 / q)) / μ B :=
      ENNReal.div_le_div_right hholder _
    _ = ((∫⁻ x in B, f x ^ p ∂μ) ^ (1 / p) * μ B ^ (1 / q)) /
          (μ B ^ (1 / p) * μ B ^ (1 / q)) := by
      rw [← ENNReal.rpow_add (1 / p) (1 / q) hμ0.ne' hμfin.ne, one_div, one_div,
        hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    _ = (∫⁻ x in B, f x ^ p ∂μ) ^ (1 / p) / μ B ^ (1 / p) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr hμq_top) (Or.inr hμq_ne0),
        mul_mul_mul_comm, ENNReal.mul_inv_cancel hμq_ne0 hμq_top, mul_one, ← div_eq_mul_inv]

omit [PseudoMetricSpace X] in
private theorem ofReal_setAverage_eq_setLAverage [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hμ0 : 0 < μ B) (hμfin : μ B < ⊤)
    {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : IntegrableOn f B μ) :
    ENNReal.ofReal (⨍ x in B, f x ∂μ) = ⨍⁻ x in B, ENNReal.ofReal (f x) ∂μ := by
  rw [setAverage_eq, setLAverage_eq, smul_eq_mul, measureReal_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg),
    div_eq_mul_inv, mul_comm]
  congr 1
  have hreal_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hμ0.ne' hμfin.ne
  rw [ENNReal.ofReal_inv_of_pos hreal_pos, ENNReal.ofReal_toReal hμfin.ne]

omit [PseudoMetricSpace X] in
private theorem ennreal_mul_div_self (a : ℝ≥0∞) {b : ℝ≥0∞} (hb0 : 0 < b) (hbfin : b < ⊤) :
    (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hb0.ne' hbfin.ne, mul_one]

omit [PseudoMetricSpace X] in
private theorem ofReal_abs_setAverage_rpow_le [MeasurableSpace X]
    {μ : Measure X} {B : Set X} (hμ0 : 0 < μ B) (hμfin : μ B < ⊤)
    {g : X → ℝ} (hg_int : IntegrableOn g B μ) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (|⨍ w in B, g w ∂μ| ^ p) ≤ ⨍⁻ w in B, ENNReal.ofReal (|g w| ^ p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have habs_le : |⨍ w in B, g w ∂μ| ≤ ⨍ w in B, |g w| ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul, abs_inv,
      abs_of_nonneg measureReal_nonneg, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.mpr measureReal_nonneg)
  have hae : AEMeasurable (fun w ↦ ENNReal.ofReal |g w|) (μ.restrict B) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_int.norm.aemeasurable
  have hstep1 : ENNReal.ofReal |⨍ w in B, g w ∂μ| ≤
      (⨍⁻ w in B, ENNReal.ofReal |g w| ^ p ∂μ) ^ (1 / p) := by
    calc ENNReal.ofReal |⨍ w in B, g w ∂μ|
      _ ≤ ENNReal.ofReal (⨍ w in B, |g w| ∂μ) := ENNReal.ofReal_le_ofReal habs_le
      _ = ⨍⁻ w in B, ENNReal.ofReal |g w| ∂μ :=
        ofReal_setAverage_eq_setLAverage hμ0 hμfin (fun _ ↦ abs_nonneg _) hg_int.norm
      _ ≤ (⨍⁻ w in B, ENNReal.ofReal |g w| ^ p ∂μ) ^ (1 / p) :=
        setLAverage_le_rpow_setLAverage hμ0 hμfin hae hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  calc ENNReal.ofReal |⨍ w in B, g w ∂μ| ^ p
    _ ≤ ((⨍⁻ w in B, ENNReal.ofReal |g w| ^ p ∂μ) ^ (1 / p)) ^ p :=
      ENNReal.rpow_le_rpow hstep1 hp0.le
    _ = ⨍⁻ w in B, ENNReal.ofReal |g w| ^ p ∂μ := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ = ⨍⁻ w in B, ENNReal.ofReal (|g w| ^ p) ∂μ := by
      congr 2 with w; exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le

private theorem lipschitzWith_integrableOn_ball [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (x₀ : X) {R : ℝ} (hR : 0 < R) {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    IntegrableOn v (Metric.ball x₀ R) μ := by
  have hfin : IsFiniteMeasure (μ.restrict (Metric.ball x₀ R)) := ⟨by simpa using hball_fin x₀ hR⟩
  refine Measure.integrableOn_of_bounded (hball_fin x₀ hR).ne hv.continuous.aestronglyMeasurable
    (M := |v x₀| + (L : ℝ) * R) ?_
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  refine Filter.Eventually.of_forall fun w hw ↦ ?_
  rw [Metric.mem_ball] at hw
  have hlip : |v w - v x₀| ≤ (L : ℝ) * R := by
    calc |v w - v x₀| = dist (v w) (v x₀) := Real.dist_eq _ _
      _ ≤ (L : ℝ) * dist w x₀ := hv.dist_le_mul w x₀
      _ ≤ (L : ℝ) * R := mul_le_mul_of_nonneg_left hw.le L.coe_nonneg
  have habs := abs_sub_abs_le_abs_sub (v w) (v x₀)
  rw [Real.norm_eq_abs]; linarith

private theorem fractional_poincare_pointwise [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (x₀ : X) {R : ℝ} (hR : 0 < R) {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v)
    {y : X} (hy : y ∈ Metric.ball x₀ R) :
    ENNReal.ofReal (|v y - ⨍ w in Metric.ball x₀ R, v w ∂μ|) ≤
      ENNReal.ofReal (2 ^ s * c_μ ^ (2 / p) * R ^ s) *
        (∫⁻ w in Metric.ball x₀ R,
          ENNReal.ofReal (|v y - v w| ^ p) /
            (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ) ^ (1 / p) := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  set B : Set X := Metric.ball x₀ R
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hμB_pos : 0 < μ B := hball_pos x₀ hR
  have hμB_fin : μ B < ⊤ := hball_fin x₀ hR
  have hv_int : IntegrableOn v B μ := lipschitzWith_integrableOn_ball hball_fin x₀ hR hv
  have hfin_B : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hμB_fin⟩
  set v_B : ℝ := ⨍ w in B, v w ∂μ
  have hconst_int : IntegrableOn (fun _ : X ↦ v y) B μ := integrableOn_const hμB_fin.ne
  have hdiff_eq : v y - v_B = ⨍ w in B, (v y - v w) ∂μ := by
    rw [setAverage_fun_sub hconst_int hv_int]; congr 1
    rw [setAverage_eq, smul_eq_mul, setIntegral_const, smul_eq_mul]
    have hreal_ne0 : μ.real B ≠ 0 := (ENNReal.toReal_pos hμB_pos.ne' hμB_fin.ne).ne'
    field_simp [hreal_ne0]
  have havg_le : ENNReal.ofReal (|v y - v_B|) ≤
      (⨍⁻ w in B, ENNReal.ofReal (|v y - v w| ^ p) ∂μ) ^ (1 / p) := by
    have h1 := ofReal_abs_setAverage_rpow_le hμB_pos hμB_fin (hconst_int.sub hv_int) hp1
    simp only [Pi.sub_apply] at h1
    rw [← hdiff_eq, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp0.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
  set C₀ : ℝ := (2 * R) ^ (s * p) * c_μ ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  set K_w : X → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (|v y - v w| ^ p) /
      (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w)))
  have hkernel_w : ∀ w ∈ B, ENNReal.ofReal (|v y - v w| ^ p) ≤ ENNReal.ofReal C₀ * μ B * K_w w := by
    intro w hw
    rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := w)) with hdist0 | hdist_pos
    · have hvw : v y = v w := by
        have := hv.dist_le_mul y w; rw [← hdist0, mul_zero, dist_le_zero] at this; exact this
      simp [hvw, Real.zero_rpow hp0.ne']
    · rw [Metric.mem_ball] at hy hw
      have hdist_le_2R : dist y w ≤ 2 * R := by
        calc dist y w ≤ dist y x₀ + dist x₀ w := dist_triangle y x₀ w
          _ = dist y x₀ + dist w x₀ := by rw [dist_comm x₀ w]
          _ ≤ R + R := add_le_add hy.le hw.le
          _ = 2 * R := by ring
      have hball_sub_4R : Metric.ball y (dist y w) ⊆ Metric.ball x₀ ((2 : ℝ) ^ (2 : ℕ) * R) := by
        intro u hu; rw [Metric.mem_ball] at hu ⊢
        calc dist u x₀ ≤ dist u y + dist y x₀ := dist_triangle u y x₀
          _ < dist y w + R := add_lt_add hu hy
          _ ≤ 2 * R + R := add_le_add_left hdist_le_2R R
          _ < (2 : ℝ) ^ (2 : ℕ) * R := by norm_num; linarith
      have hμ_yw_le : μ (Metric.ball y (dist y w)) ≤ ENNReal.ofReal (c_μ ^ 2) * μ B :=
        (measure_mono hball_sub_4R).trans (measure_ball_two_pow_mul_le hc0.le hdoub 2 x₀ hR)
      have hμ_yw_ne0 : μ (Metric.ball y (dist y w)) ≠ 0 := (hball_pos y hdist_pos).ne'
      have hμ_yw_top : μ (Metric.ball y (dist y w)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hball_sub_4R) (hball_fin x₀ (by positivity))).ne
      have hden_ne0 : ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w)) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdist_pos _)).ne' hμ_yw_ne0
      have hden_top : ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_yw_top
      have hden_le : ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w)) ≤
          ENNReal.ofReal C₀ * μ B := by
        calc ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))
          _ ≤ ENNReal.ofReal ((2 * R) ^ (s * p)) * (ENNReal.ofReal (c_μ ^ 2) * μ B) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow dist_nonneg hdist_le_2R (by positivity))) hμ_yw_le
          _ = ENNReal.ofReal C₀ * μ B := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (|v y - v w| ^ p)
        _ = (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) * K_w w := by
          dsimp [K_w]
          rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal (|v y - v w| ^ p)) _, ← mul_assoc,
            ENNReal.mul_inv_cancel hden_ne0 hden_top, one_mul]
        _ ≤ (ENNReal.ofReal C₀ * μ B) * K_w w := mul_le_mul_left hden_le _
  have hint_w :
      ⨍⁻ w in B, ENNReal.ofReal (|v y - v w| ^ p) ∂μ ≤ ENNReal.ofReal C₀ * ∫⁻ w in B, K_w w ∂μ := by
    rw [setLAverage_eq]
    have hmono := setLIntegral_mono' (μ := μ) hB_meas hkernel_w
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμB_fin.ne)] at hmono
    calc (∫⁻ w in B, ENNReal.ofReal (|v y - v w| ^ p) ∂μ) / μ B
      _ ≤ (ENNReal.ofReal C₀ * μ B * ∫⁻ w in B, K_w w ∂μ) / μ B := ENNReal.div_le_div_right hmono _
      _ = ENNReal.ofReal C₀ * ∫⁻ w in B, K_w w ∂μ := by
        rw [mul_right_comm]; exact ennreal_mul_div_self _ hμB_pos hμB_fin
  have hconst_pow :
      ENNReal.ofReal C₀ ^ (1 / p) = ENNReal.ofReal (2 ^ s * c_μ ^ (2 / p) * R ^ s) := by
    rw [ENNReal.ofReal_rpow_of_pos hC₀_pos]; congr 1; dsimp [C₀]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast c_μ 2, ← Real.rpow_mul hc0.le]
    have hsp1 : s * p * (1 / p) = s := by field_simp [hp0.ne']
    have h2p : ((2 : ℕ) : ℝ) * (1 / p) = 2 / p := by norm_num; ring
    rw [hsp1, h2p, Real.mul_rpow zero_lt_two.le hR.le]; ring
  calc ENNReal.ofReal (|v y - v_B|)
    _ ≤ (⨍⁻ w in B, ENNReal.ofReal (|v y - v w| ^ p) ∂μ) ^ (1 / p) := havg_le
    _ ≤ (ENNReal.ofReal C₀ * ∫⁻ w in B, K_w w ∂μ) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hint_w (by positivity)
    _ = ENNReal.ofReal (2 ^ s * c_μ ^ (2 / p) * R ^ s) * (∫⁻ w in B, K_w w ∂μ) ^ (1 / p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hconst_pow]

/-- Fractional $(s, 1, q, p)$-Poincaré inequality on open balls for Lipschitz functions. -/
theorem fractional_poincare_ball [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {s p q : ℝ} (hs0 : 0 < s) (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (x₀ : X) {R : ℝ} (hR : 0 < R) {v : X → ℝ} {L : ℝ≥0} (hv : LipschitzWith L v) :
    ⨍⁻ y in Metric.ball x₀ R, ENNReal.ofReal (|v y - ⨍ w in Metric.ball x₀ R, v w ∂μ|) ∂μ ≤
      ENNReal.ofReal (2 ^ s * c_μ ^ (2 / p) * R ^ s) *
        (⨍⁻ y in Metric.ball x₀ R,
          (∫⁻ w in Metric.ball x₀ R,
            ENNReal.ofReal (|v y - v w| ^ p) /
              (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ) ^ (q / p)
          ∂μ) ^ (1 / q) := by
  have hp1 : 1 ≤ p := hq1.trans hqp
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set B : Set X := Metric.ball x₀ R
  have hμB_pos : 0 < μ B := hball_pos x₀ hR
  have hμB_fin : μ B < ⊤ := hball_fin x₀ hR
  set v_B : ℝ := ⨍ w in B, v w ∂μ
  have hae_y : AEMeasurable (fun y ↦ ENNReal.ofReal |v y - v_B|) (μ.restrict B) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.comp (hv.continuous.sub continuous_const)).measurable).aemeasurable
  set I_y : X → ℝ≥0∞ := fun y ↦
    ∫⁻ w in B,
      ENNReal.ofReal (|v y - v w| ^ p) /
        (ENNReal.ofReal (dist y w ^ (s * p)) * μ (Metric.ball y (dist y w))) ∂μ
  set C₁ : ℝ≥0∞ := ENNReal.ofReal (2 ^ s * c_μ ^ (2 / p) * R ^ s)
  calc ⨍⁻ y in B, ENNReal.ofReal (|v y - v_B|) ∂μ
    _ ≤ (⨍⁻ y in B, ENNReal.ofReal (|v y - v_B|) ^ q ∂μ) ^ (1 / q) :=
      setLAverage_le_rpow_setLAverage hμB_pos hμB_fin hae_y hq1
    _ ≤ (⨍⁻ y in B, (C₁ * I_y y ^ (1 / p)) ^ q ∂μ) ^ (1 / q) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      rw [setLAverage_eq, setLAverage_eq]
      apply ENNReal.div_le_div_right
      exact setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦
        ENNReal.rpow_le_rpow
          (fractional_poincare_pointwise hcμ hball_pos hball_fin hdoub hs0 hp1 x₀ hR hv hy) hq0.le
    _ = C₁ * (⨍⁻ y in B, I_y y ^ (q / p) ∂μ) ^ (1 / q) := by
      have hrw : ∀ y : X, (C₁ * I_y y ^ (1 / p)) ^ q = C₁ ^ q * I_y y ^ (q / p) := fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
      simp_rw [hrw]
      rw [setLAverage_eq, setLAverage_eq,
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top),
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc _ (∫⁻ a in B, I_y a ^ (q / p) ∂μ),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      dsimp [C₁]; simp only [div_eq_mul_inv]

private lemma holefilling_annulus_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {s p σ κ r : ℝ}
    (hs0 : 0 < s) (hp : 1 ≤ p) (hκ : 2 ≤ κ) (hr : 0 < r)
    {E : Set X} {z : X} (hF_sub : truncationSet E z r ⊆ Metric.closedBall z r)
    (hzF : z ∈ truncationSet E z r) (u : X → ℝ) :
    ∫⁻ x in (Metric.ball z (σ * κ * r) \ truncationSet E z r) \ Metric.ball z (κ * r),
      ENNReal.ofReal (|u x| ^ p) /
        ENNReal.ofReal (Metric.infDist x (truncationSet E z r) ^ (s * p)) ∂μ ≤
      ENNReal.ofReal (r ^ (-(s * p))) *
        ∫⁻ x in Metric.ball z (σ * κ * r), ENNReal.ofReal (|u x| ^ p) ∂μ := by
  have hsp_pos : 0 < s * p := mul_pos hs0 (zero_lt_one.trans_le hp)
  set F : Set X := truncationSet E z r
  have hS_ann_meas : MeasurableSet ((Metric.ball z (σ * κ * r) \ F) \ Metric.ball z (κ * r)) :=
    (Metric.isOpen_ball.measurableSet.diff isClosed_closure.measurableSet).diff
      Metric.isOpen_ball.measurableSet
  calc ∫⁻ x in (Metric.ball z (σ * κ * r) \ F) \ Metric.ball z (κ * r),
        ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ
    _ ≤ ∫⁻ x in (Metric.ball z (σ * κ * r) \ F) \ Metric.ball z (κ * r),
          ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (|u x| ^ p) ∂μ := by
      refine setLIntegral_mono' hS_ann_meas fun x hx ↦ ?_
      have hx_not_small : κ * r ≤ dist x z := by simpa [Metric.mem_ball] using hx.2
      have hdist_ge_r : r ≤ Metric.infDist x F := by
        refine (Metric.le_infDist ⟨z, hzF⟩).mpr fun w hwF ↦ ?_
        have hwz : dist w z ≤ r := Metric.mem_closedBall.mp (hF_sub hwF)
        have htri := dist_triangle x w z
        nlinarith
      have hden_le :
          ENNReal.ofReal (r ^ (s * p)) ≤ ENNReal.ofReal (Metric.infDist x F ^ (s * p)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hdist_ge_r hsp_pos.le)
      calc ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
        _ ≤ ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (r ^ (s * p)) :=
            ENNReal.div_le_div_left hden_le _
        _ = ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (|u x| ^ p) := by
          rw [div_eq_mul_inv, mul_comm, Real.rpow_neg hr.le,
            ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _)]
    _ ≤ ∫⁻ x in Metric.ball z (σ * κ * r),
          ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (|u x| ^ p) ∂μ :=
      lintegral_mono_set (sdiff_subset.trans sdiff_subset)
    _ = ENNReal.ofReal (r ^ (-(s * p))) *
          ∫⁻ x in Metric.ball z (σ * κ * r), ENNReal.ofReal (|u x| ^ p) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

omit [PseudoMetricSpace X] in
private lemma holefilling_big_split [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 1 ≤ p)
    {B_big : Set X} {u : X → ℝ} (hu_meas : Measurable u) (u_big u_small : ℝ) :
    ∫⁻ x in B_big, ENNReal.ofReal (|u x| ^ p) ∂μ ≤
      ENNReal.ofReal (3 ^ p) *
        ((∫⁻ x in B_big, ENNReal.ofReal (|u x - u_big| ^ p) ∂μ) +
          μ B_big * ENNReal.ofReal (|u_big - u_small| ^ p) +
          μ B_big * ENNReal.ofReal (|u_small| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h3p : ∀ x : X, ENNReal.ofReal (|u x| ^ p) ≤
      ENNReal.ofReal (3 ^ p) *
        (ENNReal.ofReal (|u x - u_big| ^ p) + ENNReal.ofReal (|u_big - u_small| ^ p) +
          ENNReal.ofReal (|u_small| ^ p)) := by
    intro x
    set a : ℝ := |u x - u_big|; set b : ℝ := |u_big - u_small|; set c : ℝ := |u_small|
    have habc : |u x| ≤ a + b + c := by
      have h1 : u x = (u x - u_big) + (u_big - u_small) + u_small := by ring
      calc |u x| = |(u x - u_big) + (u_big - u_small) + u_small| := by rw [← h1]
        _ ≤ |(u x - u_big) + (u_big - u_small)| + |u_small| := abs_add_le _ _
        _ ≤ a + b + c := add_le_add_left (abs_add_le _ _) _
    set m : ℝ := max a (max b c)
    have hm_nonneg : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
    have habc_le_3m : a + b + c ≤ 3 * m := by
      linarith [le_max_left a (max b c), le_trans (le_max_left b c) (le_max_right a (max b c)),
        le_trans (le_max_right b c) (le_max_right a (max b c))]
    have hmp_le : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
      dsimp [m]
      rcases le_total a (max b c) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total b c with h2 | h2
        · rw [max_eq_right h2]
          linarith [Real.rpow_nonneg (abs_nonneg (u x - u_big)) p,
            Real.rpow_nonneg (abs_nonneg (u_big - u_small)) p]
        · rw [max_eq_left h2]
          linarith [Real.rpow_nonneg (abs_nonneg (u x - u_big)) p,
            Real.rpow_nonneg (abs_nonneg u_small) p]
      · rw [max_eq_left h1]
        linarith [Real.rpow_nonneg (abs_nonneg (u_big - u_small)) p,
          Real.rpow_nonneg (abs_nonneg u_small) p]
    have hreal : |u x| ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
      calc |u x| ^ p ≤ (a + b + c) ^ p := Real.rpow_le_rpow (abs_nonneg _) habc hp0.le
        _ ≤ (3 * m) ^ p := Real.rpow_le_rpow (by positivity) habc_le_3m hp0.le
        _ = 3 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nonneg
        _ ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := mul_le_mul_of_nonneg_left hmp_le (by positivity)
    calc ENNReal.ofReal (|u x| ^ p)
      _ ≤ ENNReal.ofReal (3 ^ p * (a ^ p + b ^ p + c ^ p)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (3 ^ p) *
            (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) + ENNReal.ofReal (c ^ p)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
  have h1 := lintegral_mono h3p (μ := μ.restrict B_big)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hae1 : AEMeasurable (fun x ↦ ENNReal.ofReal (|u x - u_big| ^ p)) (μ.restrict B_big) :=
    (ENNReal.measurable_ofReal.comp
      (((hu_meas.sub measurable_const).norm).pow_const p)).aemeasurable
  rw [lintegral_add_right' _ aemeasurable_const, lintegral_add_right' _ aemeasurable_const,
    lintegral_const, lintegral_const, Measure.restrict_apply_univ] at h1
  simpa [mul_comm (ENNReal.ofReal _)] using h1

omit [PseudoMetricSpace X] in
private lemma holefilling_avg_diff_bound [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 1 ≤ p)
    {B_big B_small : Set X} (hB_sub : B_small ⊆ B_big)
    (hμ_small_pos : 0 < μ B_small) (hμ_small_fin : μ B_small < ⊤)
    {C_vol : ℝ} (hμ_big_le_small : μ B_big ≤ ENNReal.ofReal C_vol * μ B_small)
    {u : X → ℝ} (hu_int_small : IntegrableOn u B_small μ) (u_big : ℝ) :
    μ B_big * ENNReal.ofReal (|u_big - ⨍ w in B_small, u w ∂μ| ^ p) ≤
      ENNReal.ofReal C_vol * ∫⁻ x in B_big, ENNReal.ofReal (|u x - u_big| ^ p) ∂μ := by
  have hconst_small : IntegrableOn (fun _ : X ↦ u_big) B_small μ :=
    integrableOn_const hμ_small_fin.ne
  have hdiff_eq : u_big - ⨍ w in B_small, u w ∂μ = ⨍ w in B_small, (u_big - u w) ∂μ := by
    rw [setAverage_fun_sub hconst_small hu_int_small]; congr 1
    rw [setAverage_eq, smul_eq_mul, setIntegral_const, smul_eq_mul]
    have hreal_ne0 : μ.real B_small ≠ 0 :=
      (ENNReal.toReal_pos hμ_small_pos.ne' hμ_small_fin.ne).ne'
    field_simp [hreal_ne0]
  have hpow_le : ENNReal.ofReal (|u_big - ⨍ w in B_small, u w ∂μ| ^ p) ≤
      ⨍⁻ w in B_small, ENNReal.ofReal (|u w - u_big| ^ p) ∂μ := by
    have h1 := ofReal_abs_setAverage_rpow_le hμ_small_pos hμ_small_fin
      (hconst_small.sub hu_int_small) hp
    simp only [Pi.sub_apply] at h1
    rw [← hdiff_eq] at h1
    refine h1.trans_eq ?_
    congr 2 with w; rw [abs_sub_comm]
  rw [setLAverage_eq] at hpow_le
  calc μ B_big * ENNReal.ofReal (|u_big - ⨍ w in B_small, u w ∂μ| ^ p)
    _ ≤ (ENNReal.ofReal C_vol * μ B_small) *
          ((∫⁻ w in B_small, ENNReal.ofReal (|u w - u_big| ^ p) ∂μ) / μ B_small) :=
      mul_le_mul' hμ_big_le_small hpow_le
    _ = ENNReal.ofReal C_vol * ∫⁻ w in B_small, ENNReal.ofReal (|u w - u_big| ^ p) ∂μ := by
      rw [mul_assoc, mul_comm (μ B_small) _,
        ENNReal.div_mul_cancel hμ_small_pos.ne' hμ_small_fin.ne]
    _ ≤ ENNReal.ofReal C_vol * ∫⁻ w in B_big, ENNReal.ofReal (|u w - u_big| ^ p) ∂μ :=
      mul_le_mul_right (lintegral_mono_set hB_sub) _

omit [PseudoMetricSpace X] in
private lemma holefilling_small_zero_bound [MeasurableSpace X] {μ : Measure X} {p : ℝ}
    (hp : 1 ≤ p) {B_big B_small F : Set X} (hB_meas : MeasurableSet B_small)
    (hF_meas : MeasurableSet F) (hμ_small_pos : 0 < μ B_small) (hμ_small_fin : μ B_small < ⊤)
    {C_vol : ℝ} (hμ_big_le_small : μ B_big ≤ ENNReal.ofReal C_vol * μ B_small)
    {u : X → ℝ} (hu_int_small : IntegrableOn u B_small μ) (hu_zero : ∀ x ∈ F, u x = 0) :
    μ B_big * ENNReal.ofReal (|⨍ w in B_small, u w ∂μ| ^ p) ≤
      ENNReal.ofReal C_vol * ∫⁻ x in B_small \ F, ENNReal.ofReal (|u x| ^ p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hS_in_meas : MeasurableSet (B_small \ F) := hB_meas.diff hF_meas
  have hind_eq : ∀ w ∈ B_small,
      ENNReal.ofReal (|u w| ^ p) =
        (B_small \ F).indicator (fun w ↦ ENNReal.ofReal (|u w| ^ p)) w := by
    intro w hw
    by_cases hwF : w ∈ F
    · have hw_not : w ∉ B_small \ F := fun h ↦ h.2 hwF
      simp [hu_zero w hwF, Real.zero_rpow hp0.ne', hw_not]
    · have hw_in : w ∈ B_small \ F := ⟨hw, hwF⟩
      simp [hw_in]
  have hpow_le : ENNReal.ofReal (|⨍ w in B_small, u w ∂μ| ^ p) ≤
      (∫⁻ w in B_small \ F, ENNReal.ofReal (|u w| ^ p) ∂μ) / μ B_small := by
    calc ENNReal.ofReal (|⨍ w in B_small, u w ∂μ| ^ p)
      _ ≤ ⨍⁻ w in B_small, ENNReal.ofReal (|u w| ^ p) ∂μ :=
        ofReal_abs_setAverage_rpow_le hμ_small_pos hμ_small_fin hu_int_small hp
      _ = (∫⁻ w in B_small,
            (B_small \ F).indicator (fun w ↦ ENNReal.ofReal (|u w| ^ p)) w ∂μ) / μ B_small := by
        rw [setLAverage_eq]; congr 1
        exact setLIntegral_congr_fun hB_meas hind_eq
      _ = (∫⁻ w in B_small \ F, ENNReal.ofReal (|u w| ^ p) ∂μ) / μ B_small := by
        rw [lintegral_indicator hS_in_meas, Measure.restrict_restrict hS_in_meas,
          inter_eq_left.mpr sdiff_subset]
  calc μ B_big * ENNReal.ofReal (|⨍ w in B_small, u w ∂μ| ^ p)
    _ ≤ (ENNReal.ofReal C_vol * μ B_small) *
          ((∫⁻ w in B_small \ F, ENNReal.ofReal (|u w| ^ p) ∂μ) / μ B_small) :=
      mul_le_mul' hμ_big_le_small hpow_le
    _ = ENNReal.ofReal C_vol * ∫⁻ w in B_small \ F, ENNReal.ofReal (|u w| ^ p) ∂μ := by
      rw [mul_assoc, mul_comm (μ B_small) _,
        ENNReal.div_mul_cancel hμ_small_pos.ne' hμ_small_fin.ne]

private lemma holefilling_small_weight_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {s p κ r : ℝ}
    (hs0 : 0 < s) (hp : 1 ≤ p) (hκ : 0 < κ) (hr : 0 < r)
    {F : Set X} (hF_closed : IsClosed F) {z : X} (hzF : z ∈ F) (u : X → ℝ) :
    ENNReal.ofReal (r ^ (-(s * p))) *
        ∫⁻ x in Metric.ball z (κ * r) \ F, ENNReal.ofReal (|u x| ^ p) ∂μ ≤
      ENNReal.ofReal (κ ^ (s * p)) *
        ∫⁻ x in Metric.ball z (κ * r) \ F,
          ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ := by
  have hsp_pos : 0 < s * p := mul_pos hs0 (zero_lt_one.trans_le hp)
  have hS_in_meas : MeasurableSet (Metric.ball z (κ * r) \ F) :=
    Metric.isOpen_ball.measurableSet.diff hF_closed.measurableSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS_in_meas fun x hx ↦ ?_
  have hdist_pos : 0 < Metric.infDist x F :=
    lt_of_le_of_ne Metric.infDist_nonneg fun heq ↦
      hx.2 ((hF_closed.mem_iff_infDist_zero ⟨z, hzF⟩).mpr heq.symm)
  have hdist_le : Metric.infDist x F ≤ κ * r :=
    (Metric.infDist_le_dist_of_mem hzF).trans (Metric.mem_ball.mp hx.1).le
  have hpow_le : Metric.infDist x F ^ (s * p) ≤ κ ^ (s * p) * r ^ (s * p) :=
    (Real.rpow_le_rpow hdist_pos.le hdist_le hsp_pos.le).trans_eq
      (Real.mul_rpow hκ.le hr.le)
  have hden_pos : 0 < ENNReal.ofReal (Metric.infDist x F ^ (s * p)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdist_pos _)
  have h1 : ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ≤
      ENNReal.ofReal (κ ^ (s * p)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc r ^ (-(s * p)) * Metric.infDist x F ^ (s * p)
      _ ≤ r ^ (-(s * p)) * (κ ^ (s * p) * r ^ (s * p)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = κ ^ (s * p) * (r ^ (-(s * p)) * r ^ (s * p)) := by ring
      _ = κ ^ (s * p) * r ^ (-(s * p) + s * p) := by rw [← Real.rpow_add hr]
      _ = κ ^ (s * p) := by rw [neg_add_cancel, Real.rpow_zero, mul_one]
  calc ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (|u x| ^ p)
    _ = (ENNReal.ofReal (r ^ (-(s * p))) * ENNReal.ofReal (Metric.infDist x F ^ (s * p))) *
          (ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))) := by
      rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal (|u x| ^ p)) _, ← mul_assoc,
        mul_assoc (ENNReal.ofReal (r ^ _)),
        ENNReal.mul_inv_cancel hden_pos.ne' ENNReal.ofReal_ne_top, mul_one]
    _ ≤ ENNReal.ofReal (κ ^ (s * p)) *
          (ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))) :=
      mul_le_mul_left h1 _

/-- Holefilling inequality for the fractional Hardy integral on concentric balls
`B(z, κ r) ⊆ B(z, σ κ r)` for Lipschitz functions vanishing on `F = truncationSet E z r`. -/
theorem holefilling_inequality [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    {E : Set X} (hE : IsClosed E)
    {σ κ : ℝ} (hσ : 1 ≤ σ) (hκ : 2 ≤ κ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {z : X}, z ∈ E → ∀ {r : ℝ}, 0 < r →
        ∀ {u : X → ℝ}, (∃ L : ℝ≥0, LipschitzWith L u) →
          (∀ x ∈ truncationSet E z r, u x = 0) →
          ∫⁻ x in Metric.ball z (σ * κ * r) \ truncationSet E z r,
            ENNReal.ofReal (|u x| ^ p) /
              ENNReal.ofReal (Metric.infDist x (truncationSet E z r) ^ (s * p)) ∂μ ≤
            ENNReal.ofReal C₁ * fracEnergy μ s p (Metric.ball z (σ * κ * r)) u +
            ENNReal.ofReal C₂ *
              ∫⁻ x in Metric.ball z (κ * r) \ truncationSet E z r,
                ENNReal.ofReal (|u x| ^ p) /
                  ENNReal.ofReal (Metric.infDist x (truncationSet E z r) ^ (s * p)) ∂μ := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have _ := hs1
  let k : ℕ := Nat.ceil (Real.log σ / Real.log 2)
  have hσ_le_2k : σ ≤ (2 : ℝ) ^ k := by
    have hk : Real.log σ / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
    have h1 : Real.log σ ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ (Real.log_pos one_lt_two)).mp hk
    calc σ = Real.exp (Real.log σ) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  let M_sk : ℝ := (2 ^ s * c_μ ^ (2 / p) * (σ * κ) ^ s) ^ p
  let C₁ : ℝ := 3 ^ p * (1 + c_μ ^ k) * M_sk
  let C₂ : ℝ := 1 + 3 ^ p * c_μ ^ k * κ ^ (s * p)
  refine ⟨C₁, C₂, by positivity, by positivity, ?_⟩
  intro z hz r hr u ⟨L, hu⟩ hu_zero
  obtain ⟨hzF, hF_sub, _⟩ := truncationSet_mem_and_subset hE hz hr
  set F : Set X := truncationSet E z r
  set B_big : Set X := Metric.ball z (σ * κ * r)
  set B_small : Set X := Metric.ball z (κ * r)
  have hR_small_pos : 0 < κ * r := by positivity
  have hR_big_pos : 0 < σ * κ * r := by positivity
  have hB_sub : B_small ⊆ B_big :=
    Metric.ball_subset_ball (by nlinarith [mul_pos (by linarith : (0 : ℝ) < κ) hr])
  have hμ_big_le_small : μ B_big ≤ ENNReal.ofReal (c_μ ^ k) * μ B_small := by
    have hsub_k : B_big ⊆ Metric.ball z ((2 : ℝ) ^ k * (κ * r)) :=
      Metric.ball_subset_ball (by
        calc σ * κ * r = σ * (κ * r) := by ring
          _ ≤ (2 : ℝ) ^ k * (κ * r) := mul_le_mul_of_nonneg_right hσ_le_2k (by positivity))
    exact (measure_mono hsub_k).trans (measure_ball_two_pow_mul_le hc0.le hdoub k z hR_small_pos)
  set S_in : Set X := B_small \ F
  set S_ann : Set X := (B_big \ F) \ B_small
  set H : X → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
  have hann := holefilling_annulus_le (μ := μ) (σ := σ) hs0 hp hκ hr
    (hF_sub.trans inter_subset_right) hzF u
  have hsplit := holefilling_big_split (μ := μ) (B_big := B_big) hp hu.continuous.measurable
    (⨍ w in B_big, u w ∂μ) (⨍ w in B_small, u w ∂μ)
  have havg_diff := holefilling_avg_diff_bound hp hB_sub (hball_pos z hR_small_pos)
    (hball_fin z hR_small_pos) hμ_big_le_small
    (lipschitzWith_integrableOn_ball hball_fin z hR_small_pos hu) (⨍ w in B_big, u w ∂μ)
  have hsmall0 := holefilling_small_zero_bound hp Metric.isOpen_ball.measurableSet
    isClosed_closure.measurableSet (hball_pos z hR_small_pos) (hball_fin z hR_small_pos)
    hμ_big_le_small (lipschitzWith_integrableOn_ball hball_fin z hR_small_pos hu) hu_zero
  have hsmall_wt :
      ENNReal.ofReal (r ^ (-(s * p))) * ∫⁻ x in S_in, ENNReal.ofReal (|u x| ^ p) ∂μ ≤
        ENNReal.ofReal (κ ^ (s * p)) * ∫⁻ x in S_in, H x ∂μ :=
    holefilling_small_weight_le (μ := μ) hs0 hp
      (lt_of_lt_of_le two_pos hκ) hr isClosed_closure hzF u
  set M_big : ℝ := (2 ^ s * c_μ ^ (2 / p) * (σ * κ * r) ^ s) ^ p
  have hpoincare_big :
      ∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ ≤
        ENNReal.ofReal M_big * fracEnergy μ s p B_big u := by
    rw [fracEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    have hpt := ENNReal.rpow_le_rpow
      (fractional_poincare_pointwise hcμ hball_pos hball_fin hdoub hs0 hp z hR_big_pos hu hy)
      hp0.le
    have hpos_base : 0 < 2 ^ s * c_μ ^ (2 / p) * (σ * κ * r) ^ s := by positivity
    rwa [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos hpos_base,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpt
  have hr_cancel : r ^ (-(s * p)) * M_big = M_sk := by
    dsimp [M_big, M_sk]
    have hR_split : (2 : ℝ) ^ s * c_μ ^ (2 / p) * (σ * κ * r) ^ s =
        (2 ^ s * c_μ ^ (2 / p) * (σ * κ) ^ s) * r ^ s := by
      rw [Real.mul_rpow (by positivity) hr.le]; ring
    rw [hR_split, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
    calc r ^ (-(s * p)) * ((2 ^ s * c_μ ^ (2 / p) * (σ * κ) ^ s) ^ p * r ^ (s * p))
      _ = (2 ^ s * c_μ ^ (2 / p) * (σ * κ) ^ s) ^ p * (r ^ (-(s * p)) * r ^ (s * p)) := by ring
      _ = (2 ^ s * c_μ ^ (2 / p) * (σ * κ) ^ s) ^ p := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
  have hunion : B_big \ F = S_in ∪ S_ann := by
    ext x; simp only [S_in, S_ann, mem_union, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ ↦
        (em (x ∈ B_small)).elim (fun h3 ↦ .inl ⟨h3, h2⟩) (fun h3 ↦ .inr ⟨⟨h1, h2⟩, h3⟩),
      fun h ↦ h.elim (fun ⟨h3, h2⟩ ↦ ⟨hB_sub h3, h2⟩) (fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩)⟩
  have hann_final : ∫⁻ x in S_ann, H x ∂μ ≤
      ENNReal.ofReal C₁ * fracEnergy μ s p B_big u +
        ENNReal.ofReal (3 ^ p * c_μ ^ k * κ ^ (s * p)) * ∫⁻ x in S_in, H x ∂μ := by
    have hstepA :
        (∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ) +
          μ B_big * ENNReal.ofReal (|⨍ w in B_big, u w ∂μ - ⨍ w in B_small, u w ∂μ| ^ p) ≤
        ENNReal.ofReal ((1 + c_μ ^ k) * M_big) * fracEnergy μ s p B_big u := by
      calc (∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ) +
            μ B_big * ENNReal.ofReal (|⨍ w in B_big, u w ∂μ - ⨍ w in B_small, u w ∂μ| ^ p)
        _ ≤ 1 * (∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ) +
              ENNReal.ofReal (c_μ ^ k) *
                ∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ := by
          rw [one_mul]; exact add_le_add_right havg_diff _
        _ = ENNReal.ofReal (1 + c_μ ^ k) *
              ∫⁻ x in B_big, ENNReal.ofReal (|u x - ⨍ w in B_big, u w ∂μ| ^ p) ∂μ := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; ring
        _ ≤ ENNReal.ofReal (1 + c_μ ^ k) * (ENNReal.ofReal M_big * fracEnergy μ s p B_big u) :=
          mul_le_mul_right hpoincare_big _
        _ = ENNReal.ofReal ((1 + c_μ ^ k) * M_big) * fracEnergy μ s p B_big u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    calc ∫⁻ x in S_ann, H x ∂μ
      _ ≤ ENNReal.ofReal (r ^ (-(s * p))) * ∫⁻ x in B_big, ENNReal.ofReal (|u x| ^ p) ∂μ := hann
      _ ≤ ENNReal.ofReal (r ^ (-(s * p))) * (ENNReal.ofReal (3 ^ p) *
            (ENNReal.ofReal ((1 + c_μ ^ k) * M_big) * fracEnergy μ s p B_big u +
              ENNReal.ofReal (c_μ ^ k) * ∫⁻ x in S_in, ENNReal.ofReal (|u x| ^ p) ∂μ)) :=
        mul_le_mul_right (hsplit.trans (mul_le_mul_right (add_le_add hstepA hsmall0) _)) _
      _ = ENNReal.ofReal (3 ^ p * (1 + c_μ ^ k) * (r ^ (-(s * p)) * M_big)) *
            fracEnergy μ s p B_big u + ENNReal.ofReal (3 ^ p * c_μ ^ k) *
            (ENNReal.ofReal (r ^ (-(s * p))) * ∫⁻ x in S_in, ENNReal.ofReal (|u x| ^ p) ∂μ) := by
        rw [mul_add (ENNReal.ofReal (3 ^ p)), mul_add (ENNReal.ofReal (r ^ (-(s * p))))]
        congr 1
        · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        · rw [mul_left_comm (ENNReal.ofReal (r ^ (-(s * p)))),
            mul_left_comm (ENNReal.ofReal (r ^ (-(s * p)))),
            ← mul_assoc (ENNReal.ofReal (3 ^ p)), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C₁ * fracEnergy μ s p B_big u +
            ENNReal.ofReal (3 ^ p * c_μ ^ k) *
              (ENNReal.ofReal (κ ^ (s * p)) * ∫⁻ x in S_in, H x ∂μ) := by
        rw [hr_cancel]; exact add_le_add_right (mul_le_mul_right hsmall_wt _) _
      _ = ENNReal.ofReal C₁ * fracEnergy μ s p B_big u +
            ENNReal.ofReal (3 ^ p * c_μ ^ k * κ ^ (s * p)) * ∫⁻ x in S_in, H x ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hS_ann_meas : MeasurableSet S_ann :=
    (Metric.isOpen_ball.measurableSet.diff isClosed_closure.measurableSet).diff
      Metric.isOpen_ball.measurableSet
  calc ∫⁻ x in B_big \ F, H x ∂μ
    _ = (∫⁻ x in S_in, H x ∂μ) + ∫⁻ x in S_ann, H x ∂μ := by
      rw [hunion]; exact lintegral_union hS_ann_meas (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
    _ ≤ (∫⁻ x in S_in, H x ∂μ) + (ENNReal.ofReal C₁ * fracEnergy μ s p B_big u +
          ENNReal.ofReal (3 ^ p * c_μ ^ k * κ ^ (s * p)) * ∫⁻ x in S_in, H x ∂μ) :=
      add_le_add_right hann_final _
    _ = ENNReal.ofReal C₁ * fracEnergy μ s p B_big u +
          ENNReal.ofReal C₂ * ∫⁻ x in S_in, H x ∂μ := by
      dsimp [C₂]; rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]; ring

end PoincareAndHolefilling

end Papers.arxiv_2311_12748
