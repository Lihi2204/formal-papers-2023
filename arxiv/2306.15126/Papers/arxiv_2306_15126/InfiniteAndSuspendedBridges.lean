module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.GraphlikeEmbedding
public import Papers.arxiv_2306_15126.PlanarBridgeMultiEquilibria

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Countably Infinite Equilibria (`Σ^∞`) and Higher-Dimensional Suspensions (Remarks 2 and 3)

Formalizes Remarks 2 and 3 of Arathoon–Kvalheim (`arXiv:2306.15126v2`):

1. **Countably infinite stacked bridge surface `Σ^∞` (`bridgeEmbedInf`,
   `isSmoothEmbedding_bridgeEmbedInf`)**: continues stacking punctured horizontal planes
   $A_0, A_1, A_2, \dots$ downwards to $-\infty$ and snakes the connecting bridge curve upwards
   through $(0, 0, -j)$ for every $j \in \mathbb{N}$ (Remark 2, `\label{extended}`). On every
   half-plane $\{u_0 \le 2l - 3\}$, `bridgeEmbedInf` agrees with a vertical translate of
   `bridgeEmbed l`, immediately yielding $C^\infty$ smoothness, immersion, injectivity, properness,
   and flow invariance under `linearFlow saddleCenterGen3`.
2. **Planar flow with countably infinitely many isolated equilibria
   (`planarCountableEquilibriaFlow`)**: proves that the pulled-back $C^\infty$ flow on
   $\mathbb{R}^2$ is linearized in $(\mathbb{R}^3, \text{saddleCenterGen3})$ and has exact
   equilibrium set $\{\text{bridgeEquilibriumParam } j = (2j - 1, 0) \mid j \in \mathbb{N}\}$, with
   every equilibrium isolated.
3. **Higher-dimensional suspensions to $\mathbb{R}^k$ for all $k \ge 2$
   (`suspendedMultiEquilibriaFlow`, `suspendedCountableEquilibriaFlow`)**: suspends the planar
   systems on $\mathbb{R}^2$ with $\dot{w} = w$ on $\mathbb{R}^d$ ($k = 2 + d$) via `prodExpFlow`
   (Remark 3, `\label{big_dim}`), preserving smoothness, linearizability into $\mathbb{R}^{k+1}$,
   and exact countable/finite isolated equilibrium sets.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Infinite stacked bridge embedding `Σ^∞` (Remark 2, `\label{extended}`) -/

section InfiniteBridgeSurface

/-- Infinite horizontal wave profile `bridgeWaveInf`: linear slope `(π/2)(-x - 1)` for `x ≤ -2`
and `-cos((π/2) x)` for all `x ≥ -1`, oscillating through infinitely many zeros `2j - 1`
(`j ∈ ℕ`). -/
noncomputable def bridgeWaveInf (x : ℝ) : ℝ :=
  smoothBlend (-2) (-1)
    (fun t ↦ (Real.pi / 2) * (-t - 1))
    (fun t ↦ -Real.cos ((Real.pi / 2) * t)) x

lemma bridgeWaveInf_eq_bridgeWave {l : ℕ} {x : ℝ} (hx : x ≤ 2 * (l : ℝ) - 3) :
    bridgeWaveInf x = bridgeWave l x := by
  have hinner : smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
      (fun t ↦ -Real.cos ((Real.pi / 2) * t))
      (fun t ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (t - (2 * (l : ℝ) - 3))) x =
      -Real.cos ((Real.pi / 2) * x) :=
    smoothBlend_of_le (by linarith) _ _ hx
  rw [bridgeWaveInf, bridgeWave_def, smoothBlend_def, smoothBlend_def, hinner]

/-- Infinite staircase vertical profile `bridgeHeightInf u v = -∑_{m ≥ 0} cellDrop m u v`,
truncated at `Nat.floor (max u 0) + 2` (all higher terms vanish identically). -/
noncomputable def bridgeHeightInf (u v : ℝ) : ℝ :=
  -∑ m ∈ Finset.range (Nat.floor (max u 0) + 2), cellDrop m u v

lemma bridgeHeightInf_eq_neg_sum {N : ℕ} {u v : ℝ} (hu : u ≤ 2 * (N : ℝ) - 1) :
    bridgeHeightInf u v = -∑ m ∈ Finset.range N, cellDrop m u v := by
  dsimp only [bridgeHeightInf]
  congr 1
  let M := Nat.floor (max u 0) + 2
  have hM_bound : u ≤ 2 * (M : ℝ) - 1 := by
    have hfl : max u 0 < (Nat.floor (max u 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : u ≤ max u 0 := le_max_left u 0
    have hcast : (M : ℝ) = (Nat.floor (max u 0) : ℝ) + 2 := by dsimp [M]; push_cast; ring
    linarith
  rcases le_or_gt M N with hMN | hNM
  · rw [← Finset.sum_subset (Finset.range_mono hMN)]
    intro m hm hnot
    rw [Finset.mem_range, not_lt] at hnot
    have hm_ge : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnot
    exact cellDrop_of_le (by linarith)
  · symm
    rw [← Finset.sum_subset (Finset.range_mono hNM.le)]
    intro m hm hnot
    rw [Finset.mem_range, not_lt] at hnot
    have hm_ge : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnot
    exact cellDrop_of_le (by linarith)

/-- Infinite stacked bridge map `bridgeEmbedInf : (Fin 2 → ℝ) → (Fin 3 → ℝ)` whose image is the
surface `Σ^∞ ⊂ ℝ^3` of Remark 2 (`\label{extended}`). -/
noncomputable def bridgeEmbedInf (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => bridgeWaveInf (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2)
    | 1 => u 1
    | 2 => bridgeHeightInf (u 0) (u 1)

lemma bridgeEmbedInf_apply_zero (u : Fin 2 → ℝ) :
    bridgeEmbedInf u 0 = bridgeWaveInf (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2) := rfl

lemma bridgeEmbedInf_apply_one (u : Fin 2 → ℝ) : bridgeEmbedInf u 1 = u 1 := rfl

lemma bridgeEmbedInf_apply_two (u : Fin 2 → ℝ) :
    bridgeEmbedInf u 2 = bridgeHeightInf (u 0) (u 1) := rfl

/-- On `{u | u 0 ≤ 2l - 3}` (`l ≥ 2`), `bridgeEmbedInf u` equals `bridgeEmbed l u` shifted
vertically by `-(l - 1)`. -/
lemma bridgeEmbedInf_eq_shift_bridgeEmbed {l : ℕ} (hl : 2 ≤ l) {u : Fin 2 → ℝ}
    (hu : u 0 ≤ 2 * (l : ℝ) - 3) :
    bridgeEmbedInf u =
      ![bridgeEmbed l u 0, bridgeEmbed l u 1, bridgeEmbed l u 2 - ((l : ℝ) - 1)] := by
  have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  ext i
  fin_cases i
  · change bridgeWaveInf (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2) = bridgeEmbed l u 0
    rw [bridgeEmbed_apply_zero, bridgeWaveInf_eq_bridgeWave hu]
  · simp [bridgeEmbedInf_apply_one, bridgeEmbed_apply_one]
  · change bridgeHeightInf (u 0) (u 1) = bridgeEmbed l u 2 - ((l : ℝ) - 1)
    rw [bridgeEmbed_apply_two,
      bridgeHeightInf_eq_neg_sum (N := l - 1) (by rw [hl_sub]; linarith), bridgeHeight_def]
    ring

lemma contDiff_bridgeEmbedInf : ContDiff ℝ ∞ bridgeEmbedInf := by
  rw [contDiff_iff_contDiffAt]
  intro u
  let N : ℕ := Nat.floor (max (u 0) 0) + 2
  let l : ℕ := N + 2
  have hl : 2 ≤ l := by omega
  have hlt : u 0 < 2 * (l : ℝ) - 3 := by
    have hfl : max (u 0) 0 < (Nat.floor (max (u 0) 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : u 0 ≤ max (u 0) 0 := le_max_left _ _
    have hl_cast : (l : ℝ) = (Nat.floor (max (u 0) 0) : ℝ) + 4 := by
      dsimp [l, N]; push_cast; ring
    linarith
  let g : (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ bridgeEmbed l w - ![0, 0, (l : ℝ) - 1]
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_bridgeEmbed l).sub contDiff_const
  have hev : bridgeEmbedInf =ᶠ[𝓝 u] g := by
    have hopen : IsOpen {w : Fin 2 → ℝ | w 0 < 2 * (l : ℝ) - 3} :=
      isOpen_lt (continuous_apply 0) continuous_const
    filter_upwards [hopen.mem_nhds hlt] with w hw
    rw [bridgeEmbedInf_eq_shift_bridgeEmbed hl hw.le]
    ext i
    fin_cases i <;> (simp only [g, Pi.sub_apply]; first | exact (sub_zero _).symm | rfl)
  exact hg_cd.contDiffAt.congr_of_eventuallyEq hev

theorem bridgeEmbedInf_injective : Function.Injective bridgeEmbedInf := by
  intro u w heq
  let N : ℕ := Nat.floor (max (max (u 0) (w 0)) 0) + 2
  let l : ℕ := N + 2
  have hl : 2 ≤ l := by omega
  have hfl : max (max (u 0) (w 0)) 0 < (Nat.floor (max (max (u 0) (w 0)) 0) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hl_cast : (l : ℝ) = (Nat.floor (max (max (u 0) (w 0)) 0) : ℝ) + 4 := by
    dsimp [l, N]; push_cast; ring
  have hu : u 0 ≤ 2 * (l : ℝ) - 3 := by
    have := le_trans (le_max_left (u 0) (w 0)) (le_max_left _ (0 : ℝ))
    linarith
  have hw : w 0 ≤ 2 * (l : ℝ) - 3 := by
    have := le_trans (le_max_right (u 0) (w 0)) (le_max_left _ (0 : ℝ))
    linarith
  rw [bridgeEmbedInf_eq_shift_bridgeEmbed hl hu, bridgeEmbedInf_eq_shift_bridgeEmbed hl hw] at heq
  apply bridgeEmbed_injective hl
  ext i
  fin_cases i
  · exact congr_fun heq 0
  · exact congr_fun heq 1
  · have h2 : bridgeEmbed l u 2 - ((l : ℝ) - 1) = bridgeEmbed l w 2 - ((l : ℝ) - 1) :=
      congr_fun heq 2
    change bridgeEmbed l u 2 = bridgeEmbed l w 2
    linarith

theorem isImmersion_bridgeEmbedInf (u : Fin 2 → ℝ) :
    Function.Injective (fderiv ℝ bridgeEmbedInf u) := by
  let N : ℕ := Nat.floor (max (u 0) 0) + 2
  let l : ℕ := N + 2
  have hl : 2 ≤ l := by omega
  have hlt : u 0 < 2 * (l : ℝ) - 3 := by
    have hfl : max (u 0) 0 < (Nat.floor (max (u 0) 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : u 0 ≤ max (u 0) 0 := le_max_left _ _
    have hl_cast : (l : ℝ) = (Nat.floor (max (u 0) 0) : ℝ) + 4 := by
      dsimp [l, N]; push_cast; ring
    linarith
  let g : (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
    fun w ↦ bridgeEmbed l w - ![0, 0, (l : ℝ) - 1]
  have hev : bridgeEmbedInf =ᶠ[𝓝 u] g := by
    have hopen : IsOpen {w : Fin 2 → ℝ | w 0 < 2 * (l : ℝ) - 3} :=
      isOpen_lt (continuous_apply 0) continuous_const
    filter_upwards [hopen.mem_nhds hlt] with w hw
    rw [bridgeEmbedInf_eq_shift_bridgeEmbed hl hw.le]
    ext i
    fin_cases i <;> (simp only [g, Pi.sub_apply]; first | exact (sub_zero _).symm | rfl)
  have hf_eq : fderiv ℝ bridgeEmbedInf u = fderiv ℝ g u := hev.fderiv_eq
  have hg_fderiv : fderiv ℝ g u = fderiv ℝ (bridgeEmbed l) u := by
    have h1 : HasFDerivAt (bridgeEmbed l) (fderiv ℝ (bridgeEmbed l) u) u :=
      ((contDiff_bridgeEmbed l).differentiable (by decide) u).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ (bridgeEmbed l) u) u := by
      simpa [g] using h1.sub_const (![0, 0, (l : ℝ) - 1] : Fin 3 → ℝ)
    exact h2.fderiv
  rw [hf_eq, hg_fderiv]
  exact isImmersion_bridgeEmbed hl u

theorem isClosedEmbedding_bridgeEmbedInf : Topology.IsClosedEmbedding bridgeEmbedInf := by
  have hcont : Continuous bridgeEmbedInf := contDiff_bridgeEmbedInf.continuous
  have hproper : IsProperMap bridgeEmbedInf := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let B : ℝ := Real.sqrt 2 * max R 0
    let M : ℝ := max (max R 0) (max (1 + (2 / Real.pi) * B) (2 * max R 0 + 3))
    have hsub : bridgeEmbedInf ⁻¹' K ⊆ Metric.closedBall 0 M := by
      intro u hu
      have hmem : bridgeEmbedInf u ∈ Metric.closedBall 0 R := hR hu
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by
        have h0 : ‖bridgeEmbedInf u‖ ≤ R := by simpa [dist_zero_right] using hmem
        exact le_trans (norm_nonneg _) h0)] at hmem
      have hu1_le : |u 1| ≤ max R 0 :=
        le_trans (by simpa [bridgeEmbedInf_apply_one] using hmem 1) (le_max_left R 0)
      have h2_le : |bridgeHeightInf (u 0) (u 1)| ≤ max R 0 :=
        le_trans (by simpa [bridgeEmbedInf_apply_two] using hmem 2) (le_max_left R 0)
      have h0_le : |bridgeWaveInf (u 0)| * Real.sqrt (u 1 ^ 2 + 1 / 2) ≤ max R 0 := by
        have h0 := hmem 0
        rw [bridgeEmbedInf_apply_zero, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < Real.sqrt (u 1 ^ 2 + 1 / 2))] at h0
        exact le_trans h0 (le_max_left R 0)
      have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (u 1 ^ 2 + 1 / 2) := by
        rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 1)])
      have hwave_le : |bridgeWaveInf (u 0)| ≤ B := by
        have h1 : |bridgeWaveInf (u 0)| * (1 / Real.sqrt 2) ≤ max R 0 :=
          le_trans (mul_le_mul_of_nonneg_left hsqrt_ge (abs_nonneg _)) h0_le
        have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        dsimp only [B]
        calc |bridgeWaveInf (u 0)|
            = (|bridgeWaveInf (u 0)| * (1 / Real.sqrt 2)) * Real.sqrt 2 := by
                field_simp [hsq2_pos.ne']
          _ ≤ max R 0 * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_right h1 hsq2_pos.le
          _ = Real.sqrt 2 * max R 0 := mul_comm _ _
      have hu0_le : |u 0| ≤ M := by
        rcases le_or_gt (u 0) (-2) with hlo | hlo
        · rw [bridgeWaveInf_eq_bridgeWave (l := 2) (by norm_num; linarith),
            bridgeWave_of_le_neg_two hlo, abs_mul,
            abs_of_pos (by positivity : 0 < Real.pi / 2), abs_of_nonneg (by linarith)] at hwave_le
          have hbound : -u 0 - 1 ≤ (2 / Real.pi) * B := by
            calc -u 0 - 1 = ((Real.pi / 2) * (-u 0 - 1)) * (2 / Real.pi) := by
                  field_simp [Real.pi_ne_zero]
              _ ≤ B * (2 / Real.pi) :=
                  mul_le_mul_of_nonneg_right hwave_le (by positivity)
              _ = (2 / Real.pi) * B := mul_comm _ _
          rw [abs_of_nonpos (by linarith)]
          exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hu0_upper : u 0 ≤ 2 * max R 0 + 3 := by
            by_contra hgt
            push Not at hgt
            let k : ℕ := Nat.floor (max R 0) + 1
            have hk_le : 2 * (k : ℝ) + 1 ≤ u 0 := by
              have hfl : (Nat.floor (max R 0) : ℝ) ≤ max R 0 := Nat.floor_le (le_max_right R 0)
              have hk_cast : (k : ℝ) = (Nat.floor (max R 0) : ℝ) + 1 := by
                dsimp [k]; push_cast; ring
              linarith
            let N : ℕ := Nat.floor (max (u 0) 0) + 2
            have hk_lt_N : k < N := by
              have hfl : max R 0 < (Nat.floor (max R 0) : ℝ) + 1 := Nat.lt_floor_add_one _
              have hu_pos : 0 ≤ u 0 := by
                have : 0 ≤ max R 0 := le_max_right R 0
                linarith
              have hmax_u : max (u 0) 0 = u 0 := max_eq_left hu_pos
              have hfl_u : max (u 0) 0 < (Nat.floor (max (u 0) 0) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              have hlt_r : (k : ℝ) < (N : ℝ) := by
                have hk_cast : (k : ℝ) = (Nat.floor (max R 0) : ℝ) + 1 := by
                  dsimp [k]; push_cast; ring
                have hN_cast : (N : ℝ) = (Nat.floor (max (u 0) 0) : ℝ) + 2 := by
                  dsimp [N]; push_cast; ring
                linarith
              exact Nat.cast_lt.mp hlt_r
            have hsum_ge : (k : ℝ) + 1 ≤ ∑ m ∈ Finset.range N, cellDrop m (u 0) (u 1) := by
              have hsub_range : Finset.range (k + 1) ⊆ Finset.range N :=
                Finset.range_mono (by omega)
              have hle_sum : ∑ m ∈ Finset.range (k + 1), cellDrop m (u 0) (u 1) ≤
                  ∑ m ∈ Finset.range N, cellDrop m (u 0) (u 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range
                  fun m _ _ ↦ (cellDrop_mem_Icc m (u 0) (u 1)).1
              have hterm : ∀ m ∈ Finset.range (k + 1), cellDrop m (u 0) (u 1) = 1 := by
                intro m hm
                have hm_le : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp
                  (Finset.mem_range.mp hm))
                exact cellDrop_of_ge (by linarith)
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_one, Nat.cast_add, Nat.cast_one] at hle_sum
              exact hle_sum
            have habs_h : (k : ℝ) + 1 ≤ |bridgeHeightInf (u 0) (u 1)| := by
              dsimp only [bridgeHeightInf]
              rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ (cellDrop_mem_Icc m _ _).1)]
              exact hsum_ge
            have hfl_gt : max R 0 < (k : ℝ) := by
              have hfl : max R 0 < (Nat.floor (max R 0) : ℝ) + 1 := Nat.lt_floor_add_one _
              have hk_cast : (k : ℝ) = (Nat.floor (max R 0) : ℝ) + 1 := by
                dsimp [k]; push_cast; ring
              linarith
            linarith
          have hM_ge : 2 * max R 0 + 3 ≤ M :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
          rw [abs_le]
          refine ⟨by linarith, by linarith⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) hu0_le)]
      intro i
      fin_cases i
      · simpa using hu0_le
      · exact le_trans hu1_le (le_max_left (max R 0) _)
    exact (isCompact_closedBall (0 : Fin 2 → ℝ) M).of_isClosed_subset
      (hK.isClosed.preimage hcont) hsub
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont bridgeEmbedInf_injective hproper.isClosedMap

/-- `bridgeEmbedInf : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is a `C^∞` embedding of `ℝ^2` onto `Σ^∞`. -/
theorem isSmoothEmbedding_bridgeEmbedInf :
    IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) bridgeEmbedInf :=
  isSmoothEmbedding_of_contDiff contDiff_bridgeEmbedInf
    isImmersion_bridgeEmbedInf isClosedEmbedding_bridgeEmbedInf.isEmbedding

/-- `Set.range bridgeEmbedInf = Σ^∞` is invariant under `linearFlow saddleCenterGen3`. -/
theorem range_bridgeEmbedInf_invariant (t : ℝ) (u : Fin 2 → ℝ) :
    ∃ u' : Fin 2 → ℝ, linearFlow saddleCenterGen3 t (bridgeEmbedInf u) = bridgeEmbedInf u' := by
  let N : ℕ := Nat.floor (max (u 0) 0) + 2
  let l : ℕ := N + 2
  have hl : 2 ≤ l := by omega
  have hu : u 0 < 2 * (l : ℝ) - 4 := by
    have hfl : max (u 0) 0 < (Nat.floor (max (u 0) 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : u 0 ≤ max (u 0) 0 := le_max_left _ _
    have hl_cast : (l : ℝ) = (Nat.floor (max (u 0) 0) : ℝ) + 4 := by
      dsimp [l, N]; push_cast; ring
    linarith
  obtain ⟨u', hu'⟩ := range_bridgeEmbed_invariant hl t u
  have h2_eq : bridgeEmbed l u' 2 = bridgeEmbed l u 2 := by
    have h2 := congr_fun hu' 2
    rw [linearFlow_saddleCenterGen3] at h2
    simpa using h2.symm
  have hu'_bound : u' 0 ≤ 2 * (l : ℝ) - 3 := by
    by_contra hgt
    push Not at hgt
    have hz_u' : bridgeEmbed l u' 2 = 0 := bridgeHeight_eq_zero_of_ge_top hl hgt.le
    have hz_u : bridgeEmbed l u 2 = 0 := h2_eq.symm.trans hz_u'
    have hsum_eq : sumCellDrop l (u 0) (u 1) = (l : ℝ) - 1 := by
      rw [bridgeEmbed_apply_two, bridgeHeight_eq_sub_sumCellDrop] at hz_u
      linarith
    have htop := sumCellDrop_eq_top_imp hl hsum_eq
    linarith
  refine ⟨u', ?_⟩
  rw [bridgeEmbedInf_eq_shift_bridgeEmbed hl (by linarith),
    bridgeEmbedInf_eq_shift_bridgeEmbed hl hu'_bound, linearFlow_saddleCenterGen3]
  have h0 := congr_fun hu' 0
  have h1 := congr_fun hu' 1
  rw [linearFlow_saddleCenterGen3] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simp [h2_eq]

end InfiniteBridgeSurface

/-! ### 2. Planar flow with countably many isolated equilibria and `ℝ^k` suspensions -/

section CountableAndSuspendedFlows

/-- **Remark 2 (`\label{extended}`, countably infinite equilibria)**: smooth planar flow on
`Fin 2 → ℝ` induced by `bridgeEmbedInf` inside `(ℝ^3, linearFlow saddleCenterGen3)`. -/
noncomputable def planarCountableEquilibriaFlow : _root_.Flow ℝ (Fin 2 → ℝ) :=
  pullbackLinearFlow isClosedEmbedding_bridgeEmbedInf.isEmbedding saddleCenterGen3
    range_bridgeEmbedInf_invariant

theorem bridgeEmbedInf_equivariant_planarCountableEquilibriaFlow (t : ℝ) (u : Fin 2 → ℝ) :
    linearFlow saddleCenterGen3 t (bridgeEmbedInf u) =
      bridgeEmbedInf (planarCountableEquilibriaFlow t u) :=
  pullbackLinearFlow_equivariant isClosedEmbedding_bridgeEmbedInf.isEmbedding saddleCenterGen3
    range_bridgeEmbedInf_invariant t u

theorem isSmoothFlow_planarCountableEquilibriaFlow :
    IsSmoothFlow 𝓘(ℝ, Fin 2 → ℝ) planarCountableEquilibriaFlow :=
  isSmoothFlow_pullback_of_embedding isSmoothEmbedding_bridgeEmbedInf saddleCenterGen3
    range_bridgeEmbedInf_invariant

theorem isLinearizingEmbeddingIn_planarCountableEquilibriaFlow :
    IsLinearizingEmbeddingIn 𝓘(ℝ, Fin 2 → ℝ) planarCountableEquilibriaFlow
      saddleCenterGen3 bridgeEmbedInf :=
  ⟨isSmoothEmbedding_bridgeEmbedInf, bridgeEmbedInf_equivariant_planarCountableEquilibriaFlow⟩

theorem isLinearizingEmbedding_planarCountableEquilibriaFlow :
    IsLinearizingEmbedding 𝓘(ℝ, Fin 2 → ℝ) planarCountableEquilibriaFlow bridgeEmbedInf :=
  ⟨saddleCenterGen3, isLinearizingEmbeddingIn_planarCountableEquilibriaFlow⟩

/-- Exact characterization of equilibria of `planarCountableEquilibriaFlow`: `u` is a fixed point
if and only if `u = bridgeEquilibriumParam j = (2j - 1, 0)` for some `j : ℕ`. -/
theorem planarCountableEquilibriaFlow_fixed_iff (u : Fin 2 → ℝ) :
    (∀ t : ℝ, planarCountableEquilibriaFlow t u = u) ↔
      ∃ j : ℕ, u = bridgeEquilibriumParam j := by
  let N : ℕ := Nat.floor (max (u 0) 0) + 2
  let l : ℕ := N + 2
  have hl : 2 ≤ l := by omega
  have hu : u 0 ≤ 2 * (l : ℝ) - 3 := by
    have hfl : max (u 0) 0 < (Nat.floor (max (u 0) 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : u 0 ≤ max (u 0) 0 := le_max_left _ _
    have hl_cast : (l : ℝ) = (Nat.floor (max (u 0) 0) : ℝ) + 4 := by
      dsimp [l, N]; push_cast; ring
    linarith
  constructor
  · intro hfix
    have hfix3 : ∀ t : ℝ, linearFlow saddleCenterGen3 t (bridgeEmbed l u) = bridgeEmbed l u := by
      intro t
      have hinf := bridgeEmbedInf_equivariant_planarCountableEquilibriaFlow t u
      rw [hfix t, bridgeEmbedInf_eq_shift_bridgeEmbed hl hu, linearFlow_saddleCenterGen3] at hinf
      rw [linearFlow_saddleCenterGen3]
      ext i
      fin_cases i
      · exact congr_fun hinf 0
      · exact congr_fun hinf 1
      · simp
    have hfix_l : ∀ t : ℝ, planarMultiEquilibriaFlow hl t u = u := by
      intro t
      apply bridgeEmbed_injective hl
      rw [← bridgeEmbed_equivariant_planarMultiEquilibriaFlow hl t u]
      exact hfix3 t
    obtain ⟨j, _, rfl⟩ := (planarMultiEquilibriaFlow_fixed_iff hl u).mp hfix_l
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩ t
    apply bridgeEmbedInf_injective
    rw [← bridgeEmbedInf_equivariant_planarCountableEquilibriaFlow t]
    let l' : ℕ := j + 2
    have hl' : 2 ≤ l' := by omega
    have hj_le : (bridgeEquilibriumParam j) 0 ≤ 2 * (l' : ℝ) - 3 := by
      simp only [bridgeEquilibriumParam_def, Matrix.cons_val_zero]
      have hl'_cast : (l' : ℝ) = (j : ℝ) + 2 := by dsimp [l']; push_cast; ring
      linarith
    rw [bridgeEmbedInf_eq_shift_bridgeEmbed hl' hj_le,
      bridgeEmbed_bridgeEquilibriumParam hl' (by omega : j < l'), linearFlow_saddleCenterGen3]
    ext i
    fin_cases i <;> simp

/-- Every equilibrium of `planarCountableEquilibriaFlow` is isolated
(with separating radius `2`). -/
theorem isolated_fixed_planarCountableEquilibriaFlow {u₀ : Fin 2 → ℝ}
    (hfix : ∀ t : ℝ, planarCountableEquilibriaFlow t u₀ = u₀) :
    ∃ U ∈ 𝓝 u₀, ∀ u ∈ U, (∀ t : ℝ, planarCountableEquilibriaFlow t u = u) → u = u₀ := by
  obtain ⟨j₀, rfl⟩ := (planarCountableEquilibriaFlow_fixed_iff u₀).mp hfix
  refine ⟨Metric.ball (bridgeEquilibriumParam j₀) 2, Metric.ball_mem_nhds _ zero_lt_two,
    fun u hu hfix_u ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (planarCountableEquilibriaFlow_fixed_iff u).mp hfix_u
  rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_two] at hu
  have h0 := hu 0
  simp only [bridgeEquilibriumParam_def, Matrix.cons_val_zero, Real.dist_eq] at h0
  have hj_eq : j = j₀ := by
    rw [abs_lt] at h0
    have hlt1 : (j₀ : ℝ) < (j : ℝ) + 1 := by linarith
    have hlt2 : (j : ℝ) < (j₀ : ℝ) + 1 := by linarith
    have hn1 : j₀ < j + 1 := by exact_mod_cast hlt1
    have hn2 : j < j₀ + 1 := by exact_mod_cast hlt2
    omega
  rw [hj_eq]

/-- **Remark 3 (`\label{big_dim}`, finite equilibria in `ℝ^{2+d}`)**: suspension of
`planarMultiEquilibriaFlow hl` with `ẇ = w` on `Fin d → ℝ`, giving a smooth linearizable flow on
`Fin (2 + d) → ℝ` with `l` isolated equilibria. -/
noncomputable def suspendedMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) (d : ℕ) :
    _root_.Flow ℝ (Fin (2 + d) → ℝ) :=
  prodExpFlow (planarMultiEquilibriaFlow hl) d

theorem isSmoothFlow_suspendedMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) (d : ℕ) :
    IsSmoothFlow 𝓘(ℝ, Fin (2 + d) → ℝ) (suspendedMultiEquilibriaFlow hl d) :=
  isSmoothFlow_prodExpFlow (isSmoothFlow_planarMultiEquilibriaFlow hl) d

theorem isLinearizingEmbedding_suspendedMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) (d : ℕ) :
    ∃ g : (Fin (2 + d) → ℝ) → (Fin (3 + d) → ℝ),
      IsLinearizingEmbedding 𝓘(ℝ, Fin (2 + d) → ℝ) (suspendedMultiEquilibriaFlow hl d) g :=
  isLinearizingEmbedding_prodExpFlow (isLinearizingEmbedding_planarMultiEquilibriaFlow hl) d

theorem suspendedMultiEquilibriaFlow_fixed_iff {l : ℕ} (hl : 2 ≤ l) (d : ℕ)
    (z : Fin (2 + d) → ℝ) :
    (∀ t : ℝ, suspendedMultiEquilibriaFlow hl d t z = z) ↔
      ∃ j < l, z = Fin.append (bridgeEquilibriumParam j) (0 : Fin d → ℝ) := by
  rw [suspendedMultiEquilibriaFlow, fixed_prodExpFlow_iff, planarMultiEquilibriaFlow_fixed_iff hl]
  constructor
  · rintro ⟨⟨j, hj, hx⟩, hy⟩
    refine ⟨j, hj, ?_⟩
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp only [Fin.append_left]; exact congr_fun hx i
    · intro r; simp only [Fin.append_right, Pi.zero_apply]; exact congr_fun hy r
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj, ?_⟩, ?_⟩
    · ext i; simp [Fin.append_left]
    · ext r; simp [Fin.append_right]

theorem isolated_fixed_suspendedMultiEquilibriaFlow {l : ℕ} (hl : 2 ≤ l) (d : ℕ)
    {z₀ : Fin (2 + d) → ℝ} (hfix : ∀ t : ℝ, suspendedMultiEquilibriaFlow hl d t z₀ = z₀) :
    ∃ V ∈ 𝓝 z₀, ∀ z ∈ V, (∀ t : ℝ, suspendedMultiEquilibriaFlow hl d t z = z) → z = z₀ := by
  obtain ⟨j, hj, rfl⟩ := (suspendedMultiEquilibriaFlow_fixed_iff hl d z₀).mp hfix
  exact isolated_fixed_prodExpFlow d (isolated_fixed_planarMultiEquilibriaFlow hl
    ((planarMultiEquilibriaFlow_fixed_iff hl _).mpr ⟨j, hj, rfl⟩))

/-- **Remark 3 (`\label{big_dim}`, countably infinite equilibria in `ℝ^{2+d}`)**: suspension of
`planarCountableEquilibriaFlow` with `ẇ = w` on `Fin d → ℝ`, giving a smooth linearizable flow on
`Fin (2 + d) → ℝ` with countably infinitely many isolated equilibria. -/
noncomputable def suspendedCountableEquilibriaFlow (d : ℕ) :
    _root_.Flow ℝ (Fin (2 + d) → ℝ) :=
  prodExpFlow planarCountableEquilibriaFlow d

theorem isSmoothFlow_suspendedCountableEquilibriaFlow (d : ℕ) :
    IsSmoothFlow 𝓘(ℝ, Fin (2 + d) → ℝ) (suspendedCountableEquilibriaFlow d) :=
  isSmoothFlow_prodExpFlow isSmoothFlow_planarCountableEquilibriaFlow d

theorem isLinearizingEmbedding_suspendedCountableEquilibriaFlow (d : ℕ) :
    ∃ g : (Fin (2 + d) → ℝ) → (Fin (3 + d) → ℝ),
      IsLinearizingEmbedding 𝓘(ℝ, Fin (2 + d) → ℝ) (suspendedCountableEquilibriaFlow d) g :=
  isLinearizingEmbedding_prodExpFlow isLinearizingEmbedding_planarCountableEquilibriaFlow d

theorem suspendedCountableEquilibriaFlow_fixed_iff (d : ℕ) (z : Fin (2 + d) → ℝ) :
    (∀ t : ℝ, suspendedCountableEquilibriaFlow d t z = z) ↔
      ∃ j : ℕ, z = Fin.append (bridgeEquilibriumParam j) (0 : Fin d → ℝ) := by
  rw [suspendedCountableEquilibriaFlow, fixed_prodExpFlow_iff,
    planarCountableEquilibriaFlow_fixed_iff]
  constructor
  · rintro ⟨⟨j, hx⟩, hy⟩
    refine ⟨j, ?_⟩
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp only [Fin.append_left]; exact congr_fun hx i
    · intro r; simp only [Fin.append_right, Pi.zero_apply]; exact congr_fun hy r
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, ?_⟩, ?_⟩
    · ext i; simp [Fin.append_left]
    · ext r; simp [Fin.append_right]

theorem isolated_fixed_suspendedCountableEquilibriaFlow (d : ℕ) {z₀ : Fin (2 + d) → ℝ}
    (hfix : ∀ t : ℝ, suspendedCountableEquilibriaFlow d t z₀ = z₀) :
    ∃ V ∈ 𝓝 z₀, ∀ z ∈ V, (∀ t : ℝ, suspendedCountableEquilibriaFlow d t z = z) → z = z₀ := by
  obtain ⟨j, rfl⟩ := (suspendedCountableEquilibriaFlow_fixed_iff d z₀).mp hfix
  exact isolated_fixed_prodExpFlow d (isolated_fixed_planarCountableEquilibriaFlow
    ((planarCountableEquilibriaFlow_fixed_iff _).mpr ⟨j, rfl⟩))

end CountableAndSuspendedFlows

end Papers.arxiv_2306_15126
