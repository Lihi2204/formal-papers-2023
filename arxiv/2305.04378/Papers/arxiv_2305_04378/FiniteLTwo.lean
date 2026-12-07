module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.ZeroSets

import Papers.arxiv_2305_04378.FiniteLCore
import Papers.arxiv_2305_04378.FiniteLOne
import Papers.arxiv_2305_04378.FiniteLThree
import Papers.arxiv_2305_04378.ProbBounds
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Lemma `\label{lemma-L2}`: Symmetric Finite L-Shape with $s = 2$

This module proves Lemma `\label{lemma-L2}` under standard Lean axioms using the slow periodic
dynamics with $M$-saturated lines from `FiniteLThree`: for $6 \le r \le \rho$, the finite
L-shaped zero set `finiteLZeroSet r 2 2` (minimal counts $(0, r)$, $(2, 2)$, $(r, 0)$) has pure
critical power $\gamma_c = 2 r / 3$.

## Main declarations

- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_finiteLZeroSet_two`
- `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_finiteLZeroSet_two`
- `Papers.arxiv_2305_04378.isPureCriticalPower_finiteLZeroSet_two`
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2305_04378

public section


/-! ### 2. Lemma `\label{lemma-L2}`: symmetric finite L-shape with $s = 2$ -/

section LemmaL2

/-- Upper bound of Lemma `\label{lemma-L2}`: for $6 \le r \le \rho$,
$T \lesssim p^{-2 r / 3}$ for `finiteLZeroSet r 2 2`. -/
theorem stochLe_crossOriginHitTime_finiteLZeroSet_two {r ρ : ℕ} (hr : 6 ≤ r) (hrρ : r ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(2 * (r : ℝ) / 3))) := by
  have hγ : (0 : ℝ) < 2 * (r : ℝ) / 3 := by positivity
  refine stochLe_crossOriginHitTime_of_finiteLSpan_linear (isLowerSet_finiteLZeroSet r 2 2)
    (C := 3) (by omega) hγ fun n hno ↦ ?_
  have hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop :=
    tendsto_natCast_atTop_of_rpow_isLittleO hγ hno
  have hmul_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) / 3))
      smallProbFilter atTop :=
    tendsto_mul_rpow_atTop_of_rpow_isLittleO (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hno
  have hstrip_top : Tendsto (fun p : unitInterval ↦
      (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ r) 1) ^ 2 *
        (min ((n p : ℝ) * (p : ℝ) ^ 2) 1) ^ (r - 2)) smallProbFilter atTop := by
    have hpow_top : Tendsto (fun p : unitInterval ↦
        ((n p : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) / 3)) ^ 3) smallProbFilter atTop :=
      (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hmul_top
    have hmin_top : Tendsto (fun p : unitInterval ↦
        min (n p : ℝ) (((n p : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) / 3)) ^ 3)) smallProbFilter atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        ((hn_top.eventually_ge_atTop b).and (hpow_top.eventually_ge_atTop b)).mono fun _ h ↦
          le_min h.1 h.2
    refine tendsto_atTop_mono' smallProbFilter ?_ hmin_top
    filter_upwards [eventually_pos_smallProbFilter,
      hmul_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with p hp hge1
    have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hexp : (2 : ℝ) ≤ 2 * (r : ℝ) / 3 := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hp2 : (p : ℝ) ^ (2 * (r : ℝ) / 3) ≤ (p : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (p : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_ge hp hp1 hexp
    have hnp2 : 1 ≤ (n p : ℝ) * (p : ℝ) ^ 2 :=
      hge1.trans (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg _))
    rw [min_eq_right hnp2, one_pow, mul_one]
    rcases le_total ((n p : ℝ) * (p : ℝ) ^ r) 1 with hle | hge
    · rw [min_eq_left hle]
      refine (min_le_right _ _).trans_eq ?_
      have hpr : ((p : ℝ) ^ (2 * (r : ℝ) / 3)) ^ 3 = ((p : ℝ) ^ r) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_natCast (p : ℝ) r,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.le]
        congr 1; ring
      calc ((n p : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) / 3)) ^ 3
          = (n p : ℝ) ^ 3 * ((p : ℝ) ^ (2 * (r : ℝ) / 3)) ^ 3 := mul_pow _ _ _
        _ = (n p : ℝ) ^ 3 * ((p : ℝ) ^ r) ^ 2 := by rw [hpr]
        _ = (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ r) ^ 2 := by ring
    · rw [min_eq_right hge, one_pow, mul_one]; exact min_le_left _ _
  exact withHighProb_isBoxSpannedAt_finiteLZeroSet_of_strip (by omega) (by omega) (by omega) hrρ
    hn_top hstrip_top

/-- Horizontal close-pair witness event for Lemma `\label{lemma-L2}` (the four configurations in
`eq-L2-1` with box side $W = 17 M$). -/
private def l2BadHoriz (r n M : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  let W := 17 * M
  let J := Finset.Ico (0 : ℤ) n
  (∃ a ∈ J, ∃ b ∈ J, ∃ K : Fin 1 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ torusBox n a b W ∧ #(K i) = 2 * r - 2 ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j)) ∨
  (∃ y ∈ J, ∃ a₁ ∈ J, ∃ a₂ ∈ J, ∃ K : Fin 2 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ ![torusBox n a₁ y W, torusBox n a₂ y W] i ∧
      #(K i) = r ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j)) ∨
  (∃ y ∈ J, ∃ a₁ ∈ J, ∃ a₂ ∈ J, ∃ b₂ ∈ J, ∃ K : Fin 3 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ ![torusBox n a₁ y W, torusBox n a₂ y W, torusBox n a₂ b₂ W] i ∧
      #(K i) = ![r, r - 1, r - 1] i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j)) ∨
  (∃ y ∈ J, ∃ a₁ ∈ J, ∃ b₁ ∈ J, ∃ a₂ ∈ J, ∃ b₂ ∈ J, ∃ K : Fin 4 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆
        ![torusBox n a₁ y W, torusBox n a₁ b₁ W, torusBox n a₂ y W, torusBox n a₂ b₂ W] i ∧
      #(K i) = r - 1 ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j))

/-- Unified strip dichotomy for a single horizontal saturated line $y_*$ near $y_2$ inside a
vertical strip `S`: either $r$ black sites lie in one $(17 M)$-box at $(a, y_2 - 8 M)$ (Type A), or
two disjoint $(r - 1)$-sets of black sites lie in $(17 M)$-boxes at $(a, y_2 - 8 M)$ and $(a, b)$
(Type B). -/
private theorem l2_line_typeA_or_typeB {r ρ n M τ : ℕ} (hr : 6 ≤ r) (hn : 1 ≤ n)
    (hM : 4 * r * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r 2 ρ n M ξ₀ f)
    (hnoH : ∀ y₁ ∈ (f τ).horizH, ∀ y₂ ∈ (f τ).horizH, y₁ ≠ y₂ → 6 * M < torusDist n y₁ y₂)
    (hnoV : ∀ x₁ ∈ (f τ).vertV, ∀ x₂ ∈ (f τ).vertV, x₁ ≠ x₂ → 6 * M < torusDist n x₁ x₂)
    {y₂ y₀ x₀ : ℤ} (hy_dist : torusDist n y₀ y₂ ≤ 6 * M)
    {X V : Finset ℤ} (hXsub : X ⊆ torusInterval n x₀ M) (hXcard : #X = r)
    (hVsub : V ⊆ (f τ).vertV)
    (hcol : ∀ x ∈ X \ V, ∃ b ∈ (f 0).occA, b.1 = x ∧ torusDist n b.2 y₀ ≤ (r - 1) * ρ) :
    let W := 17 * M
    let yA := (y₂ - (8 * M : ℕ) : ℤ) % (n : ℤ)
    let Strip := (f 0).occA.filter fun z ↦ ∃ u ∈ X, torusDist n z.1 u ≤ (r - 1) * ρ
    (∃ a ∈ Finset.Ico (0 : ℤ) n, ∃ K : Finset (ℤ × ℤ),
      K ⊆ Strip ∧ K ⊆ torusBox n a yA W ∧ #K = r) ∨
    (∃ a ∈ Finset.Ico (0 : ℤ) n, ∃ b ∈ Finset.Ico (0 : ℤ) n,
      ∃ K₁ K₂ : Finset (ℤ × ℤ), K₁ ⊆ Strip ∧ K₂ ⊆ Strip ∧ Disjoint K₁ K₂ ∧
        K₁ ⊆ torusBox n a yA W ∧ K₂ ⊆ torusBox n a b W ∧ #K₁ = r - 1 ∧ #K₂ = r - 1) := by
  classical
  set R : ℕ := (r - 1) * ρ
  set W : ℕ := 17 * M
  set yA : ℤ := (y₂ - (8 * M : ℕ) : ℤ) % (n : ℤ)
  set a : ℤ := (x₀ - (R : ℤ)) % (n : ℤ)
  set Strip : Finset (ℤ × ℤ) := (f 0).occA.filter fun z ↦ ∃ u ∈ X, torusDist n z.1 u ≤ R
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have haI : a ∈ Finset.Ico (0 : ℤ) n :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
  have h4r : 4 * (r * ρ) = 4 * r * ρ := by ring
  have h2r : 2 * (r * ρ) = 2 * r * ρ := by ring
  have hRM : 4 * R + 1 ≤ M := by
    have : R ≤ r * ρ := Nat.mul_le_mul_right ρ (by omega)
    omega
  have h2rM : 2 * r * ρ + 1 ≤ M := by omega
  have hx_box : ∀ z ∈ (f 0).occA, ∀ u ∈ X, torusDist n z.1 u ≤ R →
      z.1 ∈ torusInterval n a W := by
    intro z hz u hu hd
    have hzI := mem_latticeBox2D.mp ((((isValidSlowSatRun_def ..).mp hf).2.1 0).1 hz)
    have h1 := mem_torusInterval_of_mem_torusInterval_of_torusDist_le hn (hXsub hu) hd
    rw [Int.emod_eq_of_lt hzI.1.1 hzI.1.2] at h1
    exact torusInterval_mono_len n a (by omega : M + 2 * R ≤ W) h1
  have hy_box : ∀ z ∈ (f 0).occA, torusDist n z.2 y₂ ≤ 8 * M →
      z.2 ∈ torusInterval n yA W := by
    intro z hz hd
    have hzI := mem_latticeBox2D.mp ((((isValidSlowSatRun_def ..).mp hf).2.1 0).1 hz)
    have h1 : z.2 % (n : ℤ) ∈ torusInterval n (y₂ - (8 * M : ℕ)) (2 * (8 * M) + 1) :=
      mem_torusInterval_of_torusDist_le hn (by rw [torusDist_comm]; exact hd)
    rw [Int.emod_eq_of_lt hzI.2.1 hzI.2.2] at h1
    rw [show yA = (y₂ - (8 * M : ℕ) : ℤ) % (n : ℤ) from rfl, torusInterval_emod_start]
    exact torusInterval_mono_len n _ (by omega : 2 * (8 * M) + 1 ≤ W) h1
  -- Pick one black site in each column `x ∈ X \ V`.
  let K₁ : Finset (ℤ × ℤ) := (X \ V).attach.image fun ⟨x, hx⟩ ↦ Classical.choose (hcol x hx)
  have hK₁_prop : ∀ z ∈ K₁, z ∈ (f 0).occA ∧ z.1 ∈ X \ V ∧ torusDist n z.2 y₀ ≤ R := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, hx⟩, _, rfl⟩
    obtain ⟨h0, h1, hd⟩ := Classical.choose_spec (hcol x hx)
    refine ⟨h0, ?_, hd⟩
    rw [h1]; exact hx
  have hK₁_card : #K₁ = #(X \ V) := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      have h1 := (Classical.choose_spec (hcol x₁ hx₁)).2.1
      have h2 := (Classical.choose_spec (hcol x₂ hx₂)).2.1
      exact Subtype.ext (h1.symm.trans ((congrArg Prod.fst heq).trans h2))
  have hK₁_strip : K₁ ⊆ Strip := fun z hz ↦ by
    obtain ⟨h0, hx, _⟩ := hK₁_prop z hz
    exact Finset.mem_filter.mpr ⟨h0, z.1, (Finset.mem_sdiff.mp hx).1, by simp⟩
  have hK₁_box : K₁ ⊆ torusBox n a yA W := fun z hz ↦ by
    obtain ⟨h0, hx, hd⟩ := hK₁_prop z hz
    rw [mem_torusBox]
    refine ⟨hx_box z h0 z.1 (Finset.mem_sdiff.mp hx).1 (by simp), hy_box z h0 ?_⟩
    exact (torusDist_triangle hn z.2 y₀ y₂).trans (by omega)
  -- At most one column of `X` lies in `V ⊆ (f τ).vertV`.
  have hXV_le : #(X ∩ V) ≤ 1 := by
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    by_contra hne
    have h1 := hnoV x₁ (hVsub (Finset.mem_inter.mp hx₁).2)
      x₂ (hVsub (Finset.mem_inter.mp hx₂).2) hne
    have h2 := torusDist_le_of_mem_torusInterval_pair hn
      (hXsub (Finset.mem_inter.mp hx₁).1) (hXsub (Finset.mem_inter.mp hx₂).1)
    omega
  rcases Finset.eq_empty_or_nonempty (X ∩ V) with hemp | ⟨x₃, hx₃⟩
  · left
    have hdiff : X \ V = X :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
    exact ⟨a, haI, K₁, hK₁_strip, hK₁_box, by rw [hK₁_card, hdiff, hXcard]⟩
  · have hXV_card : #(X ∩ V) = 1 :=
      le_antisymm hXV_le (Finset.card_pos.mpr ⟨x₃, hx₃⟩)
    have hK₁_r1 : #K₁ = r - 1 := by
      have hpart := Finset.card_sdiff_add_card_inter X V
      omega
    have hx₃X : x₃ ∈ X := (Finset.mem_inter.mp hx₃).1
    have hx₃V : x₃ ∈ (f τ).vertV := hVsub (Finset.mem_inter.mp hx₃).2
    obtain ⟨t₃, ht₃_lt, hx₃_not, hx₃_sat, _⟩ := hf.exists_vertV_entry hx₃V
    obtain ⟨y₃₀, hy₃₀I, Y₃, hY₃sub, hY₃card, hY₃mem⟩ := exists_vertMSat_finset hx₃_sat
    let Y₃' : Finset ℤ := Y₃ \ (f t₃).horizH
    have hYH_le : #(Y₃ ∩ (f t₃).horizH) ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      by_contra hne
      have h1 := hnoH y₁ (hf.horizH_mono ht₃_lt.le (Finset.mem_inter.mp hy₁).2)
        y₂ (hf.horizH_mono ht₃_lt.le (Finset.mem_inter.mp hy₂).2) hne
      have h2 := torusDist_le_of_mem_torusInterval_pair hn
        (hY₃sub (Finset.mem_inter.mp hy₁).1) (hY₃sub (Finset.mem_inter.mp hy₂).1)
      omega
    have hY₃'_ge : r - 1 ≤ #Y₃' := by
      have hpart := Finset.card_sdiff_add_card_inter Y₃ (f t₃).horizH
      dsimp only [Y₃']; omega
    -- Every `y ∈ Y₃'` is either black at `(x₃, y)` or has 2 black sites on row `y` near `x₃`.
    have hrow : ∀ y ∈ Y₃', (x₃, y) ∈ (f 0).occA ∨
        ∃ L : Finset (ℤ × ℤ), L ⊆ (f 0).occA ∧ #L = 2 ∧
          ∀ b ∈ L, b.2 = y ∧ torusDist n b.1 x₃ ≤ R := by
      intro y hy
      by_cases h0 : (x₃, y) ∈ (f 0).occA
      · exact Or.inl h0
      · right
        have hyY : y ∈ Y₃ := (Finset.mem_sdiff.mp hy).1
        have hyH : y ∉ (f t₃).horizH := (Finset.mem_sdiff.mp hy).2
        have hocc : (x₃, y) ∈ (f t₃).occA := by
          rcases mem_slowSatState_eff.mp (hY₃mem y hyY) with hA | ⟨_, hH | hV⟩
          · exact hA
          · exact absurd hH hyH
          · exact absurd hV hx₃_not
        obtain ⟨t_z, ht_z_lt, _, _, L, hLsub, hLcard, hLprop⟩ :=
          exists_black_horiz_card_of_mem_slowSatA (by omega : 1 ≤ 2) (by omega) hn h2rM hf hocc h0
        have hfilt : ((f t_z).vertV.filter fun x ↦ torusDist n x x₃ ≤ r * ρ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hd
          have hxτ : x ∈ (f τ).vertV := hf.vertV_mono (by omega : t_z ≤ τ) hx
          have hne : x ≠ x₃ := fun h ↦ hx₃_not (hf.vertV_mono ht_z_lt.le (h ▸ hx))
          have := hnoV x hxτ x₃ hx₃V hne
          omega
        rw [hfilt, Finset.card_empty] at hLcard
        exact ⟨L, hLsub, hLcard, fun b hb ↦ ⟨(hLprop b hb).1, (hLprop b hb).2.2⟩⟩
    by_cases hnear : ∃ y₁ ∈ Y₃', torusDist n y₁ y₀ ≤ R
    · -- Subcase 2b: all black sites from `Y₃'` fall inside `Strip ∩ torusBox n a yA W` → Type A!
      left
      rcases hnear with ⟨y₁, hy₁, hy₁_dist⟩
      let B_box := Strip ∩ torusBox n a yA W
      have hy_in_box : ∀ y ∈ Y₃', ∀ b ∈ (f 0).occA, b.2 = y → torusDist n b.1 x₃ ≤ R →
          b ∈ B_box := by
        intro y hy b hb0 hb2 hb1
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hb0, x₃, hx₃X, hb1⟩, ?_⟩
        rw [mem_torusBox]
        refine ⟨hx_box b hb0 x₃ hx₃X hb1, hy_box b hb0 ?_⟩
        have hdy : torusDist n y y₁ ≤ M :=
          torusDist_le_of_mem_torusInterval_pair hn
            (hY₃sub (Finset.mem_sdiff.mp hy).1) (hY₃sub (Finset.mem_sdiff.mp hy₁).1)
        rw [hb2]
        have hd12 : torusDist n y₁ y₂ ≤ R + 6 * M :=
          (torusDist_triangle hn y₁ y₀ y₂).trans (by omega)
        exact ((torusDist_triangle hn y y₁ y₂).trans (Nat.add_le_add hdy hd12)).trans (by omega)
      have hB_ge : r ≤ #B_box := by
        by_cases hex0 : ∃ y ∈ Y₃', (x₃, y) ∈ (f 0).occA
        · rcases hex0 with ⟨y, hy, hxy0⟩
          have hxy_in : (x₃, y) ∈ B_box := hy_in_box y hy (x₃, y) hxy0 rfl (by simp)
          have hxy_not : (x₃, y) ∉ K₁ := fun h ↦
            (Finset.mem_sdiff.mp (hK₁_prop _ h).2.1).2 (Finset.mem_inter.mp hx₃).2
          have hsub : insert (x₃, y) K₁ ⊆ B_box :=
            Finset.insert_subset hxy_in (Finset.subset_inter hK₁_strip hK₁_box)
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hxy_not, hK₁_r1] at this; omega
        · push Not at hex0
          have hrow2 : ∀ y ∈ Y₃', 2 ≤ #(B_box.filter fun b ↦ b.2 = y) := by
            intro y hy
            rcases hrow y hy with h0 | ⟨L, hLsub, hLcard, hLprop⟩
            · exact absurd h0 (hex0 y hy)
            · have hLB : L ⊆ B_box.filter fun b ↦ b.2 = y := fun b hb ↦
                Finset.mem_filter.mpr
                  ⟨hy_in_box y hy b (hLsub hb) (hLprop b hb).1 (hLprop b hb).2, (hLprop b hb).1⟩
              exact hLcard ▸ Finset.card_le_card hLB
          have hdisj : (Y₃' : Set ℤ).PairwiseDisjoint fun y ↦ B_box.filter fun b ↦ b.2 = y :=
            fun y₁ _ y₂ _ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
              hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
          have hbi_sub : Y₃'.biUnion (fun y ↦ B_box.filter fun b ↦ b.2 = y) ⊆ B_box := by
            intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨_, _, hbf⟩
            exact (Finset.mem_filter.mp hbf).1
          have hsum_le : 2 * #Y₃' ≤ #B_box := by
            calc 2 * #Y₃' = ∑ _y ∈ Y₃', 2 := by simp [mul_comm]
              _ ≤ ∑ y ∈ Y₃', #(B_box.filter fun b ↦ b.2 = y) := Finset.sum_le_sum hrow2
              _ = #(Y₃'.biUnion fun y ↦ B_box.filter fun b ↦ b.2 = y) :=
                  (Finset.card_biUnion hdisj).symm
              _ ≤ #B_box := Finset.card_le_card hbi_sub
          omega
      obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hB_ge
      exact ⟨a, haI, K, hKsub.trans Finset.inter_subset_left,
        hKsub.trans Finset.inter_subset_right, hKcard⟩
    · -- Subcase 2a: every `y ∈ Y₃'` has `R < torusDist n y y₀`, giving disjoint `K₁, K₂` → Type B!
      right
      push Not at hnear
      obtain ⟨Y₃s, hY₃s_sub, hY₃s_card⟩ := Finset.exists_subset_card_eq hY₃'_ge
      have hrow1 : ∀ y ∈ Y₃s, ∃ b ∈ (f 0).occA, b.2 = y ∧ torusDist n b.1 x₃ ≤ R := by
        intro y hy
        rcases hrow y (hY₃s_sub hy) with h0 | ⟨L, hLsub, hLcard, hLprop⟩
        · exact ⟨(x₃, y), h0, rfl, by simp⟩
        · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #L)
          exact ⟨b, hLsub hb, hLprop b hb⟩
      let K₂ : Finset (ℤ × ℤ) := Y₃s.attach.image fun ⟨y, hy⟩ ↦ Classical.choose (hrow1 y hy)
      have hK₂_prop : ∀ z ∈ K₂, z ∈ (f 0).occA ∧ z.2 ∈ Y₃s ∧ torusDist n z.1 x₃ ≤ R := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨⟨y, hy⟩, _, rfl⟩
        obtain ⟨h0, h2, hd⟩ := Classical.choose_spec (hrow1 y hy)
        refine ⟨h0, ?_, hd⟩
        rw [h2]; exact hy
      have hK₂_card : #K₂ = r - 1 := by
        rw [Finset.card_image_of_injective]
        · simpa using hY₃s_card
        · intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
          have h1 := (Classical.choose_spec (hrow1 y₁ hy₁)).2.1
          have h2 := (Classical.choose_spec (hrow1 y₂ hy₂)).2.1
          exact Subtype.ext (h1.symm.trans ((congrArg Prod.snd heq).trans h2))
      have hK₂_strip : K₂ ⊆ Strip := fun z hz ↦ by
        obtain ⟨h0, _, hd⟩ := hK₂_prop z hz
        exact Finset.mem_filter.mpr ⟨h0, x₃, hx₃X, hd⟩
      have hK₂_box : K₂ ⊆ torusBox n a y₃₀ W := fun z hz ↦ by
        obtain ⟨h0, hy, hd⟩ := hK₂_prop z hz
        rw [mem_torusBox]
        exact ⟨hx_box z h0 x₃ hx₃X hd,
          torusInterval_mono_len n y₃₀ (by omega : M ≤ W)
            (hY₃sub (Finset.mem_sdiff.mp (hY₃s_sub hy)).1)⟩
      have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
        have h1 := (hK₁_prop z hz₁).2.2
        have h2 := hnear z.2 (hY₃s_sub (hK₂_prop z hz₂).2.1)
        omega
      exact ⟨a, haI, y₃₀, hy₃₀I, K₁, K₂, hK₁_strip, hK₂_strip, hdisj, hK₁_box, hK₂_box,
        hK₁_r1, hK₂_card⟩

/-- Deterministic slow-saturation trigger for Lemma `\label{lemma-L2}`: at the first step `τ`
creating two distinct horizontal saturated lines within distance $6 M$, the initial configuration
`ξ₀` satisfies `l2BadHoriz r n M ξ₀`. -/
private theorem l2_horiz_close_pair_implies_bad {r ρ n M τ : ℕ} (hr : 6 ≤ r) (hn : 1 ≤ n)
    (hM : 4 * r * ρ + 1 ≤ M) {ξ₀ : Set (ℤ × ℤ)} {f : ℕ → SlowSatState}
    (hf : IsValidSlowSatRun r 2 ρ n M ξ₀ f)
    (hnoH : ∀ y₁ ∈ (f τ).horizH, ∀ y₂ ∈ (f τ).horizH, y₁ ≠ y₂ → 6 * M < torusDist n y₁ y₂)
    (hnoV : ∀ x₁ ∈ (f τ).vertV, ∀ x₂ ∈ (f τ).vertV, x₁ ≠ x₂ → 6 * M < torusDist n x₁ x₂)
    {y₂ : ℤ} (hy₂H : y₂ ∉ (f τ).horizH) (hy₂Sat : IsHorizMSat r n M ((f τ).eff n) y₂)
    (hclose : ∃ y ∈ (f τ).horizH, torusDist n y y₂ ≤ 6 * M) :
    l2BadHoriz r n M ξ₀ := by
  classical
  set R : ℕ := (r - 1) * ρ
  set W : ℕ := 17 * M
  have hn' : (0 : ℤ) < (n : ℤ) := by omega
  have h4r : 4 * (r * ρ) = 4 * r * ρ := by ring
  have h2r : 2 * (r * ρ) = 2 * r * ρ := by ring
  have h2rM : 2 * r * ρ + 1 ≤ M := by omega
  have hRM : 4 * R + 1 ≤ M := by
    have : R ≤ r * ρ := Nat.mul_le_mul_right ρ (by omega)
    omega
  -- Pick `y₁ ∈ (f τ).horizH` minimizing `torusDist n y y₂`.
  have hHne : (f τ).horizH.Nonempty := let ⟨y, hy, _⟩ := hclose; ⟨y, hy⟩
  obtain ⟨y₁, hy₁H, hy₁_min⟩ := (f τ).horizH.exists_min_image (fun y ↦ torusDist n y y₂) hHne
  have hy₁_dist : torusDist n y₁ y₂ ≤ 6 * M :=
    let ⟨y, hy, hd⟩ := hclose; (hy₁_min y hy).trans hd
  have hy₁_ne : y₁ ≠ y₂ := fun h ↦ hy₂H (h ▸ hy₁H)
  -- Any `y' ∈ (f τ).horizH` within `r * ρ` of `y₂` must equal `y₁`.
  have hy₁_uniq : ∀ y' ∈ (f τ).horizH, torusDist n y' y₂ ≤ r * ρ → y' = y₁ := by
    intro y' hy' hd
    by_contra hne
    have h1 := hnoH y' hy' y₁ hy₁H hne
    have h2 : torusDist n y₁ y₂ ≤ r * ρ := (hy₁_min y' hy').trans hd
    have h3 : torusDist n y' y₁ ≤ 2 * r * ρ :=
      (torusDist_triangle hn y' y₂ y₁).trans (by rw [torusDist_comm n y₂ y₁]; omega)
    omega
  -- Saturation sets `X₁` (at `t₁ < τ` for `y₁`) and `X₂` (at `τ` for `y₂`).
  obtain ⟨t₁, ht₁_lt, hy₁_not, hy₁Sat, _⟩ := hf.exists_horizH_entry hy₁H
  obtain ⟨x₁₀, hx₁₀I, X₁, hX₁sub, hX₁card, hX₁mem⟩ := exists_horizMSat_finset hy₁Sat
  obtain ⟨x₂₀, hx₂₀I, X₂, hX₂sub, hX₂card, hX₂mem⟩ := exists_horizMSat_finset hy₂Sat
  -- (P1) Every `x ∈ X₁ \ (f t₁).vertV` is either black at `(x, y₁)` or has 2 black sites near `y₁`.
  have hP1 : ∀ x ∈ X₁ \ (f t₁).vertV, (x, y₁) ∈ (f 0).occA ∨
      ∃ L : Finset (ℤ × ℤ), L ⊆ (f 0).occA ∧ #L = 2 ∧
        ∀ b ∈ L, b.1 = x ∧ torusDist n b.2 y₁ ≤ R := by
    intro x hx
    by_cases h0 : (x, y₁) ∈ (f 0).occA
    · exact Or.inl h0
    · right
      have hxX : x ∈ X₁ := (Finset.mem_sdiff.mp hx).1
      have hxV : x ∉ (f t₁).vertV := (Finset.mem_sdiff.mp hx).2
      have hocc : (x, y₁) ∈ (f t₁).occA := by
        rcases mem_slowSatState_eff.mp (hX₁mem x hxX) with hA | ⟨_, hH | hV⟩
        · exact hA
        · exact absurd hH hy₁_not
        · exact absurd hV hxV
      obtain ⟨t_z, ht_z_lt, _, _, L, hLsub, hLcard, hLprop⟩ :=
        exists_black_vert_card_of_mem_slowSatA (by omega : 1 ≤ 2) (by omega) hn h2rM hf hocc h0
      have hfilt : ((f t_z).horizH.filter fun y ↦ torusDist n y y₁ ≤ r * ρ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy hd
        have hyτ : y ∈ (f τ).horizH := hf.horizH_mono (by omega : t_z ≤ τ) hy
        have hne : y ≠ y₁ := fun h ↦ hy₁_not (hf.horizH_mono ht_z_lt.le (h ▸ hy))
        have := hnoH y hyτ y₁ hy₁H hne
        omega
      rw [hfilt, Finset.card_empty] at hLcard
      exact ⟨L, hLsub, hLcard, fun b hb ↦ ⟨(hLprop b hb).1, (hLprop b hb).2.2⟩⟩
  -- (P2) Every `x ∈ X₂ \ (f τ).vertV` has a black site in column `x` near `y₂` with `b.2 ≠ y₁`.
  have hP2 : ∀ x ∈ X₂ \ (f τ).vertV,
      ∃ b ∈ (f 0).occA, b.1 = x ∧ b.2 ≠ y₁ ∧ torusDist n b.2 y₂ ≤ R := by
    intro x hx
    by_cases h0 : (x, y₂) ∈ (f 0).occA
    · exact ⟨(x, y₂), h0, rfl, hy₁_ne.symm, by simp⟩
    · have hxX : x ∈ X₂ := (Finset.mem_sdiff.mp hx).1
      have hxV : x ∉ (f τ).vertV := (Finset.mem_sdiff.mp hx).2
      have hocc : (x, y₂) ∈ (f τ).occA := by
        rcases mem_slowSatState_eff.mp (hX₂mem x hxX) with hA | ⟨_, hH | hV⟩
        · exact hA
        · exact absurd hH hy₂H
        · exact absurd hV hxV
      obtain ⟨t_z, ht_z_lt, _, _, L, hLsub, hLcard, hLprop⟩ :=
        exists_black_vert_card_of_mem_slowSatA (by omega : 1 ≤ 2) (by omega) hn h2rM hf hocc h0
      let H_near := (f t_z).horizH.filter fun y ↦ torusDist n y y₂ ≤ r * ρ
      have hHsub : H_near ⊆ {y₁} := fun y hy ↦ by
        obtain ⟨hyH, hd⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_singleton.mpr (hy₁_uniq y (hf.horizH_mono ht_z_lt.le hyH) hd)
      by_cases hy₁_in : y₁ ∈ (f t_z).horizH
      · have hHle : #H_near ≤ 1 := (Finset.card_le_card hHsub).trans (by simp)
        have hLpos : 0 < #L := by dsimp only [H_near] at hHle; dsimp only at hLcard; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hLpos
        obtain ⟨hb1, hbH, hbd⟩ := hLprop b hb
        exact ⟨b, hLsub hb, hb1, fun h ↦ hbH (h ▸ hy₁_in), hbd⟩
      · have hHemp : H_near = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hy1 : y = y₁ := Finset.mem_singleton.mp (hHsub hy)
          exact hy₁_in (hy1 ▸ (Finset.mem_filter.mp hy).1)
        rw [show ((f t_z).horizH.filter fun y ↦ torusDist n y y₂ ≤ r * ρ) = H_near from rfl,
          hHemp, Finset.card_empty] at hLcard
        obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #L)
        by_cases h1 : b₁.2 ≠ y₁
        · exact ⟨b₁, hLsub hb₁, (hLprop b₁ hb₁).1, h1, (hLprop b₁ hb₁).2.2⟩
        · push Not at h1
          have h2 : b₂.2 ≠ y₁ := fun h2 ↦ hne
            (Prod.ext ((hLprop b₁ hb₁).1.trans (hLprop b₂ hb₂).1.symm) (h1.trans h2.symm))
          exact ⟨b₂, hLsub hb₂, (hLprop b₂ hb₂).1, h2, (hLprop b₂ hb₂).2.2⟩
  have hA0_sub : ∀ K : Finset (ℤ × ℤ), K ⊆ (f 0).occA → (K : Set (ℤ × ℤ)) ⊆ ξ₀ := fun K hK z hz ↦
    (mem_slowSatInit_occA.mp
      (by rw [← ((isValidSlowSatRun_def ..).mp hf).1]; exact hK (Finset.mem_coe.mp hz))).2
  -- Case split on whether `X₁` and `X₂` have elements within distance `M`.
  by_cases hcloseX : ∃ u₁ ∈ X₁, ∃ u₂ ∈ X₂, torusDist n u₁ u₂ ≤ M
  · -- Case 1: `X₁ ∪ X₂` fits in a `17M × 17M` box with `≥ 2 * r - 2` black sites → Event (1).
    left
    rcases hcloseX with ⟨u₁, hu₁, u₂, hu₂, hu_dist⟩
    have hu_bound : ∀ u ∈ X₁ ∪ X₂, torusDist n u u₁ ≤ 2 * M := fun u hu ↦ by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (torusDist_le_of_mem_torusInterval_pair hn (hX₁sub h1) (hX₁sub hu₁)).trans (by omega)
      · have h21 : torusDist n u₂ u₁ ≤ M := by rw [torusDist_comm]; exact hu_dist
        have hd2 := torusDist_le_of_mem_torusInterval_pair hn (hX₂sub h2) (hX₂sub hu₂)
        exact ((torusDist_triangle hn u u₂ u₁).trans (Nat.add_le_add hd2 h21)).trans (by omega)
    have hVinter_le : #((X₁ ∪ X₂) ∩ (f τ).vertV) ≤ 1 := by
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      by_contra hne
      have h1 := hnoV v₁ (Finset.mem_inter.mp hv₁).2 v₂ (Finset.mem_inter.mp hv₂).2 hne
      have hv2 : torusDist n u₁ v₂ ≤ 2 * M := by
        rw [torusDist_comm]; exact hu_bound v₂ (Finset.mem_inter.mp hv₂).1
      have h2 := (torusDist_triangle hn v₁ u₁ v₂).trans
        (Nat.add_le_add (hu_bound v₁ (Finset.mem_inter.mp hv₁).1) hv2)
      omega
    let X₁' := X₁ \ (f τ).vertV
    let X₂' := X₂ \ (f τ).vertV
    have hX₁'_ge : r - 1 ≤ #X₁' := by
      have hsub : X₁ ∩ (f τ).vertV ⊆ (X₁ ∪ X₂) ∩ (f τ).vertV :=
        Finset.inter_subset_inter_right Finset.subset_union_left
      have := Finset.card_sdiff_add_card_inter X₁ (f τ).vertV
      have := Finset.card_le_card hsub; dsimp only [X₁']; omega
    have hX₂'_ge : r - 1 ≤ #X₂' := by
      have hsub : X₂ ∩ (f τ).vertV ⊆ (X₁ ∪ X₂) ∩ (f τ).vertV :=
        Finset.inter_subset_inter_right Finset.subset_union_right
      have := Finset.card_sdiff_add_card_inter X₂ (f τ).vertV
      have := Finset.card_le_card hsub; dsimp only [X₂']; omega
    let aB : ℤ := (u₁ - (2 * M : ℕ) : ℤ) % (n : ℤ)
    let bB : ℤ := (y₂ - (7 * M : ℕ) : ℤ) % (n : ℤ)
    let Box := (f 0).occA ∩ torusBox n aB bB W
    have hmem_Box : ∀ b ∈ (f 0).occA, b.1 ∈ X₁ ∪ X₂ → torusDist n b.2 y₂ ≤ 7 * M → b ∈ Box := by
      intro b hb0 hb1 hb2
      have hbI := mem_latticeBox2D.mp ((((isValidSlowSatRun_def ..).mp hf).2.1 0).1 hb0)
      refine Finset.mem_inter.mpr ⟨hb0, mem_torusBox.mpr ⟨?_, ?_⟩⟩
      · have hdu : torusDist n u₁ b.1 ≤ 2 * M := by rw [torusDist_comm]; exact hu_bound b.1 hb1
        have h1 := mem_torusInterval_of_torusDist_le hn hdu
        rw [Int.emod_eq_of_lt hbI.1.1 hbI.1.2] at h1
        rw [show aB = (u₁ - (2 * M : ℕ) : ℤ) % (n : ℤ) from rfl, torusInterval_emod_start]
        exact torusInterval_mono_len n _ (by omega : 2 * (2 * M) + 1 ≤ W) h1
      · have hdy : torusDist n y₂ b.2 ≤ 7 * M := by rw [torusDist_comm]; exact hb2
        have h1 := mem_torusInterval_of_torusDist_le hn hdy
        rw [Int.emod_eq_of_lt hbI.2.1 hbI.2.2] at h1
        rw [show bB = (y₂ - (7 * M : ℕ) : ℤ) % (n : ℤ) from rfl, torusInterval_emod_start]
        exact torusInterval_mono_len n _ (by omega : 2 * (7 * M) + 1 ≤ W) h1
    have hcol_cnt : ∀ x ∈ X₁' ∪ X₂',
        (if x ∈ X₁' then 1 else 0) + (if x ∈ X₂' then 1 else 0) ≤
          #(Box.filter fun b ↦ b.1 = x) := by
      intro x hx
      by_cases h1 : x ∈ X₁' <;> by_cases h2 : x ∈ X₂'
      · simp only [h1, h2, ↓reduceIte]
        have hx1 : x ∈ X₁ \ (f t₁).vertV := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp h1).1,
            fun hv ↦ (Finset.mem_sdiff.mp h1).2 (hf.vertV_mono ht₁_lt.le hv)⟩
        obtain ⟨b₂, hb₂0, hb₂1, hb₂ne, hb₂d⟩ := hP2 x h2
        have hb₂B : b₂ ∈ Box.filter fun b ↦ b.1 = x := Finset.mem_filter.mpr
          ⟨hmem_Box b₂ hb₂0 (hb₂1 ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1)
            (by omega), hb₂1⟩
        rcases hP1 x hx1 with hxy0 | ⟨L, hLsub, hLcard, hLprop⟩
        · have hb₁B : (x, y₁) ∈ Box.filter fun b ↦ b.1 = x := Finset.mem_filter.mpr
            ⟨hmem_Box (x, y₁) hxy0 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
              (by dsimp only; omega), rfl⟩
          have hne : (x, y₁) ≠ b₂ := fun h ↦ hb₂ne (congrArg Prod.snd h).symm
          exact Finset.one_lt_card.mpr ⟨(x, y₁), hb₁B, b₂, hb₂B, hne⟩
        · have hLB : L ⊆ Box.filter fun b ↦ b.1 = x := fun b hb ↦ by
            have hbd := (hLprop b hb).2
            exact Finset.mem_filter.mpr ⟨hmem_Box b (hLsub hb)
              ((hLprop b hb).1 ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
              ((torusDist_triangle hn b.2 y₁ y₂).trans (by omega)), (hLprop b hb).1⟩
          exact (show 1 + 1 = #L by omega) ▸ Finset.card_le_card hLB
      · simp only [h1, h2, ↓reduceIte]
        have hx1 : x ∈ X₁ \ (f t₁).vertV := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp h1).1,
            fun hv ↦ (Finset.mem_sdiff.mp h1).2 (hf.vertV_mono ht₁_lt.le hv)⟩
        rcases hP1 x hx1 with hxy0 | ⟨L, hLsub, hLcard, hLprop⟩
        · exact Finset.card_pos.mpr ⟨(x, y₁), Finset.mem_filter.mpr
            ⟨hmem_Box (x, y₁) hxy0 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
              (by dsimp only; omega), rfl⟩⟩
        · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #L)
          have hbd := (hLprop b hb).2
          exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr
            ⟨hmem_Box b (hLsub hb)
              ((hLprop b hb).1 ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
              ((torusDist_triangle hn b.2 y₁ y₂).trans (by omega)), (hLprop b hb).1⟩⟩
      · simp only [h1, h2, ↓reduceIte]
        obtain ⟨b₂, hb₂0, hb₂1, _, hb₂d⟩ := hP2 x h2
        exact Finset.card_pos.mpr ⟨b₂, Finset.mem_filter.mpr
          ⟨hmem_Box b₂ hb₂0 (hb₂1 ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1)
            (by omega), hb₂1⟩⟩
      · exfalso; rcases Finset.mem_union.mp hx with h | h <;> contradiction
    have hdisj : ((X₁' ∪ X₂' : Finset ℤ) : Set ℤ).PairwiseDisjoint
        fun x ↦ Box.filter fun b ↦ b.1 = x := fun x₁ _ x₂ _ hne ↦
      Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
        hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
    have hbi_sub : (X₁' ∪ X₂').biUnion (fun x ↦ Box.filter fun b ↦ b.1 = x) ⊆ Box := by
      intro b hb; rcases Finset.mem_biUnion.mp hb with ⟨_, _, hbf⟩
      exact (Finset.mem_filter.mp hbf).1
    have hsum_eq : ∑ x ∈ X₁' ∪ X₂',
        ((if x ∈ X₁' then 1 else 0) + (if x ∈ X₂' then 1 else 0)) = #X₁' + #X₂' := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      congr 1
      · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
        simp
      · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
        simp
    have hBox_ge : 2 * r - 2 ≤ #Box := by
      calc 2 * r - 2 ≤ #X₁' + #X₂' := by omega
        _ = ∑ x ∈ X₁' ∪ X₂', ((if x ∈ X₁' then 1 else 0) + (if x ∈ X₂' then 1 else 0)) :=
            hsum_eq.symm
        _ ≤ ∑ x ∈ X₁' ∪ X₂', #(Box.filter fun b ↦ b.1 = x) := Finset.sum_le_sum hcol_cnt
        _ = #((X₁' ∪ X₂').biUnion fun x ↦ Box.filter fun b ↦ b.1 = x) :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ #Box := Finset.card_le_card hbi_sub
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hBox_ge
    refine ⟨aB, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩,
      bB, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩,
      fun _ ↦ K, fun _ ↦ ⟨hKsub.trans Finset.inter_subset_right, hKcard,
        hA0_sub K (hKsub.trans Finset.inter_subset_left)⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  · -- Case 2: strips around `X₁` and `X₂` are disjoint; apply `l2_line_typeA_or_typeB` to both!
    right
    push Not at hcloseX
    set Strip₁ := (f 0).occA.filter fun z ↦ ∃ u ∈ X₁, torusDist n z.1 u ≤ R
    set Strip₂ := (f 0).occA.filter fun z ↦ ∃ u ∈ X₂, torusDist n z.1 u ≤ R
    have hSdisj : Disjoint Strip₁ Strip₂ := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨_, u₁, hu₁, hd₁⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, u₂, hu₂, hd₂⟩ := Finset.mem_filter.mp hz₂
      have := hcloseX u₁ hu₁ u₂ hu₂
      have hd1' : torusDist n u₁ z.1 ≤ R := by rw [torusDist_comm]; exact hd₁
      have := (torusDist_triangle hn u₁ z.1 u₂).trans (Nat.add_le_add hd1' hd₂)
      omega
    have hcol1 : ∀ x ∈ X₁ \ (f t₁).vertV, ∃ b ∈ (f 0).occA, b.1 = x ∧ torusDist n b.2 y₁ ≤ R := by
      intro x hx
      rcases hP1 x hx with h0 | ⟨L, hLsub, hLcard, hLprop⟩
      · exact ⟨(x, y₁), h0, rfl, by simp⟩
      · obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #L)
        exact ⟨b, hLsub hb, hLprop b hb⟩
    have hcol2 : ∀ x ∈ X₂ \ (f τ).vertV, ∃ b ∈ (f 0).occA, b.1 = x ∧ torusDist n b.2 y₂ ≤ R := by
      intro x hx; obtain ⟨b, h0, h1, _, hd⟩ := hP2 x hx; exact ⟨b, h0, h1, hd⟩
    have h1 := l2_line_typeA_or_typeB hr hn hM hf hnoH hnoV hy₁_dist hX₁sub hX₁card
      (hf.vertV_mono ht₁_lt.le) hcol1
    have h2 := l2_line_typeA_or_typeB hr hn hM hf hnoH hnoV (by simp : torusDist n y₂ y₂ ≤ 6 * M)
      hX₂sub hX₂card Finset.Subset.rfl hcol2
    set yA : ℤ := (y₂ - (8 * M : ℕ) : ℤ) % (n : ℤ)
    have hyAI : yA ∈ Finset.Ico (0 : ℤ) n :=
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
    have hS1sub : Strip₁ ⊆ (f 0).occA := Finset.filter_subset _ _
    have hS2sub : Strip₂ ⊆ (f 0).occA := Finset.filter_subset _ _
    rcases h1 with ⟨a₁, ha₁, K₁, hK₁S, hK₁B, hK₁c⟩ |
        ⟨a₁, ha₁, b₁, hb₁, K₁, K₁', hK₁S, hK₁'S, hD₁, hK₁B, hK₁'B, hK₁c, hK₁'c⟩
    · rcases h2 with ⟨a₂, ha₂, K₂, hK₂S, hK₂B, hK₂c⟩ |
          ⟨a₂, ha₂, b₂, hb₂, K₂, K₂', hK₂S, hK₂'S, hD₂, hK₂B, hK₂'B, hK₂c, hK₂'c⟩
      · left
        refine ⟨yA, hyAI, a₁, ha₁, a₂, ha₂, ![K₁, K₂], ?_, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hK₁B, hK₁c, hA0_sub _ (hK₁S.trans hS1sub)⟩
          · exact ⟨hK₂B, hK₂c, hA0_sub _ (hK₂S.trans hS2sub)⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          · exact absurd rfl hij
          · exact hSdisj.mono hK₁S hK₂S
          · exact hSdisj.symm.mono hK₂S hK₁S
          · exact absurd rfl hij
      · right; left
        refine ⟨yA, hyAI, a₁, ha₁, a₂, ha₂, b₂, hb₂, ![K₁, K₂, K₂'], ?_, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hK₁B, hK₁c, hA0_sub _ (hK₁S.trans hS1sub)⟩
          · exact ⟨hK₂B, hK₂c, hA0_sub _ (hK₂S.trans hS2sub)⟩
          · exact ⟨hK₂'B, hK₂'c, hA0_sub _ (hK₂'S.trans hS2sub)⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;>
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          · exact absurd rfl hij
          · exact hSdisj.mono hK₁S hK₂S
          · exact hSdisj.mono hK₁S hK₂'S
          · exact hSdisj.symm.mono hK₂S hK₁S
          · exact absurd rfl hij
          · exact hD₂
          · exact hSdisj.symm.mono hK₂'S hK₁S
          · exact hD₂.symm
          · exact absurd rfl hij
    · rcases h2 with ⟨a₂, ha₂, K₂, hK₂S, hK₂B, hK₂c⟩ |
          ⟨a₂, ha₂, b₂, hb₂, K₂, K₂', hK₂S, hK₂'S, hD₂, hK₂B, hK₂'B, hK₂c, hK₂'c⟩
      · right; left
        refine ⟨yA, hyAI, a₂, ha₂, a₁, ha₁, b₁, hb₁, ![K₂, K₁, K₁'], ?_, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hK₂B, hK₂c, hA0_sub _ (hK₂S.trans hS2sub)⟩
          · exact ⟨hK₁B, hK₁c, hA0_sub _ (hK₁S.trans hS1sub)⟩
          · exact ⟨hK₁'B, hK₁'c, hA0_sub _ (hK₁'S.trans hS1sub)⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;>
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
          · exact absurd rfl hij
          · exact hSdisj.symm.mono hK₂S hK₁S
          · exact hSdisj.symm.mono hK₂S hK₁'S
          · exact hSdisj.mono hK₁S hK₂S
          · exact absurd rfl hij
          · exact hD₁
          · exact hSdisj.mono hK₁'S hK₂S
          · exact hD₁.symm
          · exact absurd rfl hij
      · right; right
        refine ⟨yA, hyAI, a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, ![K₁, K₁', K₂, K₂'], ?_, ?_⟩
        · intro i; fin_cases i
          · exact ⟨hK₁B, hK₁c, hA0_sub _ (hK₁S.trans hS1sub)⟩
          · exact ⟨hK₁'B, hK₁'c, hA0_sub _ (hK₁'S.trans hS1sub)⟩
          · exact ⟨hK₂B, hK₂c, hA0_sub _ (hK₂S.trans hS2sub)⟩
          · exact ⟨hK₂'B, hK₂'c, hA0_sub _ (hK₂'S.trans hS2sub)⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;>
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three]
          · exact absurd rfl hij
          · exact hD₁
          · exact hSdisj.mono hK₁S hK₂S
          · exact hSdisj.mono hK₁S hK₂'S
          · exact hD₁.symm
          · exact absurd rfl hij
          · exact hSdisj.mono hK₁'S hK₂S
          · exact hSdisj.mono hK₁'S hK₂'S
          · exact hSdisj.symm.mono hK₂S hK₁S
          · exact hSdisj.symm.mono hK₂S hK₁'S
          · exact absurd rfl hij
          · exact hD₂
          · exact hSdisj.symm.mono hK₂'S hK₁S
          · exact hSdisj.symm.mono hK₂'S hK₁'S
          · exact hD₂.symm
          · exact absurd rfl hij

/-- Probability bound for `l2BadHoriz` (Equation `eq-L2-1` in `\label{lemma-L2}`), with box width
$W = 17 M$. -/
private theorem l2BadHoriz_prob_le {r n M : ℕ} (hr : 6 ≤ r) (hM : 1 ≤ M) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l2BadHoriz r n M ξ₀} ≤
      ((17 * M : ℕ) : ℝ) ^ (8 * r) *
        ((n : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2) + (n : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) +
          (n : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) + (n : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4)) := by
  set W : ℕ := 17 * M
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hWbox : ∀ a b : ℤ, (#(torusBox n a b W) : ℝ) ≤ (W : ℝ) ^ 2 := fun a b ↦ by
    exact_mod_cast card_torusBox_le n a b W
  let J := Finset.Ico (0 : ℤ) n
  have hJcard : (#J : ℝ) = (n : ℝ) := by simp [J]
  let E1 : Set (Set (ℤ × ℤ)) := {ξ₀ | ∃ x ∈ J ×ˢ J, ∃ K : Fin 1 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ (fun _ ↦ torusBox n x.1 x.2 W) i ∧ #(K i) = (fun _ ↦ 2 * r - 2) i ∧
      (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧ Pairwise fun i j ↦ Disjoint (K i) (K j)}
  let E2 : Set (Set (ℤ × ℤ)) := {ξ₀ | ∃ x ∈ J ×ˢ (J ×ˢ J), ∃ K : Fin 2 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ ![torusBox n x.2.1 x.1 W, torusBox n x.2.2 x.1 W] i ∧
      #(K i) = (fun _ ↦ r) i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j)}
  let E3 : Set (Set (ℤ × ℤ)) := {ξ₀ | ∃ x ∈ J ×ˢ (J ×ˢ (J ×ˢ J)), ∃ K : Fin 3 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ ![torusBox n x.2.1 x.1 W, torusBox n x.2.2.1 x.1 W,
      torusBox n x.2.2.1 x.2.2.2 W] i ∧ #(K i) = ![r, r - 1, r - 1] i ∧
      (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧ Pairwise fun i j ↦ Disjoint (K i) (K j)}
  let E4 : Set (Set (ℤ × ℤ)) := {ξ₀ | ∃ x ∈ J ×ˢ (J ×ˢ (J ×ˢ (J ×ˢ J))),
    ∃ K : Fin 4 → Finset (ℤ × ℤ),
    (∀ i, K i ⊆ ![torusBox n x.2.1 x.1 W, torusBox n x.2.1 x.2.2.1 W,
      torusBox n x.2.2.2.1 x.1 W, torusBox n x.2.2.2.1 x.2.2.2.2 W] i ∧
      #(K i) = (fun _ ↦ r - 1) i ∧ (K i : Set (ℤ × ℤ)) ⊆ ξ₀) ∧
    Pairwise fun i j ↦ Disjoint (K i) (K j)}
  have hsub : {ξ₀ | l2BadHoriz r n M ξ₀} ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro ξ₀ h
    rcases h with ⟨a, ha, b, hb, K, hK, hD⟩ | ⟨y, hy, a₁, ha₁, a₂, ha₂, K, hK, hD⟩ |
      ⟨y, hy, a₁, ha₁, a₂, ha₂, b₂, hb₂, K, hK, hD⟩ |
      ⟨y, hy, a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂, K, hK, hD⟩
    · left; left; left; exact ⟨(a, b), Finset.mk_mem_product ha hb, K, hK, hD⟩
    · left; left; right
      exact ⟨(y, a₁, a₂), Finset.mk_mem_product hy (Finset.mk_mem_product ha₁ ha₂), K, hK, hD⟩
    · left; right
      exact ⟨(y, a₁, a₂, b₂), Finset.mk_mem_product hy
        (Finset.mk_mem_product ha₁ (Finset.mk_mem_product ha₂ hb₂)), K, hK, hD⟩
    · right
      exact ⟨(y, a₁, b₁, a₂, b₂), Finset.mk_mem_product hy (Finset.mk_mem_product ha₁
        (Finset.mk_mem_product hb₁ (Finset.mk_mem_product ha₂ hb₂))), K, hK, hD⟩
  have hE1 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real E1 ≤
      (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2)) := by
    refine (setBernoulli_real_exists_finset_disjoint_le _ _ _ p).trans ?_
    calc ∑ x ∈ J ×ˢ J, _
        ≤ ∑ _x ∈ J ×ˢ J, (W : ℝ) ^ (8 * r) * (p : ℝ) ^ (2 * r - 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            simp only [Fin.prod_univ_one, Fin.sum_univ_one]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg p) _)
            calc (#(torusBox n x.1 x.2 W) : ℝ) ^ (2 * r - 2)
                ≤ ((W : ℝ) ^ 2) ^ (2 * r - 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
              _ = (W : ℝ) ^ (2 * (2 * r - 2)) := by rw [← pow_mul]
              _ ≤ (W : ℝ) ^ (8 * r) := pow_le_pow_right₀ hW1 (by omega)
      _ = (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2)) := by
          simp [Finset.card_product, hJcard]; ring
  have hE2 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real E2 ≤
      (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 3 * (p : ℝ) ^ (2 * r)) := by
    refine (setBernoulli_real_exists_finset_disjoint_le _ _ _ p).trans ?_
    calc ∑ x ∈ J ×ˢ (J ×ˢ J), _
        ≤ ∑ _x ∈ J ×ˢ (J ×ˢ J), (W : ℝ) ^ (8 * r) * (p : ℝ) ^ (2 * r) :=
          Finset.sum_le_sum fun x _ ↦ by
            simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, show r + r = 2 * r by omega]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg p) _)
            have h1 : (#(torusBox n x.2.1 x.1 W) : ℝ) ^ r ≤ ((W : ℝ) ^ 2) ^ r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h2 : (#(torusBox n x.2.2 x.1 W) : ℝ) ^ r ≤ ((W : ℝ) ^ 2) ^ r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            calc _ ≤ ((W : ℝ) ^ 2) ^ r * ((W : ℝ) ^ 2) ^ r :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
              _ = (W : ℝ) ^ (4 * r) := by rw [← pow_mul, ← pow_add]; congr 1; omega
              _ ≤ (W : ℝ) ^ (8 * r) := pow_le_pow_right₀ hW1 (by omega)
      _ = (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 3 * (p : ℝ) ^ (2 * r)) := by
          simp [Finset.card_product, hJcard]; ring
  have hE3 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real E3 ≤
      (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2)) := by
    refine (setBernoulli_real_exists_finset_disjoint_le _ _ _ p).trans ?_
    calc ∑ x ∈ J ×ˢ (J ×ˢ (J ×ˢ J)), _
        ≤ ∑ _x ∈ J ×ˢ (J ×ˢ (J ×ˢ J)), (W : ℝ) ^ (8 * r) * (p : ℝ) ^ (3 * r - 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            rw [show r + (r - 1) + (r - 1) = 3 * r - 2 by omega]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg p) _)
            have h1 : (#(torusBox n x.2.1 x.1 W) : ℝ) ^ r ≤ ((W : ℝ) ^ 2) ^ r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h2 : (#(torusBox n x.2.2.1 x.1 W) : ℝ) ^ (r - 1) ≤ ((W : ℝ) ^ 2) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h3 : (#(torusBox n x.2.2.1 x.2.2.2 W) : ℝ) ^ (r - 1) ≤ ((W : ℝ) ^ 2) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            calc _ ≤ ((W : ℝ) ^ 2) ^ r * ((W : ℝ) ^ 2) ^ (r - 1) * ((W : ℝ) ^ 2) ^ (r - 1) :=
                  mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                    (by positivity) (by positivity)
              _ = (W : ℝ) ^ (2 * r + 2 * (r - 1) + 2 * (r - 1)) := by
                  simp only [← pow_mul, ← pow_add]
              _ ≤ (W : ℝ) ^ (8 * r) := pow_le_pow_right₀ hW1 (by omega)
      _ = (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2)) := by
          simp [Finset.card_product, hJcard]; ring
  have hE4 : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real E4 ≤
      (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4)) := by
    refine (setBernoulli_real_exists_finset_disjoint_le _ _ _ p).trans ?_
    calc ∑ x ∈ J ×ˢ (J ×ˢ (J ×ˢ (J ×ˢ J))), _
        ≤ ∑ _x ∈ J ×ˢ (J ×ˢ (J ×ˢ (J ×ˢ J))), (W : ℝ) ^ (8 * r) * (p : ℝ) ^ (4 * r - 4) :=
          Finset.sum_le_sum fun x _ ↦ by
            simp only [Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
              show r - 1 + (r - 1) + (r - 1) + (r - 1) = 4 * r - 4 by omega]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (unitInterval.nonneg p) _)
            have h1 : (#(torusBox n x.2.1 x.1 W) : ℝ) ^ (r - 1) ≤ ((W : ℝ) ^ 2) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h2 : (#(torusBox n x.2.1 x.2.2.1 W) : ℝ) ^ (r - 1) ≤ ((W : ℝ) ^ 2) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h3 : (#(torusBox n x.2.2.2.1 x.1 W) : ℝ) ^ (r - 1) ≤ ((W : ℝ) ^ 2) ^ (r - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            have h4 : (#(torusBox n x.2.2.2.1 x.2.2.2.2 W) : ℝ) ^ (r - 1) ≤
                ((W : ℝ) ^ 2) ^ (r - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hWbox _ _) _
            calc _ ≤ ((W : ℝ) ^ 2) ^ (r - 1) * ((W : ℝ) ^ 2) ^ (r - 1) *
                    ((W : ℝ) ^ 2) ^ (r - 1) * ((W : ℝ) ^ 2) ^ (r - 1) :=
                  mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                    (by positivity) (by positivity)) h4 (by positivity) (by positivity)
              _ = (W : ℝ) ^ (2 * (r - 1) + 2 * (r - 1) + 2 * (r - 1) + 2 * (r - 1)) := by
                  simp only [← pow_mul, ← pow_add]
              _ ≤ (W : ℝ) ^ (8 * r) := pow_le_pow_right₀ hW1 (by omega)
      _ = (W : ℝ) ^ (8 * r) * ((n : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4)) := by
          simp [Finset.card_product, hJcard]; ring
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  have h1234 : μ.real {ξ₀ | l2BadHoriz r n M ξ₀} ≤
      μ.real E1 + μ.real E2 + μ.real E3 + μ.real E4 := by
    calc μ.real {ξ₀ | l2BadHoriz r n M ξ₀}
        ≤ μ.real (E1 ∪ E2 ∪ E3 ∪ E4) := measureReal_mono hsub
      _ ≤ μ.real (E1 ∪ E2 ∪ E3) + μ.real E4 := measureReal_union_le _ _
      _ ≤ (μ.real (E1 ∪ E2) + μ.real E3) + μ.real E4 :=
          add_le_add_left (measureReal_union_le _ _) _
      _ ≤ ((μ.real E1 + μ.real E2) + μ.real E3) + μ.real E4 :=
          add_le_add_left (add_le_add_left (measureReal_union_le _ _) _) _
  linarith

/-- Lower bound of Lemma `\label{lemma-L2}`: for $6 \le r$ and $1 \le \rho$,
$T \gtrsim p^{-2 r / 3}$ for `finiteLZeroSet r 2 2`. -/
theorem stochGe_crossOriginHitTime_finiteLZeroSet_two {r ρ : ℕ} (hr : 6 ≤ r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (finiteLZeroSet r 2 2) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(2 * (r : ℝ) / 3))) := by
  have hγ : (0 : ℝ) < 2 * (r : ℝ) / 3 := by positivity
  refine stochGe_crossOriginHitTime_of_periodic_density_isLittleO hρ hγ fun n hn_top hno ε hε ↦ ?_
  let a : unitInterval → ℝ := fun p ↦ (n p : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) / 3)
  have ha_zero : Tendsto a smallProbFilter (nhds 0) :=
    tendsto_mul_rpow_zero_of_isLittleO_rpow_neg hno
  have ha_pos : ∀ᶠ p : unitInterval in smallProbFilter, 0 < a p := by
    filter_upwards [eventually_pos_smallProbFilter,
      hn_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with p hp hn
    exact mul_pos hn (Real.rpow_pos_of_pos hp _)
  let M : unitInterval → ℕ := fun p ↦ max (4 * r * ρ + 1) ⌊(a p) ^ (-(1 / (24 * (r : ℝ))))⌋₊
  have hM_top : Tendsto (fun p ↦ (M p : ℝ)) smallProbFilter atTop := by
    have hinv : Tendsto (fun p ↦ (a p) ^ (-(1 / (24 * (r : ℝ))))) smallProbFilter atTop := by
      have ha_nhds : Tendsto a smallProbFilter (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero ha_pos
      have h1 : Tendsto (fun p ↦ (a p)⁻¹ ^ (1 / (24 * (r : ℝ)))) smallProbFilter atTop :=
        (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (24 * (r : ℝ)))).comp
          (tendsto_inv_nhdsGT_zero.comp ha_nhds)
      refine h1.congr' ?_
      filter_upwards [ha_pos] with p hap
      rw [Real.inv_rpow hap.le, Real.rpow_neg hap.le]
    refine tendsto_atTop_mono (fun p ↦ ?_) (tendsto_atTop_add_const_right _ (-1 : ℝ) hinv)
    have hfl : (a p) ^ (-(1 / (24 * (r : ℝ)))) - 1 ≤
        (⌊(a p) ^ (-(1 / (24 * (r : ℝ))))⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((a p) ^ (-(1 / (24 * (r : ℝ)))))]
    exact hfl.trans (Nat.cast_le.mpr (le_max_right _ _))
  let rhs : unitInterval → ℝ := fun p ↦
    2 * ((17 * M p : ℕ) : ℝ) ^ (8 * r) * (4 * (a p) ^ 2)
  have hrhs_zero : Tendsto rhs smallProbFilter (nhds 0) := by
    have ha_pow : Tendsto (fun p ↦ (a p) ^ ((5 : ℝ) / 3)) smallProbFilter (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ ((5 : ℝ) / 3)) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun x : ℝ ↦ x ^ ((5 : ℝ) / 3)) :=
          continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
        simpa [Real.zero_rpow (by norm_num : ((5 : ℝ) / 3) ≠ 0)] using hc.tendsto 0
      exact h0.comp ha_zero
    have hbound : ∀ᶠ p : unitInterval in smallProbFilter,
        rhs p ≤ 8 * (17 : ℝ) ^ (8 * r) * (a p) ^ ((5 : ℝ) / 3) := by
      filter_upwards [ha_pos, ha_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hM_top.eventually (Filter.eventually_ge_atTop ((4 * r * ρ + 2 : ℕ) : ℝ))]
          with p hap ha1 hMbig
      have hM_le : (M p : ℝ) ≤ (a p) ^ (-(1 / (24 * (r : ℝ)))) := by
        have hgt : 4 * r * ρ + 1 < M p := by
          have : 4 * r * ρ + 2 ≤ M p := by exact_mod_cast hMbig
          omega
        have hMeq : M p = ⌊(a p) ^ (-(1 / (24 * (r : ℝ))))⌋₊ := by
          dsimp only [M] at hgt ⊢; omega
        rw [hMeq]; exact Nat.floor_le (Real.rpow_nonneg hap.le _)
      have hMpow : ((M p : ℝ) ^ (8 * r)) ≤ (a p) ^ (-(1 / (3 : ℝ))) := by
        calc (M p : ℝ) ^ (8 * r)
            ≤ ((a p) ^ (-(1 / (24 * (r : ℝ))))) ^ (8 * r) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
          _ = (a p) ^ (-(1 / (24 * (r : ℝ))) * ((8 * r : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hap.le]
          _ = (a p) ^ (-(1 / (3 : ℝ))) := by
              congr 1; push_cast; field_simp; ring
      have hcomb : (a p) ^ (-(1 / (3 : ℝ))) * (a p) ^ 2 = (a p) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (a p) 2, ← Real.rpow_add hap]; congr 1; norm_num
      dsimp only [rhs]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      calc 2 * ((17 : ℝ) ^ (8 * r) * (M p : ℝ) ^ (8 * r)) * (4 * (a p) ^ 2)
          = 8 * (17 : ℝ) ^ (8 * r) * ((M p : ℝ) ^ (8 * r) * (a p) ^ 2) := by ring
        _ ≤ 8 * (17 : ℝ) ^ (8 * r) * ((a p) ^ (-(1 / (3 : ℝ))) * (a p) ^ 2) := by
            gcongr
        _ = 8 * (17 : ℝ) ^ (8 * r) * (a p) ^ ((5 : ℝ) / 3) := by rw [hcomb]
    refine squeeze_zero' (Eventually.of_forall fun p ↦ by positivity) hbound ?_
    simpa using ha_pow.const_mul (8 * (17 : ℝ) ^ (8 * r))
  refine squeeze_zero' (Eventually.of_forall fun p ↦ ENNReal.toReal_nonneg) ?_ hrhs_zero
  filter_upwards [eventually_pos_smallProbFilter, ha_pos,
    ha_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hn_top.eventually (Filter.eventually_ge_atTop (max 1 (2 * (r : ℝ) / ε + 1))),
    hM_top.eventually (Filter.eventually_ge_atTop (2 * (r : ℝ) / ε + 1))] with p hp hap ha1 hnb hMb
  have hn1 : 1 ≤ n p := by
    have : (1 : ℝ) ≤ (n p : ℝ) := (le_max_left _ _).trans hnb
    exact_mod_cast this
  have hM4 : 4 * r * ρ + 1 ≤ M p := le_max_left _ _
  have hM1 : 1 ≤ M p := by omega
  -- If `ξ₀` has neither horizontal nor vertical bad event, its density is `< ε`.
  have hsub_ev : {ξ₀ : Set (ℤ × ℤ) | ε * (n p : ℝ) ^ 2 ≤
      ((crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard : ℝ)} ⊆
      {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} ∪ {ξ₀ | l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀)} := by
    intro ξ₀ hdens
    by_contra hnot
    obtain ⟨hnotH, hnotV⟩ : ¬ l2BadHoriz r (n p) (M p) ξ₀ ∧
        ¬ l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀) := by
      simpa [Set.mem_union] using hnot
    set f := slowSatRun r 2 ρ (n p) (M p) ξ₀
    have hvalid : IsValidSlowSatRun r 2 ρ (n p) (M p) ξ₀ f :=
      isValidSlowSatRun_slowSatRun r 2 ρ (n p) (M p) ξ₀
    -- No time `t` can ever have two distinct parallel saturated lines within `6 * M p`.
    have hsep : ∀ t, (∀ y₁ ∈ (f t).horizH, ∀ y₂ ∈ (f t).horizH,
        y₁ ≠ y₂ → 6 * M p < torusDist (n p) y₁ y₂) ∧
        (∀ x₁ ∈ (f t).vertV, ∀ x₂ ∈ (f t).vertV,
        x₁ ≠ x₂ → 6 * M p < torusDist (n p) x₁ x₂) := by
      intro t; by_contra hbad
      let P : ℕ → Prop := fun k ↦
        (∃ y₁ ∈ (f k).horizH, ∃ y₂ ∈ (f k).horizH, y₁ ≠ y₂ ∧ torusDist (n p) y₁ y₂ ≤ 6 * M p) ∨
        (∃ x₁ ∈ (f k).vertV, ∃ x₂ ∈ (f k).vertV, x₁ ≠ x₂ ∧ torusDist (n p) x₁ x₂ ≤ 6 * M p)
      have hPt : P t := by
        by_cases hH : ∀ y₁ ∈ (f t).horizH, ∀ y₂ ∈ (f t).horizH,
            y₁ ≠ y₂ → 6 * M p < torusDist (n p) y₁ y₂
        · right; push Not at hbad; exact hbad hH
        · left; push Not at hH; exact hH
      classical
      let k := Nat.find (⟨t, hPt⟩ : ∃ u, P u)
      have hkP : P k := Nat.find_spec (⟨t, hPt⟩ : ∃ u, P u)
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | hp'
        · rw [h0] at hkP
          have h0eq := ((isValidSlowSatRun_def ..).mp hvalid).1
          simp [P, h0eq] at hkP
        · exact hp'
      have hprev : ¬ P (k - 1) := Nat.find_min (⟨t, hPt⟩ : ∃ u, P u) (by omega : k - 1 < k)
      have hnoH_p : ∀ y₁ ∈ (f (k - 1)).horizH, ∀ y₂ ∈ (f (k - 1)).horizH,
          y₁ ≠ y₂ → 6 * M p < torusDist (n p) y₁ y₂ := by
        intro y₁ hy₁ y₂ hy₂ hne; by_contra hle; push Not at hle
        exact hprev (Or.inl ⟨y₁, hy₁, y₂, hy₂, hne, hle⟩)
      have hnoV_p : ∀ x₁ ∈ (f (k - 1)).vertV, ∀ x₂ ∈ (f (k - 1)).vertV,
          x₁ ≠ x₂ → 6 * M p < torusDist (n p) x₁ x₂ := by
        intro x₁ hx₁ x₂ hx₂ hne; by_contra hle; push Not at hle
        exact hprev (Or.inr ⟨x₁, hx₁, x₂, hx₂, hne, hle⟩)
      have hkeq : k = (k - 1) + 1 := by omega
      rw [hkeq] at hkP
      rcases ((isValidSlowSatRun_def ..).mp hvalid).2.2 (k - 1) with
        h | ⟨y₂, _, hy₂H, hy₂Sat, h⟩ | ⟨x₂, _, hx₂V, hx₂Sat, h⟩ | ⟨_, _, _, _, _, _, h⟩
      · dsimp only [P] at hkP; rw [h] at hkP; exact hprev hkP
      · rcases hkP with ⟨y₁, hy₁, y₁', hy₁', hne, hd⟩ | hV
        · rw [h] at hy₁ hy₁'
          have hcl : ∃ y ∈ (f (k - 1)).horizH, torusDist (n p) y y₂ ≤ 6 * M p := by
            rcases Finset.mem_insert.mp hy₁ with rfl | hy₁p <;>
              rcases Finset.mem_insert.mp hy₁' with rfl | hy₁'p
            · exact absurd rfl hne
            · exact ⟨y₁', hy₁'p, by rw [torusDist_comm]; exact hd⟩
            · exact ⟨y₁, hy₁p, hd⟩
            · exact absurd hd (not_le.mpr (hnoH_p y₁ hy₁p y₁' hy₁'p hne))
          exact hnotH (l2_horiz_close_pair_implies_bad hr hn1 hM4 hvalid hnoH_p hnoV_p
            hy₂H hy₂Sat hcl)
        · rw [h] at hV; exact hprev (Or.inr hV)
      · rcases hkP with hH | ⟨x₁, hx₁, x₁', hx₁', hne, hd⟩
        · rw [h] at hH; exact hprev (Or.inl hH)
        · rw [h] at hx₁ hx₁'
          have hcl : ∃ x ∈ (f (k - 1)).vertV, torusDist (n p) x x₂ ≤ 6 * M p := by
            rcases Finset.mem_insert.mp hx₁ with rfl | hx₁p <;>
              rcases Finset.mem_insert.mp hx₁' with rfl | hx₁'p
            · exact absurd rfl hne
            · exact ⟨x₁', hx₁'p, by rw [torusDist_comm]; exact hd⟩
            · exact ⟨x₁, hx₁p, hd⟩
            · exact absurd hd (not_le.mpr (hnoV_p x₁ hx₁p x₁' hx₁'p hne))
          have hx₂Sat' : IsHorizMSat r (n p) (M p) ((f (k - 1)).swap.eff (n p)) x₂ := by
            rw [slowSatState_swap_eff, isHorizMSat_swap_iff]; exact hx₂Sat
          exact hnotV (l2_horiz_close_pair_implies_bad hr hn1 hM4 hvalid.swap hnoV_p hnoH_p
            hx₂V hx₂Sat' hcl)
      · dsimp only [P] at hkP; rw [h] at hkP; exact hprev hkP
    obtain ⟨T, _, hdom, hnoSat⟩ := exists_slowSatRun_stable r 2 ρ (n p) (M p) ξ₀
    have hHcard : #(f T).horizH ≤ n p / M p + 1 := by
      simpa using card_le_of_inter_torusInterval_le (k := 1) hn1 hM1
        ((((isValidSlowSatRun_def ..).mp hvalid).2.1 T).2.1) fun y₀ _ ↦ by
          rw [Finset.card_le_one]
          intro y₁ hy₁ y₂ hy₂
          by_contra hne
          have h1 := (hsep T).1 y₁ (Finset.mem_inter.mp hy₁).1 y₂ (Finset.mem_inter.mp hy₂).1 hne
          have h2 := torusDist_le_of_mem_torusInterval_pair hn1
            (Finset.mem_inter.mp hy₁).2 (Finset.mem_inter.mp hy₂).2
          omega
    have hnc : (crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard ≤
        (n p / M p + 1) * n p * r := by
      have h1 := (Set.ncard_le_ncard hdom
        ((latticeBox2D (n p)).finite_toSet.subset (hvalid.eff_subset_box T))).trans
        (ncard_le_of_saturated_rows (by omega : 1 ≤ r) hn1 hM1 (hvalid.eff_subset_box T)
          ((((isValidSlowSatRun_def ..).mp hvalid).2.1 T).2.1) hnoSat)
      calc _ ≤ #(f T).horizH * n p + n p * ((n p / M p + 1) * (r - 1)) := h1
        _ ≤ (n p / M p + 1) * n p + n p * ((n p / M p + 1) * (r - 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hHcard) _
        _ = (n p / M p + 1) * n p * r := by
            have : 1 + (r - 1) = r := by omega
            calc _ = (n p / M p + 1) * n p * (1 + (r - 1)) := by ring
              _ = (n p / M p + 1) * n p * r := by rw [this]
    have hnc_r : ((crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard : ℝ) <
        ε * (n p : ℝ) ^ 2 := by
      have hdiv : ((n p / M p : ℕ) : ℝ) ≤ (n p : ℝ) / (M p : ℝ) :=
        Nat.cast_div_le
      have hM_lt : (r : ℝ) / (M p : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 * (r : ℝ) / ε < (M p : ℝ) := by linarith
        have := (div_lt_iff₀ hε).mp h1; linarith
      have hn_lt : (r : ℝ) / (n p : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 2 * (r : ℝ) / ε < (n p : ℝ) :=
          lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hnb)
        have := (div_lt_iff₀ hε).mp h1; linarith
      have h1 : ((crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard : ℝ) ≤
          ((n p : ℝ) / (M p : ℝ) + 1) * (n p : ℝ) * (r : ℝ) := by
        have hnat : ((crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard : ℝ) ≤
            (((n p / M p : ℕ) : ℝ) + 1) * (n p : ℝ) * (r : ℝ) := by exact_mod_cast hnc
        exact hnat.trans (by gcongr)
      have h2 : ((n p : ℝ) / (M p : ℝ) + 1) * (n p : ℝ) * (r : ℝ) =
          ((r : ℝ) / (M p : ℝ) + (r : ℝ) / (n p : ℝ)) * (n p : ℝ) ^ 2 := by
        have hnpos : (n p : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h2] at h1
      have h3 : ((r : ℝ) / (M p : ℝ) + (r : ℝ) / (n p : ℝ)) * (n p : ℝ) ^ 2 <
          ε * (n p : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      exact lt_of_le_of_lt h1 h3
    exact not_le.mpr hnc_r hdens
  -- Bound the swap-preimage event by the exact same `l2BadHoriz_prob_le` bound.
  have hswap_le : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀)} ≤
      ((17 * M p : ℕ) : ℝ) ^ (8 * r) *
        ((n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2) + (n p : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) +
          (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) + (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4)) := by
    have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
    have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
      ProbabilityTheory.measurable_image_set_of_injective hbi.injective
    have hm_bad : MeasurableSet {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} := by
      have hm_ex : ∀ (J : Finset ℤ) (P : ℤ → Set (ℤ × ℤ) → Prop),
          (∀ a ∈ J, MeasurableSet {ξ₀ | P a ξ₀}) →
          MeasurableSet {ξ₀ | ∃ a ∈ J, P a ξ₀} := fun J P hP ↦ by
        have : {ξ₀ | ∃ a ∈ J, P a ξ₀} = ⋃ a ∈ J, {ξ₀ | P a ξ₀} := by ext ξ₀; simp
        rw [this]
        exact MeasurableSet.biUnion (Finset.countable_toSet J) hP
      have hset_or : ∀ (P Q : Set (ℤ × ℤ) → Prop),
          MeasurableSet {ξ₀ | P ξ₀} → MeasurableSet {ξ₀ | Q ξ₀} →
          MeasurableSet {ξ₀ | P ξ₀ ∨ Q ξ₀} := fun P Q hP hQ ↦ hP.union hQ
      dsimp only [l2BadHoriz]
      refine hset_or _ _ ?_ (hset_or _ _ ?_ (hset_or _ _ ?_ ?_))
      · exact hm_ex _ _ fun a _ ↦ hm_ex _ _ fun b _ ↦
          measurableSet_exists_disjoint_card_subsets
            (fun _ : Fin 1 ↦ torusBox (n p) a b (17 * M p)) (fun _ ↦ 2 * r - 2)
      · exact hm_ex _ _ fun y _ ↦ hm_ex _ _ fun a₁ _ ↦ hm_ex _ _ fun a₂ _ ↦
          measurableSet_exists_disjoint_card_subsets
            ![torusBox (n p) a₁ y (17 * M p), torusBox (n p) a₂ y (17 * M p)] (fun _ ↦ r)
      · exact hm_ex _ _ fun y _ ↦ hm_ex _ _ fun a₁ _ ↦ hm_ex _ _ fun a₂ _ ↦
          hm_ex _ _ fun b₂ _ ↦
          measurableSet_exists_disjoint_card_subsets
            ![torusBox (n p) a₁ y (17 * M p), torusBox (n p) a₂ y (17 * M p),
              torusBox (n p) a₂ b₂ (17 * M p)] ![r, r - 1, r - 1]
      · exact hm_ex _ _ fun y _ ↦ hm_ex _ _ fun a₁ _ ↦ hm_ex _ _ fun b₁ _ ↦
          hm_ex _ _ fun a₂ _ ↦ hm_ex _ _ fun b₂ _ ↦
          measurableSet_exists_disjoint_card_subsets
            ![torusBox (n p) a₁ y (17 * M p), torusBox (n p) a₁ b₁ (17 * M p),
              torusBox (n p) a₂ y (17 * M p), torusBox (n p) a₂ b₂ (17 * M p)]
            (fun _ ↦ r - 1)
    have heq : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀)} =
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} := by
      calc _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image Prod.swap ⁻¹' {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀}) := rfl
        _ = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
            {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} := (map_measureReal_apply hmeas hm_bad).symm
        _ = _ := by rw [map_image_setBernoulli_univ_of_bijective hbi p]
    rw [heq]; exact l2BadHoriz_prob_le hr hM1 p
  -- Compare each of the 4 terms against `(a p) ^ 2` (using `r ≥ 6` and `a p < 1`).
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have ht1 : (n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2) ≤ (a p) ^ 2 := by
    have hexp : (2 * (2 * (r : ℝ) / 3)) ≤ ((2 * r - 2 : ℕ) : ℝ) := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    calc (n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2)
        = (n p : ℝ) ^ 2 * (p : ℝ) ^ (((2 * r - 2 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * (2 * (r : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hp1 hexp) (by positivity)
      _ = (a p) ^ 2 := by
          dsimp only [a]
          rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 * (r : ℝ) / 3)) 2, ← Real.rpow_mul hp.le]
          congr 1; ring
  have ht2 : (n p : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) ≤ (a p) ^ 2 := by
    have h3 : (n p : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) = (a p) ^ 3 := by
      dsimp only [a]
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 * (r : ℝ) / 3)) 3, ← Real.rpow_mul hp.le,
        ← Real.rpow_natCast (p : ℝ) (2 * r)]
      congr 2; push_cast; ring
    rw [h3]; nlinarith [sq_nonneg (a p)]
  have ht3 : (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) ≤ (a p) ^ 2 := by
    have hexp : (4 * (2 * (r : ℝ) / 3)) ≤ ((3 * r - 2 : ℕ) : ℝ) := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h4 : (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) ≤ (a p) ^ 4 := by
      calc (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2)
          = (n p : ℝ) ^ 4 * (p : ℝ) ^ (((3 * r - 2 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (n p : ℝ) ^ 4 * (p : ℝ) ^ (4 * (2 * (r : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hp1 hexp) (by positivity)
        _ = (a p) ^ 4 := by
            dsimp only [a]
            rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 * (r : ℝ) / 3)) 4, ← Real.rpow_mul hp.le]
            congr 1; ring
    have ha42 : (a p) ^ 4 ≤ (a p) ^ 2 := by
      have hsq : (a p) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (a p)]
    exact h4.trans ha42
  have ht4 : (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4) ≤ (a p) ^ 2 := by
    have hexp : (5 * (2 * (r : ℝ) / 3)) ≤ ((4 * r - 4 : ℕ) : ℝ) := by
      have : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h5 : (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4) ≤ (a p) ^ 5 := by
      calc (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4)
          = (n p : ℝ) ^ 5 * (p : ℝ) ^ (((4 * r - 4 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (n p : ℝ) ^ 5 * (p : ℝ) ^ (5 * (2 * (r : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hp1 hexp) (by positivity)
        _ = (a p) ^ 5 := by
            dsimp only [a]
            rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 * (r : ℝ) / 3)) 5, ← Real.rpow_mul hp.le]
            congr 1; ring
    have ha52 : (a p) ^ 5 ≤ (a p) ^ 2 := by
      have hsq : (a p) ^ 2 ≤ 1 := by nlinarith
      have hcb : (a p) ^ 3 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (a p)]
    exact h5.trans ha52
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (finiteLZeroSet r 2 2) ρ (n p) ξ₀).ncard : ℝ)}
      ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          ({ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} ∪
            {ξ₀ | l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀)}) := measureReal_mono hsub_ev
    _ ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | l2BadHoriz r (n p) (M p) ξ₀} +
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | l2BadHoriz r (n p) (M p) (Prod.swap '' ξ₀)} := measureReal_union_le _ _
    _ ≤ 2 * (((17 * M p : ℕ) : ℝ) ^ (8 * r) *
          ((n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2) + (n p : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) +
            (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) + (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4))) := by
        linarith [l2BadHoriz_prob_le (n := n p) hr hM1 p, hswap_le]
    _ ≤ rhs p := by
        dsimp only [rhs]
        have hsum4 : (n p : ℝ) ^ 2 * (p : ℝ) ^ (2 * r - 2) + (n p : ℝ) ^ 3 * (p : ℝ) ^ (2 * r) +
            (n p : ℝ) ^ 4 * (p : ℝ) ^ (3 * r - 2) + (n p : ℝ) ^ 5 * (p : ℝ) ^ (4 * r - 4) ≤
            4 * (a p) ^ 2 := by linarith
        calc 2 * (((17 * M p : ℕ) : ℝ) ^ (8 * r) * _)
            = 2 * ((17 * M p : ℕ) : ℝ) ^ (8 * r) * _ := by ring
          _ ≤ 2 * ((17 * M p : ℕ) : ℝ) ^ (8 * r) * (4 * (a p) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum4 (by positivity)

/-- **Lemma `\label{lemma-L2}`**: For $6 \le r \le \rho$, `finiteLZeroSet r 2 2` has pure critical
power $\gamma_c = 2 r / 3$. -/
theorem isPureCriticalPower_finiteLZeroSet_two {r ρ : ℕ} (hr : 6 ≤ r) (hrρ : r ≤ ρ) :
    IsPureCriticalPower (finiteLZeroSet r 2 2) ρ (2 * (r : ℝ) / 3) := by
  refine isPureCriticalPower_of_stochAsymp (by positivity) ?_
  rw [stochAsymp_def]
  exact ⟨stochLe_crossOriginHitTime_finiteLZeroSet_two hr hrρ,
    stochGe_crossOriginHitTime_finiteLZeroSet_two hr (by omega)⟩

end LemmaL2

end

end Papers.arxiv_2305_04378
