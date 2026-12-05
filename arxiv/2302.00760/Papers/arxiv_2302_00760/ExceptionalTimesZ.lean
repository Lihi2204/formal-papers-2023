module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.LazyWalkTwoLIL

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exceptional Times for Permuted Lazy Random Walks on $\mathbb{Z} \cong \mathbb{T}_2$

Formalizes Theorem 1.7 (`thm:lazy-bad`, Section 5.1) of Angel–Richey–Spinka–Yehudayoff
(`arXiv:2302.00760`, lines 261–267 and 703–738) with the repaired sharp constant $2 / \sqrt{3}$:
there exists a deterministic sequence of translations $(\pi_t)$ of $\mathbb{Z} \cong \mathbb{T}_2$
such that in every process coupling $(X_t, Y_t)$ of the lazy random walk and the permuted lazy
random walk, almost surely
$$
\limsup_{t \to \infty} \frac{|X_t| - |Y_t|}{\sqrt{t \log \log t}} = \frac{2}{\sqrt{3}}.
$$

## Main declarations

* `Papers.arxiv_2302_00760.lazyWalkPhi`, `Papers.arxiv_2302_00760.lazyWalkBlockRate`,
  `Papers.arxiv_2302_00760.lazyWalkBlockStart`, `Papers.arxiv_2302_00760.lazyWalkBlockIndex`,
  `Papers.arxiv_2302_00760.lazyTranslationSeq`, `Papers.arxiv_2302_00760.lazyBadPerm`.
* `Papers.arxiv_2302_00760.map_permutedLazyWalkMeasure_add_translation`,
  `Papers.arxiv_2302_00760.exists_processCoupling_lazyBadPerm`,
  `Papers.arxiv_2302_00760.thm_lazy_bad`,
  `Papers.arxiv_2302_00760.exists_translation_lazy_bad`.

## Source correspondence

* `permuted-RW-20.tex` Section 1.3 (lines 258–267) and
  Section 5.1 (lines 703–738), including `\label{thm:lazy-bad}` and `\label{eq:limsup}`.

## Formalization Notes

* In `arXiv:2302.00760`, line 265 writes $\sqrt{3}/2$ instead of
  $2/\sqrt{3}$. The lazy random walk on $\mathbb{Z}$ takes steps $-1, 0, +1$ each with probability
  $1/3$, so its step variance is $\sigma^2 = 2/3$ and its iterated-logarithm scaling constant is
  $\sqrt{2\sigma^2} = \sqrt{4/3} = 2/\sqrt{3}$, matching $\phi(t) = \lfloor (\frac{4}{3} t
  \log \log t)^{1/2} \rfloor$ used in the proof at line 712. `thm_lazy_bad` establishes the
  repaired constant `2 / Real.sqrt 3`. (Disproved literal `\label{eq:limsup}` in `Errata.lean`.)
-/

public section

open scoped ENNReal BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section ExceptionalTimesOnZ

/-- Truncated LIL scaling $\phi(t) = \lfloor \sqrt{\frac{4}{3} t \log \log t} \rfloor$. -/
noncomputable def lazyWalkPhi (t : ℕ) : ℕ := Nat.floor (lazyWalkL t)

theorem lazyWalkPhi_def (t : ℕ) :
    lazyWalkPhi t = Nat.floor (Real.sqrt (4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) := by
  rw [lazyWalkPhi, lazyWalkL_def]

private lemma four_lt_lazyWalkL {t : ℕ} (ht : 16 ≤ t) : 4 < lazyWalkL t := by
  have := one_lt_log_log_of_sixteen_le ht; have : (16 : ℝ) ≤ t := by exact_mod_cast ht
  rw [lazyWalkL_def]
  exact Real.lt_sqrt_of_sq_lt (by rw [show (4 : ℝ) ^ 2 = 16 by norm_num]; nlinarith)

private lemma lazyWalkL_monotoneOn : MonotoneOn lazyWalkL (Set.Ici 16) := fun a ha b _ hab ↦ by
  have ha16 : 16 ≤ a := ha; have hll := one_lt_log_log_of_sixteen_le ha16
  have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  rw [lazyWalkL_def, lazyWalkL_def]
  exact Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hab)
    (by norm_num)) (Real.log_le_log (Real.log_pos ha1) (Real.log_le_log (by positivity :
      (0 : ℝ) < a) (by exact_mod_cast hab : (a : ℝ) ≤ b))) (by linarith) (by positivity))

/-- Block growth rate $f(t) = \lfloor t^{1/4} \rfloor + 1$ partitioning $\mathbb{N}$ into blocks
$[b_j, b_{j+1})$. -/
def lazyWalkBlockRate (t : ℕ) : ℕ := Nat.sqrt (Nat.sqrt t) + 1

private lemma lazyWalkBlockRate_pos (t : ℕ) : 1 ≤ lazyWalkBlockRate t := Nat.le_add_left 1 _

private lemma lazyWalkBlockRate_tendsto : Tendsto lazyWalkBlockRate atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨N ^ 4, fun t ht ↦ by
    have h1 : N * N ≤ Nat.sqrt t := Nat.le_sqrt.mpr <|
      (show N * N * (N * N) = N ^ 4 by ring).symm ▸ ht
    have h2 : N ≤ Nat.sqrt (Nat.sqrt t) := Nat.le_sqrt.mpr h1
    exact h2.trans (Nat.le_add_right _ 1)⟩

private lemma lazyWalkBlockRate_le_self {t : ℕ} (ht : 2 ≤ t) : lazyWalkBlockRate t ≤ t := by
  by_cases ht4 : t < 4
  · have := Nat.sqrt_lt'.mpr (by omega : t < 2 ^ 2); have := Nat.sqrt_le_self (Nat.sqrt t)
    dsimp [lazyWalkBlockRate]; omega
  · have := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ t); have := Nat.sqrt_le t
    have := Nat.sqrt_le_self (Nat.sqrt t)
    have : Nat.sqrt t + 1 ≤ Nat.sqrt t * Nat.sqrt t := by zify; nlinarith
    dsimp [lazyWalkBlockRate]; omega

private lemma lazyWalkBlockRate_pow_four_le {t : ℕ} (ht : 1 ≤ t) :
    (lazyWalkBlockRate t) ^ 4 ≤ 16 * t := by
  let s₁ := Nat.sqrt t; let s₂ := Nat.sqrt s₁
  have hs1 : 1 ≤ s₁ := Nat.le_sqrt.mpr (by omega); have hs2 : 1 ≤ s₂ := Nat.le_sqrt.mpr (by omega)
  have h1 : (s₂ + 1) ^ 4 ≤ (2 * s₂) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  exact h1.trans ((show (2 * s₂) ^ 4 = 16 * ((s₂ * s₂) * (s₂ * s₂)) by ring) ▸
    Nat.mul_le_mul_left 16 ((Nat.mul_le_mul (Nat.sqrt_le s₁) (Nat.sqrt_le s₁)).trans
      (Nat.sqrt_le t)))

private lemma lazyWalkBlockRate_le_mul_lazyWalkL {t : ℕ} (ht : 16 ≤ t) :
    (lazyWalkBlockRate t : ℝ) ≤ (4 / (lazyWalkBlockRate t : ℝ)) * lazyWalkL t := by
  have hf_pos : (0 : ℝ) < lazyWalkBlockRate t := by exact_mod_cast lazyWalkBlockRate_pos t
  have hpow4 : ((lazyWalkBlockRate t : ℝ) ^ 2) ^ 2 ≤ (4 * Real.sqrt (t : ℝ)) ^ 2 := by
    rw [← pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    exact_mod_cast (by simpa [show (4 : ℕ) ^ 2 = 16 by norm_num] using
      lazyWalkBlockRate_pow_four_le (by omega : 1 ≤ t))
  have hsq := le_of_sq_le_sq hpow4 (by positivity); have hll := one_lt_log_log_of_sixteen_le ht
  have hsqrt_le : Real.sqrt (t : ℝ) ≤ lazyWalkL t := by
    rw [lazyWalkL_def]
    exact Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity])
  rw [div_mul_eq_mul_div, le_div_iff₀ hf_pos, ← sq]; nlinarith

private lemma lazyWalkL_add_le_mul {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ b : ℕ in atTop, ∀ u : ℕ,
    b ≤ u → u ≤ b + lazyWalkBlockRate b → lazyWalkL u ≤ (1 + δ) * lazyWalkL b := by
  filter_upwards [eventually_ge_atTop 16, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (16 / δ ^ 4), (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      δ⁻¹] with b hb16 hbδ hblog u hbu hub
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbf : (lazyWalkBlockRate b : ℝ) ≤ δ * (b : ℝ) := by
    have h16 : (16 : ℝ) ≤ (b : ℝ) * δ ^ 4 := (div_le_iff₀ (by positivity)).mp hbδ
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have h1b : (b : ℝ) ≤ (b : ℝ) ^ 3 := by
      have hb_sq : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith [hb1]
      nlinarith [hb1, hb_sq]
    have hf4 : (lazyWalkBlockRate b : ℝ) ^ 4 ≤ 16 * (b : ℝ) := by
      exact_mod_cast lazyWalkBlockRate_pow_four_le (by omega)
    rw [← div_le_iff₀ hbpos]; refine (pow_le_pow_iff_left₀ (by positivity) hδ.le (by omega :
      4 ≠ 0)).mp ?_; rw [div_pow]; exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (by nlinarith [mul_le_mul h16 h1b (by positivity) (by positivity)])
  have hub_r : (u : ℝ) ≤ (b : ℝ) + (lazyWalkBlockRate b : ℝ) := by exact_mod_cast hub
  have hu_le : (u : ℝ) ≤ (1 + δ) * (b : ℝ) := hub_r.trans (by linarith)
  have hu2 : (u : ℝ) ≤ 2 * (b : ℝ) := by
    have := lazyWalkBlockRate_le_self (by omega : 2 ≤ b); exact_mod_cast (hub.trans (by omega))
  have hll_b := one_lt_log_log_of_sixteen_le hb16
  have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_u_le : Real.log (u : ℝ) ≤ Real.log (b : ℝ) + 1 := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) hu2
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hll_u_le : Real.log (Real.log (u : ℝ)) ≤ (1 + δ) * Real.log (Real.log (b : ℝ)) := by
    have h1 := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < u))) hlog_u_le
    rw [show Real.log (b : ℝ) + 1 = Real.log (b : ℝ) * (1 + (Real.log (b : ℝ))⁻¹) by
        rw [mul_add, mul_one, mul_inv_cancel₀ hlog_b_pos.ne'],
      Real.log_mul hlog_b_pos.ne' (by positivity)] at h1
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (Real.log (b : ℝ))⁻¹)
    have := (inv_le_comm₀ hlog_b_pos hδ).mpr hblog; nlinarith
  have hll_u_nn : 0 ≤ Real.log (Real.log (u : ℝ)) := (zero_lt_one.trans hll_b).le.trans
    (Real.log_le_log hlog_b_pos (Real.log_le_log (by positivity) (by exact_mod_cast hbu)))
  have hprod : 4 / 3 * (u : ℝ) * Real.log (Real.log (u : ℝ)) ≤
      (1 + δ) ^ 2 * (4 / 3 * (b : ℝ) * Real.log (Real.log (b : ℝ))) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hu_le (by norm_num)) hll_u_le hll_u_nn
      (by positivity)).trans_eq (by ring)
  rw [lazyWalkL_def, lazyWalkL_def]
  exact (Real.sqrt_le_sqrt hprod).trans_eq <| by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

/-- Starting indices $b_0 = 1$, $b_{j+1} = b_j + f(b_j)$ of the blocks in Section 5.1. -/
def lazyWalkBlockStart : ℕ → ℕ
  | 0 => 1
  | j + 1 => lazyWalkBlockStart j + lazyWalkBlockRate (lazyWalkBlockStart j)

private lemma lazyWalkBlockStart_pos (j : ℕ) : 1 ≤ lazyWalkBlockStart j := by
  induction j <;> simp [lazyWalkBlockStart]; omega

private lemma lazyWalkBlockStart_strictMono : StrictMono lazyWalkBlockStart :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := lazyWalkBlockRate_pos (lazyWalkBlockStart j); simp [lazyWalkBlockStart]; omega

private lemma le_lazyWalkBlockStart (j : ℕ) : j + 1 ≤ lazyWalkBlockStart j :=
  Nat.rec (by simp [lazyWalkBlockStart]) (fun j _ ↦ by
    have := lazyWalkBlockRate_pos (lazyWalkBlockStart j); simp [lazyWalkBlockStart]; omega) j

private lemma three_le_lazyWalkBlockStart_succ (j : ℕ) : 3 ≤ lazyWalkBlockStart (j + 1) :=
  (show lazyWalkBlockStart 1 = 3 by simp [lazyWalkBlockStart, lazyWalkBlockRate]) ▸
    lazyWalkBlockStart_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le j))

private lemma exists_lt_lazyWalkBlockStart (t : ℕ) : ∃ j : ℕ, t < lazyWalkBlockStart (j + 1) :=
  ⟨t, lt_of_lt_of_le (by omega) (le_lazyWalkBlockStart (t + 1))⟩

/-- Index $j$ of the unique block $[b_j, b_{j+1})$ containing $t \ge 1$ (and $0$ for $t = 0$). -/
noncomputable def lazyWalkBlockIndex (t : ℕ) : ℕ := Nat.find (exists_lt_lazyWalkBlockStart t)

private lemma lazyWalkBlockStart_blockIndex_le {t : ℕ} (ht : 1 ≤ t) :
    lazyWalkBlockStart (lazyWalkBlockIndex t) ≤ t := by
  cases h : lazyWalkBlockIndex t with
  | zero => simpa [lazyWalkBlockStart] using ht
  | succ k => exact le_of_not_gt (Nat.find_min (exists_lt_lazyWalkBlockStart t) (m := k)
      (by dsimp [lazyWalkBlockIndex] at h; rw [h]; exact Nat.lt_succ_self k))

private lemma lt_lazyWalkBlockStart_blockIndex_add (t : ℕ) : t < lazyWalkBlockStart
    (lazyWalkBlockIndex t) + lazyWalkBlockRate (lazyWalkBlockStart (lazyWalkBlockIndex t)) :=
  Nat.find_spec (exists_lt_lazyWalkBlockStart t)

private lemma lazyWalkBlockIndex_add (j : ℕ) {i : ℕ}
    (hi : i < lazyWalkBlockRate (lazyWalkBlockStart j)) :
    lazyWalkBlockIndex (lazyWalkBlockStart j + i) = j := by
  refine le_antisymm (Nat.find_min' (exists_lt_lazyWalkBlockStart _)
    (by simp [lazyWalkBlockStart]; omega)) ?_
  by_contra hlt; let m := lazyWalkBlockIndex (lazyWalkBlockStart j + i)
  have hspec : lazyWalkBlockStart j + i < lazyWalkBlockStart (m + 1) :=
    Nat.find_spec (exists_lt_lazyWalkBlockStart _)
  have := lazyWalkBlockStart_strictMono.monotone (show m + 1 ≤ j by omega); omega

private lemma lt_two_mul_blockStart_blockIndex {t : ℕ} (ht : 3 ≤ t) :
    t < 2 * lazyWalkBlockStart (lazyWalkBlockIndex t) := by
  have hb2 : 2 ≤ lazyWalkBlockStart (lazyWalkBlockIndex t) := by
    cases h : lazyWalkBlockIndex t with
    | zero => have := lt_lazyWalkBlockStart_blockIndex_add t; rw [h, show lazyWalkBlockStart 0 = 1
        by rfl, show lazyWalkBlockRate 1 = 2 by simp [lazyWalkBlockRate]] at this; omega
    | succ k => exact le_trans (by norm_num) (three_le_lazyWalkBlockStart_succ k)
  have := lt_lazyWalkBlockStart_blockIndex_add t; have := lazyWalkBlockRate_le_self hb2; omega

private lemma tendsto_blockStart_blockIndex :
    Tendsto (fun t ↦ lazyWalkBlockStart (lazyWalkBlockIndex t)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N + 3, fun t ht ↦ by
    have := lt_two_mul_blockStart_blockIndex (by omega : 3 ≤ t); omega⟩

/-- Deterministic translation sequence $(\ell_t)_{t \in \mathbb{N}}$ sweeping
$[-2\phi(b_j), 2\phi(b_j)]$ linearly across each block $[b_j, b_{j+1})$. -/
noncomputable def lazyTranslationSeq (t : ℕ) : ℤ :=
  if t = 0 then 0
  else let b := lazyWalkBlockStart (lazyWalkBlockIndex t)
    Int.floor ((lazyWalkPhi b : ℝ) * (4 * (((t - b : ℕ) : ℝ) / (lazyWalkBlockRate b : ℝ)) - 2))

private lemma exists_mem_block_lazyTranslationSeq_close (j : ℕ) {z : ℤ}
    (hb8 : 8 ≤ lazyWalkBlockRate (lazyWalkBlockStart j))
    (hz : |(z : ℝ)| ≤ (3 / 2 : ℝ) * (lazyWalkPhi (lazyWalkBlockStart j) : ℝ)) :
    ∃ i < lazyWalkBlockRate (lazyWalkBlockStart j),
      |(lazyTranslationSeq (lazyWalkBlockStart j + i) : ℝ) - (z : ℝ)| ≤
        4 * (lazyWalkPhi (lazyWalkBlockStart j) : ℝ) /
          (lazyWalkBlockRate (lazyWalkBlockStart j) : ℝ) := by
  let b := lazyWalkBlockStart j; let fb := lazyWalkBlockRate b; let φb := lazyWalkPhi b
  let g : ℕ → ℝ := fun i ↦ (φb : ℝ) * (4 * ((i : ℝ) / (fb : ℝ)) - 2)
  have hb_pos := lazyWalkBlockStart_pos j; have hfb8 : 8 ≤ fb := hb8
  have hfb_pos : (0 : ℝ) < fb := by exact_mod_cast (by omega : 0 < fb)
  have hℓ : ∀ i < fb, lazyTranslationSeq (b + i) = Int.floor (g i) := fun i hi ↦ by
    simp only [lazyTranslationSeq, show b + i ≠ 0 by omega, ↓reduceIte]
    dsimp [g, b, fb, φb]; rw [lazyWalkBlockIndex_add j hi, Nat.add_sub_cancel_left]
  let S := (Finset.range fb).filter (fun i ↦ z ≤ lazyTranslationSeq (b + i))
  have hS_ne : S.Nonempty := ⟨fb - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [hℓ (fb - 1) (by omega), Int.le_floor]
    have h1 : (7 / 8 : ℝ) ≤ ((fb - 1 : ℕ) : ℝ) / (fb : ℝ) := by
      have hfb8r : (8 : ℝ) ≤ fb := by exact_mod_cast hfb8
      rw [Nat.cast_sub (by omega : 1 ≤ fb), Nat.cast_one, le_div_iff₀ hfb_pos]; linarith
    have h32 : (3 / 2 : ℝ) * (φb : ℝ) ≤ g (fb - 1) := by
      dsimp [g]; rw [mul_comm (3 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact ((le_abs_self _).trans hz).trans h32⟩⟩
  let i₀ := S.min' hS_ne; have hi₀_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
  have hi₀_lt : i₀ < fb := Finset.mem_range.mp hi₀_mem.1
  have hz_le : z ≤ lazyTranslationSeq (b + i₀) := hi₀_mem.2; refine ⟨i₀, hi₀_lt, ?_⟩
  by_cases hi0 : i₀ = 0
  · have hℓ0 : (lazyTranslationSeq (b + 0) : ℝ) ≤ g 0 := by
      rw [hℓ 0 (by omega)]; exact Int.floor_le _
    have hzr : (z : ℝ) ≤ -2 * (φb : ℝ) := le_trans (by exact_mod_cast (hi0 ▸ hz_le :
      z ≤ lazyTranslationSeq (b + 0))) (hℓ0.trans_eq (by dsimp [g]; ring))
    have hφ0 : (φb : ℝ) = 0 := by linarith [(abs_le.mp hz).1, show (0 : ℝ) ≤ φb by positivity]
    have hzr0 : (z : ℝ) = 0 := by linarith [(abs_le.mp hz).1]
    rw [hi0, show (lazyTranslationSeq (b + 0) : ℝ) = 0 by rw [hℓ 0 (by omega)]; simp [g, hφ0],
      hzr0, sub_zero, abs_zero]; positivity
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0; have hkb : k < fb := by omega
    have hzk : ¬ z ≤ lazyTranslationSeq (b + k) := fun h ↦ Nat.not_lt.mpr
      (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkb, h⟩)) (by omega)
    have hgk : g k < (z : ℝ) := lt_of_lt_of_le (by have h1 := Int.lt_floor_add_one (g k); rwa [← hℓ
      k hkb] at h1) (by exact_mod_cast (by omega : lazyTranslationSeq (b + k) + 1 ≤ z))
    have hℓ_hi : (lazyTranslationSeq (b + (k + 1)) : ℝ) ≤ g (k + 1) := by
      rw [hℓ (k + 1) (by omega)]; exact Int.floor_le _
    have hdiff : g (k + 1) - g k = 4 * (φb : ℝ) / (fb : ℝ) := by
      dsimp [g]; push_cast; field_simp [hfb_pos.ne']; ring
    have hz_hi : z ≤ lazyTranslationSeq (b + (k + 1)) := by rwa [← Nat.succ_eq_add_one, ← hk]
    rw [hk, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hz_hi :
      (z : ℝ) ≤ (lazyTranslationSeq (b + (k + 1)) : ℝ)))]; linarith

/-- Translation permutation schedule $\pi_t(z) = z + (\ell_{t-1} - \ell_t)$ (identity at $t = 0$)
on `RegularTreeVertex 2`. -/
noncomputable def lazyBadPerm (t : ℕ) : Equiv.Perm (RegularTreeVertex 2) :=
  if t = 0 then Equiv.refl _
  else treeTwoTranslate (lazyTranslationSeq (t - 1) - lazyTranslationSeq t)

theorem isTreeTwoTranslation_lazyBadPerm (t : ℕ) : IsTreeTwoTranslation (lazyBadPerm t) := by
  rw [lazyBadPerm]; split_ifs
  exacts [treeTwoTranslate_zero ▸ isTreeTwoTranslation_treeTwoTranslate 0,
    isTreeTwoTranslation_treeTwoTranslate _]

private lemma permutePMF_eq_map {V : Type*} (π : Equiv.Perm V) (p : PMF V) :
    permutePMF π p = p.map π := by
  ext w; rw [permutePMF_apply, PMF.map_apply, tsum_eq_single (π.symm w) fun u hu ↦ by
    simp [show w ≠ π u from fun h ↦ hu (π.symm_apply_eq.mpr h).symm]]; simp

/-- Translating the permuted lazy walk by $+\ell_t$ recovers the standard lazy random walk law on
$\mathbb{T}_2 \cong \mathbb{Z}$. -/
theorem map_permutedLazyWalkMeasure_add_translation :
    (permutedLazyWalkMeasure (regularTreeGraph 2) lazyBadPerm (regularTreeRoot 2)).map
        (fun y t ↦ treeTwoTranslate (lazyTranslationSeq t) (y t)) =
      lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2) := by
  rw [permutedLazyWalkMeasure_def, lazyWalkMeasure_def]
  refine map_inhomogWalkMeasure_timewise (fun t v ↦ treeTwoTranslate (lazyTranslationSeq t) v)
    (by simp [lazyTranslationSeq]; rfl) fun t v ↦ ?_
  have hcomp : treeTwoTranslate (lazyTranslationSeq (t + 1)) ∘
      (lazyBadPerm (t + 1) : RegularTreeVertex 2 → RegularTreeVertex 2) =
      treeTwoTranslate (lazyTranslationSeq t) := by
    ext w; change treeTwoTranslate (lazyTranslationSeq (t + 1)) (lazyBadPerm (t + 1) w) = _
    simp only [lazyBadPerm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, treeTwoTranslate_add,
      sub_add_cancel]
  rw [permutePMF_eq_map, PMF.map_comp, hcomp, ← permutePMF_eq_map]
  exact permutePMF_lazyStep_treeTwoTranslate (lazyTranslationSeq t) v

private structure CouplingSample.{u} : Type u where
  toProd : (ℕ → RegularTreeVertex 2) × (ℕ → RegularTreeVertex 2)
  pad : PUnit.{u + 1}

private instance instMeasurableSpaceCouplingSample.{u} : MeasurableSpace CouplingSample.{u} :=
  MeasurableSpace.comap CouplingSample.toProd inferInstance

/-- Existence of a process coupling between the standard and permuted lazy walks on
$\mathbb{T}_2$. -/
theorem exists_processCoupling_lazyBadPerm.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℕ → RegularTreeVertex 2),
      IsProcessCoupling P (lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2))
        (permutedLazyWalkMeasure (regularTreeGraph 2) lazyBadPerm (regularTreeRoot 2)) X Y := by
  let Ω₀ := (ℕ → RegularTreeVertex 2) × (ℕ → RegularTreeVertex 2)
  let μ := inhomogWalkMeasure (fun _ ↦ lazyStep (regularTreeGraph 2)) (regularTreeRoot 2)
  let ν := inhomogWalkMeasure (fun t v ↦ permutePMF (lazyBadPerm (t + 1))
    (lazyStep (regularTreeGraph 2) v)) (regularTreeRoot 2)
  let embed : Ω₀ → CouplingSample.{u} := fun p ↦ ⟨p, PUnit.unit⟩
  have hdown : Measurable (CouplingSample.toProd : CouplingSample.{u} → Ω₀) := comap_measurable _
  have hup : Measurable embed := measurable_iff_comap_le.mpr
    fun _ ⟨_, ⟨u, hu, htu⟩, hst⟩ ↦ by rw [← hst, ← htu]; exact hu
  refine ⟨CouplingSample.{u}, inferInstance, (μ.prod ν).map embed, (·.toProd.1), (·.toProd.2),
    (isProcessCoupling_iff _ _ _ _ _).mpr ⟨⟨by rw [Measure.map_apply hup .univ,
      Set.preimage_univ, measure_univ]⟩, measurable_fst.comp hdown, measurable_snd.comp hdown,
    by rw [show (fun ω : CouplingSample.{u} ↦ ω.toProd.1) = Prod.fst ∘ CouplingSample.toProd
          from rfl, Measure.map_map (measurable_fst.comp hdown) hup,
        show (Prod.fst ∘ CouplingSample.toProd) ∘ embed = Prod.fst from rfl,
        Measure.map_fst_prod, measure_univ, one_smul, lazyWalkMeasure_def],
    by rw [show (fun ω : CouplingSample.{u} ↦ ω.toProd.2) = Prod.snd ∘ CouplingSample.toProd
          from rfl, Measure.map_map (measurable_snd.comp hdown) hup,
        show (Prod.snd ∘ CouplingSample.toProd) ∘ embed = Prod.snd from rfl,
        Measure.map_snd_prod, measure_univ, one_smul, permutedLazyWalkMeasure_def]⟩⟩

private lemma dist_regularTreeTwo_triangle (a b c : RegularTreeVertex 2) :
    (regularTreeGraph 2).dist a c ≤
      (regularTreeGraph 2).dist a b + (regularTreeGraph 2).dist b c := by
  simp only [dist_regularTreeTwo_eq]
  rw [show regularTreeTwoIsoIntLine a - regularTreeTwoIsoIntLine c =
    (regularTreeTwoIsoIntLine a - regularTreeTwoIsoIntLine b) +
    (regularTreeTwoIsoIntLine b - regularTreeTwoIsoIntLine c) by ring]
  exact Int.natAbs_add_le _ _

private lemma dist_le_sub_of_step_le_one (x : ℕ → RegularTreeVertex 2)
    (hstep : ∀ t : ℕ, (regularTreeGraph 2).dist (x t) (x (t + 1)) ≤ 1) (u v : ℕ) :
    (regularTreeGraph 2).dist (x u) (x v) ≤ max u v - min u v := by
  have hind (a : ℕ) : ∀ k : ℕ, (regularTreeGraph 2).dist (x a) (x (a + k)) ≤ k :=
    Nat.rec (by rw [Nat.zero_eq, add_zero, (regularTreeGraph 2).dist_self]) fun k ih ↦
      (dist_regularTreeTwo_triangle _ (x (a + k)) _).trans
        (Nat.add_le_add ih (by simpa [Nat.add_assoc] using hstep (a + k)))
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv, min_eq_left huv]; simpa [Nat.add_sub_of_le huv] using hind u (v - u)
  · rw [(regularTreeGraph 2).dist_comm, max_eq_left hvu, min_eq_right hvu]
    simpa [Nat.add_sub_of_le hvu] using hind v (u - v)

private lemma cast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp [Int.cast_abs]

/-- Theorem 1.7 / `thm:lazy-bad` (`arXiv:2302.00760`, repaired constant $2 / \sqrt{3}$): for every
process coupling $(X_t, Y_t)$ of the lazy walk and the permuted lazy walk using `lazyBadPerm`,
almost surely $\limsup_{t \to \infty} (|X_t| - |Y_t|) / \sqrt{t \log \log t} = 2 / \sqrt{3}$. -/
theorem thm_lazy_bad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ → RegularTreeVertex 2}
    (hC : IsProcessCoupling P (lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2))
      (permutedLazyWalkMeasure (regularTreeGraph 2) lazyBadPerm (regularTreeRoot 2)) X Y) :
    ∀ᵐ ω ∂P,
      let R : ℕ → ℝ := fun t ↦
        (((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t) : ℝ) -
          ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y ω t) : ℝ)) /
          Real.sqrt ((t : ℝ) * Real.log (Real.log (t : ℝ)))
      atTop.IsBoundedUnder (· ≤ ·) R ∧ atTop.IsCoboundedUnder (· ≤ ·) R ∧
        Filter.limsup R atTop = 2 / Real.sqrt 3 := by
  obtain ⟨_, hX, hY, hmapX, hmapY⟩ := (isProcessCoupling_iff P _ _ X Y).mp hC
  let Φ_Y : (ℕ → RegularTreeVertex 2) → (ℕ → RegularTreeVertex 2) :=
    fun y t ↦ treeTwoTranslate (lazyTranslationSeq t) (y t)
  have hΦ_meas : Measurable Φ_Y :=
    Measurable.of_eval fun t ↦ (Measurable.of_discrete).comp (measurable_pi_apply t)
  let Y' : Ω → ℕ → RegularTreeVertex 2 := Φ_Y ∘ Y; have hY' : Measurable Y' := hΦ_meas.comp hY
  have hmapY' : P.map Y' = lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2) := by
    rw [show Y' = Φ_Y ∘ Y from rfl, ← Measure.map_map hΦ_meas hY, hmapY]
    exact map_permutedLazyWalkMeasure_add_translation
  have hXup : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᶠ t in atTop, ((regularTreeGraph 2).dist (regularTreeRoot 2)
      (X ω t) : ℝ) ≤ (1 + 1 / (n + 1 : ℝ)) * lazyWalkL t := ae_all_iff.mpr fun _ ↦
    (ae_map_iff hX.aemeasurable (measurableSet_eventually_dist_le _)).mp
      (hmapX ▸ ae_eventually_dist_lazyWalk_two_le (by positivity))
  have hXlow : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ᶠ t in atTop, (1 - 1 / (n + 1 : ℝ)) * lazyWalkL t ≤
      ((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t) : ℝ) := ae_all_iff.mpr fun _ ↦
    (ae_map_iff hX.aemeasurable (measurableSet_frequently_dist_ge _)).mp
      (hmapX ▸ ae_frequently_dist_lazyWalk_two_ge (by positivity))
  filter_upwards [(ae_map_iff hX.aemeasurable measurableSet_forall_dist_succ_le_one).mp
      (hmapX ▸ ae_forall_dist_succ_le_one_lazyWalk_two),
    (ae_map_iff hY'.aemeasurable measurableSet_forall_dist_succ_le_one).mp
      (hmapY' ▸ ae_forall_dist_succ_le_one_lazyWalk_two), hXup,
    (ae_map_iff hY'.aemeasurable (measurableSet_eventually_dist_le _)).mp
      (hmapY' ▸ ae_eventually_dist_lazyWalk_two_le (ε := 1 / 8) (by norm_num)), hXlow]
    with ω hXs hYs hXu hYu hXl; intro R
  have hL_eq : ∀ t : ℕ, lazyWalkL t =
      (2 / Real.sqrt 3) * Real.sqrt ((t : ℝ) * Real.log (Real.log (t : ℝ))) := fun t ↦ by
    rw [lazyWalkL_def, show 4 / 3 * (t : ℝ) * Real.log (Real.log (t : ℝ)) = (2 / Real.sqrt 3) ^ 2 *
        ((t : ℝ) * Real.log (Real.log (t : ℝ))) by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hden_pos : ∀ {t : ℕ}, 16 ≤ t → 0 < Real.sqrt ((t : ℝ) * Real.log (Real.log (t : ℝ))) :=
    fun {t} ht ↦ Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (by omega : 0 < t))
      (zero_lt_one.trans (one_lt_log_log_of_sixteen_le ht)))
  have hupper : ∀ n : ℕ, ∀ᶠ t in atTop, R t ≤ (1 + 1 / (n + 1 : ℝ)) * (2 / Real.sqrt 3) :=
    fun n ↦ (eventually_ge_atTop 16).and (hXu n) |>.mono fun t ⟨ht16, hxt⟩ ↦
      (div_le_iff₀ (hden_pos ht16)).mpr <| (sub_le_self _ (Nat.cast_nonneg _)).trans
        ((hxt.trans_eq (congrArg _ (hL_eq t))).trans_eq (mul_assoc _ _ _).symm)
  have hbdd := Filter.isBoundedUnder_of_eventually_le (hupper 0)
  have hlower : ∀ n : ℕ, ∃ᶠ t in atTop, (1 - 1 / (n + 1 : ℝ)) * (2 / Real.sqrt 3) ≤ R t := by
    intro n; let ε' : ℝ := 1 / (n + 1 : ℝ); let η : ℝ := min ε' (1 / 2) / 6; let n' := Nat.ceil η⁻¹
    have hη_pos : 0 < η := by dsimp [η, ε']; positivity
    have hη_le : η ≤ 1 / 12 := by dsimp [η]; linarith [min_le_right ε' (1 / 2)]
    have hη_6 : 6 * η ≤ ε' := by dsimp [η]; linarith [min_le_left ε' (1 / 2)]
    have hη_n' : 1 / (n' + 1 : ℝ) ≤ η := by
      rw [one_div, inv_le_comm₀ (by positivity) hη_pos]; exact (Nat.le_ceil _).trans (by linarith)
    have hbl_ev := tendsto_blockStart_blockIndex.eventually ((eventually_ge_atTop 16).and
      (hYu.and ((lazyWalkL_add_le_mul hη_pos).and
      (lazyWalkBlockRate_tendsto.eventually (eventually_ge_atTop (Nat.ceil (12 / η) + 8))))))
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨t, -, hxt, ht_ge, hb16, hyb, hLadd, hfb_ge⟩ := (Filter.frequently_atTop.mp
      ((hXl n').and_eventually ((eventually_ge_atTop (max 3 (2 * N))).and hbl_ev))) N
    let j := lazyWalkBlockIndex t; let b := lazyWalkBlockStart j
    have htb : b ≤ t := lazyWalkBlockStart_blockIndex_le (by omega : 1 ≤ t)
    have htb_lt : t < b + lazyWalkBlockRate b := lt_lazyWalkBlockStart_blockIndex_add t
    have ht_2b : t < 2 * b := lt_two_mul_blockStart_blockIndex (le_trans (le_max_left _ _) ht_ge)
    have ht2N : 2 * N ≤ t := le_trans (le_max_right _ _) ht_ge
    change 16 ≤ b at hb16; change Nat.ceil (12 / η) + 8 ≤ lazyWalkBlockRate b at hfb_ge
    change ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y' ω b) : ℝ) ≤
      (1 + 1 / 8 : ℝ) * lazyWalkL b at hyb
    change ∀ u, b ≤ u → u ≤ b + lazyWalkBlockRate b →
      lazyWalkL u ≤ (1 + η) * lazyWalkL b at hLadd
    have hfb8 : 8 ≤ lazyWalkBlockRate b := le_trans (by omega) hfb_ge
    have hfb_eta : 12 / (lazyWalkBlockRate b : ℝ) ≤ η := by
      have hfb_pos : (0 : ℝ) < lazyWalkBlockRate b := by exact_mod_cast (by omega : 0 < _)
      have h2 : 12 / η ≤ (lazyWalkBlockRate b : ℝ) := (Nat.le_ceil (12 / η)).trans
        (by exact_mod_cast (by omega : Nat.ceil (12 / η) ≤ lazyWalkBlockRate b))
      rw [div_le_iff₀ hη_pos] at h2; exact (div_le_iff₀ hfb_pos).mpr (by linarith)
    let z : ℤ := regularTreeTwoIsoIntLine (Y' ω b)
    have hz_bound : |(z : ℝ)| ≤ (3 / 2 : ℝ) * (lazyWalkPhi b : ℝ) := by
      have h4L := four_lt_lazyWalkL hb16; have hfl := Nat.lt_floor_add_one (lazyWalkL b)
      rw [← lazyWalkPhi] at hfl; rw [dist_regularTreeTwo_root, cast_natAbs_eq_abs] at hyb; linarith
    obtain ⟨i₀, hi₀_lt, hi₀_close⟩ := exists_mem_block_lazyTranslationSeq_close j hfb8 hz_bound
    change i₀ < lazyWalkBlockRate b at hi₀_lt
    change |(lazyTranslationSeq (b + i₀) : ℝ) - (z : ℝ)| ≤
      4 * (lazyWalkPhi b : ℝ) / (lazyWalkBlockRate b : ℝ) at hi₀_close
    let t' := b + i₀; refine ⟨t', by omega, ?_⟩
    have hX_diff : ((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t) : ℝ) ≤
        ((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t') : ℝ) +
          (lazyWalkBlockRate b : ℝ) := by exact_mod_cast
      (dist_regularTreeTwo_triangle _ (X ω t') _).trans (Nat.add_le_add_left
        ((dist_le_sub_of_step_le_one (X ω) hXs t' t).trans (by omega)) _)
    have hY_t' : ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y ω t') : ℝ) ≤
        (lazyWalkBlockRate b : ℝ) + 4 * (lazyWalkPhi b : ℝ) / (lazyWalkBlockRate b : ℝ) := by
      have hcoord : regularTreeTwoIsoIntLine (Y ω t') =
          regularTreeTwoIsoIntLine (Y' ω t') - lazyTranslationSeq t' := by
        rw [show Y' ω t' = treeTwoTranslate (lazyTranslationSeq t') (Y ω t') from rfl,
          regularTreeTwoIsoIntLine_treeTwoTranslate]; ring
      have hY'_diff : |((regularTreeTwoIsoIntLine (Y' ω t') : ℝ) - (z : ℝ))| ≤
          (lazyWalkBlockRate b : ℝ) := by
        rw [← show ((regularTreeGraph 2).dist (Y' ω b) (Y' ω t') : ℝ) =
          |((regularTreeTwoIsoIntLine (Y' ω t') : ℝ) - (z : ℝ))| by
            rw [dist_regularTreeTwo_eq, abs_sub_comm, cast_natAbs_eq_abs]; push_cast; rfl]
        exact_mod_cast (dist_le_sub_of_step_le_one (Y' ω) hYs b t').trans (by omega)
      rw [dist_regularTreeTwo_root, cast_natAbs_eq_abs, hcoord]; push_cast
      have htri := abs_sub_le (regularTreeTwoIsoIntLine (Y' ω t') : ℝ) (z : ℝ)
        (lazyTranslationSeq t' : ℝ)
      rw [abs_sub_comm (z : ℝ) (lazyTranslationSeq t' : ℝ)] at htri
      exact htri.trans (add_le_add hY'_diff hi₀_close)
    have hfb_bound := lazyWalkBlockRate_le_mul_lazyWalkL hb16
    have hphi_bound : 4 * (lazyWalkPhi b : ℝ) / (lazyWalkBlockRate b : ℝ) ≤
        (4 / (lazyWalkBlockRate b : ℝ)) * lazyWalkL b := (mul_div_right_comm 4 _ _).trans_le <|
      mul_le_mul_of_nonneg_left (by rw [lazyWalkPhi, lazyWalkL_def]
                                    exact Nat.floor_le (Real.sqrt_nonneg _)) (by positivity)
    have hLb_le_Lt := lazyWalkL_monotoneOn hb16 (le_trans hb16 htb) htb
    have hLt'_le := hLadd t' (Nat.le_add_right b i₀) (by omega)
    have hLb_nn : 0 ≤ lazyWalkL b := by rw [lazyWalkL_def]; exact Real.sqrt_nonneg _
    have h12 := mul_le_mul_of_nonneg_right hfb_eta hLb_nn
    have hsum12 : 3 * ((4 / (lazyWalkBlockRate b : ℝ)) * lazyWalkL b) =
        (12 / (lazyWalkBlockRate b : ℝ)) * lazyWalkL b := by ring
    have hX_lb := (mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1 - 1 / (n' + 1 : ℝ))
      hLb_nn).trans ((mul_le_mul_of_nonneg_left hLb_le_Lt (by linarith)).trans hxt)
    have hdiff_ge : (1 - 2 * η) * lazyWalkL b ≤
        ((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t') : ℝ) -
          ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y ω t') : ℝ) := by linarith
    have hε'1 : 0 ≤ 1 - ε' := by
      dsimp [ε']; rw [sub_nonneg]; exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hmul_cmp : (1 - ε') * lazyWalkL t' ≤ (1 - 2 * η) * lazyWalkL b := by
      have : 0 ≤ ε' * η := mul_nonneg (by dsimp [ε']; positivity) hη_pos.le
      exact (mul_le_mul_of_nonneg_left hLt'_le hε'1).trans <| by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hLb_nn
    dsimp [R]; rw [le_div_iff₀ (hden_pos (le_trans hb16 (Nat.le_add_right b i₀)))]
    exact (by rw [mul_assoc, ← hL_eq t'] :
      (1 - ε') * (2 / Real.sqrt 3) * Real.sqrt ((t' : ℝ) * Real.log (Real.log (t' : ℝ))) =
        (1 - ε') * lazyWalkL t').trans_le (hmul_cmp.trans hdiff_ge)
  have hcobdd := Filter.IsCoboundedUnder.of_frequently_ge (hlower 1)
  refine ⟨hbdd, hcobdd, le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using ((tendsto_const_nhds (x :=
      (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (2 / Real.sqrt 3)) <|
      Eventually.of_forall fun n ↦ Filter.limsup_le_of_le hcobdd (hupper n))
    (le_of_tendsto_of_tendsto (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (2 / Real.sqrt 3)) tendsto_const_nhds <|
      Eventually.of_forall fun n ↦ Filter.le_limsup_of_frequently_le (hlower n) hbdd)⟩

/-- Existence form of Theorem 1.7 / `thm:lazy-bad` (`arXiv:2302.00760`, repaired constant
$2 / \sqrt{3}$). -/
theorem exists_translation_lazy_bad.{u} :
    ∃ π : ℕ → Equiv.Perm (RegularTreeVertex 2),
      (∀ t : ℕ, IsTreeTwoTranslation (π t)) ∧
      (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (X Y : Ω → ℕ → RegularTreeVertex 2),
        IsProcessCoupling P (lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2))
          (permutedLazyWalkMeasure (regularTreeGraph 2) π (regularTreeRoot 2)) X Y) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
          {X Y : Ω → ℕ → RegularTreeVertex 2},
        IsProcessCoupling P (lazyWalkMeasure (regularTreeGraph 2) (regularTreeRoot 2))
          (permutedLazyWalkMeasure (regularTreeGraph 2) π (regularTreeRoot 2)) X Y →
        ∀ᵐ ω ∂P,
          let R : ℕ → ℝ := fun t ↦
            (((regularTreeGraph 2).dist (regularTreeRoot 2) (X ω t) : ℝ) -
              ((regularTreeGraph 2).dist (regularTreeRoot 2) (Y ω t) : ℝ)) /
              Real.sqrt ((t : ℝ) * Real.log (Real.log (t : ℝ)))
          atTop.IsBoundedUnder (· ≤ ·) R ∧ atTop.IsCoboundedUnder (· ≤ ·) R ∧
            Filter.limsup R atTop = 2 / Real.sqrt 3) :=
  ⟨lazyBadPerm, isTreeTwoTranslation_lazyBadPerm, exists_processCoupling_lazyBadPerm.{u},
    fun hC ↦ thm_lazy_bad hC⟩

end ExceptionalTimesOnZ

end Papers.arxiv_2302_00760
