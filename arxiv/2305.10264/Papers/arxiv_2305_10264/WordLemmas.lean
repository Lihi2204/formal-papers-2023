module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoria Rudykh, Nikita Shulga, "Difference
   of irrationality measure functions", arXiv:2305.10264, https://arxiv.org/abs/2305.10264, DOI:
   https://doi.org/10.1007/s00605-023-01914-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityMeasure
public import Mathlib.Data.Nat.Nth

/-!
# Difference Constants, Denominator-Union Word, and Finiteness of Short `B`-Blocks

This module formalizes the asymptotic irrationality-measure difference constant $C_{\alpha,\beta}$,
the golden and silver constants $C_1, C_2, K$, the infinite denominator-union word $W$ on the
alphabet $\{B^j_i, Q^j, T_i\}$, the consecutive $B$-block decomposition, and the finiteness of
$BB$ and $B^{n-1}_{s-1} Q^n B^{n+1}_s$ ($a_{n+1} = 1$) subwords from Sections 1 and 2 of Viktoria
Rudykh and Nikita Shulga, *Difference of irrationality measure functions* (`arXiv:2305.10264`).

## Main declarations

- `Papers.«arxiv-2305.10264».irrationalityDiffConst`,
  `Papers.«arxiv-2305.10264».irrationalityGoldenConst`,
  `Papers.«arxiv-2305.10264».irrationalitySilverConst`,
  `Papers.«arxiv-2305.10264».irrationalitySilverRatio`: asymptotic difference constant
  $C_{\alpha,\beta} \in [0, \infty]$ and optimal threshold constants $C_1 = \sqrt{\varphi} - 1$,
  $C_2 = \sqrt{\sqrt{2} + 1} - 1$, and $K = C_2 + 1 = \sqrt{\sqrt{2} + 1}$.
- `Papers.«arxiv-2305.10264».DenomLetter`, `Papers.«arxiv-2305.10264».denomUnionSet`,
  `Papers.«arxiv-2305.10264».denomUnionSeq`, `Papers.«arxiv-2305.10264».denomWord`:
  combinatorics-on-words encoding $W$ of $D_\alpha \cup D_\beta$ together with
  letter-membership characterizations and consecutive $B$-block index decomposition.
- `Papers.«arxiv-2305.10264».finite_subword_both_both`,
  `Papers.«arxiv-2305.10264».finite_subword_both_left_both_one`,
  `Papers.«arxiv-2305.10264».finite_subword_both_right_both_one`: finiteness of $BB$,
  $B^{n-1}_{s-1} Q^n B^{n+1}_s$ with $a_{n+1} = 1$, and $B^{n-1}_{s-1} T_s B^n_{s+1}$ with
  $b_{s+1} = 1$ when $\alpha \pm \beta \notin \mathbb{Z}$.

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- Section 1 (`C_{\alpha,\beta}`, `C_1`, `C_2`) and `\label{eq1}`:
  `irrationalityDiffConst`, `irrationalityGoldenConst`, `irrationalitySilverConst`,
  `irrationalitySilverRatio`, `infinite_nat_irrationalityMeasureFun_diff_iff_forall_exists_real`,
  `exists_eventually_lt_of_irrationalityDiffConst_lt`,
  `irrationalityDiffConst_le_of_eventually_le`.
- Section 2 word construction (`W` on `{B^j_i, Q^j, T_i}`):
  `DenomLetter`, `denomUnionSet`, `denomUnionSeq`, `denomWord`, `denomWord_swap`,
  `left_mem_range_denomWord_iff`, `right_mem_range_denomWord_iff`,
  `both_mem_range_denomWord_of_one_le`, `denomWord_block_between_both`.
- `\label{lemma1}`: `finite_convDen_eq_and_succ_eq`, `finite_subword_both_both`.
- `\label{lemma2}`: `finite_subword_both_left_both_one`, `finite_subword_both_right_both_one`.

## Formalization notes

None in this module (see `README.md` for Lemma 7 and Remarks 12–13).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2305_10264

open Real Dynamics PaperLib.Dynamics

/-! ### 1. Asymptotic difference constant `C_{α,β}` and named constants -/

/-- The asymptotic irrationality-measure difference constant `C_{α,β} ∈ ℝ≥0∞` of `α, β : ℝ`,
defined as the supremum of `ENNReal.ofReal C` over all `C : ℝ` such that
`C * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|` holds for infinitely many natural numbers
`1 ≤ t`. -/
noncomputable def irrationalityDiffConst (α β : ℝ) : ℝ≥0∞ :=
  ⨆ (C : ℝ)
    (_ : {t : ℕ | 1 ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite),
    ENNReal.ofReal C

/-- Definitional formula for `irrationalityDiffConst`. -/
theorem irrationalityDiffConst_def (α β : ℝ) :
    irrationalityDiffConst α β =
      ⨆ (C : ℝ)
        (_ : {t : ℕ | 1 ≤ t ∧
          C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
            |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite),
        ENNReal.ofReal C := by rfl

/-- Because `irrationalityMeasureFun` is constant on `[n, n + 1)` for `1 ≤ n`, infinitely many
natural thresholds `1 ≤ t` satisfy the relative difference bound with constant `C` if and only if
arbitrarily large real thresholds `t ≥ T` satisfy it. -/
theorem infinite_nat_irrationalityMeasureFun_diff_iff_forall_exists_real (α β C : ℝ) :
    {t : ℕ | 1 ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite ↔
      ∀ T : ℝ, 1 ≤ T → ∃ t : ℝ, T ≤ t ∧
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
          |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| := by
  refine ⟨fun hinf T hT ↦ ?_, fun hall ↦ Set.infinite_iff_exists_gt.mpr fun N ↦ ?_⟩
  · obtain ⟨n, ⟨_, hbound⟩, hn⟩ := hinf.exists_gt ⌈T⌉₊
    exact ⟨n, (Nat.le_ceil T).trans (mod_cast hn.le), hbound⟩
  · have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := mod_cast Nat.le_add_left 1 N
    obtain ⟨t, ht, hbound⟩ := hall (N + 1 : ℕ) hN1
    have ht1 : 1 ≤ t := hN1.trans ht
    have hfl : N + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht
    rw [irrationalityMeasureFun_eq_natFloor α ht1,
      irrationalityMeasureFun_eq_natFloor β ht1] at hbound
    exact ⟨⌊t⌋₊, ⟨by omega, hbound⟩, by omega⟩

/-- Symmetry `C_{α,β} = C_{β,α}` of `irrationalityDiffConst`. -/
theorem irrationalityDiffConst_comm (α β : ℝ) :
    irrationalityDiffConst α β = irrationalityDiffConst β α := by
  simp only [irrationalityDiffConst_def, min_comm (α.irrationalityMeasureFun _),
    abs_sub_comm (α.irrationalityMeasureFun _)]

/-- Lower bound `ENNReal.ofReal C ≤ irrationalityDiffConst α β` from infinitely many natural
witnesses `1 ≤ t`. -/
theorem le_irrationalityDiffConst_of_infinite {α β C : ℝ}
    (h : {t : ℕ | 1 ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite) :
    ENNReal.ofReal C ≤ irrationalityDiffConst α β :=
  le_iSup₂_of_le C h le_rfl

/-- Lower bound `ENNReal.ofReal C ≤ irrationalityDiffConst α β` from arbitrarily large real
witnesses `t ≥ T`. -/
theorem le_irrationalityDiffConst_of_forall_exists_ge {α β C : ℝ}
    (h : ∀ T : ℝ, 1 ≤ T → ∃ t : ℝ, T ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|) :
    ENNReal.ofReal C ≤ irrationalityDiffConst α β :=
  le_irrationalityDiffConst_of_infinite
    ((infinite_nat_irrationalityMeasureFun_diff_iff_forall_exists_real α β C).mpr h)

/-- Any threshold `C : ℝ` with `ENNReal.ofReal C < irrationalityDiffConst α β` is attained at
infinitely many natural arguments `1 ≤ t`. -/
theorem infinite_of_lt_irrationalityDiffConst {α β C : ℝ}
    (h : ENNReal.ofReal C < irrationalityDiffConst α β) :
    {t : ℕ | 1 ≤ t ∧
      C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Infinite := by
  rw [irrationalityDiffConst_def, lt_iSup_iff] at h
  obtain ⟨C', hC'⟩ := h
  rw [lt_iSup_iff] at hC'
  obtain ⟨hinf, hlt⟩ := hC'
  have hCC' : C < C' := by
    by_contra! hle
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
  refine hinf.mono ?_
  rintro t ⟨ht1, hbound⟩
  have hmin : 0 ≤ min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) :=
    le_min (irrationalityMeasureFun_nonneg α t) (irrationalityMeasureFun_nonneg β t)
  exact ⟨ht1, (mul_le_mul_of_nonneg_right hCC'.le hmin).trans hbound⟩

/-- If `|ψ_α(t) - ψ_β(t)| < C * min (ψ_α(t)) (ψ_β(t))` holds for all `t ≥ T₀` with `1 ≤ T₀`, then
`irrationalityDiffConst α β ≤ ENNReal.ofReal C`. -/
theorem irrationalityDiffConst_le_of_eventually_lt {α β C : ℝ}
    (h : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    irrationalityDiffConst α β ≤ ENNReal.ofReal C := by
  obtain ⟨T₀, hT₀, hall⟩ := h
  refine iSup₂_le fun C' hinf ↦ ?_
  by_contra! hlt
  have hCC' : C ≤ C' := by
    by_contra! hgt
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
  obtain ⟨n, ⟨_, hbound⟩, hn⟩ := hinf.exists_gt ⌈T₀⌉₊
  have hnT₀ : T₀ ≤ (n : ℝ) := (Nat.le_ceil T₀).trans (mod_cast hn.le)
  have hstrict := hall n hnT₀
  have hmin : 0 ≤ min (α.irrationalityMeasureFun n) (β.irrationalityMeasureFun n) :=
    le_min (irrationalityMeasureFun_nonneg α n) (irrationalityMeasureFun_nonneg β n)
  exact (hstrict.trans_le (mul_le_mul_of_nonneg_right hCC' hmin)).not_ge hbound

/-- For irrational `α`, if `|ψ_α(t) - ψ_β(t)| ≤ C * min (ψ_α(t)) (ψ_β(t))` holds for all `t ≥ T₀`
with `1 ≤ T₀`, then `irrationalityDiffConst α β ≤ ENNReal.ofReal C`. -/
theorem irrationalityDiffConst_le_of_eventually_le {α β C : ℝ} (hα : Irrational α)
    (h : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| ≤
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t)) :
    irrationalityDiffConst α β ≤ ENNReal.ofReal C := by
  obtain ⟨T₀, _, hall⟩ := h
  refine iSup₂_le fun C' hinf ↦ ?_
  by_contra! hlt
  have hCC' : C < C' := by
    by_contra! hge
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hge)
  obtain ⟨n, ⟨hn1, hbound⟩, hn⟩ := hinf.exists_gt ⌈T₀⌉₊
  have hnT₀ : T₀ ≤ (n : ℝ) := (Nat.le_ceil T₀).trans (mod_cast hn.le)
  have hle := hall n hnT₀
  have hα_pos : 0 < α.irrationalityMeasureFun n := hα.irrationalityMeasureFun_pos (mod_cast hn1)
  have hβ_pos : 0 < β.irrationalityMeasureFun n := by
    refine (irrationalityMeasureFun_nonneg β n).lt_of_ne' fun h0 ↦ ?_
    rw [h0, min_eq_right hα_pos.le, mul_zero, sub_zero, abs_of_pos hα_pos] at hle
    linarith
  have hmin_pos : 0 < min (α.irrationalityMeasureFun n) (β.irrationalityMeasureFun n) :=
    lt_min hα_pos hβ_pos
  exact (hle.trans_lt (mul_lt_mul_of_pos_right hCC' hmin_pos)).not_ge hbound

/-- If `irrationalityDiffConst α β < ENNReal.ofReal C`, there exists a threshold `1 ≤ T₀` such
that `|ψ_α(t) - ψ_β(t)| < C * min (ψ_α(t)) (ψ_β(t))` holds for every `t ≥ T₀`. -/
theorem exists_eventually_lt_of_irrationalityDiffConst_lt {α β C : ℝ}
    (h : irrationalityDiffConst α β < ENNReal.ofReal C) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| <
        C * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) := by
  have hne_top : irrationalityDiffConst α β ≠ ⊤ := ne_top_of_lt h
  let r := (irrationalityDiffConst α β).toReal
  have hr_eq : ENNReal.ofReal r = irrationalityDiffConst α β := ENNReal.ofReal_toReal hne_top
  have hrC : r < C := by
    by_contra! hge
    exact h.not_ge (hr_eq ▸ ENNReal.ofReal_le_ofReal hge)
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  let C₁ := (r + C) / 2
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  have hC₁_lt : C₁ < C := by dsimp only [C₁]; linarith
  have hof_lt : irrationalityDiffConst α β < ENNReal.ofReal C₁ := by
    rw [← hr_eq, ENNReal.ofReal_lt_ofReal_iff hC₁_pos]; dsimp only [C₁]; linarith
  have hfin : {t : ℕ | 1 ≤ t ∧
      C₁ * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t|}.Finite := by
    by_contra hinf
    exact hof_lt.not_ge (le_irrationalityDiffConst_of_infinite hinf)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := mod_cast Nat.le_add_left 1 N
  refine ⟨(N + 1 : ℕ), hN1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := hN1.trans ht
  have hfl : N + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hnotMem : ⌊t⌋₊ ∉ {n : ℕ | 1 ≤ n ∧
      C₁ * min (α.irrationalityMeasureFun n) (β.irrationalityMeasureFun n) ≤
        |α.irrationalityMeasureFun n - β.irrationalityMeasureFun n|} :=
    fun hm ↦ (hN hm).not_gt (by omega)
  have hlt₁ : |α.irrationalityMeasureFun ⌊t⌋₊ - β.irrationalityMeasureFun ⌊t⌋₊| <
      C₁ * min (α.irrationalityMeasureFun ⌊t⌋₊) (β.irrationalityMeasureFun ⌊t⌋₊) := by
    by_contra! hge
    exact hnotMem ⟨by omega, hge⟩
  have hmin_pos : 0 < min (α.irrationalityMeasureFun ⌊t⌋₊) (β.irrationalityMeasureFun ⌊t⌋₊) := by
    have hprod : 0 < C₁ * min (α.irrationalityMeasureFun ⌊t⌋₊) (β.irrationalityMeasureFun ⌊t⌋₊) :=
      (abs_nonneg _).trans_lt hlt₁
    exact pos_of_mul_pos_right hprod hC₁_pos.le
  rw [irrationalityMeasureFun_eq_natFloor α ht1, irrationalityMeasureFun_eq_natFloor β ht1]
  exact hlt₁.trans (mul_lt_mul_of_pos_right hC₁_lt hmin_pos)

/-- For irrational `α`, if `α + β` or `α - β` is an integer, then `irrationalityDiffConst α β = 0`.
-/
theorem irrationalityDiffConst_eq_zero_of_add_or_sub_intCast {α β : ℝ} (hα : Irrational α)
    (h : ∃ z : ℤ, α + β = z ∨ α - β = z) :
    irrationalityDiffConst α β = 0 := by
  have heq := irrationalityMeasureFun_eq_of_add_or_sub_intCast h
  refine le_antisymm ?_ bot_le
  simpa using irrationalityDiffConst_le_of_eventually_le hα (C := 0)
    ⟨1, le_rfl, fun t _ ↦ by simp [heq]⟩

/-- Moshchevitin's optimal golden-ratio difference constant `C_1 = √φ - 1`. -/
noncomputable def irrationalityGoldenConst : ℝ := √goldenRatio - 1

/-- Definitional formula for `irrationalityGoldenConst`. -/
theorem irrationalityGoldenConst_def : irrationalityGoldenConst = √goldenRatio - 1 := by rfl

/-- The optimal silver-ratio difference constant `C_2 = √(√2 + 1) - 1`. -/
noncomputable def irrationalitySilverConst : ℝ := √(√2 + 1) - 1

/-- Definitional formula for `irrationalitySilverConst`. -/
theorem irrationalitySilverConst_def : irrationalitySilverConst = √(√2 + 1) - 1 := by rfl

/-- The shifted silver-ratio constant `K = C_2 + 1 = √(√2 + 1)`. -/
noncomputable def irrationalitySilverRatio : ℝ := √(√2 + 1)

/-- Definitional formula for `irrationalitySilverRatio`. -/
theorem irrationalitySilverRatio_def : irrationalitySilverRatio = √(√2 + 1) := by rfl

/-- Strict positivity `0 < C_1` of `irrationalityGoldenConst`. -/
theorem irrationalityGoldenConst_pos : 0 < irrationalityGoldenConst := by
  rw [irrationalityGoldenConst_def, sub_pos, ← sqrt_one]
  exact sqrt_lt_sqrt zero_le_one one_lt_goldenRatio

/-- Strict inequality `C_1 < C_2` between the golden and silver difference constants. -/
theorem irrationalityGoldenConst_lt_irrationalitySilverConst :
    irrationalityGoldenConst < irrationalitySilverConst := by
  have h1 : (1 : ℝ) < √2 := sqrt_one ▸ sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [irrationalityGoldenConst_def, irrationalitySilverConst_def, sub_lt_sub_iff_right]
  exact sqrt_lt_sqrt goldenRatio_pos.le (goldenRatio_lt_two.trans (by linarith))

/-- Strict positivity `0 < C_2` of `irrationalitySilverConst`. -/
theorem irrationalitySilverConst_pos : 0 < irrationalitySilverConst :=
  irrationalityGoldenConst_pos.trans irrationalityGoldenConst_lt_irrationalitySilverConst

/-- Additive relation `K = C_2 + 1`. -/
theorem irrationalitySilverRatio_eq_add_one :
    irrationalitySilverRatio = irrationalitySilverConst + 1 := by
  rw [irrationalitySilverRatio_def, irrationalitySilverConst_def]; ring

/-- Strict positivity `0 < K` of `irrationalitySilverRatio`. -/
theorem irrationalitySilverRatio_pos : 0 < irrationalitySilverRatio := by
  rw [irrationalitySilverRatio_eq_add_one]; linarith [irrationalitySilverConst_pos]

/-- Exact square identity `K^2 = √2 + 1`. -/
@[simp, grind =] theorem irrationalitySilverRatio_sq :
    irrationalitySilverRatio ^ 2 = √2 + 1 := by
  rw [irrationalitySilverRatio_def]
  exact sq_sqrt (by positivity)

/-- Rational upper bound `K < 777 / 500` (`1.55377... < 1.554`). -/
theorem irrationalitySilverRatio_lt : irrationalitySilverRatio < 777 / 500 := by
  have hsqrt2 : √2 < (353729 / 250000 : ℝ) := by
    rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ 353729 / 250000)]
    exact sqrt_lt_sqrt zero_le_two (by norm_num)
  rw [irrationalitySilverRatio_def, ← sqrt_sq (by positivity : (0 : ℝ) ≤ 777 / 500)]
  refine sqrt_lt_sqrt (by positivity) ?_
  linarith

/-- Rational square comparison `(777 / 500)^2 < 29 / 12` together with `K^2 < 29 / 12`. -/
theorem irrationalitySilverRatio_sq_lt_twenty_nine_twelfths :
    (777 / 500 : ℝ) ^ 2 < 29 / 12 ∧ irrationalitySilverRatio ^ 2 < 29 / 12 := by
  have h1 : (777 / 500 : ℝ) ^ 2 < 29 / 12 := by norm_num
  refine ⟨h1, (pow_lt_pow_left₀ irrationalitySilverRatio_lt
    irrationalitySilverRatio_pos.le (by norm_num)).trans h1⟩

/-! ### 2. Combinatorics-on-words encoding `W` of `D_α ∪ D_β` -/

/-- Alphabet `{B^j_i, Q^j, T_i}` for the combined convergent-denominator word `W` of `(α, β)`:
- `DenomLetter.both j i` represents `B^j_i` (`q_j(α) = t_i(β)` in `D_α ∩ D_β`);
- `DenomLetter.left j` represents `Q^j` (`q_j(α) ∈ D_α \ D_β`);
- `DenomLetter.right i` represents `T_i` (`t_i(β) ∈ D_β \ D_α`). -/
inductive DenomLetter : Type
  | both (j i : ℕ)
  | left (j : ℕ)
  | right (i : ℕ)
  deriving DecidableEq, Repr

namespace DenomLetter

/-- Predicate selecting letters of the form `DenomLetter.both j i` (`B^j_i`). -/
def IsBoth : DenomLetter → Prop
  | .both _ _ => True
  | _ => False

/-- Predicate selecting letters of the form `DenomLetter.left j` (`Q^j`). -/
def IsLeft : DenomLetter → Prop
  | .left _ => True
  | _ => False

/-- Predicate selecting letters of the form `DenomLetter.right i` (`T_i`). -/
def IsRight : DenomLetter → Prop
  | .right _ => True
  | _ => False

@[simp, grind .] theorem isBoth_both (j i : ℕ) : (both j i).IsBoth := by trivial
@[simp, grind .] theorem not_isBoth_left (j : ℕ) : ¬ (left j).IsBoth := by exact not_false
@[simp, grind .] theorem not_isBoth_right (i : ℕ) : ¬ (right i).IsBoth := by exact not_false

@[simp, grind .] theorem isLeft_left (j : ℕ) : (left j).IsLeft := by trivial
@[simp, grind .] theorem not_isLeft_both (j i : ℕ) : ¬ (both j i).IsLeft := by exact not_false
@[simp, grind .] theorem not_isLeft_right (i : ℕ) : ¬ (right i).IsLeft := by exact not_false

@[simp, grind .] theorem isRight_right (i : ℕ) : (right i).IsRight := by trivial
@[simp, grind .] theorem not_isRight_both (j i : ℕ) : ¬ (both j i).IsRight := by exact not_false
@[simp, grind .] theorem not_isRight_left (j : ℕ) : ¬ (left j).IsRight := by exact not_false

/-- Decidability of `DenomLetter.IsBoth`. -/
instance instDecidableIsBoth : DecidablePred IsBoth
  | .both j i => isTrue (isBoth_both j i)
  | .left j => isFalse (not_isBoth_left j)
  | .right i => isFalse (not_isBoth_right i)

/-- Decidability of `DenomLetter.IsLeft`. -/
instance instDecidableIsLeft : DecidablePred IsLeft
  | .both j i => isFalse (not_isLeft_both j i)
  | .left j => isTrue (isLeft_left j)
  | .right i => isFalse (not_isLeft_right i)

/-- Decidability of `DenomLetter.IsRight`. -/
instance instDecidableIsRight : DecidablePred IsRight
  | .both j i => isFalse (not_isRight_both j i)
  | .left j => isFalse (not_isRight_left j)
  | .right i => isTrue (isRight_right i)

@[grind =] theorem isBoth_iff {w : DenomLetter} : w.IsBoth ↔ ∃ j i : ℕ, w = both j i := by
  cases w <;> simp

@[grind =] theorem isLeft_iff {w : DenomLetter} : w.IsLeft ↔ ∃ j : ℕ, w = left j := by
  cases w <;> simp

@[grind =] theorem isRight_iff {w : DenomLetter} : w.IsRight ↔ ∃ i : ℕ, w = right i := by
  cases w <;> simp

/-- Involutive alphabet symmetry swapping `α`-indices and `β`-indices (`B^j_i ↦ B^i_j`,
`Q^j ↦ T_j`, `T_i ↦ Q^i`). -/
def swap : DenomLetter → DenomLetter
  | .both j i => .both i j
  | .left j => .right j
  | .right i => .left i

@[simp, grind =] theorem swap_both (j i : ℕ) : (both j i).swap = both i j := by rfl
@[simp, grind =] theorem swap_left (j : ℕ) : (left j).swap = right j := by rfl
@[simp, grind =] theorem swap_right (i : ℕ) : (right i).swap = left i := by rfl

@[simp, grind =] theorem swap_swap (w : DenomLetter) : w.swap.swap = w := by
  cases w <;> rfl

@[simp, grind =] theorem isBoth_swap (w : DenomLetter) : w.swap.IsBoth ↔ w.IsBoth := by
  cases w <;> simp

@[simp, grind =] theorem isLeft_swap (w : DenomLetter) : w.swap.IsLeft ↔ w.IsRight := by
  cases w <;> simp

@[simp, grind =] theorem isRight_swap (w : DenomLetter) : w.swap.IsRight ↔ w.IsLeft := by
  cases w <;> simp

end DenomLetter

/-- The union `D_α ∪ D_β` of the convergent-denominator sets of `α` and `β`. -/
noncomputable def denomUnionSet (α β : ℝ) : Set ℕ :=
  Set.range (convDen α) ∪ Set.range (convDen β)

/-- Definitional formula for `denomUnionSet`. -/
theorem denomUnionSet_def (α β : ℝ) :
    denomUnionSet α β = Set.range (convDen α) ∪ Set.range (convDen β) := by rfl

@[simp, grind =] theorem mem_denomUnionSet_iff {α β : ℝ} {u : ℕ} :
    u ∈ denomUnionSet α β ↔ u ∈ Set.range (convDen α) ∨ u ∈ Set.range (convDen β) := by rfl

/-- Symmetry `D_α ∪ D_β = D_β ∪ D_α`. -/
theorem denomUnionSet_comm (α β : ℝ) : denomUnionSet α β = denomUnionSet β α :=
  Set.union_comm _ _

/-- `1 = q_0(α)` always belongs to `denomUnionSet α β`. -/
theorem one_mem_denomUnionSet (α β : ℝ) : 1 ∈ denomUnionSet α β :=
  Or.inl ⟨0, convDen_zero α⟩

/-- Strict monotonicity of `convDen α` on `Set.Ici 1` for irrational `α`. -/
theorem strictMonoOn_convDen_Ici_one {α : ℝ} (hα : Irrational α) :
    StrictMonoOn (convDen α) (Set.Ici 1) := by
  have hsm : StrictMono (fun k : ℕ ↦ convDen α (k + 1)) :=
    strictMono_nat_of_lt_succ fun k ↦ convDen_lt_succ_of_one_le hα (Nat.le_add_left 1 k)
  intro j₁ hj₁ j₂ hj₂ hlt
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hj₂
  exact hsm (by omega)

/-- For irrational `α`, the range of `convDen α` is infinite. -/
theorem infinite_range_convDen {α : ℝ} (hα : Irrational α) :
    (Set.range (convDen α)).Infinite := by
  have hsm : StrictMono (fun k : ℕ ↦ convDen α (k + 1)) :=
    strictMono_nat_of_lt_succ fun k ↦ convDen_lt_succ_of_one_le hα (Nat.le_add_left 1 k)
  exact (Set.infinite_range_of_injective hsm.injective).mono
    (Set.range_comp_subset_range (· + 1) (convDen α))

/-- If `α` is irrational, `denomUnionSet α β` is infinite. -/
theorem infinite_denomUnionSet_left {α : ℝ} (hα : Irrational α) (β : ℝ) :
    (denomUnionSet α β).Infinite :=
  (infinite_range_convDen hα).mono Set.subset_union_left

/-- If `β` is irrational, `denomUnionSet α β` is infinite. -/
theorem infinite_denomUnionSet_right (α : ℝ) {β : ℝ} (hβ : Irrational β) :
    (denomUnionSet α β).Infinite :=
  (infinite_range_convDen hβ).mono Set.subset_union_right

/-- If `α` or `β` is irrational, `denomUnionSet α β` is infinite. -/
theorem infinite_denomUnionSet {α β : ℝ} (h : Irrational α ∨ Irrational β) :
    (denomUnionSet α β).Infinite :=
  h.elim (fun hα ↦ infinite_denomUnionSet_left hα β) (fun hβ ↦ infinite_denomUnionSet_right α hβ)

/-- Increasing enumeration `k ↦ Nat.nth (· ∈ denomUnionSet α β) k` of `D_α ∪ D_β`. -/
noncomputable def denomUnionSeq (α β : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ denomUnionSet α β) k

/-- Definitional formula for `denomUnionSeq`. -/
theorem denomUnionSeq_def (α β : ℝ) (k : ℕ) :
    denomUnionSeq α β k = Nat.nth (· ∈ denomUnionSet α β) k := by rfl

/-- Symmetry of `denomUnionSeq` in `(α, β)`. -/
theorem denomUnionSeq_comm (α β : ℝ) (k : ℕ) :
    denomUnionSeq α β k = denomUnionSeq β α k := by
  rw [denomUnionSeq_def, denomUnionSeq_def, denomUnionSet_comm]

/-- When `α` or `β` is irrational, `denomUnionSeq α β` is strictly increasing. -/
theorem denomUnionSeq_strictMono {α β : ℝ} (h : Irrational α ∨ Irrational β) :
    StrictMono (denomUnionSeq α β) :=
  Nat.nth_strictMono (infinite_denomUnionSet h)

/-- When `α` or `β` is irrational, every value `denomUnionSeq α β k` belongs to `denomUnionSet α β`.
-/
theorem denomUnionSeq_mem {α β : ℝ} (h : Irrational α ∨ Irrational β) (k : ℕ) :
    denomUnionSeq α β k ∈ denomUnionSet α β :=
  Nat.nth_mem_of_infinite (infinite_denomUnionSet h) k

/-- When `α` or `β` is irrational, the range of `denomUnionSeq α β` equals `denomUnionSet α β`. -/
theorem range_denomUnionSeq {α β : ℝ} (h : Irrational α ∨ Irrational β) :
    Set.range (denomUnionSeq α β) = denomUnionSet α β :=
  Nat.range_nth_of_infinite (infinite_denomUnionSet h)

/-- For irrational `α` and `β`, the initial element of `D_α ∪ D_β` is `denomUnionSeq α β 0 = 1`. -/
@[simp, grind =] theorem denomUnionSeq_zero {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) :
    denomUnionSeq α β 0 = 1 := by
  rw [denomUnionSeq_def, Nat.nth_zero]
  refine le_antisymm (Nat.sInf_le (one_mem_denomUnionSet α β))
    (le_csInf ⟨1, one_mem_denomUnionSet α β⟩ ?_)
  rintro u (⟨j, rfl⟩ | ⟨i, rfl⟩)
  · exact one_le_convDen hα j
  · exact one_le_convDen hβ i

/-- For irrational `α` and `β`, `2 ≤ denomUnionSeq α β (k + 1)` for every `k : ℕ`. -/
theorem two_le_denomUnionSeq_succ {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) (k : ℕ) :
    2 ≤ denomUnionSeq α β (k + 1) := by
  have hlt : denomUnionSeq α β 0 < denomUnionSeq α β (k + 1) :=
    denomUnionSeq_strictMono (Or.inl hα) (Nat.zero_lt_succ k)
  rw [denomUnionSeq_zero hα hβ] at hlt
  omega

/-- For irrational `α` and `1 ≤ u`, `u ∈ Set.range (convDen α)` holds if and only if
`convDen α (lastConvDenIdx α u) = u`. -/
theorem mem_range_convDen_iff_lastConvDenIdx {α : ℝ} (hα : Irrational α) {u : ℕ} (hu : 1 ≤ u) :
    u ∈ Set.range (convDen α) ↔ convDen α (lastConvDenIdx α u) = u := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨lastConvDenIdx α u, h⟩⟩
  have huR : (1 : ℝ) ≤ (u : ℝ) := mod_cast hu
  have hle : convDen α (lastConvDenIdx α u) ≤ u :=
    mod_cast convDen_lastConvDenIdx_le hα huR
  have hj_le : j ≤ lastConvDenIdx α u :=
    le_lastConvDenIdx_of_convDen_le hα (mod_cast hj.le)
  have hmon : Monotone (convDen α) := monotone_nat_of_le_succ (convDen_le_succ hα)
  exact le_antisymm hle (hj.symm.trans_le (hmon hj_le))

/-- If `convDen α j = u` with `2 ≤ u` for irrational `α`, then `1 ≤ j` and
`j = lastConvDenIdx α u`. -/
theorem eq_lastConvDenIdx_of_convDen_eq {α : ℝ} (hα : Irrational α) {j u : ℕ} (hu : 2 ≤ u)
    (hj : convDen α j = u) : 1 ≤ j ∧ j = lastConvDenIdx α u := by
  have hj1 : 1 ≤ j := by
    by_contra! h0
    interval_cases j
    rw [convDen_zero] at hj
    omega
  refine ⟨hj1, (lastConvDenIdx_eq_of_mem_Ico hα (mod_cast hj.le) ?_).symm⟩
  exact_mod_cast hj ▸ convDen_lt_succ_of_one_le hα hj1

/-- Uniqueness of positive-index convergent denominators: for irrational `α` and `2 ≤ u`, if
`u ∈ Set.range (convDen α)`, there is a unique index `j : ℕ` (which satisfies `1 ≤ j`) with
`convDen α j = u`. -/
theorem existsUnique_convDen_eq_of_two_le {α : ℝ} (hα : Irrational α) {u : ℕ} (hu : 2 ≤ u)
    (hmem : u ∈ Set.range (convDen α)) :
    ∃! j : ℕ, 1 ≤ j ∧ convDen α j = u := by
  have heq := (mem_range_convDen_iff_lastConvDenIdx hα (by omega)).mp hmem
  have hj1 := (eq_lastConvDenIdx_of_convDen_eq hα hu heq).1
  exact ⟨lastConvDenIdx α u, ⟨hj1, heq⟩,
    fun j ⟨_, hj⟩ ↦ (eq_lastConvDenIdx_of_convDen_eq hα hu hj).2⟩

/-- Infinite word `W` on `{B^j_i, Q^j, T_i}` encoding the sorted union `D_α ∪ D_β`:
- `denomWord α β 0 = DenomLetter.both 0 0` (`B^0_0`, corresponding to `1 = q_0 = t_0`);
- for `k + 1`, letting `u := denomUnionSeq α β (k + 1)`, `denomWord α β (k + 1)` is `B^j_i` if `u`
  lies in both `D_α` and `D_β` (with unique indices `j = lastConvDenIdx α u` and
  `i = lastConvDenIdx β u`), `Q^j` if only in `D_α`, and `T_i` if only in `D_β` (with fallback
  `B^0_0` when unreachable). -/
noncomputable def denomWord (α β : ℝ) : ℕ → DenomLetter
  | 0 => .both 0 0
  | k + 1 =>
    let u := denomUnionSeq α β (k + 1)
    let j := lastConvDenIdx α u
    let i := lastConvDenIdx β u
    if convDen α j = u then
      if convDen β i = u then .both j i else .left j
    else
      if convDen β i = u then .right i else .both 0 0

/-- Initial letter `denomWord α β 0 = DenomLetter.both 0 0` (`B^0_0`). -/
@[simp, grind =] theorem denomWord_zero (α β : ℝ) :
    denomWord α β 0 = .both 0 0 := by rfl

/-- Definitional step formula for `denomWord α β (k + 1)`. -/
theorem denomWord_succ_def (α β : ℝ) (k : ℕ) :
    denomWord α β (k + 1) =
      let u := denomUnionSeq α β (k + 1)
      let j := lastConvDenIdx α u
      let i := lastConvDenIdx β u
      if convDen α j = u then
        if convDen β i = u then .both j i else .left j
      else
        if convDen β i = u then .right i else .both 0 0 := by rfl

/-- Exact swap symmetry `(denomWord α β k).swap = denomWord β α k` for all `α, β : ℝ` and `k : ℕ`.
-/
@[simp, grind =] theorem denomWord_swap (α β : ℝ) (k : ℕ) :
    (denomWord α β k).swap = denomWord β α k := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [denomWord_succ_def, denomWord_succ_def, denomUnionSeq_comm α β (m + 1)]
    dsimp only
    split_ifs <;> rfl

/-- Characterization of `denomWord α β k = DenomLetter.both j i` for `1 ≤ k` and irrational `α, β`.
-/
theorem both_mem_range_denomWord_of_one_le {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k j i : ℕ} (hk : 1 ≤ k) :
    denomWord α β k = .both j i ↔
      convDen α j = denomUnionSeq α β k ∧ convDen β i = denomUnionSeq α β k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set u := denomUnionSeq α β (m + 1)
  have hu2 : 2 ≤ u := two_le_denomUnionSeq_succ hα hβ m
  have hu_mem : u ∈ denomUnionSet α β := denomUnionSeq_mem (Or.inl hα) (m + 1)
  rw [denomWord_succ_def]
  dsimp only
  change (if convDen α (lastConvDenIdx α u) = u then
      if convDen β (lastConvDenIdx β u) = u then DenomLetter.both (lastConvDenIdx α u)
        (lastConvDenIdx β u)
      else .left (lastConvDenIdx α u)
    else if convDen β (lastConvDenIdx β u) = u then .right (lastConvDenIdx β u)
    else .both 0 0) = .both j i ↔ convDen α j = u ∧ convDen β i = u
  refine ⟨fun h ↦ ?_, fun ⟨hj, hi⟩ ↦ ?_⟩
  · split_ifs at h with h1 h2 h3
    · injection h with hj' hi'
      exact ⟨hj' ▸ h1, hi' ▸ h2⟩
    · exfalso
      rcases hu_mem with hmemα | hmemβ
      · exact h1 ((mem_range_convDen_iff_lastConvDenIdx hα (by omega)).mp hmemα)
      · exact h3 ((mem_range_convDen_iff_lastConvDenIdx hβ (by omega)).mp hmemβ)
  · have hj_eq := (eq_lastConvDenIdx_of_convDen_eq hα hu2 hj).2
    have hi_eq := (eq_lastConvDenIdx_of_convDen_eq hβ hu2 hi).2
    subst hj_eq hi_eq
    simp [hj, hi]

/-- Characterization of `denomWord α β k = DenomLetter.left r` for irrational `α, β`. -/
theorem denomWord_eq_left_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {k r : ℕ} :
    denomWord α β k = .left r ↔
      1 ≤ k ∧ convDen α r = denomUnionSeq α β k ∧ denomUnionSeq α β k ∉ Set.range (convDen β) := by
  cases k with
  | zero => simp
  | succ m =>
    set u := denomUnionSeq α β (m + 1)
    have hu2 : 2 ≤ u := two_le_denomUnionSeq_succ hα hβ m
    rw [denomWord_succ_def]
    dsimp only
    change (if convDen α (lastConvDenIdx α u) = u then
        if convDen β (lastConvDenIdx β u) = u then DenomLetter.both (lastConvDenIdx α u)
          (lastConvDenIdx β u)
        else .left (lastConvDenIdx α u)
      else if convDen β (lastConvDenIdx β u) = u then .right (lastConvDenIdx β u)
      else .both 0 0) = .left r ↔ 1 ≤ m + 1 ∧ convDen α r = u ∧ u ∉ Set.range (convDen β)
    refine ⟨fun h ↦ ?_, fun ⟨_, hr, hnotβ⟩ ↦ ?_⟩
    · split_ifs at h with h1 h2 h3
      injection h with hr'
      exact ⟨by omega, hr' ▸ h1,
        fun hm ↦ h2 ((mem_range_convDen_iff_lastConvDenIdx hβ (by omega)).mp hm)⟩
    · have hr_eq := (eq_lastConvDenIdx_of_convDen_eq hα hu2 hr).2
      have hnot_eq : convDen β (lastConvDenIdx β u) ≠ u :=
        fun heq ↦ hnotβ ⟨lastConvDenIdx β u, heq⟩
      subst hr_eq
      simp [hr, hnot_eq]

/-- Characterization of `denomWord α β k = DenomLetter.right s` for irrational `α, β`. -/
theorem denomWord_eq_right_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {k s : ℕ} :
    denomWord α β k = .right s ↔
      1 ≤ k ∧ convDen β s = denomUnionSeq α β k ∧ denomUnionSeq α β k ∉ Set.range (convDen α) := by
  rw [show (denomWord α β k = .right s) ↔ (denomWord β α k = .left s) from
    ⟨fun h ↦ by rw [← denomWord_swap, h]; rfl,
      fun h ↦ by
        have := congrArg DenomLetter.swap h
        rwa [denomWord_swap, DenomLetter.swap_left] at this⟩,
    denomWord_eq_left_iff hβ hα, denomUnionSeq_comm β α k]

/-- For irrational `α` and `β`, `DenomLetter.left r` (`Q^r`) occurs in `denomWord α β` if and only
if `convDen α r ∉ Set.range (convDen β)`. -/
theorem left_mem_range_denomWord_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {r : ℕ} :
    DenomLetter.left r ∈ Set.range (denomWord α β) ↔ convDen α r ∉ Set.range (convDen β) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨_, hr, hnot⟩ := (denomWord_eq_left_iff hα hβ).mp hk
    rwa [hr]
  · have hmem : convDen α r ∈ denomUnionSet α β := Or.inl ⟨r, rfl⟩
    rw [← range_denomUnionSeq (Or.inl hα)] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hk1 : 1 ≤ k := by
      by_contra! h0; interval_cases k
      rw [denomUnionSeq_zero hα hβ] at hk
      exact hnot ⟨0, by rw [convDen_zero, ← hk]⟩
    exact ⟨k, (denomWord_eq_left_iff hα hβ).mpr ⟨hk1, hk.symm, hk ▸ hnot⟩⟩

/-- When `DenomLetter.left r` occurs in `denomWord α β` for irrational `α, β`, one has `1 ≤ r`,
`2 ≤ convDen α r`, and `convDen α (r - 1) < convDen α r`. -/
theorem one_le_and_convDen_pred_lt_of_left_mem_denomWord {α β : ℝ} (hα : Irrational α)
    (hβ : Irrational β) {r : ℕ} (hr : DenomLetter.left r ∈ Set.range (denomWord α β)) :
    1 ≤ r ∧ 2 ≤ convDen α r ∧ convDen α (r - 1) < convDen α r := by
  have hnot := (left_mem_range_denomWord_iff hα hβ).mp hr
  have hr1 : 1 ≤ r := by by_contra! h0; interval_cases r; exact hnot ⟨0, by simp⟩
  have hqr2 : 2 ≤ convDen α r := by
    have := one_le_convDen hα r
    by_contra! hlt; exact hnot ⟨0, by rw [convDen_zero]; omega⟩
  refine ⟨hr1, hqr2, ?_⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · simp only [Nat.sub_self, convDen_zero]; omega
  · have hlt := convDen_lt_succ_of_one_le hα (by omega : 1 ≤ r - 1)
    rwa [show r - 1 + 1 = r by omega] at hlt

/-- For irrational `α` and `β`, `DenomLetter.right s` (`T_s`) occurs in `denomWord α β` if and only
if `convDen β s ∉ Set.range (convDen α)`. -/
theorem right_mem_range_denomWord_iff {α β : ℝ} (hα : Irrational α) (hβ : Irrational β) {s : ℕ} :
    DenomLetter.right s ∈ Set.range (denomWord α β) ↔ convDen β s ∉ Set.range (convDen α) := by
  rw [← left_mem_range_denomWord_iff hβ hα]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← denomWord_swap, hk]; rfl⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by
      have := congrArg DenomLetter.swap hk
      rwa [denomWord_swap, DenomLetter.swap_left] at this⟩⟩

/-- When `DenomLetter.right s` occurs in `denomWord α β` for irrational `α, β`, one has `1 ≤ s`,
`2 ≤ convDen β s`, and `convDen β (s - 1) < convDen β s`. -/
theorem one_le_and_convDen_pred_lt_of_right_mem_denomWord {α β : ℝ} (hα : Irrational α)
    (hβ : Irrational β) {s : ℕ} (hs : DenomLetter.right s ∈ Set.range (denomWord α β)) :
    1 ≤ s ∧ 2 ≤ convDen β s ∧ convDen β (s - 1) < convDen β s :=
  one_le_and_convDen_pred_lt_of_left_mem_denomWord hβ hα
    ((left_mem_range_denomWord_iff hβ hα).mpr ((right_mem_range_denomWord_iff hα hβ).mp hs))

private lemma denomWord_left_between_both {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k₁ k₂ n₀ s₀ n₁ s₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂)
    (hb₁ : denomWord α β k₁ = .both n₀ s₀) (hb₂ : denomWord α β k₂ = .both n₁ s₁)
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth) :
    1 ≤ n₀ ∧ n₀ < n₁ ∧
      ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card = n₁ - n₀ - 1 ∧
      ∀ j, n₀ < j → j < n₁ → ∃ p ∈ Finset.Ioo k₁ k₂, denomWord α β p = .left j := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
  have hk₂1 : 1 ≤ k₂ := by omega
  obtain ⟨hn₀_eq, _⟩ :=
    (both_mem_range_denomWord_of_one_le hα hβ (Nat.le_add_left 1 m₁)).mp hb₁
  obtain ⟨hn₁_eq, _⟩ := (both_mem_range_denomWord_of_one_le hα hβ hk₂1).mp hb₂
  have hu₁2 : 2 ≤ denomUnionSeq α β (m₁ + 1) := two_le_denomUnionSeq_succ hα hβ m₁
  have hn₀1 : 1 ≤ n₀ := (eq_lastConvDenIdx_of_convDen_eq hα hu₁2 hn₀_eq).1
  have hsmU := denomUnionSeq_strictMono (β := β) (Or.inl hα)
  have hu_lt : denomUnionSeq α β (m₁ + 1) < denomUnionSeq α β k₂ := hsmU hk
  have hmonα := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hn₀_lt : n₀ < n₁ := by
    by_contra! hle; have := hmonα hle; omega
  have hL_ex : ∀ j, n₀ < j → j < n₁ → ∃ p ∈ Finset.Ioo (m₁ + 1) k₂, denomWord α β p = .left j := by
    intro j hjn₀ hjn₁
    have hq_lo : denomUnionSeq α β (m₁ + 1) < convDen α j :=
      hn₀_eq ▸ strictMonoOn_convDen_Ici_one hα hn₀1 (show 1 ≤ j by omega) hjn₀
    have hq_hi : convDen α j < denomUnionSeq α β k₂ :=
      hn₁_eq ▸ strictMonoOn_convDen_Ici_one hα (show 1 ≤ j by omega) (show 1 ≤ n₁ by omega) hjn₁
    have hmem : convDen α j ∈ Set.range (denomUnionSeq α β) := by
      rw [range_denomUnionSeq (Or.inl hα)]; exact Or.inl ⟨j, rfl⟩
    obtain ⟨p, hp_eq⟩ := hmem
    have hp_lo : m₁ + 1 < p := hsmU.lt_iff_lt.mp (hp_eq.symm ▸ hq_lo)
    have hp_hi : p < k₂ := hsmU.lt_iff_lt.mp (hp_eq.symm ▸ hq_hi)
    have hnb := hmid p hp_lo hp_hi
    refine ⟨p, Finset.mem_Ioo.mpr ⟨hp_lo, hp_hi⟩, ?_⟩
    rcases hpw : denomWord α β p with ⟨_, _⟩ | r | i
    · exact False.elim (hnb (by simp [hpw]))
    · obtain ⟨_, hr_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hpw
      have hr1 : 1 ≤ r :=
        (eq_lastConvDenIdx_of_convDen_eq hα (by omega) (hr_eq.trans hp_eq)).1
      have hrj : r = j :=
        (strictMonoOn_convDen_Ici_one hα).injOn hr1 (show 1 ≤ j by omega) (hr_eq.trans hp_eq)
      exact congrArg DenomLetter.left hrj
    · obtain ⟨_, _, hnotα⟩ := (denomWord_eq_right_iff hα hβ).mp hpw
      exact False.elim (hnotα ⟨j, hp_eq.symm⟩)
  refine ⟨hn₀1, hn₀_lt, ?_, hL_ex⟩
  rw [← Nat.card_Ioo n₀ n₁]
  refine Finset.card_bij (fun p _ ↦ lastConvDenIdx α (denomUnionSeq α β p)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp_mem, r, hpw⟩ := (Finset.mem_filter.mp hp).imp_right DenomLetter.isLeft_iff.mp
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioo.mp hp_mem
    obtain ⟨_, hr_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hpw
    have hu2 : 2 ≤ denomUnionSeq α β p := by have := hsmU hp_lo; omega
    rw [← (eq_lastConvDenIdx_of_convDen_eq hα hu2 hr_eq).2, Finset.mem_Ioo]
    refine ⟨by by_contra! hle; have := hmonα hle; have := hsmU hp_lo; omega,
      by by_contra! hge; have := hmonα hge; have := hsmU hp_hi; omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, r₁, hpw₁⟩ := (Finset.mem_filter.mp hp₁).imp_right DenomLetter.isLeft_iff.mp
    obtain ⟨_, r₂, hpw₂⟩ := (Finset.mem_filter.mp hp₂).imp_right DenomLetter.isLeft_iff.mp
    obtain ⟨hp₁_1, hr₁_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hpw₁
    obtain ⟨hp₂_1, hr₂_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hpw₂
    obtain ⟨q₁, rfl⟩ := Nat.exists_eq_add_of_le' hp₁_1
    obtain ⟨q₂, rfl⟩ := Nat.exists_eq_add_of_le' hp₂_1
    have hidx₁ :=
      (eq_lastConvDenIdx_of_convDen_eq hα (two_le_denomUnionSeq_succ hα hβ q₁) hr₁_eq).2
    have hidx₂ :=
      (eq_lastConvDenIdx_of_convDen_eq hα (two_le_denomUnionSeq_succ hα hβ q₂) hr₂_eq).2
    exact hsmU.injective (hr₁_eq.symm.trans ((congrArg (convDen α)
      (hidx₁.trans (heq.trans hidx₂.symm))).trans hr₂_eq))
  · intro j hj
    obtain ⟨hjn₀, hjn₁⟩ := Finset.mem_Ioo.mp hj
    obtain ⟨p, hp_mem, hpw⟩ := hL_ex j hjn₀ hjn₁
    obtain ⟨hp_1, hr_eq, _⟩ := (denomWord_eq_left_iff hα hβ).mp hpw
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp_1
    exact ⟨q + 1, Finset.mem_filter.mpr ⟨hp_mem, by simp [hpw]⟩,
      (eq_lastConvDenIdx_of_convDen_eq hα (two_le_denomUnionSeq_succ hα hβ q) hr_eq).2.symm⟩

/-- Consecutive `B`-letter block decomposition: if `1 ≤ k₁ < k₂`, `denomWord α β k₁ = B^{n₀}_{s₀}`,
`denomWord α β k₂ = B^{n₁}_{s₁}`, and no intermediate position `k₁ < p < k₂` is a `B`-letter, then
`1 ≤ n₀ < n₁`, `1 ≤ s₀ < s₁`, the intermediate `Q`-letters are precisely `Q^j` for `n₀ < j < n₁`
(so `n₁ = n₀ + k + 1` where `k` is the count of intermediate `Q`-letters), the intermediate
`T`-letters are precisely `T_i` for `s₀ < i < s₁` (so `s₁ = s₀ + m + 1` where `m` is the count of
intermediate `T`-letters), and `k + m = k₂ - k₁ - 1`. -/
theorem denomWord_block_between_both {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    {k₁ k₂ n₀ s₀ n₁ s₁ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ < k₂)
    (hb₁ : denomWord α β k₁ = .both n₀ s₀) (hb₂ : denomWord α β k₂ = .both n₁ s₁)
    (hmid : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord α β p).IsBoth) :
    let k := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card
    let m := ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card
    1 ≤ n₀ ∧ 1 ≤ s₀ ∧ n₁ = n₀ + k + 1 ∧ s₁ = s₀ + m + 1 ∧ k + m = k₂ - k₁ - 1 ∧
      (∀ j, n₀ < j → j < n₁ → ∃ p ∈ Finset.Ioo k₁ k₂, denomWord α β p = .left j) ∧
      (∀ i, s₀ < i → i < s₁ → ∃ p ∈ Finset.Ioo k₁ k₂, denomWord α β p = .right i) := by
  obtain ⟨hn₀1, hn₀_lt, hcardL, hL_ex⟩ :=
    denomWord_left_between_both hα hβ hk₁ hk hb₁ hb₂ hmid
  have hb₁' : denomWord β α k₁ = .both s₀ n₀ := by rw [← denomWord_swap, hb₁]; rfl
  have hb₂' : denomWord β α k₂ = .both s₁ n₁ := by rw [← denomWord_swap, hb₂]; rfl
  have hmid' : ∀ p, k₁ < p → p < k₂ → ¬ (denomWord β α p).IsBoth := fun p hp₁ hp₂ ↦ by
    rw [← denomWord_swap, DenomLetter.isBoth_swap]; exact hmid p hp₁ hp₂
  obtain ⟨hs₀1, hs₀_lt, hcardR', hR_ex'⟩ :=
    denomWord_left_between_both hβ hα hk₁ hk hb₁' hb₂' hmid'
  have hswap_filter : {p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight} =
      {p ∈ Finset.Ioo k₁ k₂ | (denomWord β α p).IsLeft} := by
    ext p
    simp only [Finset.mem_filter, ← denomWord_swap α β p, DenomLetter.isLeft_swap]
  have hcardR : ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card = s₁ - s₀ - 1 := by
    rwa [hswap_filter]
  have hR_ex : ∀ i, s₀ < i → i < s₁ → ∃ p ∈ Finset.Ioo k₁ k₂, denomWord α β p = .right i := by
    intro i his₀ his₁
    obtain ⟨p, hp_mem, hpw⟩ := hR_ex' i his₀ his₁
    refine ⟨p, hp_mem, ?_⟩
    have := congrArg DenomLetter.swap hpw
    rwa [← denomWord_swap, DenomLetter.swap_swap, DenomLetter.swap_left] at this
  have hfilter_eq : {p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight} =
      {p ∈ Finset.Ioo k₁ k₂ | ¬ (denomWord α β p).IsLeft} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine and_congr_right fun ⟨hp_lo, hp_hi⟩ ↦ ?_
    have hnb := hmid p hp_lo hp_hi
    rcases hpw : denomWord α β p with ⟨_, _⟩ | _ | _ <;> simp_all
  have hsum : ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsLeft}).card +
      ({p ∈ Finset.Ioo k₁ k₂ | (denomWord α β p).IsRight}).card = k₂ - k₁ - 1 := by
    rw [hfilter_eq, Finset.card_filter_add_card_filter_not, Nat.card_Ioo]
  dsimp only
  refine ⟨hn₀1, hs₀1, by omega, by omega, hsum, hL_ex, hR_ex⟩

/-! ### 3. Finiteness of `BB` and `B Q B` (`a_{n+1} = 1`) subwords -/

/-- Linear lower bound `j ≤ convDen α (j + 1)` for irrational `α` and every `j : ℕ`. -/
theorem le_convDen_succ {α : ℝ} (hα : Irrational α) (j : ℕ) :
    j ≤ convDen α (j + 1) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hlt := convDen_lt_succ_of_one_le hα (Nat.le_add_left 1 j)
    omega

private lemma abs_convDen_mul_sub_convNum_lt_one {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |(convDen α k : ℝ) * α - (convNum α k : ℝ)| < 1 :=
  (cfApproxDist_lt_one_div_convDen hα k).trans_le
    ((one_div_le_one_div_of_le one_pos (mod_cast one_le_convDen hα (k + 1))).trans_eq
      (by norm_num))

private lemma distInt_add_and_sub_pos {α β : ℝ} (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    0 < min (Real.distInt (α + β)) (Real.distInt (α - β)) := by
  refine lt_min ?_ ?_
  · exact (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦
      let ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0; (hsep z).1 hz
  · exact (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦
      let ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0; (hsep z).2 hz

private lemma convDen_le_of_unimodular_pair {α β : ℝ}
    (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) {Q Q' : ℕ} (hQ1 : 1 ≤ Q)
    {P P' R R' : ℤ} {e₁ e₂ : ℕ}
    (hdet₁ : P' * (Q : ℤ) - (Q' : ℤ) * P = (-1) ^ e₁)
    (hdet₂ : R' * (Q : ℤ) - (Q' : ℤ) * R = (-1) ^ e₂)
    (herr₁ : |(Q : ℝ) * α - (P : ℝ)| < 1)
    (herr₂ : |(Q : ℝ) * β - (R : ℝ)| < 1) :
    Q ≤ ⌊2 / min (Real.distInt (α + β)) (Real.distInt (α - β))⌋₊ := by
  have hcop : IsCoprime (Q : ℤ) (Q' : ℤ) := by
    refine ⟨(-1) ^ e₁ * P', (-1) ^ e₁ * (-P), ?_⟩
    calc ((-1 : ℤ) ^ e₁ * P') * (Q : ℤ) + ((-1 : ℤ) ^ e₁ * (-P)) * (Q' : ℤ)
        = (-1 : ℤ) ^ e₁ * (P' * (Q : ℤ) - (Q' : ℤ) * P) := by ring
      _ = (-1 : ℤ) ^ e₁ * (-1 : ℤ) ^ e₁ := by rw [hdet₁]
      _ = 1 := by rw [← mul_pow]; simp
  obtain ⟨σ, hσ_or, hσ_pow⟩ :
      ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (-1 : ℤ) ^ e₁ = σ * (-1 : ℤ) ^ e₂ :=
    ⟨(-1) ^ (e₁ + e₂), neg_one_pow_eq_or ℤ (e₁ + e₂), by rw [pow_add, mul_assoc, ← mul_pow]; simp⟩
  have hdvd_mul : (Q : ℤ) ∣ (Q' : ℤ) * (P - σ * R) := by
    refine ⟨P' - σ * R', ?_⟩
    linear_combination -hdet₁ + σ * hdet₂ - hσ_pow
  obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := mod_cast hQ1
  have hσ_abs : |(σ : ℝ)| = 1 := by
    rcases hσ_or with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hdiff_lt : |(α - (σ : ℝ) * β) - (z : ℝ)| < 2 / (Q : ℝ) := by
    have hzR : (P : ℝ) - (σ : ℝ) * (R : ℝ) = (Q : ℝ) * (z : ℝ) := mod_cast hz
    have hrewrite : (α - (σ : ℝ) * β) - (z : ℝ) =
        (((Q : ℝ) * α - (P : ℝ)) - (σ : ℝ) * ((Q : ℝ) * β - (R : ℝ))) / (Q : ℝ) := by
      field_simp; linear_combination hzR
    rw [hrewrite, abs_div, abs_of_pos hQR_pos, div_lt_div_iff_of_pos_right hQR_pos]
    calc |((Q : ℝ) * α - (P : ℝ)) - (σ : ℝ) * ((Q : ℝ) * β - (R : ℝ))|
        ≤ |(Q : ℝ) * α - (P : ℝ)| + |(σ : ℝ) * ((Q : ℝ) * β - (R : ℝ))| := abs_sub _ _
      _ = |(Q : ℝ) * α - (P : ℝ)| + |(Q : ℝ) * β - (R : ℝ)| := by rw [abs_mul, hσ_abs, one_mul]
      _ < 1 + 1 := add_lt_add herr₁ herr₂
      _ = 2 := by norm_num
  have hδ_pos := distInt_add_and_sub_pos hsep
  have hδ_le : min (Real.distInt (α + β)) (Real.distInt (α - β)) ≤
      Real.distInt (α - (σ : ℝ) * β) := by
    rcases hσ_or with h1 | hm1
    · rw [h1, Int.cast_one, one_mul]; exact min_le_right _ _
    · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]; exact min_le_left _ _
  have hlt_div : min (Real.distInt (α + β)) (Real.distInt (α - β)) < 2 / (Q : ℝ) :=
    (hδ_le.trans (Real.distInt_le_abs_sub_int _ z)).trans_lt hdiff_lt
  have hQ_lt : (Q : ℝ) < 2 / min (Real.distInt (α + β)) (Real.distInt (α - β)) :=
    (lt_div_iff₀ hδ_pos).mpr ((mul_comm _ _).trans_lt ((lt_div_iff₀ hQR_pos).mp hlt_div))
  exact Nat.le_floor hQ_lt.le

/-- If `α` and `β` are irrational with `α ± β ∉ ℤ`, only finitely many pairs `(n, s)` with
`1 ≤ n` and `1 ≤ s` satisfy `q_n(α) = t_s(β)` and `q_{n+1}(α) = t_{s+1}(β)`. -/
theorem finite_convDen_eq_and_succ_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      convDen α p.1 = convDen β p.2 ∧ convDen α (p.1 + 1) = convDen β (p.2 + 1)}.Finite := by
  let B := ⌊2 / min (Real.distInt (α + β)) (Real.distInt (α - β))⌋₊
  refine ((Finset.Icc 0 B ×ˢ Finset.Icc 0 B).finite_toSet).subset ?_
  rintro ⟨n, s⟩ ⟨_, _, hq_eq, hq1_eq⟩
  have hdet₁ := convNumPred_mul_convDen_sub hα (n + 1)
  have hdet₂ := convNumPred_mul_convDen_sub hβ (s + 1)
  rw [convNumPred_succ, convDenPred_succ] at hdet₁ hdet₂
  rw [← hq_eq, ← hq1_eq] at hdet₂
  have hQ_le : convDen α (n + 1) ≤ B :=
    convDen_le_of_unimodular_pair hsep (one_le_convDen hα (n + 1)) hdet₁ hdet₂
      (abs_convDen_mul_sub_convNum_lt_one hα (n + 1))
      (hq1_eq.symm ▸ abs_convDen_mul_sub_convNum_lt_one hβ (s + 1))
  have hnB : n ≤ B := (le_convDen_succ hα n).trans hQ_le
  have hsB : s ≤ B := (le_convDen_succ hβ s).trans (hq1_eq ▸ hQ_le)
  simp [hnB, hsB]

/-- For irrational `α` and `β` with `α ± β ∉ ℤ`, the infinite word `denomWord α β` contains only
finitely many consecutive `BB` subwords. -/
theorem finite_subword_both_both {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {k : ℕ | (denomWord α β k).IsBoth ∧ (denomWord α β (k + 1)).IsBoth}.Finite := by
  let B := ⌊2 / min (Real.distInt (α + β)) (Real.distInt (α - β))⌋₊
  refine (Set.finite_Iic B).subset fun k ⟨hbk, hbk1⟩ ↦ ?_
  cases k with
  | zero => exact Nat.zero_le B
  | succ m =>
    obtain ⟨n₀, s₀, hb₁⟩ := DenomLetter.isBoth_iff.mp hbk
    obtain ⟨n₁, s₁, hb₂⟩ := DenomLetter.isBoth_iff.mp hbk1
    obtain ⟨_, _, hn₁_eq, hs₁_eq, hsum, _, _⟩ :=
      denomWord_block_between_both hα hβ (Nat.le_add_left 1 m) (by omega : m + 1 < m + 2)
        hb₁ hb₂ (by omega)
    have hk0 : ({p ∈ Finset.Ioo (m + 1) (m + 2) | (denomWord α β p).IsLeft}).card = 0 := by omega
    have hm0 : ({p ∈ Finset.Ioo (m + 1) (m + 2) | (denomWord α β p).IsRight}).card = 0 := by omega
    rw [hk0, add_zero] at hn₁_eq
    rw [hm0, add_zero] at hs₁_eq
    obtain ⟨hq1_eq, ht1_eq⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hb₂
    obtain ⟨hq0_eq, ht0_eq⟩ :=
      (both_mem_range_denomWord_of_one_le hα hβ (Nat.le_add_left 1 m)).mp hb₁
    subst hn₁_eq hs₁_eq
    have hdet₁ := convNumPred_mul_convDen_sub hα (n₀ + 1)
    have hdet₂ := convNumPred_mul_convDen_sub hβ (s₀ + 1)
    rw [convNumPred_succ, convDenPred_succ] at hdet₁ hdet₂
    rw [ht0_eq.trans hq0_eq.symm, ht1_eq.trans hq1_eq.symm] at hdet₂
    have hQ_le : convDen α (n₀ + 1) ≤ B :=
      convDen_le_of_unimodular_pair hsep (one_le_convDen hα (n₀ + 1)) hdet₁ hdet₂
        (abs_convDen_mul_sub_convNum_lt_one hα (n₀ + 1))
        ((hq1_eq.trans ht1_eq.symm).symm ▸ abs_convDen_mul_sub_convNum_lt_one hβ (s₀ + 1))
    have hk_le : m + 2 ≤ denomUnionSeq α β (m + 2) :=
      (denomUnionSeq_strictMono (β := β) (Or.inl hα)).id_le (m + 2)
    rw [← hq1_eq] at hk_le
    exact (Nat.le_succ (m + 1)).trans (hk_le.trans hQ_le)

/-- For irrational `α` and `β` with `α ± β ∉ ℤ`, the infinite word `denomWord α β` contains only
finitely many subwords `B^{n-1}_{s-1} Q^n B^{n+1}_s` with `cfPartQuot α (n + 1) = 1`. -/
theorem finite_subword_both_left_both_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {k : ℕ | ∃ n s : ℕ, 1 ≤ n ∧ 1 ≤ s ∧
      denomWord α β k = .both (n - 1) (s - 1) ∧
      denomWord α β (k + 1) = .left n ∧
      denomWord α β (k + 2) = .both (n + 1) s ∧
      cfPartQuot α (n + 1) = 1}.Finite := by
  let B := ⌊2 / min (Real.distInt (α + β)) (Real.distInt (α - β))⌋₊
  refine (Set.finite_Iic B).subset ?_
  rintro k ⟨n, s, hn1, hs1, hbk, _, hbk2, ha1⟩
  cases k with
  | zero => exact Nat.zero_le B
  | succ q =>
    obtain ⟨hq0, ht0⟩ := (both_mem_range_denomWord_of_one_le hα hβ (Nat.le_add_left 1 q)).mp hbk
    obtain ⟨hq2, ht2⟩ := (both_mem_range_denomWord_of_one_le hα hβ (by omega)).mp hbk2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    simp only [Nat.add_sub_cancel] at hq0 ht0
    have ha1_nat : cfPartQuotNat α (m + 2) = 1 := by rw [cfPartQuotNat_def, ha1]; rfl
    have hden_rec : (convDen α (m + 2) : ℤ) = (convDen α (m + 1) : ℤ) + (convDen α m : ℤ) := by
      rw [convDen_add_two, ha1_nat, one_mul]; push_cast; rfl
    have hnum_rec : convNum α (m + 2) = convNum α (m + 1) + convNum α m := by
      rw [convNum_add_two, ha1, one_mul]
    have hdet₁ : convNum α m * (convDen α (m + 2) : ℤ) -
        (convDen α m : ℤ) * convNum α (m + 2) = (-1) ^ (m + 1) := by
      have hdet0 := convNumPred_mul_convDen_sub hα (m + 1)
      rw [convNumPred_succ, convDenPred_succ] at hdet0
      rw [hden_rec, hnum_rec]; linear_combination hdet0
    have hdet₂ : convNum β l * (convDen α (m + 2) : ℤ) -
        (convDen α m : ℤ) * convNum β (l + 1) = (-1) ^ (l + 1) := by
      have hdet0 := convNumPred_mul_convDen_sub hβ (l + 1)
      rw [convNumPred_succ, convDenPred_succ, ht0.trans hq0.symm, ht2.trans hq2.symm] at hdet0
      exact hdet0
    have hQ_le : convDen α (m + 2) ≤ B :=
      convDen_le_of_unimodular_pair hsep (one_le_convDen hα (m + 2)) hdet₁ hdet₂
        (abs_convDen_mul_sub_convNum_lt_one hα (m + 2))
        ((hq2.trans ht2.symm).symm ▸ abs_convDen_mul_sub_convNum_lt_one hβ (l + 1))
    have hk_le : q + 3 ≤ denomUnionSeq α β (q + 3) :=
      (denomUnionSeq_strictMono (β := β) (Or.inl hα)).id_le (q + 3)
    rw [← hq2] at hk_le
    exact (Nat.le_add_right (q + 1) 2).trans (hk_le.trans hQ_le)

/-- Symmetric form: for irrational `α` and `β` with `α ± β ∉ ℤ`, the infinite word `denomWord α β`
contains only finitely many subwords `B^{n-1}_{s-1} T_s B^n_{s+1}` with `cfPartQuot β (s + 1) = 1`.
-/
theorem finite_subword_both_right_both_one {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (hsep : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    {k : ℕ | ∃ n s : ℕ, 1 ≤ n ∧ 1 ≤ s ∧
      denomWord α β k = .both (n - 1) (s - 1) ∧
      denomWord α β (k + 1) = .right s ∧
      denomWord α β (k + 2) = .both n (s + 1) ∧
      cfPartQuot β (s + 1) = 1}.Finite := by
  have hsep' : ∀ z : ℤ, β + α ≠ z ∧ β - α ≠ z := fun z ↦
    ⟨by rw [add_comm]; exact (hsep z).1,
      fun h ↦ (hsep (-z)).2 (by push_cast; linarith)⟩
  refine (finite_subword_both_left_both_one hβ hα hsep').subset ?_
  rintro k ⟨n, s, hn1, hs1, hbk, hbk1, hbk2, hb1⟩
  refine ⟨s, n, hs1, hn1, ?_, ?_, ?_, hb1⟩
  · rw [← denomWord_swap, hbk]; rfl
  · rw [← denomWord_swap, hbk1]; rfl
  · rw [← denomWord_swap, hbk2]; rfl

end Papers.arxiv_2305_10264
