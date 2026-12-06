module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.Defs

/-!
# Potential Recovery and Kernel-to-Potential Uniqueness for Two-Delay Dirac Systems

This module formalizes (under standard Lean axioms) the algebraic potential-recovery identities,
piecewise subinterval evaluations of the characteristic kernels $K^m$ and $G^m$, correlation
almost-everywhere congruence lemmas, the unified kernel-to-potential uniqueness theorem on the
uniqueness delay regions $R_1$ and $S_1$, and concrete standing-assumption counterexamples
documenting minor display-formula typos in Section 3 of `arXiv:2308.08439v1`.

## Main declarations

* **Shifted potential-recovery identities**:
  `potEntry1_eq_recovery`, `potEntry2_eq_recovery`, `potEntry1_second_eq_recovery`,
  `potEntry2_second_eq_recovery`.
* **Piecewise subinterval evaluations of `kernelK` and `kernelG`**:
  `kernelK_eq_kernelK1_of_mem_outer`, `kernelG_eq_kernelG1_of_mem_outer`, `kernelK_of_mem_outer`,
  `kernelG_of_mem_outer`, `kernelK_of_mem_second_band`, `kernelG_of_mem_second_band`,
  `kernelK_of_mem_Ioo_first_of_notMem`, `kernelG_of_mem_Ioo_first_of_notMem`,
  `kernelK_of_mem_Ioo_mid_of_notMem`, `kernelG_of_mem_Ioo_mid_of_notMem`,
  `kernelK_of_mem_Ioo_second`, `kernelG_of_mem_Ioo_second`.
* **Correlation integral a.e.-congruence and kernel-to-potential uniqueness**:
  `alpha1_congr_ae`, `alpha2_congr_ae`, `alpha12PQ_congr_ae`, `alpha12QP_congr_ae`,
  `potentials_ae_eq_of_kernels_ae_eq`, `potentials_ae_eq_of_kernels_ae_eq_thm32`,
  `potentials_ae_eq_of_mem_delayRegionR1`, `potentials_ae_eq_of_mem_delayRegionS1`.
* **Display-formula errata counterexamples**:
  `potEntry2_second_ne_half_recoveryB2`, `potEntry2_ne_half_recoveryA2`,
  `mem_delayRegionS_sdiff_delayRegionS1_not_lt`.

## Source correspondence

* Section 3 recovery equations (Eqs. (3.3)–(3.4), lines 356–411 of `DiracTwoDelays.tex`,
  `arXiv:2308.08439v1`): `potEntry1_eq_recovery`, `potEntry2_eq_recovery`,
  `potEntry1_second_eq_recovery`, `potEntry2_second_eq_recovery`.
* Section 3 piecewise kernel representations (Eqs. (3.5)–(3.10), lines 421–642 of
  `DiracTwoDelays.tex`): `kernelK_of_mem_outer`, `kernelG_of_mem_outer`,
  `kernelK_of_mem_second_band`, `kernelG_of_mem_second_band`, `kernelK_of_mem_Ioo_first_of_notMem`,
  `kernelG_of_mem_Ioo_first_of_notMem`, `kernelK_of_mem_Ioo_mid_of_notMem`,
  `kernelG_of_mem_Ioo_mid_of_notMem`, `kernelK_of_mem_Ioo_second`, `kernelG_of_mem_Ioo_second`.
* Section 3 uniqueness theorem (Theorem 3.2, lines 412–674) and Remark 3.1 (`S_1` uniqueness,
  lines 815–819 of `DiracTwoDelays.tex`): `potentials_ae_eq_of_kernels_ae_eq`,
  `potentials_ae_eq_of_kernels_ae_eq_thm32`, `potentials_ae_eq_of_mem_delayRegionR1`,
  `potentials_ae_eq_of_mem_delayRegionS1`.

## Formalization Notes

* Formalization notes on minor display-formula discrepancies in Section 3 of `arXiv:2308.08439v1`:
  - In Eq. (3.3) (lines 359–360) and Eq. (3.4) (lines 381–382), the displayed terms
    $+\frac{1}{2} A_k(x - a_1 / 2)$ and $+\frac{1}{2} B_k(x - a_2 / 2)$ carry an extraneous factor
    of $\frac{1}{2}$: since $K^0 \mp K^1$ and $G^0 \mp G^1$ already double the mixed- and
    self-correlation terms, dividing by $2$ recovers $+ A_k(x - a_1 / 2)$ and $+ B_k(x - a_2 / 2)$
    with coefficient $1$ (`potEntry1_eq_recovery` .. `potEntry2_second_eq_recovery`; concrete
    counterexamples in `delayRegionR1` are given by `potEntry2_ne_half_recoveryA2` and
    `potEntry2_second_ne_half_recoveryB2`).
  - In Remark 3.1 (line 820), the inline expansion of $S_2 = S \setminus S_1$ writes
    $\pi / 3 < a_2 < 2\pi / 5$ instead of $\pi / 3 \le a_2 < 2\pi / 5$ (`S` allows $a_2 = \pi / 3$
    while `S_1` requires $2\pi / 5 \le a_2$; witnessed by
    `mem_delayRegionS_sdiff_delayRegionS1_not_lt`).
-/

public section

namespace Papers.arxiv_2308_08439

/-! ### 1. Shifted Recovery Identities and Subinterval Kernel Evaluations -/

/-- Shifted recovery formula expressing `potEntry1 P x` for $x \in (a_1, \pi)$ in terms of
`(kernelK P Q a₁ a₂ 0 (x - a₁ / 2) - kernelK P Q a₁ a₂ 1 (x - a₁ / 2)) / 2` and `recoveryA1`. -/
theorem potEntry1_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo a₁ Real.pi) :
    potEntry1 P x =
      (kernelK P Q a₁ a₂ 0 (x - a₁ / 2) - kernelK P Q a₁ a₂ 1 (x - a₁ / 2)) / 2 +
        recoveryA1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₁ / 2) := by
  have hy : x - a₁ / 2 ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : x - a₁ / 2 + a₁ / 2 = x := by ring
  simpa only [hshift] using potEntry1_add_half_eq_recovery P Q a₁ a₂ hy

/-- Shifted recovery formula expressing `potEntry2 P x` for $x \in (a_1, \pi)$ in terms of
`(kernelG P Q a₁ a₂ 0 (x - a₁ / 2) - kernelG P Q a₁ a₂ 1 (x - a₁ / 2)) / 2` and `recoveryA2`. -/
theorem potEntry2_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo a₁ Real.pi) :
    potEntry2 P x =
      (kernelG P Q a₁ a₂ 0 (x - a₁ / 2) - kernelG P Q a₁ a₂ 1 (x - a₁ / 2)) / 2 +
        recoveryA2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₁ / 2) := by
  have hy : x - a₁ / 2 ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : x - a₁ / 2 + a₁ / 2 = x := by ring
  simpa only [hshift] using potEntry2_add_half_eq_recovery P Q a₁ a₂ hy

/-- Shifted recovery formula expressing `potEntry1 Q x` for $x \in (a_2, \pi)$ (when $0 \le a_1$)
in terms of `(kernelK P Q a₁ a₂ 0 (x - a₂ / 2) + kernelK P Q a₁ a₂ 1 (x - a₂ / 2)) / 2` and
`recoveryB1`. -/
theorem potEntry1_second_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ x : ℝ}
    (ha₁ : 0 ≤ a₁) (hx : x ∈ Set.Ioo a₂ Real.pi) :
    potEntry1 Q x =
      (kernelK P Q a₁ a₂ 0 (x - a₂ / 2) + kernelK P Q a₁ a₂ 1 (x - a₂ / 2)) / 2 +
        recoveryB1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₂ / 2) := by
  have hy : x - a₂ / 2 ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : x - a₂ / 2 + a₂ / 2 = x := by ring
  simpa only [hshift] using potEntry1_second_add_half_eq_recovery P Q ha₁ hy

/-- Shifted recovery formula expressing `potEntry2 Q x` for $x \in (a_2, \pi)$ (when $0 \le a_1$)
in terms of `(kernelG P Q a₁ a₂ 0 (x - a₂ / 2) + kernelG P Q a₁ a₂ 1 (x - a₂ / 2)) / 2` and
`recoveryB2`. -/
theorem potEntry2_second_eq_recovery (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ x : ℝ}
    (ha₁ : 0 ≤ a₁) (hx : x ∈ Set.Ioo a₂ Real.pi) :
    potEntry2 Q x =
      (kernelG P Q a₁ a₂ 0 (x - a₂ / 2) + kernelG P Q a₁ a₂ 1 (x - a₂ / 2)) / 2 +
        recoveryB2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₂ / 2) := by
  have hy : x - a₂ / 2 ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : x - a₂ / 2 + a₂ / 2 = x := by ring
  simpa only [hshift] using potEntry2_second_add_half_eq_recovery P Q ha₁ hy

/-- On $(a_1 / 2, a_2 / 2) \cup (\pi - a_2 / 2, \pi - a_1 / 2)$ with $0 \le a_1$, the second-delay
and mixed components of `kernelK` vanish so `kernelK` reduces to `kernelK1`. -/
theorem kernelK_eq_kernelK1_of_mem_outer (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁)
    (hx : x ∈ Set.Ioo (a₁ / 2) (a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) (Real.pi - a₁ / 2)) :
    kernelK P Q a₁ a₂ m x = kernelK1 P a₁ m x := by
  have hx₂ : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  have hx₁₂ : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  rw [kernelK_def, kernelK2_of_notMem Q a₂ hx₂, kernelK12_of_notMem P Q a₁ a₂ m hx₁₂,
    kernelK21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

/-- On $(a_1 / 2, a_2 / 2) \cup (\pi - a_2 / 2, \pi - a_1 / 2)$ with $0 \le a_1$, the second-delay
and mixed components of `kernelG` vanish so `kernelG` reduces to `kernelG1`. -/
theorem kernelG_eq_kernelG1_of_mem_outer (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁)
    (hx : x ∈ Set.Ioo (a₁ / 2) (a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) (Real.pi - a₁ / 2)) :
    kernelG P Q a₁ a₂ m x = kernelG1 P a₁ m x := by
  have hx₂ : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  have hx₁₂ : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  rw [kernelG_def, kernelG2_of_notMem Q a₂ hx₂, kernelG12_of_notMem P Q a₁ a₂ m hx₁₂,
    kernelG21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

/-- Explicit evaluation $K^m(x) = (-1)^m p_1(x + a_1 / 2)$ on the outer union
$(a_1 / 2, a_2 / 2) \cup (\pi - a_2 / 2, \pi - a_1 / 2)$ when $a_2 \le 2a_1$ and
$a_1 + a_2 \le 2\pi$. -/
theorem kernelK_of_mem_outer (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2) {x : ℝ}
    (ha₂ : a₂ ≤ 2 * a₁) (hsum : a₁ + a₂ ≤ 2 * Real.pi)
    (hx : x ∈ Set.Ioo (a₁ / 2) (a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) (Real.pi - a₁ / 2)) :
    kernelK P Q a₁ a₂ m x = paritySign m * potEntry1 P (x + a₁ / 2) := by
  have ha₁ : 0 ≤ a₁ := by rcases hx with h | h <;> linarith [h.1, h.2]
  have hx₁_out : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) := by
    rcases hx with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hx₁_in : x ∉ Set.Ioo a₁ (Real.pi - a₁) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  rw [kernelK_eq_kernelK1_of_mem_outer P Q m ha₁ hx, kernelK1_of_mem P a₁ m hx₁_out,
    Set.indicator_of_notMem hx₁_in]
  ring

/-- Explicit evaluation $G^m(x) = (-1)^m p_2(x + a_1 / 2)$ on the outer union
$(a_1 / 2, a_2 / 2) \cup (\pi - a_2 / 2, \pi - a_1 / 2)$ when $a_2 \le 2a_1$ and
$a_1 + a_2 \le 2\pi$. -/
theorem kernelG_of_mem_outer (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2) {x : ℝ}
    (ha₂ : a₂ ≤ 2 * a₁) (hsum : a₁ + a₂ ≤ 2 * Real.pi)
    (hx : x ∈ Set.Ioo (a₁ / 2) (a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) (Real.pi - a₁ / 2)) :
    kernelG P Q a₁ a₂ m x = paritySign m * potEntry2 P (x + a₁ / 2) := by
  have ha₁ : 0 ≤ a₁ := by rcases hx with h | h <;> linarith [h.1, h.2]
  have hx₁_out : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) := by
    rcases hx with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hx₁_in : x ∉ Set.Ioo a₁ (Real.pi - a₁) := by
    rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  rw [kernelG_eq_kernelG1_of_mem_outer P Q m ha₁ hx, kernelG1_of_mem P a₁ m hx₁_out,
    Set.indicator_of_notMem hx₁_in]
  ring

private lemma mem_bands_of_mem_second_band {a₁ a₂ x : ℝ} (ha : a₁ ≤ a₂)
    (hsum : a₁ + a₂ / 2 ≤ Real.pi)
    (hx : x ∈ Set.Ioo (a₂ / 2) a₁ ∪ Set.Ioo (Real.pi - a₁) (Real.pi - a₂ / 2)) :
    x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) ∧
      x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) ∧
      x ∉ Set.Ioo a₁ (Real.pi - a₁) ∧
      x ∉ Set.Ioo a₂ (Real.pi - a₂) ∧
      x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hx with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · rcases hx with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  · rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]
  · rcases hx with h | h <;> intro hm <;> linarith [h.1, h.2, hm.1, hm.2]

/-- Explicit evaluation $K^m(x) = (-1)^m p_1(x + a_1 / 2) + q_1(x + a_2 / 2)$ on
$(a_2 / 2, a_1) \cup (\pi - a_1, \pi - a_2 / 2)$ when $a_1 \le a_2$ and
$a_1 + a_2 / 2 \le \pi$. -/
theorem kernelK_of_mem_second_band (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2)
    {x : ℝ} (ha : a₁ ≤ a₂) (hsum : a₁ + a₂ / 2 ≤ Real.pi)
    (hx : x ∈ Set.Ioo (a₂ / 2) a₁ ∪ Set.Ioo (Real.pi - a₁) (Real.pi - a₂ / 2)) :
    kernelK P Q a₁ a₂ m x =
      paritySign m * potEntry1 P (x + a₁ / 2) + potEntry1 Q (x + a₂ / 2) := by
  obtain ⟨hx₁_out, hx₂_out, hx₁_in, hx₂_in, hx₁₂⟩ := mem_bands_of_mem_second_band ha hsum hx
  rw [kernelK_def, kernelK1_of_mem P a₁ m hx₁_out, kernelK2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_notMem hx₁_in, Set.indicator_of_notMem hx₂_in,
    kernelK12_of_notMem P Q a₁ a₂ m hx₁₂, kernelK21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

/-- Explicit evaluation $G^m(x) = (-1)^m p_2(x + a_1 / 2) + q_2(x + a_2 / 2)$ on
$(a_2 / 2, a_1) \cup (\pi - a_1, \pi - a_2 / 2)$ when $a_1 \le a_2$ and
$a_1 + a_2 / 2 \le \pi$. -/
theorem kernelG_of_mem_second_band (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2)
    {x : ℝ} (ha : a₁ ≤ a₂) (hsum : a₁ + a₂ / 2 ≤ Real.pi)
    (hx : x ∈ Set.Ioo (a₂ / 2) a₁ ∪ Set.Ioo (Real.pi - a₁) (Real.pi - a₂ / 2)) :
    kernelG P Q a₁ a₂ m x =
      paritySign m * potEntry2 P (x + a₁ / 2) + potEntry2 Q (x + a₂ / 2) := by
  obtain ⟨hx₁_out, hx₂_out, hx₁_in, hx₂_in, hx₁₂⟩ := mem_bands_of_mem_second_band ha hsum hx
  rw [kernelG_def, kernelG1_of_mem P a₁ m hx₁_out, kernelG2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_notMem hx₁_in, Set.indicator_of_notMem hx₂_in,
    kernelG12_of_notMem P Q a₁ a₂ m hx₁₂, kernelG21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

/-- Explicit evaluation of `kernelK` for $x \in (a_1, \pi - a_1)$ outside both
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$ and $(a_2, \pi - a_2)$ when $0 \le a_1$ and
$a_2 \le 2a_1$. -/
theorem kernelK_of_mem_Ioo_first_of_notMem (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 2 * a₁) (hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁))
    (hx₁₂ : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelK P Q a₁ a₂ m x =
      paritySign m * potEntry1 P (x + a₁ / 2) + potEntry1 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry2 P) a₁ x + alpha1 (potEntry2 P) (potEntry1 P) a₁ x := by
  have hx₁_out : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂_out : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  rw [kernelK_def, kernelK1_of_mem P a₁ m hx₁_out, kernelK2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂,
    kernelK12_of_notMem P Q a₁ a₂ m hx₁₂, kernelK21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

/-- Explicit evaluation of `kernelG` for $x \in (a_1, \pi - a_1)$ outside both
$((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2)$ and $(a_2, \pi - a_2)$ when $0 \le a_1$ and
$a_2 \le 2a_1$. -/
theorem kernelG_of_mem_Ioo_first_of_notMem (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ ≤ 2 * a₁) (hx₁ : x ∈ Set.Ioo a₁ (Real.pi - a₁))
    (hx₁₂ : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelG P Q a₁ a₂ m x =
      paritySign m * potEntry2 P (x + a₁ / 2) + potEntry2 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry1 P) a₁ x - alpha1 (potEntry2 P) (potEntry2 P) a₁ x := by
  have hx₁_out : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂_out : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  rw [kernelG_def, kernelG1_of_mem P a₁ m hx₁_out, kernelG2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂,
    kernelG12_of_notMem P Q a₁ a₂ m hx₁₂, kernelG21_of_notMem P Q a₁ a₂ m hx₁₂]
  ring

private lemma mem_Ioo_bands_of_mem_mid {a₁ a₂ x : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)) :
    x ∈ Set.Ioo a₁ (Real.pi - a₁) ∧
      x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) ∧
      x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- Explicit evaluation of `kernelK` on $((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2) \setminus
(a_2, \pi - a_2)$ when $0 \le a_1 \le a_2$. -/
theorem kernelK_of_mem_Ioo_mid_of_notMem (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelK P Q a₁ a₂ m x =
      paritySign m * potEntry1 P (x + a₁ / 2) + potEntry1 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry2 P) a₁ x + alpha1 (potEntry2 P) (potEntry1 P) a₁ x +
        paritySign m * alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂ x -
        paritySign m * alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂ x +
        paritySign m * alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂ x := by
  obtain ⟨hx₁, hx₁_out, hx₂_out⟩ := mem_Ioo_bands_of_mem_mid ha₁ ha hx
  rw [kernelK_def, kernelK1_of_mem P a₁ m hx₁_out, kernelK2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂,
    kernelK12_of_mem P Q a₁ a₂ m hx, kernelK21_of_mem P Q a₁ a₂ m hx]
  ring

/-- Explicit evaluation of `kernelG` on $((a_1 + a_2) / 2, \pi - (a_1 + a_2) / 2) \setminus
(a_2, \pi - a_2)$ when $0 \le a_1 \le a_2$. -/
theorem kernelG_of_mem_Ioo_mid_of_notMem (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ}
    (m : Fin 2) {x : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2))
    (hx₂ : x ∉ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelG P Q a₁ a₂ m x =
      paritySign m * potEntry2 P (x + a₁ / 2) + potEntry2 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry1 P) a₁ x - alpha1 (potEntry2 P) (potEntry2 P) a₁ x -
        paritySign m * alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂ x -
        paritySign m * alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂ x := by
  obtain ⟨hx₁, hx₁_out, hx₂_out⟩ := mem_Ioo_bands_of_mem_mid ha₁ ha hx
  rw [kernelG_def, kernelG1_of_mem P a₁ m hx₁_out, kernelG2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂,
    kernelG12_of_mem P Q a₁ a₂ m hx, kernelG21_of_mem P Q a₁ a₂ m hx]
  ring

/-- Full ten-term evaluation of `kernelK` on the innermost interval $(a_2, \pi - a_2)$ when
$0 \le a_1 \le a_2$. -/
theorem kernelK_of_mem_Ioo_second (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2)
    {x : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelK P Q a₁ a₂ m x =
      paritySign m * potEntry1 P (x + a₁ / 2) + potEntry1 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry2 P) a₁ x + alpha1 (potEntry2 P) (potEntry1 P) a₁ x -
        alpha2 (potEntry1 Q) (potEntry2 Q) a₂ x + alpha2 (potEntry2 Q) (potEntry1 Q) a₂ x +
        paritySign m * alpha12PQ (potEntry2 P) (potEntry1 Q) a₁ a₂ x -
        paritySign m * alpha12PQ (potEntry1 P) (potEntry2 Q) a₁ a₂ x +
        paritySign m * alpha12QP (potEntry2 Q) (potEntry1 P) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry1 Q) (potEntry2 P) a₁ a₂ x := by
  have hx₁₂ : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hx₁, hx₁_out, hx₂_out⟩ := mem_Ioo_bands_of_mem_mid ha₁ ha hx₁₂
  rw [kernelK_def, kernelK1_of_mem P a₁ m hx₁_out, kernelK2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_mem hx,
    kernelK12_of_mem P Q a₁ a₂ m hx₁₂, kernelK21_of_mem P Q a₁ a₂ m hx₁₂]
  ring

/-- Full ten-term evaluation of `kernelG` on the innermost interval $(a_2, \pi - a_2)$ when
$0 \le a_1 \le a_2$. -/
theorem kernelG_of_mem_Ioo_second (P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {a₁ a₂ : ℝ} (m : Fin 2)
    {x : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)) :
    kernelG P Q a₁ a₂ m x =
      paritySign m * potEntry2 P (x + a₁ / 2) + potEntry2 Q (x + a₂ / 2) -
        alpha1 (potEntry1 P) (potEntry1 P) a₁ x - alpha1 (potEntry2 P) (potEntry2 P) a₁ x -
        alpha2 (potEntry1 Q) (potEntry1 Q) a₂ x - alpha2 (potEntry2 Q) (potEntry2 Q) a₂ x -
        paritySign m * alpha12PQ (potEntry1 P) (potEntry1 Q) a₁ a₂ x -
        paritySign m * alpha12PQ (potEntry2 P) (potEntry2 Q) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry1 Q) (potEntry1 P) a₁ a₂ x -
        paritySign m * alpha12QP (potEntry2 Q) (potEntry2 P) a₁ a₂ x := by
  have hx₁₂ : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hx₁, hx₁_out, hx₂_out⟩ := mem_Ioo_bands_of_mem_mid ha₁ ha hx₁₂
  rw [kernelG_def, kernelG1_of_mem P a₁ m hx₁_out, kernelG2_of_mem Q a₂ hx₂_out,
    Set.indicator_of_mem hx₁, Set.indicator_of_mem hx,
    kernelG12_of_mem P Q a₁ a₂ m hx₁₂, kernelG21_of_mem P Q a₁ a₂ m hx₁₂]
  ring

/-! ### 2. Correlation Congruence and Unified Kernel-to-Potential Uniqueness -/

private lemma ae_sub_eq_of_ae_eq_restrict {f f' : ℝ → ℂ} {s : Set ℝ} {b d c : ℝ}
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f') (hs : Set.Ioo (b - c) (d - c) ⊆ s) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo b d → f (t - c) = f' (t - c) := by
  have hf_sub : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (b - c) (d - c))] f' :=
    hf.filter_mono (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hs le_rfl))
  have hf_ae : ∀ᵐ z ∂MeasureTheory.volume, z ∈ Set.Ioo (b - c) (d - c) → f z = f' z :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hf_sub
  have hshift :=
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume c).quasiMeasurePreserving.ae
      hf_ae
  filter_upwards [hshift] with t ht hmem
  exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma shifted_integral_congr_ae {f f' g g' : ℝ → ℂ} {s u : Set ℝ} {b c : ℝ}
    (hb : b ≤ Real.pi)
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f')
    (hg : g =ᵐ[MeasureTheory.volume.restrict u] g')
    (hs : Set.Ioo b Real.pi ⊆ s) (hu : Set.Ioo (b - c) (Real.pi - c) ⊆ u) :
    (∫ t in b..Real.pi, f t * g (t - c)) = ∫ t in b..Real.pi, f' t * g' (t - c) := by
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
  have hf_sub : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo b Real.pi)] f' :=
    hf.filter_mono (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hs le_rfl))
  have hf_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo b Real.pi → f t = f' t :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hf_sub
  have hg_ae := ae_sub_eq_of_ae_eq_restrict hg hu
  have hpi : ({Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
    simp [MeasureTheory.mem_ae_iff]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hf_ae, hg_ae, hpi] with t hft hgt htpi hmem
  have hIoo : t ∈ Set.Ioo b Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 htpi⟩
  rw [hft hIoo, hgt hIoo]

/-- Almost-everywhere congruence for `alpha1`: if $y + a_1 \le \pi$, $f =^{\mathrm{a.e.}} f'$ on a
superset of $(y + a_1, \pi)$, and $g =^{\mathrm{a.e.}} g'$ on a superset of $(a_1, \pi - y)$, then
`alpha1 f g a₁ y = alpha1 f' g' a₁ y`. -/
theorem alpha1_congr_ae {f f' g g' : ℝ → ℂ} {s u : Set ℝ} {a₁ y : ℝ}
    (hy : y + a₁ ≤ Real.pi)
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f')
    (hg : g =ᵐ[MeasureTheory.volume.restrict u] g')
    (hs : Set.Ioo (y + a₁) Real.pi ⊆ s) (hu : Set.Ioo a₁ (Real.pi - y) ⊆ u) :
    alpha1 f g a₁ y = alpha1 f' g' a₁ y := by
  rw [alpha1_def, alpha1_def]
  have hu' : Set.Ioo (y + a₁ - y) (Real.pi - y) ⊆ u := by
    simpa only [add_sub_cancel_left] using hu
  exact shifted_integral_congr_ae hy hf hg hs hu'

/-- Almost-everywhere congruence for `alpha2`: if $y + a_2 \le \pi$, $f =^{\mathrm{a.e.}} f'$ on a
superset of $(y + a_2, \pi)$, and $g =^{\mathrm{a.e.}} g'$ on a superset of $(a_2, \pi - y)$, then
`alpha2 f g a₂ y = alpha2 f' g' a₂ y`. -/
theorem alpha2_congr_ae {f f' g g' : ℝ → ℂ} {s u : Set ℝ} {a₂ y : ℝ}
    (hy : y + a₂ ≤ Real.pi)
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f')
    (hg : g =ᵐ[MeasureTheory.volume.restrict u] g')
    (hs : Set.Ioo (y + a₂) Real.pi ⊆ s) (hu : Set.Ioo a₂ (Real.pi - y) ⊆ u) :
    alpha2 f g a₂ y = alpha2 f' g' a₂ y := by
  rw [alpha2_eq_alpha1, alpha2_eq_alpha1]
  exact alpha1_congr_ae hy hf hg hs hu

/-- Almost-everywhere congruence for `alpha12PQ`: if $y + (a_1 + a_2) / 2 \le \pi$,
$f =^{\mathrm{a.e.}} f'$ on a superset of $(y + (a_1 + a_2) / 2, \pi)$, and
$g =^{\mathrm{a.e.}} g'$ on a superset of $(a_2, \pi - y - (a_1 - a_2) / 2)$, then
`alpha12PQ f g a₁ a₂ y = alpha12PQ f' g' a₁ a₂ y`. -/
theorem alpha12PQ_congr_ae {f f' g g' : ℝ → ℂ} {s u : Set ℝ} {a₁ a₂ y : ℝ}
    (hy : y + (a₁ + a₂) / 2 ≤ Real.pi)
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f')
    (hg : g =ᵐ[MeasureTheory.volume.restrict u] g')
    (hs : Set.Ioo (y + (a₁ + a₂) / 2) Real.pi ⊆ s)
    (hu : Set.Ioo a₂ (Real.pi - y - (a₁ - a₂) / 2) ⊆ u) :
    alpha12PQ f g a₁ a₂ y = alpha12PQ f' g' a₁ a₂ y := by
  rw [alpha12PQ_def, alpha12PQ_def]
  have hlow : y + (a₁ + a₂) / 2 - (y + (a₁ - a₂) / 2) = a₂ := by ring
  have hhigh : Real.pi - (y + (a₁ - a₂) / 2) = Real.pi - y - (a₁ - a₂) / 2 := by ring
  have hu' : Set.Ioo (y + (a₁ + a₂) / 2 - (y + (a₁ - a₂) / 2))
      (Real.pi - (y + (a₁ - a₂) / 2)) ⊆ u := by
    rwa [hlow, hhigh]
  simpa only [sub_sub] using shifted_integral_congr_ae hy hf hg hs hu'

/-- Almost-everywhere congruence for `alpha12QP`: if $y + (a_1 + a_2) / 2 \le \pi$,
$f =^{\mathrm{a.e.}} f'$ on a superset of $(y + (a_1 + a_2) / 2, \pi)$, and
$g =^{\mathrm{a.e.}} g'$ on a superset of $(a_1, \pi - y - (a_2 - a_1) / 2)$, then
`alpha12QP f g a₁ a₂ y = alpha12QP f' g' a₁ a₂ y`. -/
theorem alpha12QP_congr_ae {f f' g g' : ℝ → ℂ} {s u : Set ℝ} {a₁ a₂ y : ℝ}
    (hy : y + (a₁ + a₂) / 2 ≤ Real.pi)
    (hf : f =ᵐ[MeasureTheory.volume.restrict s] f')
    (hg : g =ᵐ[MeasureTheory.volume.restrict u] g')
    (hs : Set.Ioo (y + (a₁ + a₂) / 2) Real.pi ⊆ s)
    (hu : Set.Ioo a₁ (Real.pi - y - (a₂ - a₁) / 2) ⊆ u) :
    alpha12QP f g a₁ a₂ y = alpha12QP f' g' a₁ a₂ y := by
  rw [alpha12QP_eq_alpha12PQ_swap, alpha12QP_eq_alpha12PQ_swap]
  have hy' : y + (a₂ + a₁) / 2 ≤ Real.pi := by linarith
  have hs' : Set.Ioo (y + (a₂ + a₁) / 2) Real.pi ⊆ s := by
    simpa only [add_comm a₂ a₁] using hs
  exact alpha12PQ_congr_ae hy' hf hg hs' hu

private lemma ae_kernel_shift_eq {K K' : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hK : K =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] K') :
    ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo a Real.pi → K (x - a / 2) = K' (x - a / 2) := by
  have hsub : Set.Ioo (a - a / 2) (Real.pi - a / 2) ⊆ Set.Ioo 0 Real.pi :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ae_sub_eq_of_ae_eq_restrict hK hsub

private lemma ae_eq_restrict_of_zero_and_tail {f f' : ℝ → ℂ} {a : ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioo 0 Real.pi)
    (h0 : ∀ x ∈ Set.Ioo 0 a, f x = 0 ∧ f' x = 0)
    (htail : ∀ᵐ x ∂MeasureTheory.volume, x ∈ E → x ∈ Set.Ioo a Real.pi → f x = f' x) :
    f =ᵐ[MeasureTheory.volume.restrict E] f' := by
  have hna : ({a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
    simp [MeasureTheory.mem_ae_iff]
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hE]
  filter_upwards [htail, hna] with x hxt hne hx
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · obtain ⟨hz1, hz2⟩ := h0 x ⟨(hsub hx).1, hlt⟩
    rw [hz1, hz2]
  · exact absurd rfl hne
  · exact hxt hx ⟨hgt, (hsub hx).2⟩

private lemma pot_ae_eq_full_and_tail {a : ℝ} {P P' : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (ha_pos : 0 < a) (hP : IsDiracPotential a P) (hP' : IsDiracPotential a P')
    (h1 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo a Real.pi → potEntry1 P x = potEntry1 P' x)
    (h2 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo a Real.pi → potEntry2 P x = potEntry2 P' x) :
    P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a Real.pi)] P' ∧
      P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' := by
  have hsingleton : ({a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
    simp [MeasureTheory.mem_ae_iff]
  have hfull : P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h1, h2, hsingleton] with x hx1 hx2 hne hx
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [hP.eq_zero_of_mem_Ioo ⟨hx.1, hlt⟩, hP'.eq_zero_of_mem_Ioo ⟨hx.1, hlt⟩]
    · exact absurd rfl hne
    · rw [hP.eq_diracPotentialMatrix hx, hP'.eq_diracPotentialMatrix hx]
      have hmem : x ∈ Set.Ioo a Real.pi := ⟨hgt, hx.2⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx1 hmem, hx2 hmem]
  have hsub : Set.Ioo a Real.pi ⊆ Set.Ioo 0 Real.pi :=
    fun x hx ↦ ⟨lt_trans ha_pos hx.1, hx.2⟩
  refine ⟨?_, hfull⟩
  exact hfull.filter_mono (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl))

/-- Unified kernel-to-potential uniqueness theorem: if $0 < a_1$, $2\pi / 5 \le a_2$, and
$\pi \le 2a_1 + a_2 / 2$, then almost-everywhere equality of the characteristic kernels $K^m$ and
$G^m$ ($m \in \{0, 1\}$) on $(0, \pi)$ implies almost-everywhere equality of the Dirac potentials
$P, P'$ on $(a_1, \pi)$ and $(0, \pi)$ and of $Q, Q'$ on $(a_2, \pi)$ and $(0, \pi)$. -/
theorem potentials_ae_eq_of_kernels_ae_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha₁_pos : 0 < a₁) (ha₂_ge : 2 * Real.pi / 5 ≤ a₂) (hsum : Real.pi ≤ 2 * a₁ + a₂ / 2)
    (hK : ∀ m : Fin 2, kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelK P' Q' a₁ a₂ m)
    (hG : ∀ m : Fin 2, kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelG P' Q' a₁ a₂ m) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  have ha₂_pos : 0 < a₂ := by linarith [Real.pi_pos]
  have hK0_P := ae_kernel_shift_eq ha₁_pos (hK 0)
  have hK1_P := ae_kernel_shift_eq ha₁_pos (hK 1)
  have hG0_P := ae_kernel_shift_eq ha₁_pos (hG 0)
  have hG1_P := ae_kernel_shift_eq ha₁_pos (hG 1)
  have hK0_Q := ae_kernel_shift_eq ha₂_pos (hK 0)
  have hK1_Q := ae_kernel_shift_eq ha₂_pos (hK 1)
  have hG0_Q := ae_kernel_shift_eq ha₂_pos (hG 0)
  have hG1_Q := ae_kernel_shift_eq ha₂_pos (hG 1)
  -- Step A: `potEntry1 P =ᵐ potEntry1 P'` and `potEntry2 P =ᵐ potEntry2 P'` on `E_P`.
  let E_P : Set ℝ :=
    (Set.Ioo 0 (a₁ + a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) Real.pi) ∩ Set.Ioo 0 Real.pi
  have hE_P_meas : MeasurableSet E_P :=
    (measurableSet_Ioo.union measurableSet_Ioo).inter measurableSet_Ioo
  have hE_P_notMem : ∀ x ∈ E_P, x - a₁ / 2 ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) := by
    rintro x ⟨hx | hx, _⟩ hm <;> linarith [hx.1, hx.2, hm.1, hm.2]
  have hp1_EP : potEntry1 P =ᵐ[MeasureTheory.volume.restrict E_P] potEntry1 P' := by
    refine ae_eq_restrict_of_zero_and_tail hE_P_meas Set.inter_subset_right
      (fun x hx ↦ ⟨hP.potEntry1_eq_zero_of_mem_Ioo hx, hP'.potEntry1_eq_zero_of_mem_Ioo hx⟩) ?_
    filter_upwards [hK0_P, hK1_P] with x hk0 hk1 hx hmem
    rw [potEntry1_eq_recovery P Q a₁ a₂ hmem, potEntry1_eq_recovery P' Q' a₁ a₂ hmem,
      hk0 hmem, hk1 hmem, recoveryA1_of_notMem _ _ _ _ a₁ a₂ (hE_P_notMem x hx),
      recoveryA1_of_notMem _ _ _ _ a₁ a₂ (hE_P_notMem x hx)]
  have hp2_EP : potEntry2 P =ᵐ[MeasureTheory.volume.restrict E_P] potEntry2 P' := by
    refine ae_eq_restrict_of_zero_and_tail hE_P_meas Set.inter_subset_right
      (fun x hx ↦ ⟨hP.potEntry2_eq_zero_of_mem_Ioo hx, hP'.potEntry2_eq_zero_of_mem_Ioo hx⟩) ?_
    filter_upwards [hG0_P, hG1_P] with x hg0 hg1 hx hmem
    rw [potEntry2_eq_recovery P Q a₁ a₂ hmem, potEntry2_eq_recovery P' Q' a₁ a₂ hmem,
      hg0 hmem, hg1 hmem, recoveryA2_of_notMem _ _ _ _ a₁ a₂ (hE_P_notMem x hx),
      recoveryA2_of_notMem _ _ _ _ a₁ a₂ (hE_P_notMem x hx)]
  -- Step B: `alpha1` agrees on `Set.Ioo a₁ (Real.pi - a₁)`.
  have halpha1 : ∀ {f f' g g' : ℝ → ℂ},
      f =ᵐ[MeasureTheory.volume.restrict E_P] f' →
      g =ᵐ[MeasureTheory.volume.restrict E_P] g' →
      ∀ y ∈ Set.Ioo a₁ (Real.pi - a₁), alpha1 f g a₁ y = alpha1 f' g' a₁ y := by
    intro f f' g g' hf hg y hy
    refine alpha1_congr_ae (by linarith [hy.2]) hf hg
      (fun t ht ↦ ⟨Or.inr ⟨by linarith [hy.1, ht.1], ht.2⟩, ⟨by linarith [hy.1, ht.1], ht.2⟩⟩)
      (fun z hz ↦ ⟨Or.inl ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩,
        ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩⟩)
  have hindP1 : ∀ z : ℝ,
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun y ↦ alpha1 (potEntry1 P) (potEntry2 P) a₁ y -
          alpha1 (potEntry2 P) (potEntry1 P) a₁ y) z =
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun y ↦ alpha1 (potEntry1 P') (potEntry2 P') a₁ y -
          alpha1 (potEntry2 P') (potEntry1 P') a₁ y) z :=
    congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha1 hp1_EP hp2_EP y hy, halpha1 hp2_EP hp1_EP y hy])
  have hindP2 : ∀ z : ℝ,
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun y ↦ alpha1 (potEntry1 P) (potEntry1 P) a₁ y +
          alpha1 (potEntry2 P) (potEntry2 P) a₁ y) z =
      (Set.Ioo a₁ (Real.pi - a₁)).indicator
        (fun y ↦ alpha1 (potEntry1 P') (potEntry1 P') a₁ y +
          alpha1 (potEntry2 P') (potEntry2 P') a₁ y) z :=
    congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha1 hp1_EP hp1_EP y hy, halpha1 hp2_EP hp2_EP y hy])
  -- Step C: `recoveryB_k` agrees outside `Set.Ioo a₂ (Real.pi - a₂)`, bootstrapping `Q =ᵐ Q'`.
  let E_Q : Set ℝ :=
    (Set.Ioo 0 (3 * a₂ / 2) ∪ Set.Ioo (Real.pi - a₂ / 2) Real.pi) ∩ Set.Ioo 0 Real.pi
  have hE_Q_meas : MeasurableSet E_Q :=
    (measurableSet_Ioo.union measurableSet_Ioo).inter measurableSet_Ioo
  have hE_Q_notMem : ∀ x ∈ E_Q, x - a₂ / 2 ∉ Set.Ioo a₂ (Real.pi - a₂) := by
    rintro x ⟨hx | hx, _⟩ hm <;> linarith [hx.1, hx.2, hm.1, hm.2]
  have hq1_EQ : potEntry1 Q =ᵐ[MeasureTheory.volume.restrict E_Q] potEntry1 Q' := by
    refine ae_eq_restrict_of_zero_and_tail hE_Q_meas Set.inter_subset_right
      (fun x hx ↦ ⟨hQ.potEntry1_eq_zero_of_mem_Ioo hx, hQ'.potEntry1_eq_zero_of_mem_Ioo hx⟩) ?_
    filter_upwards [hK0_Q, hK1_Q] with x hk0 hk1 hx hmem
    rw [potEntry1_second_eq_recovery P Q ha₁_pos.le hmem,
      potEntry1_second_eq_recovery P' Q' ha₁_pos.le hmem, hk0 hmem, hk1 hmem,
      recoveryB1_def, recoveryB1_def, hindP1, Set.indicator_of_notMem (hE_Q_notMem x hx),
      Set.indicator_of_notMem (hE_Q_notMem x hx)]
  have hq2_EQ : potEntry2 Q =ᵐ[MeasureTheory.volume.restrict E_Q] potEntry2 Q' := by
    refine ae_eq_restrict_of_zero_and_tail hE_Q_meas Set.inter_subset_right
      (fun x hx ↦ ⟨hQ.potEntry2_eq_zero_of_mem_Ioo hx, hQ'.potEntry2_eq_zero_of_mem_Ioo hx⟩) ?_
    filter_upwards [hG0_Q, hG1_Q] with x hg0 hg1 hx hmem
    rw [potEntry2_second_eq_recovery P Q ha₁_pos.le hmem,
      potEntry2_second_eq_recovery P' Q' ha₁_pos.le hmem, hg0 hmem, hg1 hmem,
      recoveryB2_def, recoveryB2_def, hindP2, Set.indicator_of_notMem (hE_Q_notMem x hx),
      Set.indicator_of_notMem (hE_Q_notMem x hx)]
  have halpha2 : ∀ {f f' g g' : ℝ → ℂ},
      f =ᵐ[MeasureTheory.volume.restrict E_Q] f' →
      g =ᵐ[MeasureTheory.volume.restrict E_Q] g' →
      ∀ y ∈ Set.Ioo a₂ (Real.pi - a₂), alpha2 f g a₂ y = alpha2 f' g' a₂ y := by
    intro f f' g g' hf hg y hy
    refine alpha2_congr_ae (by linarith [hy.2]) hf hg
      (fun t ht ↦ ⟨Or.inr ⟨by linarith [hy.1, ht.1], ht.2⟩, ⟨by linarith [hy.1, ht.1], ht.2⟩⟩)
      (fun z hz ↦ ⟨Or.inl ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩,
        ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩⟩)
  have hB1_all : ∀ z : ℝ,
      recoveryB1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ z =
        recoveryB1 (potEntry1 P') (potEntry2 P') (potEntry1 Q') (potEntry2 Q') a₁ a₂ z := fun z ↦ by
    rw [recoveryB1_def, recoveryB1_def, hindP1 z]; congr 1
    exact congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha2 hq1_EQ hq2_EQ y hy, halpha2 hq2_EQ hq1_EQ y hy]) z
  have hB2_all : ∀ z : ℝ,
      recoveryB2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ z =
        recoveryB2 (potEntry1 P') (potEntry2 P') (potEntry1 Q') (potEntry2 Q') a₁ a₂ z := fun z ↦ by
    rw [recoveryB2_def, recoveryB2_def, hindP2 z]; congr 1
    exact congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha2 hq1_EQ hq1_EQ y hy, halpha2 hq2_EQ hq2_EQ y hy]) z
  have hq1_tail : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo a₂ Real.pi → potEntry1 Q x = potEntry1 Q' x := by
    filter_upwards [hK0_Q, hK1_Q] with x hk0 hk1 hmem
    rw [potEntry1_second_eq_recovery P Q ha₁_pos.le hmem,
      potEntry1_second_eq_recovery P' Q' ha₁_pos.le hmem,
      hk0 hmem, hk1 hmem, hB1_all (x - a₂ / 2)]
  have hq2_tail : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo a₂ Real.pi → potEntry2 Q x = potEntry2 Q' x := by
    filter_upwards [hG0_Q, hG1_Q] with x hg0 hg1 hmem
    rw [potEntry2_second_eq_recovery P Q ha₁_pos.le hmem,
      potEntry2_second_eq_recovery P' Q' ha₁_pos.le hmem,
      hg0 hmem, hg1 hmem, hB2_all (x - a₂ / 2)]
  have hQ_both := pot_ae_eq_full_and_tail ha₂_pos hQ hQ' hq1_tail hq2_tail
  have hq1_full : potEntry1 Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] potEntry1 Q' :=
    hQ_both.2.mono fun x hx ↦ by rw [potEntry1_apply, potEntry1_apply, hx]
  have hq2_full : potEntry2 Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] potEntry2 Q' :=
    hQ_both.2.mono fun x hx ↦ by rw [potEntry2_apply, potEntry2_apply, hx]
  -- Step D: `alpha12PQ` and `alpha12QP` agree, giving `recoveryA_k` everywhere and `P =ᵐ P'`.
  have halpha12PQ : ∀ {f f' g g' : ℝ → ℂ},
      f =ᵐ[MeasureTheory.volume.restrict E_P] f' →
      g =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] g' →
      ∀ y ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2),
        alpha12PQ f g a₁ a₂ y = alpha12PQ f' g' a₁ a₂ y := by
    intro f f' g g' hf hg y hy
    refine alpha12PQ_congr_ae (by linarith [hy.2]) hf hg
      (fun t ht ↦ ⟨Or.inr ⟨by linarith [hy.1, ht.1], ht.2⟩, ⟨by linarith [hy.1, ht.1], ht.2⟩⟩)
      (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩)
  have halpha12QP : ∀ {f f' g g' : ℝ → ℂ},
      f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] f' →
      g =ᵐ[MeasureTheory.volume.restrict E_P] g' →
      ∀ y ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2),
        alpha12QP f g a₁ a₂ y = alpha12QP f' g' a₁ a₂ y := by
    intro f f' g g' hf hg y hy
    refine alpha12QP_congr_ae (by linarith [hy.2]) hf hg
      (fun t ht ↦ ⟨by linarith [hy.1, ht.1], ht.2⟩)
      (fun z hz ↦ ⟨Or.inl ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩,
        ⟨by linarith [hz.1], by linarith [hy.1, hz.2]⟩⟩)
  have hA1_all : ∀ z : ℝ,
      recoveryA1 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ z =
        recoveryA1 (potEntry1 P') (potEntry2 P') (potEntry1 Q') (potEntry2 Q') a₁ a₂ z := fun z ↦ by
    rw [recoveryA1_def, recoveryA1_def]
    exact congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha12PQ hp2_EP hq1_full y hy, halpha12PQ hp1_EP hq2_full y hy,
        halpha12QP hq2_full hp1_EP y hy, halpha12QP hq1_full hp2_EP y hy]) z
  have hA2_all : ∀ z : ℝ,
      recoveryA2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ z =
        recoveryA2 (potEntry1 P') (potEntry2 P') (potEntry1 Q') (potEntry2 Q') a₁ a₂ z := fun z ↦ by
    rw [recoveryA2_def, recoveryA2_def]
    exact congr_fun (Set.indicator_congr fun y hy ↦ by
      rw [halpha12PQ hp1_EP hq1_full y hy, halpha12PQ hp2_EP hq2_full y hy,
        halpha12QP hq1_full hp1_EP y hy, halpha12QP hq2_full hp2_EP y hy]) z
  have hp1_tail : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo a₁ Real.pi → potEntry1 P x = potEntry1 P' x := by
    filter_upwards [hK0_P, hK1_P] with x hk0 hk1 hmem
    rw [potEntry1_eq_recovery P Q a₁ a₂ hmem, potEntry1_eq_recovery P' Q' a₁ a₂ hmem,
      hk0 hmem, hk1 hmem, hA1_all (x - a₁ / 2)]
  have hp2_tail : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Ioo a₁ Real.pi → potEntry2 P x = potEntry2 P' x := by
    filter_upwards [hG0_P, hG1_P] with x hg0 hg1 hmem
    rw [potEntry2_eq_recovery P Q a₁ a₂ hmem, potEntry2_eq_recovery P' Q' a₁ a₂ hmem,
      hg0 hmem, hg1 hmem, hA2_all (x - a₁ / 2)]
  have hP_both := pot_ae_eq_full_and_tail ha₁_pos hP hP' hp1_tail hp2_tail
  exact ⟨⟨hP_both.1, hQ_both.1⟩, ⟨hP_both.2, hQ_both.2⟩⟩

/-- Kernel-to-potential uniqueness under the delay bounds $\pi / 3 \le a_1 < 2\pi / 5 < a_2 < \pi$
and $\pi \le 2a_1 + a_2 / 2$. -/
theorem potentials_ae_eq_of_kernels_ae_eq_thm32
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (ha : Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5 ∧ 2 * Real.pi / 5 < a₂ ∧
      a₂ < Real.pi ∧ Real.pi ≤ 2 * a₁ + a₂ / 2)
    (hK : ∀ m : Fin 2, kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelK P' Q' a₁ a₂ m)
    (hG : ∀ m : Fin 2, kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelG P' Q' a₁ a₂ m) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') :=
  potentials_ae_eq_of_kernels_ae_eq hP hQ hP' hQ'
    (by linarith [Real.pi_pos, ha.1]) ha.2.2.1.le ha.2.2.2.2 hK hG

/-- Kernel-to-potential uniqueness for delay pairs $(a_1, a_2) \in \mathrm{delayRegionR1}$. -/
theorem potentials_ae_eq_of_mem_delayRegionR1
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (hR1 : (a₁, a₂) ∈ delayRegionR1)
    (hK : ∀ m : Fin 2, kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelK P' Q' a₁ a₂ m)
    (hG : ∀ m : Fin 2, kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelG P' Q' a₁ a₂ m) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  rw [mem_delayRegionR1_iff, mem_delayRegionR_iff] at hR1
  exact potentials_ae_eq_of_kernels_ae_eq_thm32 hP hQ hP' hQ'
    ⟨hR1.1.1.le, hR1.1.2.1, hR1.2.1, hR1.1.2.2.2.1, hR1.2.2⟩ hK hG

/-- Kernel-to-potential uniqueness for delay pairs $(a_1, a_2) \in \mathrm{delayRegionS1}$
($2\pi / 5 \le a_2 < a_1 < \pi$). -/
theorem potentials_ae_eq_of_mem_delayRegionS1
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (hS1 : (a₁, a₂) ∈ delayRegionS1)
    (hK : ∀ m : Fin 2, kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelK P' Q' a₁ a₂ m)
    (hG : ∀ m : Fin 2, kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelG P' Q' a₁ a₂ m) :
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₁ Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a₂ Real.pi)] Q') ∧
    (P =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] P' ∧
      Q =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] Q') := by
  rw [mem_delayRegionS1_iff] at hS1
  exact potentials_ae_eq_of_kernels_ae_eq hP hQ hP' hQ'
    (by linarith [Real.pi_pos, hS1.1, hS1.2.1]) hS1.1
    (by linarith [Real.pi_pos, hS1.1, hS1.2.1]) hK hG

/-! ### 3. Display-Formula Counterexamples -/

private lemma isDiracPotential_indicator_one (a : ℝ) :
    IsDiracPotential a (diracPotentialMatrix 0 ((Set.Ioo a Real.pi).indicator 1)) := by
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hind : MeasureTheory.MemLp ((Set.Ioo a Real.pi).indicator (1 : ℝ → ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
    rw [MeasureTheory.memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact MeasureTheory.memLp_const (1 : ℂ)
  refine isDiracPotential_diracPotentialMatrix MeasureTheory.MemLp.zero hind fun x hx ↦ ⟨rfl, ?_⟩
  exact Set.indicator_of_notMem (fun hm : x ∈ Set.Ioo a Real.pi ↦ not_lt_of_gt hx.2 hm.1) 1

private lemma mem_delayRegionR1_three_eighths_half :
    (3 * Real.pi / 8, Real.pi / 2) ∈ delayRegionR1 := by
  have hpi := Real.pi_pos
  rw [mem_delayRegionR1_iff, mem_delayRegionR_iff]
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩

private lemma integral_indicator_one_mul {a₁ a₂ b c : ℝ} (hb : b ≤ Real.pi)
    (h1 : Set.Ioo b Real.pi ⊆ Set.Ioo a₁ Real.pi)
    (h2 : ∀ t ∈ Set.Ioo b Real.pi, t - c ∈ Set.Ioo a₂ Real.pi) :
    (∫ t in b..Real.pi,
      (Set.Ioo a₁ Real.pi).indicator (1 : ℝ → ℂ) t *
        (Set.Ioo a₂ Real.pi).indicator (1 : ℝ → ℂ) (t - c)) = ↑(Real.pi - b) := by
  rw [intervalIntegral.integral_of_le hb]
  have hpi : ({Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
    simp [MeasureTheory.mem_ae_iff]
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc b Real.pi →
      (Set.Ioo a₁ Real.pi).indicator (1 : ℝ → ℂ) t *
        (Set.Ioo a₂ Real.pi).indicator (1 : ℝ → ℂ) (t - c) = 1 := by
    filter_upwards [hpi] with t htpi hmem
    have hIoo : t ∈ Set.Ioo b Real.pi := ⟨hmem.1, lt_of_le_of_ne hmem.2 htpi⟩
    rw [Set.indicator_of_mem (h1 hIoo), Set.indicator_of_mem (h2 t hIoo)]
    simp
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hae,
    ← intervalIntegral.integral_of_le hb]
  simp

/-- Standing-assumption Dirac potential counterexample at $(a_1, a_2) = (3\pi / 8, \pi / 2) \in
\mathrm{delayRegionR1}$ and $x = 3\pi / 4 \in (a_2, \pi)$ showing that replacing `recoveryB2` by
`(1 / 2) * recoveryB2` in the second-potential recovery identity does not recover `potEntry2 Q x`.
-/
theorem potEntry2_second_ne_half_recoveryB2 :
    let a₁ : ℝ := 3 * Real.pi / 8
    let a₂ : ℝ := Real.pi / 2
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      diracPotentialMatrix 0 ((Set.Ioo a₁ Real.pi).indicator 1)
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
    let x : ℝ := 3 * Real.pi / 4
    (a₁, a₂) ∈ delayRegionR1 ∧ IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      x ∈ Set.Ioo a₂ Real.pi ∧
      (kernelG P Q a₁ a₂ 0 (x - a₂ / 2) + kernelG P Q a₁ a₂ 1 (x - a₂ / 2)) / 2 +
        (1 / 2 : ℂ) *
          recoveryB2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₂ / 2) ≠
        potEntry2 Q x := by
  dsimp only
  have hpi := Real.pi_pos
  have hx : 3 * Real.pi / 4 ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨mem_delayRegionR1_three_eighths_half, isDiracPotential_indicator_one _,
    IsDiracPotential.zero _, hx, ?_⟩
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    diracPotentialMatrix 0 ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1)
  have hrec := potEntry2_second_eq_recovery P 0 (a₁ := 3 * Real.pi / 8)
    (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 8) hx
  intro hfalse
  have hB2_zero : recoveryB2 (potEntry1 P) (potEntry2 P) (potEntry1 0) (potEntry2 0)
      (3 * Real.pi / 8) (Real.pi / 2) (3 * Real.pi / 4 - (Real.pi / 2) / 2) = 0 := by
    linear_combination -2 * hrec - 2 * hfalse
  have hy_eq : 3 * Real.pi / 4 - (Real.pi / 2) / 2 = Real.pi / 2 := by ring
  rw [hy_eq] at hB2_zero
  have hy_mem : Real.pi / 2 ∈ Set.Ioo (3 * Real.pi / 8) (Real.pi - 3 * Real.pi / 8) :=
    ⟨by linarith, by linarith⟩
  have hy_not : Real.pi / 2 ∉ Set.Ioo (Real.pi / 2) (Real.pi - Real.pi / 2) :=
    fun hm ↦ lt_irrefl _ hm.1
  rw [recoveryB2_of_mem_of_notMem _ _ _ _ _ _ hy_mem hy_not] at hB2_zero
  simp only [P, potEntry1_diracPotentialMatrix, potEntry2_diracPotentialMatrix, alpha1_zero_left,
    zero_add] at hB2_zero
  rw [alpha1_def, integral_indicator_one_mul (by linarith)
    (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)] at hB2_zero
  have hpos : (0 : ℝ) < Real.pi - (Real.pi / 2 + 3 * Real.pi / 8) := by linarith
  exact ne_of_gt hpos (Complex.ofReal_eq_zero.mp hB2_zero)

/-- Standing-assumption Dirac potential counterexample at $(a_1, a_2) = (3\pi / 8, \pi / 2) \in
\mathrm{delayRegionR1}$ and $x = 11\pi / 16 \in (a_1, \pi)$ showing that replacing `recoveryA2` by
`(1 / 2) * recoveryA2` in the first-potential recovery identity does not recover `potEntry2 P x`. -/
theorem potEntry2_ne_half_recoveryA2 :
    let a₁ : ℝ := 3 * Real.pi / 8
    let a₂ : ℝ := Real.pi / 2
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      diracPotentialMatrix 0 ((Set.Ioo a₁ Real.pi).indicator 1)
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      diracPotentialMatrix 0 ((Set.Ioo a₂ Real.pi).indicator 1)
    let x : ℝ := 11 * Real.pi / 16
    (a₁, a₂) ∈ delayRegionR1 ∧ IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      x ∈ Set.Ioo a₁ Real.pi ∧
      (kernelG P Q a₁ a₂ 0 (x - a₁ / 2) - kernelG P Q a₁ a₂ 1 (x - a₁ / 2)) / 2 +
        (1 / 2 : ℂ) *
          recoveryA2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q) a₁ a₂ (x - a₁ / 2) ≠
        potEntry2 P x := by
  dsimp only
  have hpi := Real.pi_pos
  have hx : 11 * Real.pi / 16 ∈ Set.Ioo (3 * Real.pi / 8) Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨mem_delayRegionR1_three_eighths_half, isDiracPotential_indicator_one _,
    isDiracPotential_indicator_one _, hx, ?_⟩
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    diracPotentialMatrix 0 ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1)
  let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    diracPotentialMatrix 0 ((Set.Ioo (Real.pi / 2) Real.pi).indicator 1)
  have hrec := potEntry2_eq_recovery P Q (3 * Real.pi / 8) (Real.pi / 2) hx
  intro hfalse
  have hA2_zero : recoveryA2 (potEntry1 P) (potEntry2 P) (potEntry1 Q) (potEntry2 Q)
      (3 * Real.pi / 8) (Real.pi / 2) (11 * Real.pi / 16 - (3 * Real.pi / 8) / 2) = 0 := by
    linear_combination -2 * hrec - 2 * hfalse
  have hy_eq : 11 * Real.pi / 16 - (3 * Real.pi / 8) / 2 = Real.pi / 2 := by ring
  rw [hy_eq] at hA2_zero
  have hy_mem : Real.pi / 2 ∈ Set.Ioo ((3 * Real.pi / 8 + Real.pi / 2) / 2)
      (Real.pi - (3 * Real.pi / 8 + Real.pi / 2) / 2) := ⟨by linarith, by linarith⟩
  rw [recoveryA2_of_mem _ _ _ _ _ _ hy_mem] at hA2_zero
  simp only [P, Q, potEntry1_diracPotentialMatrix, potEntry2_diracPotentialMatrix,
    alpha12PQ_zero_left, alpha12QP_zero_left, zero_add, add_zero] at hA2_zero
  have hPQ : alpha12PQ ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1)
      ((Set.Ioo (Real.pi / 2) Real.pi).indicator 1) (3 * Real.pi / 8) (Real.pi / 2)
      (Real.pi / 2) = ↑(Real.pi - (Real.pi / 2 + (3 * Real.pi / 8 + Real.pi / 2) / 2)) := by
    rw [alpha12PQ_def]
    simpa only [sub_sub] using integral_indicator_one_mul (by linarith)
      (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hQP : alpha12QP ((Set.Ioo (Real.pi / 2) Real.pi).indicator 1)
      ((Set.Ioo (3 * Real.pi / 8) Real.pi).indicator 1) (3 * Real.pi / 8) (Real.pi / 2)
      (Real.pi / 2) = ↑(Real.pi - (Real.pi / 2 + (3 * Real.pi / 8 + Real.pi / 2) / 2)) := by
    rw [alpha12QP_def]
    simpa only [sub_sub] using integral_indicator_one_mul (by linarith)
      (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [hPQ, hQP, ← Complex.ofReal_add] at hA2_zero
  have hpos : (0 : ℝ) <
      Real.pi - (Real.pi / 2 + (3 * Real.pi / 8 + Real.pi / 2) / 2) +
        (Real.pi - (Real.pi / 2 + (3 * Real.pi / 8 + Real.pi / 2) / 2)) := by linarith
  exact ne_of_gt hpos (Complex.ofReal_eq_zero.mp hA2_zero)

/-- Boundary delay pair $(\pi / 2, \pi / 3)$ belonging to `delayRegionS \ delayRegionS1` while
satisfying $a_2 = \pi / 3$ rather than $\pi / 3 < a_2$. -/
theorem mem_delayRegionS_sdiff_delayRegionS1_not_lt :
    (Real.pi / 2, Real.pi / 3) ∈ delayRegionS \ delayRegionS1 ∧
      ¬ (Real.pi / 3 < (Real.pi / 2, Real.pi / 3).2) := by
  rw [← delayRegionS2_def, mem_delayRegionS2_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨le_rfl, by linarith, by linarith, by linarith⟩, lt_irrefl _⟩

end Papers.arxiv_2308_08439
