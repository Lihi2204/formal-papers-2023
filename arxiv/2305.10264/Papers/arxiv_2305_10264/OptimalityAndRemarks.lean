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

public import Papers.arxiv_2305_10264.MainTheorem
public import Papers.arxiv_2305_10264.BlockElimination

/-!
# Optimality of `C_2` (Theorem 4) and Spectrum Remarks (Remarks 12–14)

This module formalizes Sections 4 and 5 of Viktoria Rudykh and Nikita Shulga, *Difference of
irrationality measure functions* (`arXiv:2305.10264`):
- **Theorem 4 (`\label{optimality}`)**: optimality of `C_2 = √(√2 + 1) - 1` as the infimum of
  `C_{θ,ω}` over pairs `(θ, ω)` with `θ ~_CF ω ~_CF √2` (`θ ± ω ∉ ℤ`), together with the
  irrationality-degree and `277 / 500` block-elimination obstruction showing that
  `C_2 < C_{θ,ω}` strictly for every pair of irrationals `(θ, ω)` with `θ ± ω ∉ ℤ` and at
  least one of `θ, ω` not equivalent to `Real.goldenRatio`.
- **Remark 12 (`\label{remark1}`)**: density of `{C_{θ,ω} : θ ~_CF ω ~_CF √2, θ ± ω ∉ ℤ}` in
  `[C_2, √2)`, and countability (versus uncountability of `[C_2, √2)`) via `ℚ(√2)`.
- **Remark 13 (`\label{remark2}`)**: density of `{C_{α,β} : α ~_CF β ~_CF τ, α ± β ∉ ℤ}` in
  `[C_1, τ - 1)`, countability via `ℚ(√5)`, and existence of `α ~_CF β ~_CF τ` and
  `θ ~_CF ω ~_CF √2` with `C_{α,β} > C_{θ,ω}`.
- **Remark 14 (`\label{remark3}`)**: for every `α ~_CF τ` and `β ~_CF √2`,
  `C_{α,β} ≥ τ - 1 > C_{α',β'}` for every pair `α' ~_CF β' ~_CF τ` with `α' ± β' ∉ ℤ`.

## Main declarations

- `forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt`: **Theorem 4** (`\label{optimality}`,
  `\eqref{keps}`): for every `ε > 0`, there exists `ω ~_CF √2` with `(√2 + 1) ± ω ∉ ℤ`,
  `|ψ_{√2+1}(t) - ψ_ω(t)| ≤ (C_2 + ε) min(ψ_{√2+1}(t), ψ_ω(t))` for large `t`, and
  `C_{√2+1, ω} < ENNReal.ofReal (C_2 + ε)`.
- `irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio`,
  `not_theorem4_optimality`: strict inequality `ENNReal.ofReal C_2 < C_{θ,ω}` for all irrational
  `θ, ω` with `θ ± ω ∉ ℤ` and at least one not equivalent to `τ`, and full unrestricted disproof
  of literal exact attainment `C_{θ,ω} = C_2` in Theorem 4 (`\label{optimality}`).
- `exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two`,
  `irrationalitySilverConst_lt_irrationalityDiffConst_of_isCFEquiv_sqrt_two`: exact value
  `C_{θ,ω} = max(ρ, (√2+1)/ρ) - 1 ∈ (C_2, √2) ∩ ℚ(√2)` for every `θ ~_CF ω ~_CF √2` with
  `θ ± ω ∉ ℤ`.
- `dense_irrationalityDiffConst_in_Ico_sqrt_two`,
  `not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two`: **Remark 12** (`\label{remark1}`).
- `dense_irrationalityDiffConst_in_Ico_goldenRatio`,
  `not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio`,
  `exists_isCFEquiv_goldenRatio_gt_isCFEquiv_sqrt_two`: **Remark 13** (`\label{remark2}`).
- `le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two`,
  `irrationalityDiffConst_gt_of_isCFEquiv_goldenRatio_sqrt_two`: **Remark 14**
  (`\label{remark3}`).

## Source correspondence

In `main.tex` (`arXiv:2305.10264`):
- `\label{optimality}`, `\eqref{keps}`:
  `forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt`,
  `exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two`,
  `irrationalitySilverConst_lt_irrationalityDiffConst_of_isCFEquiv_sqrt_two`,
  `irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio`,
  `not_theorem4_optimality`.
- `\label{remark1}`: `dense_irrationalityDiffConst_in_Ico_sqrt_two`,
  `not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two`, `not_remark1_sqrt_two`.
- `\label{remark2}`: `dense_irrationalityDiffConst_in_Ico_goldenRatio`,
  `not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio`, `not_remark2_goldenRatio`,
  `exists_isCFEquiv_goldenRatio_gt_isCFEquiv_sqrt_two`.
- `\label{remark3}`:
  `forall_exists_irrationalityMeasureFun_diff_ge_of_isCFEquiv_goldenRatio_sqrt_two`,
  `le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two`,
  `irrationalityDiffConst_gt_of_isCFEquiv_goldenRatio_sqrt_two`.

## Formalization notes

- **Theorem 4 (`\label{optimality}`, `\eqref{keps}`, `main.tex:487-492`, `1108-1180`)**:
  the Section 4 construction of $(\sqrt{2}+1, \omega)$ with $\omega \sim_c \sqrt{2}$ establishes
  `\eqref{keps}` for every $\varepsilon > 0$ (`forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt`).
  Conversely, combining `BlockElimination` at threshold $277/500 > C_2$, Remark 14
  ($C_{\alpha,\beta} \ge \tau - 1 > 277/500$ for mixed $(\tau, \sqrt{2})$ pairs), and the
  $\mathbb{Q}(\sqrt{2})$ irrationality obstruction
  (`not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq`),
  `irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio` and
  `not_theorem4_optimality` prove unconditionally that no pair $(\theta,\omega)$ with
  $\theta\pm\omega \notin \mathbb{Z}$ and at least one not equivalent to $\tau$ attains
  $C_{\theta,\omega} = C_2$.
- **Remarks 12–13 (`\label{remark1}`, `\label{remark2}`)**: `not_remark1_sqrt_two`,
  `not_remark2_goldenRatio`, and the non-surjectivity / left-endpoint theorems refute literal
  attainment across the uncountable half-open intervals $[C_2, \sqrt{2})$ and $[C_1, \tau - 1)$,
  while `dense_irrationalityDiffConst_in_Ico_sqrt_two` and
  `dense_irrationalityDiffConst_in_Ico_goldenRatio` establish dense countable realization in
  $\mathbb{Q}(\sqrt{2})$ and $\mathbb{Q}(\sqrt{5})$.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2305_10264

open Real Dynamics

/-! ### 1. Exact value of `C_{θ,ω}` in `ℚ(√2)` and Theorem 4 (`\label{optimality}`) -/

/-- Exact value of `irrationalityDiffConst θ ω` for any two real numbers `θ` and `ω`
continued-fraction tail equivalent to `√2` with `θ ± ω ∉ ℤ`: there exists
`C ∈ Set.Ioo C_2 (√2)` belonging to `ℚ(√2)` such that `C_{θ,ω} = ENNReal.ofReal C`. -/
theorem exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two {θ ω : ℝ}
    (hθ : IsCFEquiv θ (√2)) (hω : IsCFEquiv ω (√2)) (hne : ∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) :
    ∃ C ∈ Set.Ioo irrationalitySilverConst (√2),
      (∃ p q : ℚ, C = p + q * √2) ∧
      irrationalityDiffConst θ ω = ENNReal.ofReal C := by
  have hirrθ : Irrational θ := hθ.irrational_iff.mpr irrational_sqrt_two
  obtain ⟨ρ, _, hup, _, hlow, _, hrat, hlo, hhi⟩ :=
    exists_asymptotic_ratio_of_isCFEquiv_sqrt_two hθ hω hne
  set C := max ρ ((√2 + 1) / ρ) - 1
  have hC_mem : C ∈ Set.Ioo irrationalitySilverConst (√2) := by
    rw [irrationalitySilverConst_def]; exact ⟨hlo, hhi⟩
  refine ⟨C, hC_mem, hrat, le_antisymm (irrationalityDiffConst_le_of_eventually_le hirrθ hup) ?_⟩
  exact le_irrationalityDiffConst_of_infinite hlow

/-- Strict inequality `ENNReal.ofReal C_2 < irrationalityDiffConst θ ω` for every pair `(θ, ω)`
with `θ ~_CF √2`, `ω ~_CF √2`, and `θ ± ω ∉ ℤ`. -/
theorem irrationalitySilverConst_lt_irrationalityDiffConst_of_isCFEquiv_sqrt_two {θ ω : ℝ}
    (hθ : IsCFEquiv θ (√2)) (hω : IsCFEquiv ω (√2)) (hne : ∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) :
    ENNReal.ofReal irrationalitySilverConst < irrationalityDiffConst θ ω := by
  obtain ⟨C, ⟨hlo, _⟩, _, hC_eq⟩ :=
    exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two hθ hω hne
  have hC_pos : 0 < C := irrationalitySilverConst_pos.trans hlo
  rw [hC_eq, ENNReal.ofReal_lt_ofReal_iff hC_pos]
  exact hlo

/-- **Theorem 4 (`\label{optimality}`, `\eqref{keps}` — optimality of `C_2`)**: setting
`θ = √2 + 1`, for every `ε > 0` there exists `ω : ℝ` continued-fraction tail equivalent to `√2`
such that `θ ± ω ∉ ℤ`, neither `θ` nor `ω` is tail equivalent to `Real.goldenRatio`,
`|ψ_θ(t) - ψ_ω(t)| ≤ (C_2 + ε) * min (ψ_θ(t)) (ψ_ω(t))` holds for all sufficiently large `t`,
and `ENNReal.ofReal C_2 < irrationalityDiffConst θ ω < ENNReal.ofReal (C_2 + ε)`. -/
theorem forall_eps_exists_isCFEquiv_sqrt_two_diffConst_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : ℝ,
      IsCFEquiv (√2 + 1) (√2) ∧
      IsCFEquiv ω (√2) ∧
      ¬ IsCFEquiv (√2 + 1) goldenRatio ∧
      ¬ IsCFEquiv ω goldenRatio ∧
      (∀ z : ℤ, (√2 + 1) + ω ≠ z ∧ (√2 + 1) - ω ≠ z) ∧
      (∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
        |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
          (irrationalitySilverConst + ε) *
            min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t)) ∧
      ENNReal.ofReal irrationalitySilverConst < irrationalityDiffConst (√2 + 1) ω ∧
      irrationalityDiffConst (√2 + 1) ω < ENNReal.ofReal (irrationalitySilverConst + ε) := by
  have hθ_eq : IsCFEquiv (√2 + 1) (√2) := isCFEquiv_sqrt_two_add_one_sqrt_two
  have hθ_not_φ : ¬ IsCFEquiv (√2 + 1) goldenRatio := fun h ↦
    not_isCFEquiv_goldenRatio_sqrt_two (h.symm.trans hθ_eq)
  have hC2_mem : irrationalitySilverConst ∈ Set.Ico (√(√2 + 1) - 1) (√2) := by
    rw [irrationalitySilverConst_def]
    refine ⟨le_rfl, ?_⟩
    have hlt := irrationalitySilverRatio_lt
    have hK_def : irrationalitySilverRatio = √(√2 + 1) := irrationalitySilverRatio_def
    linarith [show (1 : ℝ) < √2 by
      rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two]
  obtain ⟨ω, C, hω_eq, hne, hC_close, ⟨T₀, hT₀, hup⟩, _⟩ :=
    exists_isCFEquiv_sqrt_two_approx_const hC2_mem (half_pos hε)
  have hω_not_φ : ¬ IsCFEquiv ω goldenRatio := fun h ↦
    not_isCFEquiv_goldenRatio_sqrt_two (h.symm.trans hω_eq)
  have hirrθ : Irrational (√2 + 1) := hθ_eq.irrational_iff.mpr irrational_sqrt_two
  have hC_lt_half : C < irrationalitySilverConst + ε / 2 := by
    have := (abs_lt.mp hC_close).2
    linarith
  have hup_half : ∀ t : ℝ, T₀ ≤ t →
      |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
        (irrationalitySilverConst + ε / 2) *
          min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) := fun t ht ↦ by
    have hmin := le_min (irrationalityMeasureFun_nonneg (√2 + 1) t)
      (irrationalityMeasureFun_nonneg ω t)
    exact (hup t ht).trans (mul_le_mul_of_nonneg_right hC_lt_half.le hmin)
  have hup_eps : ∀ t : ℝ, T₀ ≤ t →
      |(√2 + 1).irrationalityMeasureFun t - ω.irrationalityMeasureFun t| ≤
        (irrationalitySilverConst + ε) *
          min ((√2 + 1).irrationalityMeasureFun t) (ω.irrationalityMeasureFun t) := fun t ht ↦ by
    have hmin := le_min (irrationalityMeasureFun_nonneg (√2 + 1) t)
      (irrationalityMeasureFun_nonneg ω t)
    exact (hup_half t ht).trans (mul_le_mul_of_nonneg_right (by linarith) hmin)
  have hle_ofReal : irrationalityDiffConst (√2 + 1) ω ≤
      ENNReal.ofReal (irrationalitySilverConst + ε / 2) :=
    irrationalityDiffConst_le_of_eventually_le hirrθ ⟨T₀, hT₀, hup_half⟩
  obtain ⟨C₀, ⟨hlo₀, _⟩, _, hC₀_eq⟩ :=
    exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two hθ_eq hω_eq hne
  have hC₀_lt : C₀ < irrationalitySilverConst + ε := by
    have h1 : ENNReal.ofReal C₀ ≤ ENNReal.ofReal (irrationalitySilverConst + ε / 2) :=
      hC₀_eq ▸ hle_ofReal
    have h2 : C₀ ≤ irrationalitySilverConst + ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [irrationalitySilverConst_pos])).mp h1
    linarith
  refine ⟨ω, hθ_eq, hω_eq, hθ_not_φ, hω_not_φ, hne, ⟨T₀, hT₀, hup_eps⟩,
    irrationalitySilverConst_lt_irrationalityDiffConst_of_isCFEquiv_sqrt_two hθ_eq hω_eq hne, ?_⟩
  rw [hC₀_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith [irrationalitySilverConst_pos])]
  exact hC₀_lt

/-! ### 2. Remarks 12 & 13 (`\label{remark1}`, `\label{remark2}`): dense countable spectra -/

/-- **Remark 12 (`\label{remark1}`, dense realization in `[C_2, √2)`)**: for every target
`C_2' ∈ Set.Ico C_2 (√2)` and every `δ > 0`, there exist `ω : ℝ` with `ω ~_CF √2`,
`(√2 + 1) ± ω ∉ ℤ`, and `C ∈ Set.Ioo C_2 (√2) ∩ ℚ(√2)` with `|C - C_2'| < δ` and
`irrationalityDiffConst (√2 + 1) ω = ENNReal.ofReal C`. -/
theorem dense_irrationalityDiffConst_in_Ico_sqrt_two {C₂' : ℝ}
    (hC₂' : C₂' ∈ Set.Ico irrationalitySilverConst (√2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ω C : ℝ,
      IsCFEquiv ω (√2) ∧
      (∀ z : ℤ, (√2 + 1) + ω ≠ z ∧ (√2 + 1) - ω ≠ z) ∧
      C ∈ Set.Ioo irrationalitySilverConst (√2) ∧
      (∃ p q : ℚ, C = p + q * √2) ∧
      |C - C₂'| < δ ∧
      irrationalityDiffConst (√2 + 1) ω = ENNReal.ofReal C := by
  have hθ_eq : IsCFEquiv (√2 + 1) (√2) := isCFEquiv_sqrt_two_add_one_sqrt_two
  have hirrθ : Irrational (√2 + 1) := hθ_eq.irrational_iff.mpr irrational_sqrt_two
  have hC₂'_mem : C₂' ∈ Set.Ico (√(√2 + 1) - 1) (√2) := by
    rwa [← irrationalitySilverConst_def]
  obtain ⟨ω, C, hω_eq, hne, hC_close, hup, hlow⟩ :=
    exists_isCFEquiv_sqrt_two_approx_const hC₂'_mem hδ
  have hC_eq : irrationalityDiffConst (√2 + 1) ω = ENNReal.ofReal C :=
    le_antisymm (irrationalityDiffConst_le_of_eventually_le hirrθ hup)
      (le_irrationalityDiffConst_of_infinite hlow)
  obtain ⟨C₀, hC₀_mem, hrat, hC₀_eq⟩ :=
    exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two hθ_eq hω_eq hne
  have hC_pos : 0 < C := by
    have h1 : ENNReal.ofReal C₀ = ENNReal.ofReal C := hC₀_eq.symm.trans hC_eq
    have hC₀_pos : 0 < C₀ := irrationalitySilverConst_pos.trans hC₀_mem.1
    have hC_eq_C₀ : C = C₀ := (ENNReal.ofReal_eq_ofReal_iff hC₀_pos.le (by
      by_contra! hneg; simp [ENNReal.ofReal_of_nonpos hneg.le] at h1; linarith)).mp h1 |>.symm
    linarith
  have hC_eq_C₀ : C = C₀ := by
    have h1 : ENNReal.ofReal C = ENNReal.ofReal C₀ := hC_eq.symm.trans hC₀_eq
    exact (ENNReal.ofReal_eq_ofReal_iff hC_pos.le
      (irrationalitySilverConst_pos.trans hC₀_mem.1).le).mp h1
  subst hC_eq_C₀
  exact ⟨ω, C, hω_eq, hne, hC₀_mem, hrat, hC_close, hC_eq⟩

/-- **Remark 12 (`\label{remark1}`, countability obstruction)**: the set of real constants
`C' ∈ Set.Ico C_2 (√2)` realized as `irrationalityDiffConst θ ω = ENNReal.ofReal C'` for some
`θ ~_CF ω ~_CF √2` (`θ ± ω ∉ ℤ`) is countable, and therefore cannot equal the uncountable
interval `Set.Ico C_2 (√2)`. -/
theorem not_surjective_irrationalityDiffConst_isCFEquiv_sqrt_two :
    {C' ∈ Set.Ico irrationalitySilverConst (√2) |
      ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
        (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
        irrationalityDiffConst θ ω = ENNReal.ofReal C'}.Countable ∧
    {C' ∈ Set.Ico irrationalitySilverConst (√2) |
      ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
        (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
        irrationalityDiffConst θ ω = ENNReal.ofReal C'} ≠
      Set.Ico irrationalitySilverConst (√2) := by
  have hsub : {C' ∈ Set.Ico irrationalitySilverConst (√2) |
      ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
        (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
        irrationalityDiffConst θ ω = ENNReal.ofReal C'} ⊆
      Set.range (fun p : ℚ × ℚ ↦ (p.1 : ℝ) + (p.2 : ℝ) * √2) := by
    rintro C' ⟨⟨hlo, _⟩, θ, ω, hθ, hω, hne, hC'_eq⟩
    obtain ⟨C₀, ⟨hlo₀, _⟩, ⟨p, q, rfl⟩, hC₀_eq⟩ :=
      exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_sqrt_two hθ hω hne
    have hC'_pos : 0 < C' := irrationalitySilverConst_pos.trans_le hlo
    have hC₀_pos : 0 < (p : ℝ) + (q : ℝ) * √2 := irrationalitySilverConst_pos.trans hlo₀
    have heq : C' = (p : ℝ) + (q : ℝ) * √2 :=
      (ENNReal.ofReal_eq_ofReal_iff hC'_pos.le hC₀_pos.le).mp (hC'_eq.symm.trans hC₀_eq)
    exact ⟨(p, q), heq.symm⟩
  have hcnt : {C' ∈ Set.Ico irrationalitySilverConst (√2) |
      ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
        (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
        irrationalityDiffConst θ ω = ENNReal.ofReal C'}.Countable :=
    (Set.countable_range _).mono hsub
  refine ⟨hcnt, fun heq ↦ ?_⟩
  have hunc := not_countable_Ico_sqrt_two_consts
  rw [← irrationalitySilverConst_def] at hunc
  exact hunc (heq ▸ hcnt)

/-- Explicit disproof of exact endpoint attainment `C_{θ,ω} = C_2` within the `√2` equivalence
class (Section 4 / `main.tex:1183`). -/
theorem not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq :
    ¬ ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
      (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
      irrationalityDiffConst θ ω = ENNReal.ofReal irrationalitySilverConst := by
  rintro ⟨θ, ω, hθ, hω, hne, heq⟩
  exact (irrationalitySilverConst_lt_irrationalityDiffConst_of_isCFEquiv_sqrt_two hθ hω hne).ne'
    heq

/-- Explicit disproof of the literal surjectivity statement of Remark 12 (`\label{remark1}`,
`main.tex:1184-1190`). -/
theorem not_remark1_sqrt_two :
    ¬ ∀ C₂' ∈ Set.Ico irrationalitySilverConst (√2),
      ∃ θ ω : ℝ, IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
        (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
        irrationalityDiffConst θ ω = ENNReal.ofReal C₂' := by
  intro hall
  have hmem : irrationalitySilverConst ∈ Set.Ico irrationalitySilverConst (√2) := by
    refine ⟨le_rfl, ?_⟩
    have hlt := irrationalitySilverRatio_lt
    have hK_def : irrationalitySilverRatio = √(√2 + 1) := irrationalitySilverRatio_def
    rw [irrationalitySilverConst_def]
    linarith [show (1 : ℝ) < √2 by
      rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two]
  exact not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq (hall _ hmem)

/-- Exact value of `irrationalityDiffConst α β` for any two real numbers `α` and `β`
continued-fraction tail equivalent to `Real.goldenRatio` with `α ± β ∉ ℤ`: there exists
`C ∈ Set.Ioo C_1 (τ - 1)` belonging to `ℚ(√5)` such that `C_{α,β} = ENNReal.ofReal C`. -/
theorem exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β goldenRatio)
    (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    ∃ C ∈ Set.Ioo irrationalityGoldenConst (goldenRatio - 1),
      (∃ p q : ℚ, C = p + q * √5) ∧
      irrationalityDiffConst α β = ENNReal.ofReal C := by
  have hirrα : Irrational α := hα.irrational_iff.mpr goldenRatio_irrational
  obtain ⟨ρ, _, hup, _, hlow, _, hrat, hlo, hhi⟩ :=
    exists_asymptotic_ratio_of_isCFEquiv_goldenRatio hα hβ hne
  set C := max ρ (goldenRatio / ρ) - 1
  have hC_mem : C ∈ Set.Ioo irrationalityGoldenConst (goldenRatio - 1) := by
    rw [irrationalityGoldenConst_def]; exact ⟨hlo, hhi⟩
  refine ⟨C, hC_mem, hrat, le_antisymm (irrationalityDiffConst_le_of_eventually_le hirrα hup) ?_⟩
  exact le_irrationalityDiffConst_of_infinite hlow

/-- Strict inequality `ENNReal.ofReal C_1 < irrationalityDiffConst α β` for every pair `(α, β)`
with `α ~_CF τ`, `β ~_CF τ`, and `α ± β ∉ ℤ`. -/
theorem irrationalityGoldenConst_lt_irrationalityDiffConst_of_isCFEquiv_goldenRatio {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β goldenRatio)
    (hne : ∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) :
    ENNReal.ofReal irrationalityGoldenConst < irrationalityDiffConst α β := by
  obtain ⟨C, ⟨hlo, _⟩, _, hC_eq⟩ :=
    exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio hα hβ hne
  have hC_pos : 0 < C := irrationalityGoldenConst_pos.trans hlo
  rw [hC_eq, ENNReal.ofReal_lt_ofReal_iff hC_pos]
  exact hlo

/-- **Remark 13 (`\label{remark2}`, dense realization in `[C_1, τ - 1)`)**: for every target
`C_1' ∈ Set.Ico C_1 (τ - 1)` and every `δ > 0`, there exist `β : ℝ` with `β ~_CF τ`,
`τ ± β ∉ ℤ`, and `C ∈ Set.Ioo C_1 (τ - 1) ∩ ℚ(√5)` with `|C - C_1'| < δ` and
`irrationalityDiffConst τ β = ENNReal.ofReal C`. -/
theorem dense_irrationalityDiffConst_in_Ico_goldenRatio {C₁' : ℝ}
    (hC₁' : C₁' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β C : ℝ,
      IsCFEquiv β goldenRatio ∧
      (∀ z : ℤ, goldenRatio + β ≠ z ∧ goldenRatio - β ≠ z) ∧
      C ∈ Set.Ioo irrationalityGoldenConst (goldenRatio - 1) ∧
      (∃ p q : ℚ, C = p + q * √5) ∧
      |C - C₁'| < δ ∧
      irrationalityDiffConst goldenRatio β = ENNReal.ofReal C := by
  have hα_eq : IsCFEquiv goldenRatio goldenRatio := IsCFEquiv.refl goldenRatio
  have hirrα : Irrational goldenRatio := goldenRatio_irrational
  have hC₁'_mem : C₁' ∈ Set.Ico (√goldenRatio - 1) (goldenRatio - 1) := by
    rwa [← irrationalityGoldenConst_def]
  obtain ⟨β, C, hβ_eq, hne, hC_close, hup, hlow⟩ :=
    exists_isCFEquiv_goldenRatio_approx_const hC₁'_mem hδ
  have hC_eq : irrationalityDiffConst goldenRatio β = ENNReal.ofReal C :=
    le_antisymm (irrationalityDiffConst_le_of_eventually_le hirrα hup)
      (le_irrationalityDiffConst_of_infinite hlow)
  obtain ⟨C₀, hC₀_mem, hrat, hC₀_eq⟩ :=
    exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio hα_eq hβ_eq hne
  have hC_pos : 0 < C := by
    have h1 : ENNReal.ofReal C₀ = ENNReal.ofReal C := hC₀_eq.symm.trans hC_eq
    have hC₀_pos : 0 < C₀ := irrationalityGoldenConst_pos.trans hC₀_mem.1
    have hC_eq_C₀ : C = C₀ := (ENNReal.ofReal_eq_ofReal_iff hC₀_pos.le (by
      by_contra! hneg; simp [ENNReal.ofReal_of_nonpos hneg.le] at h1; linarith)).mp h1 |>.symm
    linarith
  have hC_eq_C₀ : C = C₀ := by
    have h1 : ENNReal.ofReal C = ENNReal.ofReal C₀ := hC_eq.symm.trans hC₀_eq
    exact (ENNReal.ofReal_eq_ofReal_iff hC_pos.le
      (irrationalityGoldenConst_pos.trans hC₀_mem.1).le).mp h1
  subst hC_eq_C₀
  exact ⟨β, C, hβ_eq, hne, hC₀_mem, hrat, hC_close, hC_eq⟩

/-- **Remark 13 (`\label{remark2}`, countability obstruction)**: the set of real constants
`C' ∈ Set.Ico C_1 (τ - 1)` realized as `irrationalityDiffConst α β = ENNReal.ofReal C'` for some
`α ~_CF β ~_CF τ` (`α ± β ∉ ℤ`) is countable, and therefore cannot equal the uncountable
interval `Set.Ico C_1 (τ - 1)`. -/
theorem not_surjective_irrationalityDiffConst_isCFEquiv_goldenRatio :
    {C' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1) |
      ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
        (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
        irrationalityDiffConst α β = ENNReal.ofReal C'}.Countable ∧
    {C' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1) |
      ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
        (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
        irrationalityDiffConst α β = ENNReal.ofReal C'} ≠
      Set.Ico irrationalityGoldenConst (goldenRatio - 1) := by
  have hsub : {C' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1) |
      ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
        (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
        irrationalityDiffConst α β = ENNReal.ofReal C'} ⊆
      Set.range (fun p : ℚ × ℚ ↦ (p.1 : ℝ) + (p.2 : ℝ) * √5) := by
    rintro C' ⟨⟨hlo, _⟩, α, β, hα, hβ, hne, hC'_eq⟩
    obtain ⟨C₀, ⟨hlo₀, _⟩, ⟨p, q, rfl⟩, hC₀_eq⟩ :=
      exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio hα hβ hne
    have hC'_pos : 0 < C' := irrationalityGoldenConst_pos.trans_le hlo
    have hC₀_pos : 0 < (p : ℝ) + (q : ℝ) * √5 := irrationalityGoldenConst_pos.trans hlo₀
    have heq : C' = (p : ℝ) + (q : ℝ) * √5 :=
      (ENNReal.ofReal_eq_ofReal_iff hC'_pos.le hC₀_pos.le).mp (hC'_eq.symm.trans hC₀_eq)
    exact ⟨(p, q), heq.symm⟩
  have hcnt : {C' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1) |
      ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
        (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
        irrationalityDiffConst α β = ENNReal.ofReal C'}.Countable :=
    (Set.countable_range _).mono hsub
  refine ⟨hcnt, fun heq ↦ ?_⟩
  have hunc := not_countable_Ico_goldenRatio_consts
  rw [← irrationalityGoldenConst_def] at hunc
  exact hunc (heq ▸ hcnt)

/-- Explicit disproof of exact endpoint attainment `C_{α,β} = C_1` within the `Real.goldenRatio`
equivalence class. -/
theorem not_exists_isCFEquiv_goldenRatio_irrationalityDiffConst_eq :
    ¬ ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
      (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
      irrationalityDiffConst α β = ENNReal.ofReal irrationalityGoldenConst := by
  rintro ⟨α, β, hα, hβ, hne, heq⟩
  exact (irrationalityGoldenConst_lt_irrationalityDiffConst_of_isCFEquiv_goldenRatio
    hα hβ hne).ne' heq

/-- Explicit disproof of the literal surjectivity statement of Remark 13 (`\label{remark2}`,
`main.tex:1219-1235`). -/
theorem not_remark2_goldenRatio :
    ¬ ∀ C₁' ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1),
      ∃ α β : ℝ, IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
        (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
        irrationalityDiffConst α β = ENNReal.ofReal C₁' := by
  intro hall
  have hmem : irrationalityGoldenConst ∈
      Set.Ico irrationalityGoldenConst (goldenRatio - 1) := by
    refine ⟨le_rfl, ?_⟩
    have h1 : irrationalityGoldenConst < irrationalitySilverConst :=
      irrationalityGoldenConst_lt_irrationalitySilverConst
    have h2 : irrationalitySilverConst < goldenRatio - 1 := by
      rw [irrationalitySilverConst_def]
      exact sqrt_sqrt_two_add_one_sub_one_lt_goldenRatio_sub_one
    exact h1.trans h2
  exact not_exists_isCFEquiv_goldenRatio_irrationalityDiffConst_eq (hall _ hmem)

/-- **Remark 13 (`\label{remark2}`, spectrum overlap)**: since `C_2 < τ - 1`, there exist a pair
`α ~_CF β ~_CF τ` (`α ± β ∉ ℤ`) and a pair `θ ~_CF ω ~_CF √2` (`θ ± ω ∉ ℤ`) such that
`irrationalityDiffConst θ ω < irrationalityDiffConst α β`. -/
theorem exists_isCFEquiv_goldenRatio_gt_isCFEquiv_sqrt_two :
    ∃ α β θ ω : ℝ,
      IsCFEquiv α goldenRatio ∧ IsCFEquiv β goldenRatio ∧
      (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
      IsCFEquiv θ (√2) ∧ IsCFEquiv ω (√2) ∧
      (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
      irrationalityDiffConst θ ω < irrationalityDiffConst α β := by
  have hgap : irrationalitySilverConst < goldenRatio - 1 := by
    rw [irrationalitySilverConst_def]
    exact sqrt_sqrt_two_add_one_sub_one_lt_goldenRatio_sub_one
  let δ := (goldenRatio - 1 - irrationalitySilverConst) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hC₂_mem : irrationalitySilverConst ∈ Set.Ico irrationalitySilverConst (√2) := by
    refine ⟨le_rfl, ?_⟩
    have hlt := irrationalitySilverRatio_lt
    have hK_def : irrationalitySilverRatio = √(√2 + 1) := irrationalitySilverRatio_def
    rw [irrationalitySilverConst_def]
    linarith [show (1 : ℝ) < √2 by
      rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two]
  obtain ⟨ω, C_θ, hω_eq, hne_θ, hC_θ_mem, _, hC_θ_close, hC_θ_eq⟩ :=
    dense_irrationalityDiffConst_in_Ico_sqrt_two hC₂_mem hδ
  let C₁_target := goldenRatio - 1 - δ
  have hC₁_mem : C₁_target ∈ Set.Ico irrationalityGoldenConst (goldenRatio - 1) := by
    refine ⟨?_, by dsimp only [C₁_target]; linarith⟩
    have h1 : irrationalityGoldenConst < irrationalitySilverConst :=
      irrationalityGoldenConst_lt_irrationalitySilverConst
    dsimp only [C₁_target, δ]; linarith
  obtain ⟨β, C_α, hβ_eq, hne_α, hC_α_mem, _, hC_α_close, hC_α_eq⟩ :=
    dense_irrationalityDiffConst_in_Ico_goldenRatio hC₁_mem hδ
  refine ⟨goldenRatio, β, √2 + 1, ω, IsCFEquiv.refl goldenRatio, hβ_eq, hne_α,
    isCFEquiv_sqrt_two_add_one_sqrt_two, hω_eq, hne_θ, ?_⟩
  rw [hC_θ_eq, hC_α_eq]
  have hθ_lt : C_θ < irrationalitySilverConst + δ := by
    have := (abs_lt.mp hC_θ_close).2; linarith
  have hα_gt : goldenRatio - 1 - 2 * δ < C_α := by
    have := (abs_lt.mp hC_α_close).1; dsimp only [C₁_target] at this; linarith
  have hC_α_pos : 0 < C_α := irrationalityGoldenConst_pos.trans hC_α_mem.1
  rw [ENNReal.ofReal_lt_ofReal_iff hC_α_pos]
  dsimp only [δ] at hθ_lt hα_gt
  linarith

/-! ### 3. Remark 14 (`\label{remark3}`): mixed pair `α ~_CF τ`, `β ~_CF √2` -/

/-- **Remark 14 (`\label{remark3}`, threshold form)**: for any `α ~_CF τ` and `β ~_CF √2` and
every `T ≥ 1`, there exists `t ≥ T` such that
`(τ - 1) * min (ψ_α(t)) (ψ_β(t)) ≤ |ψ_α(t) - ψ_β(t)|`. -/
theorem forall_exists_irrationalityMeasureFun_diff_ge_of_isCFEquiv_goldenRatio_sqrt_two
    {α β : ℝ} (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) {T : ℝ} (hT : 1 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧
      (goldenRatio - 1) * min (α.irrationalityMeasureFun t) (β.irrationalityMeasureFun t) ≤
        |α.irrationalityMeasureFun t - β.irrationalityMeasureFun t| :=
  (infinite_nat_irrationalityMeasureFun_diff_iff_forall_exists_real α β (goldenRatio - 1)).mp
    (infinite_irrationalityMeasureFun_diff_of_isCFEquiv_goldenRatio_sqrt_two hα hβ) T hT

/-- **Remark 14 (`\label{remark3}`, `C_{α,β}` lower bound)**: for any `α ~_CF τ` and
`β ~_CF √2`, one has `ENNReal.ofReal (τ - 1) ≤ irrationalityDiffConst α β`. -/
theorem le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two
    {α β : ℝ} (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) :
    ENNReal.ofReal (goldenRatio - 1) ≤ irrationalityDiffConst α β :=
  le_irrationalityDiffConst_of_infinite
    (infinite_irrationalityMeasureFun_diff_of_isCFEquiv_goldenRatio_sqrt_two hα hβ)

/-- **Remark 14 (`\label{remark3}`, strict dominance over all golden-ratio pairs)**: for any
`α ~_CF τ` and `β ~_CF √2`, and ANY pair `α' ~_CF β' ~_CF τ`, one has
`irrationalityDiffConst α' β' < irrationalityDiffConst α β`. -/
theorem irrationalityDiffConst_gt_of_isCFEquiv_goldenRatio_sqrt_two
    {α β α' β' : ℝ} (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2))
    (hα' : IsCFEquiv α' goldenRatio) (hβ' : IsCFEquiv β' goldenRatio) :
    irrationalityDiffConst α' β' < irrationalityDiffConst α β := by
  have hφ_sub_pos : 0 < goldenRatio - 1 := by linarith [one_lt_goldenRatio]
  by_cases hne' : ∀ z : ℤ, α' + β' ≠ z ∧ α' - β' ≠ z
  · obtain ⟨C', ⟨_, hhi'⟩, _, hC'_eq⟩ :=
      exists_irrationalityDiffConst_eq_in_Ioo_of_isCFEquiv_goldenRatio hα' hβ' hne'
    calc irrationalityDiffConst α' β'
        = ENNReal.ofReal C' := hC'_eq
      _ < ENNReal.ofReal (goldenRatio - 1) := (ENNReal.ofReal_lt_ofReal_iff hφ_sub_pos).mpr hhi'
      _ ≤ irrationalityDiffConst α β :=
          le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two hα hβ
  · have hsep : ∃ z : ℤ, α' + β' = z ∨ α' - β' = z := by
      obtain ⟨z, hz⟩ := not_forall.mp hne'
      rcases not_and_or.mp hz with h1 | h2
      · exact ⟨z, Or.inl (Classical.not_not.mp h1)⟩
      · exact ⟨z, Or.inr (Classical.not_not.mp h2)⟩
    have hirrα' : Irrational α' := hα'.irrational_iff.mpr goldenRatio_irrational
    rw [irrationalityDiffConst_eq_zero_of_add_or_sub_intCast hirrα' hsep]
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (goldenRatio - 1) := ENNReal.ofReal_pos.mpr hφ_sub_pos
      _ ≤ irrationalityDiffConst α β :=
          le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two hα hβ

/-! ### 4. Unrestricted refutation of exact attainment in Theorem 4 (`\label{optimality}`) -/

private lemma irrationalitySilverRatio_sq_lt_three_halves :
    irrationalitySilverConst < 277 / 500 := by
  rw [irrationalitySilverConst_def, ← irrationalitySilverRatio_def]
  linarith [irrationalitySilverRatio_lt]

private lemma two_hundred_seventy_seven_five_hundredths_lt_goldenRatio_sub_one :
    (277 / 500 : ℝ) < goldenRatio - 1 := by
  have h5 : (2236 / 1000 : ℝ) < √5 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [goldenRatio]
  linarith

/-- Strict lower bound `ENNReal.ofReal C_2 < irrationalityDiffConst θ ω` for **every** pair of
irrational numbers `θ, ω` with `θ ± ω ∉ ℤ` such that at least one of `θ, ω` is not equivalent to
`Real.goldenRatio`. -/
theorem irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio
    {θ ω : ℝ} (hθ : Irrational θ) (hω : Irrational ω) (hsep : ∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z)
    (hnot : ¬ IsCFEquiv θ goldenRatio ∨ ¬ IsCFEquiv ω goldenRatio) :
    ENNReal.ofReal irrationalitySilverConst < irrationalityDiffConst θ ω := by
  by_contra! hle
  have hlt_277 : irrationalityDiffConst θ ω < ENNReal.ofReal (277 / 500) :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      irrationalitySilverRatio_sq_lt_three_halves)
  obtain ⟨hθ_cls, hω_cls⟩ :=
    isCFEquiv_goldenRatio_or_sqrt_two_of_irrationalityDiffConst_lt hθ hω hsep hlt_277
  rcases hθ_cls with hθ_φ | hθ_s2 <;> rcases hω_cls with hω_φ | hω_s2
  · rcases hnot with h1 | h2 <;> [exact h1 hθ_φ; exact h2 hω_φ]
  · have hlb := le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two
      hθ_φ hω_s2
    have hub := lt_of_le_of_lt hlb hlt_277
    have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hub
    linarith [two_hundred_seventy_seven_five_hundredths_lt_goldenRatio_sub_one]
  · have hlb := le_irrationalityDiffConst_goldenRatio_sub_one_of_isCFEquiv_goldenRatio_sqrt_two
      hω_φ hθ_s2
    rw [irrationalityDiffConst_comm] at hlt_277
    have hub := lt_of_le_of_lt hlb hlt_277
    have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hub
    linarith [two_hundred_seventy_seven_five_hundredths_lt_goldenRatio_sub_one]
  · exact not_exists_isCFEquiv_sqrt_two_irrationalityDiffConst_eq
      ⟨θ, ω, hθ_s2, hω_s2, hsep,
        le_antisymm hle (le_irrationalityDiffConst_silverConst hθ hω hsep hnot)⟩

/-- **Unrestricted disproof of literal exact attainment in Theorem 4 (`\label{optimality}`,
`main.tex:487-492`)**: there do not exist irrational numbers `θ, ω : ℝ` with `θ ± ω ∉ ℤ` and
at least one of `θ, ω` not tail equivalent to `Real.goldenRatio` satisfying
`irrationalityDiffConst θ ω = ENNReal.ofReal C_2`. -/
theorem not_theorem4_optimality :
    ¬ ∃ θ ω : ℝ, Irrational θ ∧ Irrational ω ∧
      (∀ z : ℤ, θ + ω ≠ z ∧ θ - ω ≠ z) ∧
      (¬ IsCFEquiv θ goldenRatio ∨ ¬ IsCFEquiv ω goldenRatio) ∧
      irrationalityDiffConst θ ω = ENNReal.ofReal irrationalitySilverConst := by
  rintro ⟨θ, ω, hθ, hω, hsep, hnot, heq⟩
  exact (irrationalitySilverConst_lt_irrationalityDiffConst_of_not_isCFEquiv_goldenRatio
    hθ hω hsep hnot).ne' heq

/-- **Standing-hypothesis non-vacuity witness**: `α = Real.goldenRatio` and `β = √2` satisfy
all standing hypotheses of Theorem 2 (`\label{TheoremBB}`), Main Theorem 3
(`\label{maintheorem}`), and Remark 14 (`\label{remark3}`). -/
theorem exists_standing_pair_goldenRatio_sqrt_two :
    ∃ α β : ℝ, Irrational α ∧ Irrational β ∧ (∀ z : ℤ, α + β ≠ z ∧ α - β ≠ z) ∧
      IsCFEquiv α goldenRatio ∧ IsCFEquiv β (√2) ∧
      (¬ IsCFEquiv α goldenRatio ∨ ¬ IsCFEquiv β goldenRatio) :=
  ⟨goldenRatio, √2, goldenRatio_irrational, irrational_sqrt_two,
    add_ne_intCast_and_sub_ne_intCast_of_isCFEquiv_goldenRatio_sqrt_two
      (IsCFEquiv.refl goldenRatio) (IsCFEquiv.refl (√2)),
    IsCFEquiv.refl goldenRatio, IsCFEquiv.refl (√2),
    Or.inr fun h ↦ not_isCFEquiv_goldenRatio_sqrt_two h.symm⟩

end Papers.arxiv_2305_10264
