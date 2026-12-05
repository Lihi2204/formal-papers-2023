module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.TickSystem

/-!
# Theorem 4.1(ii) Counterexample and Sharp Threshold Dynamics for the Black-Legged Tick FDE

Formalization of the counterexample to the literal formulation of **Theorem 4.1(ii)** in $C_+
\setminus \{0\}$ and the sharp repaired threshold theorem for
`\eqref{ApplE1}` in Section 4 of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction
Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `IsTickActiveHistory`: the sharp active initial-history cone consisting of $\phi \in C_+$ with
  $0 < \phi_1(0) \vee 0 < \phi_2(0) \vee (\exists \theta \in [-\tau_2, 0],\, 0 < \phi_3(\theta))
  \vee (\exists \theta \in [-\tau_1, 0],\, 0 < \phi_4(\theta))$.
* `tickSol_eq_zero_of_not_isTickActiveHistory`: every $\phi \in C_+$ outside `IsTickActiveHistory`
  yields `tickSol p ϕ t = 0` identically for all $t \ge 0$.
* `counterexampleTickSystem`, `exists_tick_counterexample_not_tendsto_posEquilib`,
  `exists_not_tendsto_posEquilib_of_one_lt_R0`: explicit counterexamples (both concrete numeric and
  for every parameter choice with $\mathcal{R}_0 > 1$) demonstrating why $C_+ \setminus \{0\}$ in
  `main.tex` lines 681–684 must be narrowed to `IsTickActiveHistory`.
* `theorem4_1_ii_repaired`: sharp repaired **Theorem 4.1(ii)** when $\mathcal{R}_0 > 1$:
  existence and uniqueness of $u^*$, Lyapunov stability of $u^*$ in $C_+$, global attractivity on
  `IsTickActiveHistory`, and collapse to $0$ off `IsTickActiveHistory`.
* `exists_tick_active_nonEquilib_witness`: non-vacuity witness producing parameters with
  $\mathcal{R}_0 > 1$ and a non-equilibrium history in `IsTickActiveHistory` converging to $u^*$.

## Source correspondence

* `main.tex`, Section 4 (lines 668–685): Theorem 4.1(ii).

## Formalization notes

* Literal Theorem 4.1(ii) (`main.tex` lines 681–684) fails for nonzero histories $\phi \in C_+
  \setminus \{0\}$ vanishing at $0$ in $L, N$, on $[-\tau_2, 0]$ in $A_q$, and on $[-\tau_1, 0]$
  in $A_f$. See `Papers/arxiv_2302_12613/README.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

namespace BlackLeggedTickSystem

variable (p : BlackLeggedTickSystem)

/-! ### Active-history cone and counterexamples to literal Theorem 4.1(ii) -/

section ActiveConeAndCounterexample

/-- Sharp active initial-history cone `IsTickActiveHistory p` inside $C_+ = C([-\tau, 0],
\mathbb{R}^4_+)$: nonnegative histories that are strictly positive in at least one entry entering
`\eqref{ApplE1}` at $t \ge 0$, namely $L(0)$, $N(0)$, $A_q|_{[-\tau_2, 0]}$, or
$A_f|_{[-\tau_1, 0]}$. -/
def IsTickActiveHistory (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) : Prop :=
  0 ≤ ϕ ∧
    (0 < ϕ ⟨0, p.zero_mem_Icc⟩ 0 ∨
      0 < ϕ ⟨0, p.zero_mem_Icc⟩ 1 ∨
      (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₂) 0 ∧ 0 < ϕ θ 2) ∨
      (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₁) 0 ∧ 0 < ϕ θ 3))

theorem isTickActiveHistory_def (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) :
    p.IsTickActiveHistory ϕ =
      (0 ≤ ϕ ∧
        (0 < ϕ ⟨0, p.zero_mem_Icc⟩ 0 ∨
          0 < ϕ ⟨0, p.zero_mem_Icc⟩ 1 ∨
          (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₂) 0 ∧ 0 < ϕ θ 2) ∨
          (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₁) 0 ∧ 0 < ϕ θ 3))) := rfl

@[simp, grind =]
theorem isTickActiveHistory_iff {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} :
    p.IsTickActiveHistory ϕ ↔
      0 ≤ ϕ ∧
        (0 < ϕ ⟨0, p.zero_mem_Icc⟩ 0 ∨
          0 < ϕ ⟨0, p.zero_mem_Icc⟩ 1 ∨
          (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₂) 0 ∧ 0 < ϕ θ 2) ∨
          (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₁) 0 ∧ 0 < ϕ θ 3)) := Iff.rfl

theorem IsTickActiveHistory.nonneg {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (h : p.IsTickActiveHistory ϕ) : 0 ≤ ϕ := h.1

/-- Any nonnegative initial history outside `IsTickActiveHistory p` produces the zero solution
identically on `[0, ∞)`. -/
theorem tickSol_eq_zero_of_not_isTickActiveHistory {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (hϕ : 0 ≤ ϕ) (hn : ¬ p.IsTickActiveHistory ϕ) :
    ∀ t ≥ 0, p.tickSol ϕ t = 0 := by
  have hact : ¬ (0 < ϕ ⟨0, p.zero_mem_Icc⟩ 0 ∨ 0 < ϕ ⟨0, p.zero_mem_Icc⟩ 1 ∨
      (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₂) 0 ∧ 0 < ϕ θ 2) ∨
      (∃ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₁) 0 ∧ 0 < ϕ θ 3)) :=
    fun h ↦ hn ⟨hϕ, h⟩
  have h00 : ϕ ⟨0, p.zero_mem_Icc⟩ 0 = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hact (Or.inl h)) (hϕ _ 0)
  have h01 : ϕ ⟨0, p.zero_mem_Icc⟩ 1 = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hact (Or.inr (Or.inl h))) (hϕ _ 1)
  have h02 : ∀ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₂) 0 → ϕ θ 2 = 0 := fun θ hθ ↦
    le_antisymm (not_lt.mp fun h ↦ hact (Or.inr (Or.inr (Or.inl ⟨θ, hθ, h⟩)))) (hϕ _ 2)
  have h03 : ∀ θ : Icc (-p.τ) 0, θ.1 ∈ Icc (-p.τ₁) 0 → ϕ θ 3 = 0 := fun θ hθ ↦
    le_antisymm (not_lt.mp fun h ↦ hact (Or.inr (Or.inr (Or.inr ⟨θ, hθ, h⟩)))) (hϕ _ 3)
  have hzero0 : ϕ ⟨0, p.zero_mem_Icc⟩ = 0 := by
    ext i; fin_cases i
    · exact h00
    · exact h01
    · exact h02 ⟨0, p.zero_mem_Icc⟩ ⟨neg_nonpos.mpr p.hτ₂.le, le_rfl⟩
    · exact h03 ⟨0, p.zero_mem_Icc⟩ ⟨neg_nonpos.mpr p.hτ₁.le, le_rfl⟩
  let u₀ : ℝ → Fin 4 → ℝ := fun t ↦
    if t ≤ 0 then ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) t) else 0
  have hu₀_eq_zero : ∀ t ≥ 0, u₀ t = 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hpos
    · simpa only [u₀, le_rfl, ↓reduceIte,
        projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) p.zero_mem_Icc] using hzero0
    · simp [u₀, not_le.mpr hpos]
  have hu₀_sol : p.IsTickSol ϕ u₀ := by
    refine ⟨fun θ hθ ↦ by simp [u₀, hθ.2], ?_, fun t ht ↦ ?_⟩
    · have hc1 : ContinuousOn u₀ (Icc (-p.τ) 0) :=
        (ϕ.continuous.comp
          (continuous_projIcc (h := neg_nonpos.mpr p.τ_nonneg))).continuousOn.congr fun t ht ↦ by
          simp [u₀, ht.2]
      have hc2 : ContinuousOn u₀ (Ici 0) :=
        continuousOn_const.congr fun t ht ↦ hu₀_eq_zero t ht
      rw [← Icc_union_Ici_eq_Ici (neg_nonpos.mpr p.τ_nonneg)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Ici
    · have hder : HasDerivWithinAt u₀ 0 (Ici 0) t :=
        (hasDerivWithinAt_const t (Ici 0) (0 : Fin 4 → ℝ)).congr
          (fun s hs ↦ hu₀_eq_zero s hs) (hu₀_eq_zero t ht)
      have hrhs : p.tickRhs (ODE.historySegment u₀ t) = 0 := by
        have ht_nn : 0 ≤ t := mem_Ici.mp ht
        have hdel3 : u₀ (t - p.τ₁) 3 = 0 := by
          by_cases h1 : t - p.τ₁ ≤ 0
          · have hmem1 : t - p.τ₁ ∈ Icc (-p.τ₁) 0 := ⟨by linarith [ht_nn], h1⟩
            have hmemτ : t - p.τ₁ ∈ Icc (-p.τ) 0 :=
              ⟨by linarith [show p.τ₁ ≤ p.τ from le_max_left _ _, hmem1.1], h1⟩
            simp only [u₀, h1, ↓reduceIte,
              projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hmemτ]
            exact h03 ⟨t - p.τ₁, hmemτ⟩ hmem1
          · exact congrFun (hu₀_eq_zero _ (not_le.mp h1).le) 3
        have hdel2 : u₀ (t - p.τ₂) 2 = 0 := by
          by_cases h2 : t - p.τ₂ ≤ 0
          · have hmem2 : t - p.τ₂ ∈ Icc (-p.τ₂) 0 := ⟨by linarith [ht_nn], h2⟩
            have hmemτ : t - p.τ₂ ∈ Icc (-p.τ) 0 :=
              ⟨by linarith [show p.τ₂ ≤ p.τ from le_max_right _ _, hmem2.1], h2⟩
            simp only [u₀, h2, ↓reduceIte,
              projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hmemτ]
            exact h02 ⟨t - p.τ₂, hmemτ⟩ hmem2
          · exact congrFun (hu₀_eq_zero _ (not_le.mp h2).le) 2
        have hzt : u₀ t = 0 := hu₀_eq_zero t ht
        ext i
        rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
          rfl | rfl | rfl | rfl
        · simp only [tickRhs_apply_zero, ODE.historySegment_apply, add_zero, Pi.zero_apply,
            sub_eq_add_neg]
          rw [show t + -p.τ₁ = t - p.τ₁ by ring, hdel3, hzt, Pi.zero_apply]; ring
        · simp [tickRhs_apply_one, ODE.historySegment_apply, hzt]
        · simp [tickRhs_apply_two, ODE.historySegment_apply, hzt]
        · simp only [tickRhs_apply_three, ODE.historySegment_apply, add_zero, Pi.zero_apply,
            sub_eq_add_neg]
          rw [show t + -p.τ₂ = t - p.τ₂ by ring, hdel2, hzt, Pi.zero_apply]; ring
      rwa [hrhs]
  intro t ht
  have heq := p.eqOn_tickSol_of_isTickSol hϕ hu₀_sol
    (mem_Ici.mpr (by linarith [p.τ_nonneg] : -p.τ ≤ t))
  exact heq.symm.trans (hu₀_eq_zero t ht)

/-- For **every** parameter tuple with $\mathcal{R}_0 > 1$, there exists a nonzero continuous
nonnegative initial history $\phi \in C_+ \setminus \{0\}$ such that `tickSol p ϕ t = 0` for all
$t \ge 0$, refuting global attractivity of $u^*$ on the full set $C_+ \setminus \{0\}$. -/
theorem exists_not_tendsto_posEquilib_of_one_lt_R0 (hR₀ : 1 < p.R0) :
    ∃ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ),
      0 ≤ ϕ ∧ ϕ ≠ 0 ∧ (∀ t ≥ 0, p.tickSol ϕ t = 0) ∧
        ¬ Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib) := by
  let ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ) :=
    ⟨fun θ ↦ ![-θ.1, 0, 0, 0], by fun_prop⟩
  have hϕ_nn : 0 ≤ ϕ := fun θ i ↦ by
    fin_cases i
    · change 0 ≤ -θ.1; exact neg_nonneg.mpr θ.2.2
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ by
    have h0 := congrFun (DFunLike.congr_fun h ⟨-p.τ, le_rfl, neg_nonpos.mpr p.τ_nonneg⟩) 0
    simp only [ϕ, ContinuousMap.coe_mk, Matrix.cons_val_zero, neg_neg,
      ContinuousMap.zero_apply, Pi.zero_apply] at h0
    linarith [p.τ_pos]
  have hnot_act : ¬ p.IsTickActiveHistory ϕ := by
    rintro ⟨-, h | h | ⟨θ, -, h⟩ | ⟨θ, -, h⟩⟩ <;>
      simp [ϕ] at h
  have hzero := p.tickSol_eq_zero_of_not_isTickActiveHistory hϕ_nn hnot_act
  refine ⟨ϕ, hϕ_nn, hϕ_ne, hzero, fun hlim ↦ ?_⟩
  have hlim0 : Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 0) :=
    Tendsto.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hzero t ht).symm) tendsto_const_nhds
  have heq : p.posEquilib = 0 := tendsto_nhds_unique hlim hlim0
  have hpos0 := p.posEquilib_pos hR₀ 0
  rw [heq] at hpos0
  exact lt_irrefl _ hpos0

/-- Concrete numerical parameter tuple for `\eqref{ApplE1}` satisfying all positivity assumptions
with $\mathcal{R}_0 > 1$. -/
def counterexampleTickSystem : BlackLeggedTickSystem where
  b := 64
  r₁ := 1
  r₂ := 1
  r₃ := 1
  r₄ := 1
  d₁ := 1 / 20
  d₂ := 1 / 20
  d₃ := 1 / 20
  d₄ := 1 / 20
  τ₁ := 1
  τ₂ := 1
  N_cap := 1
  h := 1
  hb := by norm_num
  hr₁ := by norm_num
  hr₂ := by norm_num
  hr₃ := by norm_num
  hr₄ := by norm_num
  hd₁ := by norm_num
  hd₂ := by norm_num
  hd₃ := by norm_num
  hd₄ := by norm_num
  hτ₁ := by norm_num
  hτ₂ := by norm_num
  hN_cap := by norm_num
  hh := by norm_num

theorem one_lt_counterexampleTickSystem_R0 : 1 < counterexampleTickSystem.R0 := by
  rw [R0_def, gDerivZero_def]
  simp only [counterexampleTickSystem]
  have hexp : (9 / 10 : ℝ) ≤ Real.exp (-((1 / 20 : ℝ) * 1 + (1 / 20 : ℝ) * 1)) := by
    have hadd := Real.add_one_le_exp (-((1 / 20 : ℝ) * 1 + (1 / 20 : ℝ) * 1))
    linarith
  have hcoef : (0 : ℝ) < (1 / 2 : ℝ) * 64 * (1 / 1) := by norm_num
  have hprod : (0 : ℝ) < ((1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) *
      (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1))) := by norm_num
  have hlow : (1 / 2 : ℝ) * 64 * (1 / 1) * (9 / 10) *
      ((1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1))) ≤
      (1 / 2 : ℝ) * 64 * (1 / 1) * Real.exp (-((1 / 20 : ℝ) * 1 + (1 / 20 : ℝ) * 1)) *
        ((1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hcoef.le) hprod.le
  linarith [show (1 : ℝ) < (1 / 2 : ℝ) * 64 * (1 / 1) * (9 / 10) *
    ((1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1)) * (1 / (1 / 20 + 1))) by
    norm_num]

/-- **Counterexample to literal Theorem 4.1(ii) (`\label{Exampe}`, `main.tex` lines 681–684)**:
there exist valid parameters `p` with `1 < p.R0` (even with `τ₁ = τ₂ = 1`) and a nonzero
nonnegative initial history `ϕ ∈ C_+ \ {0}` whose solution remains identically `0` on `[0, ∞)` and
does not converge to `p.posEquilib`. -/
theorem exists_tick_counterexample_not_tendsto_posEquilib :
    ∃ (p : BlackLeggedTickSystem) (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)),
      1 < p.R0 ∧ 0 ≤ ϕ ∧ ϕ ≠ 0 ∧ (∀ t ≥ 0, p.tickSol ϕ t = 0) ∧
        ¬ Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib) := by
  obtain ⟨ϕ, hϕ_nn, hϕ_ne, hzero, hnot⟩ :=
    counterexampleTickSystem.exists_not_tendsto_posEquilib_of_one_lt_R0
      one_lt_counterexampleTickSystem_R0
  exact ⟨counterexampleTickSystem, ϕ, one_lt_counterexampleTickSystem_R0, hϕ_nn, hϕ_ne, hzero, hnot⟩

end ActiveConeAndCounterexample

/-! ### Strict positivity propagation around the 4-compartment delayed cycle -/

section PositivityPropagation

private def tickForcing (u : ℝ → Fin 4 → ℝ) (i : Fin 4) (s : ℝ) : ℝ :=
  match i with
  | 0 => p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (s - p.τ₁) 3
  | 1 => p.r₁ * p.g (u s 0)
  | 2 => p.r₂ * u s 1
  | 3 => (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (s - p.τ₂) 2

private def tickDecay (i : Fin 4) : ℝ :=
  match i with
  | 0 => p.d₁ + p.r₁
  | 1 => p.d₂ + p.r₂
  | 2 => p.d₃ + p.r₃
  | 3 => p.d₄ + p.r₄

private lemma tickForcing_continuousOn {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    (i : Fin 4) {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (p.tickForcing (p.tickSol ϕ) i) (Icc a b) := by
  have hc := p.continuous_tickSol ϕ
  have hnn := p.tickSol_nonneg hϕ
  fin_cases i
  · exact continuousOn_const.mul
      (((continuous_apply 3).comp (hc.comp (continuous_id.sub continuous_const))).continuousOn)
  · have h0 : ContinuousOn (fun s ↦ p.tickSol ϕ s 0) (Icc a b) :=
      ((continuous_apply 0).comp hc).continuousOn
    exact continuousOn_const.mul ((continuousOn_const.mul h0).div (continuousOn_const.add h0)
      fun s hs ↦ by
        have hs0 : 0 ≤ p.tickSol ϕ s 0 := hnn s (by linarith [ha, hs.1, p.τ_nonneg]) 0
        linarith [p.hh])
  · exact continuousOn_const.mul (((continuous_apply 1).comp hc).continuousOn)
  · exact continuousOn_const.mul
      (((continuous_apply 2).comp (hc.comp (continuous_id.sub continuous_const))).continuousOn)

private lemma tickForcing_nonneg {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    (i : Fin 4) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ s ∈ Icc a b, 0 ≤ p.tickForcing (p.tickSol ϕ) i s := by
  have hnn := p.tickSol_nonneg hϕ
  fin_cases i <;> intro s hs
  · have hs3 : -p.τ ≤ s - p.τ₁ := by
      linarith [ha, hs.1, show p.τ₁ ≤ p.τ from le_max_left _ _]
    have h3 : 0 ≤ p.tickSol ϕ (s - p.τ₁) 3 := hnn _ hs3 3
    exact mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _)) h3
  · have h0 : 0 ≤ p.tickSol ϕ s 0 := hnn s (by linarith [ha, hs.1, p.τ_nonneg]) 0
    exact mul_nonneg p.hr₁.le (p.g_nonneg h0)
  · have h1 : 0 ≤ p.tickSol ϕ s 1 := hnn s (by linarith [ha, hs.1, p.τ_nonneg]) 1
    exact mul_nonneg p.hr₂.le h1
  · have hs2 : -p.τ ≤ s - p.τ₂ := by
      linarith [ha, hs.1, show p.τ₂ ≤ p.τ from le_max_right _ _]
    have h2 : 0 ≤ p.tickSol ϕ (s - p.τ₂) 2 := hnn _ hs2 2
    exact mul_nonneg
      (mul_nonneg (div_nonneg p.hr₃.le (by norm_num)) (Real.exp_nonneg _)) h2

private lemma hasDerivWithinAt_tickSol_comp {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ p.tickSol ϕ s i)
      (p.tickForcing (p.tickSol ϕ) i t - p.tickDecay i * p.tickSol ϕ t i) (Ici 0) t := by
  have hcomp : HasDerivWithinAt (fun s ↦ p.tickSol ϕ s i)
      (p.tickRhs (ODE.historySegment (p.tickSol ϕ) t) i) (Ici 0) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t ((p.isTickSol_tickSol hϕ).hasDerivWithinAt t ht)
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simpa [tickForcing, tickDecay, ODE.historySegment_apply, sub_eq_add_neg] using hcomp
  · simpa [tickForcing, tickDecay, ODE.historySegment_apply] using hcomp
  · simpa [tickForcing, tickDecay, ODE.historySegment_apply] using hcomp
  · simpa [tickForcing, tickDecay, ODE.historySegment_apply, sub_eq_add_neg] using hcomp

private lemma tickSol_pos_persist {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) {i : Fin 4} (hpos : 0 < p.tickSol ϕ a i) :
    0 < p.tickSol ϕ t i :=
  integrating_factor_pos_of_init ha hat
    ((continuous_apply i).comp (p.continuous_tickSol ϕ)).continuousOn
    (p.tickForcing_continuousOn hϕ i ha) hpos (p.tickForcing_nonneg hϕ i ha)
    (fun _s hs ↦ p.hasDerivWithinAt_tickSol_comp hϕ i (ha.trans hs.1)) (right_mem_Icc.mpr hat)

private lemma tickSol_pos_one_of_zero {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (h0 : 0 < p.tickSol ϕ a 0) :
    0 < p.tickSol ϕ t 1 :=
  integrating_factor_pos_of_forcing ha hat
    ((continuous_apply 1).comp (p.continuous_tickSol ϕ)).continuousOn
    (p.tickForcing_continuousOn hϕ 1 ha)
    (p.tickSol_nonneg hϕ a (by linarith [p.τ_nonneg]) 1) (p.tickForcing_nonneg hϕ 1 ha)
    (left_mem_Icc.mpr hat.le) (mul_pos p.hr₁ (p.g_pos h0))
    (fun s hs ↦ p.hasDerivWithinAt_tickSol_comp hϕ 1 (ha.trans hs.1))

private lemma tickSol_pos_two_of_one {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (h1 : 0 < p.tickSol ϕ a 1) :
    0 < p.tickSol ϕ t 2 :=
  integrating_factor_pos_of_forcing ha hat
    ((continuous_apply 2).comp (p.continuous_tickSol ϕ)).continuousOn
    (p.tickForcing_continuousOn hϕ 2 ha)
    (p.tickSol_nonneg hϕ a (by linarith [p.τ_nonneg]) 2) (p.tickForcing_nonneg hϕ 2 ha)
    (left_mem_Icc.mpr hat.le) (mul_pos p.hr₂ h1)
    (fun s hs ↦ p.hasDerivWithinAt_tickSol_comp hϕ 2 (ha.trans hs.1))

private lemma tickSol_pos_three_of_two {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {s₀ t : ℝ} (hs₀ : -p.τ₂ ≤ s₀) (ht : s₀ + p.τ₂ < t) (h2 : 0 < p.tickSol ϕ s₀ 2) :
    0 < p.tickSol ϕ t 3 :=
  integrating_factor_pos_of_forcing le_rfl (by linarith : (0 : ℝ) < t)
    ((continuous_apply 3).comp (p.continuous_tickSol ϕ)).continuousOn
    (p.tickForcing_continuousOn hϕ 3 le_rfl)
    (p.tickSol_nonneg hϕ 0 (by linarith [p.τ_nonneg]) 3) (p.tickForcing_nonneg hϕ 3 le_rfl)
    ⟨by linarith, ht.le⟩
    (by
      have hsub : s₀ + p.τ₂ - p.τ₂ = s₀ := by ring
      dsimp only [tickForcing]; rw [hsub]
      have := p.hr₃; positivity)
    (fun s hs ↦ p.hasDerivWithinAt_tickSol_comp hϕ 3 hs.1)

private lemma tickSol_pos_zero_of_three {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {s₀ t : ℝ} (hs₀ : -p.τ₁ ≤ s₀) (ht : s₀ + p.τ₁ < t) (h3 : 0 < p.tickSol ϕ s₀ 3) :
    0 < p.tickSol ϕ t 0 :=
  integrating_factor_pos_of_forcing le_rfl (by linarith : (0 : ℝ) < t)
    ((continuous_apply 0).comp (p.continuous_tickSol ϕ)).continuousOn
    (p.tickForcing_continuousOn hϕ 0 le_rfl)
    (p.tickSol_nonneg hϕ 0 (by linarith [p.τ_nonneg]) 0) (p.tickForcing_nonneg hϕ 0 le_rfl)
    ⟨by linarith, ht.le⟩
    (by
      have hsub : s₀ + p.τ₁ - p.τ₁ = s₀ := by ring
      dsimp only [tickForcing]; rw [hsub]
      have := p.hb; have := p.hr₄; positivity)
    (fun s hs ↦ p.hasDerivWithinAt_tickSol_comp hϕ 0 hs.1)

/-- Strict componentwise positivity after finite time `p.τ₁ + p.τ₂ + 2` for every initial
history in `IsTickActiveHistory p`. -/
theorem tickSol_pos_of_isTickActiveHistory {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (hact : p.IsTickActiveHistory ϕ) :
    ∀ t ≥ p.τ₁ + p.τ₂ + 2, ∀ i : Fin 4, 0 < p.tickSol ϕ t i := by
  have hϕ := hact.nonneg
  have hτ₁ := p.hτ₁
  have hτ₂ := p.hτ₂
  rcases hact.2 with h0 | h1 | ⟨θ, hθ, h2⟩ | ⟨θ, hθ, h3⟩
  · have hu0_0 : 0 < p.tickSol ϕ 0 0 := by
      simpa using (p.tickSol_apply_init ⟨0, p.zero_mem_Icc⟩).symm ▸ h0
    have h_1 : 0 < p.tickSol ϕ (1 / 2) 1 :=
      p.tickSol_pos_one_of_zero hϕ le_rfl (by norm_num) hu0_0
    have h_2 : 0 < p.tickSol ϕ 1 2 :=
      p.tickSol_pos_two_of_one hϕ (by norm_num) (by norm_num) h_1
    intro t ht i; fin_cases i
    · exact p.tickSol_pos_persist hϕ le_rfl (by linarith) hu0_0
    · exact p.tickSol_pos_one_of_zero hϕ le_rfl (by linarith) hu0_0
    · exact p.tickSol_pos_two_of_one hϕ (by norm_num) (by linarith) h_1
    · exact p.tickSol_pos_three_of_two hϕ (by linarith) (by linarith) h_2
  · have hu0_1 : 0 < p.tickSol ϕ 0 1 := by
      simpa using (p.tickSol_apply_init ⟨0, p.zero_mem_Icc⟩).symm ▸ h1
    have h_2 : 0 < p.tickSol ϕ (1 / 2) 2 :=
      p.tickSol_pos_two_of_one hϕ le_rfl (by norm_num) hu0_1
    have h_3 : 0 < p.tickSol ϕ (p.τ₂ + 1) 3 :=
      p.tickSol_pos_three_of_two hϕ (by linarith) (by linarith) h_2
    intro t ht i; fin_cases i
    · exact p.tickSol_pos_zero_of_three hϕ (by linarith) (by linarith) h_3
    · exact p.tickSol_pos_persist hϕ le_rfl (by linarith) hu0_1
    · exact p.tickSol_pos_two_of_one hϕ le_rfl (by linarith) hu0_1
    · exact p.tickSol_pos_three_of_two hϕ (by linarith) (by linarith) h_2
  · have hs0_2 : 0 < p.tickSol ϕ θ.1 2 := by simpa using h2
    have h_3 : 0 < p.tickSol ϕ (p.τ₂ + 1 / 2) 3 :=
      p.tickSol_pos_three_of_two hϕ hθ.1 (by linarith [hθ.2]) hs0_2
    have h_0 : 0 < p.tickSol ϕ (p.τ₁ + p.τ₂ + 1) 0 :=
      p.tickSol_pos_zero_of_three hϕ (by linarith) (by linarith) h_3
    have h_1 : 0 < p.tickSol ϕ (p.τ₁ + p.τ₂ + 3 / 2) 1 :=
      p.tickSol_pos_one_of_zero hϕ (by linarith) (by linarith) h_0
    intro t ht i; fin_cases i
    · exact p.tickSol_pos_zero_of_three hϕ (by linarith) (by linarith) h_3
    · exact p.tickSol_pos_one_of_zero hϕ (by linarith) (by linarith) h_0
    · exact p.tickSol_pos_two_of_one hϕ (by linarith) (by linarith) h_1
    · exact p.tickSol_pos_three_of_two hϕ hθ.1 (by linarith [hθ.2]) hs0_2
  · have hs0_3 : 0 < p.tickSol ϕ θ.1 3 := by simpa using h3
    have h_0 : 0 < p.tickSol ϕ (p.τ₁ + 1 / 2) 0 :=
      p.tickSol_pos_zero_of_three hϕ hθ.1 (by linarith [hθ.2]) hs0_3
    have h_1 : 0 < p.tickSol ϕ (p.τ₁ + 1) 1 :=
      p.tickSol_pos_one_of_zero hϕ (by linarith) (by linarith) h_0
    have h_2 : 0 < p.tickSol ϕ (p.τ₁ + 3 / 2) 2 :=
      p.tickSol_pos_two_of_one hϕ (by linarith) (by linarith) h_1
    intro t ht i; fin_cases i
    · exact p.tickSol_pos_zero_of_three hϕ hθ.1 (by linarith [hθ.2]) hs0_3
    · exact p.tickSol_pos_one_of_zero hϕ (by linarith) (by linarith) h_0
    · exact p.tickSol_pos_two_of_one hϕ (by linarith) (by linarith) h_1
    · exact p.tickSol_pos_three_of_two hϕ (by linarith) (by linarith) h_2

/-- Positive invariance of `IsTickActiveHistory p` under the solution semiflow `\eqref{ApplE1}`. -/
theorem isTickActiveHistory_historyMap {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (hact : p.IsTickActiveHistory ϕ) {t : ℝ} (ht : 0 ≤ t) :
    p.IsTickActiveHistory
      (historyMap (p.tickSol ϕ) (p.continuous_tickSol ϕ).continuousOn t ht) := by
  by_contra hn
  have hψ_nn : 0 ≤ historyMap (p.tickSol ϕ) (p.continuous_tickSol ϕ).continuousOn t ht :=
    fun θ ↦ p.tickSol_nonneg hact.nonneg _ (by linarith [ht, θ.2.1])
  have hzero := p.tickSol_eq_zero_of_not_isTickActiveHistory hψ_nn hn (p.τ₁ + p.τ₂ + 2)
    (by linarith [p.hτ₁, p.hτ₂])
  have hsh := p.tickSol_shift hact.nonneg (s := t) (t := p.τ₁ + p.τ₂ + 2) ht
    (by linarith [p.hτ₁, p.hτ₂, p.τ_nonneg])
  rw [← hsh] at hzero
  have hpos := p.tickSol_pos_of_isTickActiveHistory hact (t + (p.τ₁ + p.τ₂ + 2))
    (by linarith) 0
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

end PositivityPropagation

/-! ### Monotone sub/supersolution convergence and repaired Theorem 4.1(ii) -/

section RepairedTheorem41ii

theorem tickRhs_smul_posEquilib_ge (hR₀ : 1 < p.R0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ p.tickRhs (fun _ ↦ s • p.posEquilib) := by
  have heq := p.tickRhs_posEquilib hR₀
  have hL0 : 0 ≤ p.posEquilib 0 := (p.posEquilib_pos hR₀ 0).le
  intro i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · have h0 := congrFun heq 0
    simp only [tickRhs_apply_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    nlinarith
  · have h1 := congrFun heq 1
    simp only [tickRhs_apply_one, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hsub := p.g_subhomogeneous_of_mem_Icc hL0 hs0 hs1
    nlinarith [p.hr₁.le]
  · have h2 := congrFun heq 2
    simp only [tickRhs_apply_two, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    nlinarith
  · have h3 := congrFun heq 3
    simp only [tickRhs_apply_three, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    nlinarith

theorem tickRhs_smul_posEquilib_le (hR₀ : 1 < p.R0) {lam : ℝ} (hlam : 1 ≤ lam) :
    p.tickRhs (fun _ ↦ lam • p.posEquilib) ≤ 0 := by
  have heq := p.tickRhs_posEquilib hR₀
  have hL0 : 0 ≤ p.posEquilib 0 := (p.posEquilib_pos hR₀ 0).le
  intro i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · have h0 := congrFun heq 0
    simp only [tickRhs_apply_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    nlinarith
  · have h1 := congrFun heq 1
    simp only [tickRhs_apply_one, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have hsup := p.g_superhomogeneous_of_ge_one hL0 hlam
    nlinarith [p.hr₁.le]
  · have h2 := congrFun heq 2
    simp only [tickRhs_apply_two, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    nlinarith
  · have h3 := congrFun heq 3
    simp only [tickRhs_apply_three, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    nlinarith

private lemma eq_posEquilib_of_tendsto_tickSol
    {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) {L : Fin 4 → ℝ}
    (hL_nn : 0 ≤ L) (hL_ne : L ≠ 0) (hlim : Tendsto (p.tickSol ϕ) atTop (𝓝 L)) :
    L = p.posEquilib := by
  refine p.eq_posEquilib_of_tickRhs_eq_zero hL_nn hL_ne (funext fun i ↦ ?_)
  let u := p.tickSol ϕ
  have hu_c := p.continuous_tickSol ϕ
  have hu_sol := p.isTickSol_tickSol hϕ
  have hu_nn := p.tickSol_nonneg hϕ
  have hdiff0 : Tendsto (fun t : ℝ ↦ u (t + 1) i - u t i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ u (t + 1) i) atTop (𝓝 (L i)) :=
      (continuous_apply i).continuousAt.tendsto.comp
        (hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
    have h2 : Tendsto (fun t : ℝ ↦ u t i) atTop (𝓝 (L i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hlim
    simpa only [sub_self] using h1.sub h2
  have hdiffR : Tendsto (fun t : ℝ ↦ u (t + 1) i - u t i) atTop
      (𝓝 (p.tickRhs (fun _ ↦ L) i)) := by
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    have hK_nn : 0 ≤ p.tickLipConst := p.isRetardedLipschitz_tickRhsClamped.nonneg
    set δ : ℝ := ε / (2 * (p.tickLipConst + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨T₁, hT₁⟩ := hlim δ hδ
    refine ⟨max T₁ 0 + p.τ, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := by linarith [le_max_right T₁ 0, p.τ_nonneg, ht]
    have hcont_rhs : ContinuousOn (fun s ↦ p.tickRhs (ODE.historySegment u s) i)
        (Icc t (t + 1)) :=
      ((continuous_apply i).continuousOn.comp
        ((p.continuousOn_tickRhs_historySegment hu_c.continuousOn fun s hs ↦ hu_nn s hs 0).mono
          (fun s hs ↦ ht_nn.trans hs.1))
        (Set.mapsTo_univ _ _))
    have hftc : ∫ s in t..(t + 1), p.tickRhs (ODE.historySegment u s) i = u (t + 1) i - u t i :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        ((continuous_apply i).comp hu_c).continuousOn
        (fun s hs ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
          i).hasFDerivAt.comp_hasDerivWithinAt s
          (hu_sol.hasDerivWithinAt s (ht_nn.trans hs.1.le))).hasDerivAt
            (Ici_mem_nhds (ht_nn.trans_lt hs.1)))
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith : t ≤ t + 1))
    have hconst_int : ∫ _s in t..(t + 1), p.tickRhs (fun _ ↦ L) i =
        p.tickRhs (fun _ ↦ L) i := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hsub_int : u (t + 1) i - u t i - p.tickRhs (fun _ ↦ L) i =
        ∫ s in t..(t + 1), (p.tickRhs (ODE.historySegment u s) i - p.tickRhs (fun _ ↦ L) i) := by
      rw [← hftc]
      conv_lhs => rw [← hconst_int]
      symm
      exact intervalIntegral.integral_sub
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith : t ≤ t + 1))
        intervalIntegrable_const
    rw [Real.dist_eq, hsub_int, ← Real.norm_eq_abs]
    have hbound_s : ∀ s ∈ uIoc t (t + 1),
        ‖p.tickRhs (ODE.historySegment u s) i - p.tickRhs (fun _ ↦ L) i‖ ≤
          p.tickLipConst * δ := fun s hs ↦ by
      rw [uIoc_of_le (by linarith : t ≤ t + 1)] at hs
      have hs_nn : 0 ≤ s := ht_nn.trans hs.1.le
      have hus : 0 ≤ ODE.historySegment u s 0 0 := by
        simpa [ODE.historySegment_apply] using hu_nn s (by linarith [p.τ_nonneg]) 0
      rw [← p.tickRhsClamped_eq_tickRhs hus,
        ← p.tickRhsClamped_eq_tickRhs (show 0 ≤ L 0 from hL_nn 0)]
      have hlip := p.isRetardedLipschitz_tickRhsClamped.norm_sub_le
        (φ₁ := ODE.historySegment u s) (φ₂ := fun _ ↦ L)
        (ODE.continuousOn_historySegment_of_continuousOn hu_c.continuousOn
          (t := s) (mapsTo_univ _ _))
        continuousOn_const
      have hsup : ODE.historySupNorm p.τ (ODE.historySegment u s - fun _ ↦ L) ≤ δ :=
        ODE.historySupNorm_le_of_forall_le p.τ_nonneg fun θ hθ ↦ by
          have hsθ : T₁ ≤ s + θ := by linarith [le_max_left T₁ 0, ht, hs.1, hθ.1]
          exact (hT₁ _ hsθ).le
      calc ‖p.tickRhsClamped (ODE.historySegment u s) i - p.tickRhsClamped (fun _ ↦ L) i‖
          ≤ ‖p.tickRhsClamped (ODE.historySegment u s) - p.tickRhsClamped (fun _ ↦ L)‖ :=
            norm_le_pi_norm
              (p.tickRhsClamped (ODE.historySegment u s) - p.tickRhsClamped (fun _ ↦ L)) i
        _ ≤ p.tickLipConst * ODE.historySupNorm p.τ (ODE.historySegment u s - fun _ ↦ L) := hlip
        _ ≤ p.tickLipConst * δ := mul_le_mul_of_nonneg_left hsup hK_nn
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
    rw [show |t + 1 - t| = 1 by norm_num, mul_one] at hint_le
    refine hint_le.trans_lt ?_
    have hkd : p.tickLipConst * δ < (p.tickLipConst + 1) * δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ
    have hcalc : (p.tickLipConst + 1) * δ = ε / 2 := by
      dsimp only [δ]
      field_simp [(by linarith : p.tickLipConst + 1 ≠ 0)]
    linarith
  exact tendsto_nhds_unique hdiffR hdiff0

private lemma tendsto_tickSol_const_subsol (hR₀ : 1 < p.R0) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun t : ℝ ↦ p.tickSol (constHistory p.τ 4 (s • p.posEquilib)) t) atTop
      (𝓝 p.posEquilib) := by
  let c : Fin 4 → ℝ := s • p.posEquilib
  let ϕ := constHistory p.τ 4 c
  let y := p.tickSol ϕ
  have hc_pos : ∀ i : Fin 4, 0 < c i := fun i ↦ mul_pos hs0 (p.posEquilib_pos hR₀ i)
  have hc_nn : 0 ≤ c := fun i ↦ (hc_pos i).le
  have hϕ_nn : 0 ≤ ϕ := fun _ i ↦ hc_nn i
  have hlower : ∀ t ≥ -p.τ, c ≤ y t :=
    p.const_le_tickSol_of_subsol hc_nn (p.tickRhs_smul_posEquilib_ge hR₀ hs0.le hs1)
      fun θ i ↦ by simp [ϕ, constHistory_apply]
  have hupper : ∀ t ≥ -p.τ, y t ≤ p.posEquilib :=
    p.tickSol_le_const_of_supersol (fun i ↦ (p.posEquilib_pos hR₀ i).le)
      (p.tickRhs_posEquilib hR₀).le hϕ_nn
      fun θ i ↦ by
        simp only [ϕ, constHistory_apply, c, Pi.smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left (p.posEquilib_pos hR₀ i).le hs1
  have hy_mono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → y t₁ ≤ y t₂ := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    have h1 : ϕ ≤ historyMap y (p.continuous_tickSol ϕ).continuousOn (t₂ - t₁)
        (sub_nonneg.mpr ht₁₂) := fun θ i ↦ by
      simpa [ϕ, constHistory_apply, historyMap_apply] using
        hlower (t₂ - t₁ + θ.1) (by linarith [ht₁₂, θ.2.1]) i
    have hsh := p.tickSol_shift hϕ_nn (s := t₂ - t₁) (t := t₁) (sub_nonneg.mpr ht₁₂)
      (by linarith [ht₁, p.τ_nonneg])
    rw [show t₂ - t₁ + t₁ = t₂ by ring] at hsh
    change p.tickSol ϕ t₁ ≤ p.tickSol ϕ t₂
    rw [hsh]
    exact p.tickSol_mono hϕ_nn h1 t₁ (by linarith [ht₁, p.τ_nonneg])
  let L : Fin 4 → ℝ := fun i ↦ sSup ((fun t ↦ y t i) '' Ici 0)
  have hlim : Tendsto y atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hne : ((fun t ↦ y t i) '' Ici 0).Nonempty := ⟨y 0 i, 0, le_rfl, rfl⟩
    have hbdd : BddAbove ((fun t ↦ y t i) '' Ici 0) :=
      ⟨p.posEquilib i, by
        rintro _ ⟨t, ht, rfl⟩; exact hupper t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) i⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ :=
      (lt_csSup_iff hbdd hne).mp (show L i - ε < L i by linarith)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hle1 : y t₀ i ≤ y t i := hy_mono ht₀ ht i
    have hle2 : y t i ≤ L i := le_csSup hbdd ⟨t, ht₀.trans ht, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hL_ge : c ≤ L := fun i ↦
    le_trans (hlower 0 (by linarith [p.τ_nonneg]) i)
      (le_csSup ⟨p.posEquilib i, by
        rintro _ ⟨t, ht, rfl⟩; exact hupper t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) i⟩
        ⟨0, le_rfl, rfl⟩)
  have hL_nn : 0 ≤ L := fun i ↦ (hc_nn i).trans (hL_ge i)
  have hL_ne : L ≠ 0 := fun h ↦ by
    have := (hc_pos 0).trans_le (hL_ge 0)
    rw [h] at this
    exact lt_irrefl _ this
  rwa [p.eq_posEquilib_of_tendsto_tickSol hϕ_nn hL_nn hL_ne hlim] at hlim

private lemma tendsto_tickSol_const_supersol (hR₀ : 1 < p.R0) {lam : ℝ} (hlam : 1 ≤ lam) :
    Tendsto (fun t : ℝ ↦ p.tickSol (constHistory p.τ 4 (lam • p.posEquilib)) t) atTop
      (𝓝 p.posEquilib) := by
  let c : Fin 4 → ℝ := lam • p.posEquilib
  let ϕ := constHistory p.τ 4 c
  let z := p.tickSol ϕ
  have hc_pos : ∀ i : Fin 4, 0 < c i := fun i ↦ mul_pos (by linarith) (p.posEquilib_pos hR₀ i)
  have hc_nn : 0 ≤ c := fun i ↦ (hc_pos i).le
  have hϕ_nn : 0 ≤ ϕ := fun _ i ↦ hc_nn i
  have hlower : ∀ t ≥ -p.τ, p.posEquilib ≤ z t :=
    p.const_le_tickSol_of_subsol (fun i ↦ (p.posEquilib_pos hR₀ i).le)
      (p.tickRhs_posEquilib hR₀).ge
      fun θ i ↦ by
        simp only [ϕ, constHistory_apply, c, Pi.smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_left (p.posEquilib_pos hR₀ i).le hlam
  have hupper : ∀ t ≥ -p.τ, z t ≤ c :=
    p.tickSol_le_const_of_supersol hc_nn (p.tickRhs_smul_posEquilib_le hR₀ hlam) hϕ_nn
      fun θ i ↦ by simp [ϕ, constHistory_apply]
  have hz_anti : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → z t₂ ≤ z t₁ := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    have h1 : historyMap z (p.continuous_tickSol ϕ).continuousOn (t₂ - t₁)
        (sub_nonneg.mpr ht₁₂) ≤ ϕ := fun θ i ↦ by
      simpa [ϕ, constHistory_apply, historyMap_apply] using
        hupper (t₂ - t₁ + θ.1) (by linarith [ht₁₂, θ.2.1]) i
    have hψ_nn : 0 ≤ historyMap z (p.continuous_tickSol ϕ).continuousOn (t₂ - t₁)
        (sub_nonneg.mpr ht₁₂) := fun θ ↦ p.tickSol_nonneg hϕ_nn _ (by linarith [ht₁₂, θ.2.1])
    have hsh := p.tickSol_shift hϕ_nn (s := t₂ - t₁) (t := t₁) (sub_nonneg.mpr ht₁₂)
      (by linarith [ht₁, p.τ_nonneg])
    rw [show t₂ - t₁ + t₁ = t₂ by ring] at hsh
    change p.tickSol ϕ t₂ ≤ p.tickSol ϕ t₁
    rw [hsh]
    exact p.tickSol_mono hψ_nn h1 t₁ (by linarith [ht₁, p.τ_nonneg])
  let L : Fin 4 → ℝ := fun i ↦ sInf ((fun t ↦ z t i) '' Ici 0)
  have hlim : Tendsto z atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hne : ((fun t ↦ z t i) '' Ici 0).Nonempty := ⟨z 0 i, 0, le_rfl, rfl⟩
    have hbdd : BddBelow ((fun t ↦ z t i) '' Ici 0) :=
      ⟨p.posEquilib i, by
        rintro _ ⟨t, ht, rfl⟩; exact hlower t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) i⟩
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ :=
      (csInf_lt_iff hbdd hne).mp (show L i < L i + ε by linarith)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hle1 : L i ≤ z t i := csInf_le hbdd ⟨t, ht₀.trans ht, rfl⟩
    have hle2 : z t i ≤ z t₀ i := hz_anti ht₀ ht i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hL_ge : p.posEquilib ≤ L := fun i ↦
    le_csInf ⟨z 0 i, 0, le_rfl, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hlower t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) i)
  have hL_nn : 0 ≤ L := fun i ↦ (p.posEquilib_pos hR₀ i).le.trans (hL_ge i)
  have hL_ne : L ≠ 0 := fun h ↦ by
    have := (p.posEquilib_pos hR₀ 0).trans_le (hL_ge 0)
    rw [h] at this
    exact lt_irrefl _ this
  rwa [p.eq_posEquilib_of_tendsto_tickSol hϕ_nn hL_nn hL_ne hlim] at hlim

/-- **Sharp Repaired Theorem 4.1(ii) (`\label{Exampe}`, `main.tex` lines 681–684)**:
when `1 < p.R0`:
1. `p.posEquilib` is the unique nonzero nonnegative equilibrium of `\eqref{ApplE1}` and is
   strictly positive in all four components;
2. `constHistory p.τ 4 p.posEquilib` is Lyapunov stable in `C_+`;
3. every solution starting in the sharp active cone `IsTickActiveHistory p` converges to
   `p.posEquilib` as `t → ∞` (both pointwise and in the history norm on `C([-τ, 0], ℝ⁴)`);
4. `IsTickActiveHistory p` is maximal in `C_+`: any `ϕ ∈ C_+` outside `IsTickActiveHistory p`
   yields `tickSol p ϕ t = 0` for all `t ≥ 0`. -/
theorem theorem4_1_ii_repaired (hR₀ : 1 < p.R0) :
    ((∀ i : Fin 4, 0 < p.posEquilib i) ∧
      p.IsTickSol (constHistory p.τ 4 p.posEquilib) (fun _ ↦ p.posEquilib) ∧
      (∀ u : Fin 4 → ℝ, 0 ≤ u → u ≠ 0 → p.tickRhs (fun _ ↦ u) = 0 → u = p.posEquilib)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ →
      ‖ϕ - constHistory p.τ 4 p.posEquilib‖ < δ →
      ∀ (t : ℝ) (ht : 0 ≤ t),
        ‖historyMap (p.tickSol ϕ)
          (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) t ht -
          constHistory p.τ 4 p.posEquilib‖ < ε) ∧
    (∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), p.IsTickActiveHistory ϕ →
      Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib) ∧
        Tendsto (fun t : ℝ ↦
          if htnn : 0 ≤ t then
            historyMap (p.tickSol ϕ)
              (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) t htnn
          else constHistory p.τ 4 p.posEquilib) atTop (𝓝 (constHistory p.τ 4 p.posEquilib))) ∧
    (∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ → ¬ p.IsTickActiveHistory ϕ →
      ∀ t ≥ 0, p.tickSol ϕ t = 0) := by
  let umin : ℝ := min (p.posEquilib 0)
    (min (p.posEquilib 1) (min (p.posEquilib 2) (p.posEquilib 3)))
  let umax : ℝ := max (p.posEquilib 0)
    (max (p.posEquilib 1) (max (p.posEquilib 2) (p.posEquilib 3)))
  have humin_pos : 0 < umin := lt_min (p.posEquilib_pos hR₀ 0)
    (lt_min (p.posEquilib_pos hR₀ 1)
      (lt_min (p.posEquilib_pos hR₀ 2) (p.posEquilib_pos hR₀ 3)))
  have humin_le : ∀ i : Fin 4, umin ≤ p.posEquilib i := fun i ↦ by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have humax_le : ∀ i : Fin 4, p.posEquilib i ≤ umax := fun i ↦ by
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have humax_pos : 0 < umax := (p.posEquilib_pos hR₀ 0).trans_le (humax_le 0)
  refine ⟨⟨p.posEquilib_pos hR₀, p.isTickSol_const_posEquilib hR₀,
    fun u hu_nn hu_ne hrhs ↦ p.eq_posEquilib_of_tickRhs_eq_zero hu_nn hu_ne hrhs⟩, ?_, ?_,
    fun ϕ hϕ hn ↦ p.tickSol_eq_zero_of_not_isTickActiveHistory hϕ hn⟩
  · intro ε hε
    let θ : ℝ := min (1 / 2) (ε / (4 * umax))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_eps : θ ≤ ε / (4 * umax) := min_le_right _ _
    refine ⟨θ * umin, by positivity, fun ϕ hϕ hnorm t ht ↦ ?_⟩
    have hcomp_init : ∀ s : Icc (-p.τ) 0,
        (1 - θ) • p.posEquilib ≤ ϕ s ∧ ϕ s ≤ (1 + θ) • p.posEquilib := fun s ↦ by
      have hdist : ∀ i : Fin 4, |ϕ s i - p.posEquilib i| < θ * umin := fun i ↦ by
        have h1 : |ϕ s i - p.posEquilib i| ≤ ‖ϕ - constHistory p.τ 4 p.posEquilib‖ := by
          simpa [Real.norm_eq_abs, constHistory_apply] using
            (norm_le_pi_norm ((ϕ - constHistory p.τ 4 p.posEquilib) s) i).trans
              ((ϕ - constHistory p.τ 4 p.posEquilib).norm_coe_le_norm s)
        exact h1.trans_lt hnorm
      constructor <;> intro i
      · have hle : θ * umin ≤ θ * p.posEquilib i := mul_le_mul_of_nonneg_left (humin_le i) hθ_pos.le
        change (1 - θ) * p.posEquilib i ≤ ϕ s i
        linarith [(abs_lt.mp (hdist i)).1]
      · have hle : θ * umin ≤ θ * p.posEquilib i := mul_le_mul_of_nonneg_left (humin_le i) hθ_pos.le
        change ϕ s i ≤ (1 + θ) * p.posEquilib i
        linarith [(abs_lt.mp (hdist i)).2]
    have hlow_t : ∀ r ≥ -p.τ, (1 - θ) • p.posEquilib ≤ p.tickSol ϕ r :=
      p.const_le_tickSol_of_subsol
        (fun i ↦ mul_nonneg (by linarith) (p.posEquilib_pos hR₀ i).le)
        (p.tickRhs_smul_posEquilib_ge hR₀ (by linarith) (by linarith))
        fun s ↦ (hcomp_init s).1
    have hup_t : ∀ r ≥ -p.τ, p.tickSol ϕ r ≤ (1 + θ) • p.posEquilib :=
      p.tickSol_le_const_of_supersol
        (fun i ↦ mul_nonneg (by linarith) (p.posEquilib_pos hR₀ i).le)
        (p.tickRhs_smul_posEquilib_le hR₀ (by linarith)) hϕ
        fun s ↦ (hcomp_init s).2
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s ↦ ?_
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
      (show ε / 2 < ε by linarith)
    have hrt : -p.τ ≤ t + s.1 := by linarith [ht, s.2.1]
    have hl := hlow_t (t + s.1) hrt i
    have hu := hup_t (t + s.1) hrt i
    simp only [Pi.smul_apply, smul_eq_mul] at hl hu
    simp only [ContinuousMap.sub_apply, historyMap_apply, constHistory_apply, Pi.sub_apply,
      Real.norm_eq_abs]
    have hbound_i : |p.tickSol ϕ (t + s.1) i - p.posEquilib i| ≤ θ * p.posEquilib i :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |p.tickSol ϕ (t + s.1) i - p.posEquilib i| ≤ θ * p.posEquilib i := hbound_i
      _ ≤ θ * umax := mul_le_mul_of_nonneg_left (humax_le i) hθ_pos.le
      _ ≤ (ε / (4 * umax)) * umax := mul_le_mul_of_nonneg_right hθ_eps humax_pos.le
      _ = ε / 4 := by field_simp [humax_pos.ne']
      _ ≤ ε / 2 := by linarith
  · intro ϕ hact
    have hϕ := hact.nonneg
    let u := p.tickSol ϕ
    let T₀ : ℝ := p.τ₁ + p.τ₂ + p.τ + 2
    have hT₀_nn : 0 ≤ T₀ := by linarith [p.hτ₁, p.hτ₂, p.τ_nonneg]
    have hpos_win : ∀ s : Icc (-p.τ) 0, ∀ i : Fin 4, 0 < u (T₀ + s.1) i := fun s i ↦
      p.tickSol_pos_of_isTickActiveHistory hact (T₀ + s.1) (by linarith [s.2.1]) i
    have hmin_each : ∀ i : Fin 4, ∃ cᵢ > 0, ∀ s : Icc (-p.τ) 0,
        cᵢ * p.posEquilib i ≤ u (T₀ + s.1) i := fun i ↦ by
      let q : ℝ → ℝ := fun θ ↦ u (T₀ + θ) i / p.posEquilib i
      have hq_cont : ContinuousOn q (Icc (-p.τ) 0) :=
        (((continuous_apply i).comp ((p.continuous_tickSol ϕ).comp
          (continuous_const.add continuous_id))).continuousOn).div continuousOn_const
          fun _ _ ↦ (p.posEquilib_pos hR₀ i).ne'
      obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨0, p.zero_mem_Icc⟩ hq_cont
      have hq_pos : 0 < q θ₀ := div_pos (hpos_win ⟨θ₀, hθ₀_mem⟩ i) (p.posEquilib_pos hR₀ i)
      refine ⟨q θ₀, hq_pos, fun s ↦ ?_⟩
      exact (le_div_iff₀ (p.posEquilib_pos hR₀ i)).mp (hθ₀_min s.2)
    have hmax_each : ∀ i : Fin 4, ∃ Mᵢ : ℝ, ∀ s : Icc (-p.τ) 0,
        u (T₀ + s.1) i ≤ Mᵢ * p.posEquilib i := fun i ↦ by
      let q : ℝ → ℝ := fun θ ↦ u (T₀ + θ) i / p.posEquilib i
      have hq_cont : ContinuousOn q (Icc (-p.τ) 0) :=
        (((continuous_apply i).comp ((p.continuous_tickSol ϕ).comp
          (continuous_const.add continuous_id))).continuousOn).div continuousOn_const
          fun _ _ ↦ (p.posEquilib_pos hR₀ i).ne'
      obtain ⟨θ₁, _hθ₁_mem, hθ₁_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, p.zero_mem_Icc⟩ hq_cont
      refine ⟨q θ₁, fun s ↦ ?_⟩
      exact (div_le_iff₀ (p.posEquilib_pos hR₀ i)).mp (hθ₁_max s.2)
    choose c hci hcle using hmin_each
    choose M hMle using hmax_each
    let ε₀ : ℝ := min 1 (min (c 0) (min (c 1) (min (c 2) (c 3))))
    let lam₀ : ℝ := max 1 (max (M 0) (max (M 1) (max (M 2) (M 3))))
    have hε₀_pos : 0 < ε₀ :=
      lt_min zero_lt_one (lt_min (hci 0) (lt_min (hci 1) (lt_min (hci 2) (hci 3))))
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    have hlam₀_ge1 : 1 ≤ lam₀ := le_max_left _ _
    have hε₀_le_c : ∀ i : Fin 4, ε₀ ≤ c i := fun i ↦ by
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      · exact (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hM_le_lam₀ : ∀ i : Fin 4, M i ≤ lam₀ := fun i ↦ by
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
      · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
    let φ_sub := constHistory p.τ 4 (ε₀ • p.posEquilib)
    let φ_sup := constHistory p.τ 4 (lam₀ • p.posEquilib)
    let ψ_T₀ := historyMap u
      (Continuous.continuousOn (s := Ici (-p.τ)) (p.continuous_tickSol ϕ)) T₀ hT₀_nn
    have hφ_sub_nn : 0 ≤ φ_sub := fun _ i ↦
      mul_nonneg hε₀_pos.le (p.posEquilib_pos hR₀ i).le
    have hψ_nn : 0 ≤ ψ_T₀ := fun s ↦ p.tickSol_nonneg hϕ _ (by linarith [hT₀_nn, s.2.1])
    have hsub_le_ψ : φ_sub ≤ ψ_T₀ := fun s i ↦ by
      dsimp only [φ_sub, ψ_T₀]
      exact (mul_le_mul_of_nonneg_right (hε₀_le_c i) (p.posEquilib_pos hR₀ i).le).trans (hcle i s)
    have hψ_le_sup : ψ_T₀ ≤ φ_sup := fun s i ↦ by
      dsimp only [φ_sup, ψ_T₀]
      exact (hMle i s).trans (mul_le_mul_of_nonneg_right (hM_le_lam₀ i) (p.posEquilib_pos hR₀ i).le)
    have hsub_lim := p.tendsto_tickSol_const_subsol hR₀ hε₀_pos hε₀_le1
    have hsup_lim := p.tendsto_tickSol_const_supersol hR₀ hlam₀_ge1
    have hshift_lim : Tendsto (fun t : ℝ ↦ u (T₀ + t)) atTop (𝓝 p.posEquilib) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hsqueeze : Tendsto (fun t : ℝ ↦ u (T₀ + t) i) atTop (𝓝 (p.posEquilib i)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          ((continuous_apply i).continuousAt.tendsto.comp hsub_lim)
          ((continuous_apply i).continuousAt.tendsto.comp hsup_lim)
          (eventually_ge_atTop 0 |>.mono fun t _ht ↦ by
            dsimp only [u]
            rw [p.tickSol_shift hϕ (s := T₀) (t := t) hT₀_nn (by linarith [p.τ_nonneg])]
            exact p.tickSol_mono hφ_sub_nn hsub_le_ψ t (by linarith [p.τ_nonneg]) i)
          (eventually_ge_atTop 0 |>.mono fun t _ht ↦ by
            dsimp only [u]
            rw [p.tickSol_shift hϕ (s := T₀) (t := t) hT₀_nn (by linarith [p.τ_nonneg])]
            exact p.tickSol_mono hψ_nn hψ_le_sup t (by linarith [p.τ_nonneg]) i)
      exact hsqueeze
    have hpt_lim : Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib) := by
      have hback := hshift_lim.comp (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
      refine hback.congr fun t ↦ ?_
      simp [u]
    refine ⟨hpt_lim, ?_⟩
    rw [Metric.tendsto_atTop] at hpt_lim ⊢
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := hpt_lim (ε / 2) (by positivity)
    refine ⟨max T₁ 0 + p.τ, fun t ht ↦ ?_⟩
    have htnn : 0 ≤ t := by linarith [le_max_right T₁ 0, p.τ_nonneg, ht]
    rw [dite_eq_left htnn, dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun s ↦ ?_
    have hts : T₁ ≤ t + s.1 := by linarith [le_max_left T₁ 0, ht, s.2.1]
    have hd := hT₁ (t + s.1) hts
    rw [dist_eq_norm] at hd
    simpa [historyMap_apply, constHistory_apply] using hd.trans (by linarith)

/-- Non-vacuity witness for the sharp active-history cone: there exist valid parameters `p` with
`1 < p.R0` and a non-equilibrium initial history `ϕ` in `IsTickActiveHistory p` whose solution
converges to the positive equilibrium `p.posEquilib`. -/
theorem exists_tick_active_nonEquilib_witness :
    ∃ (p : BlackLeggedTickSystem) (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)),
      1 < p.R0 ∧ p.IsTickActiveHistory ϕ ∧ ϕ ≠ constHistory p.τ 4 p.posEquilib ∧
        Tendsto (fun t : ℝ ↦ p.tickSol ϕ t) atTop (𝓝 p.posEquilib) := by
  let p := counterexampleTickSystem
  have hR₀ : 1 < p.R0 := one_lt_counterexampleTickSystem_R0
  let ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ) := constHistory p.τ 4 ![1, 0, 0, 0]
  have hϕ_nn : 0 ≤ ϕ := fun θ i ↦ by
    change 0 ≤ ϕ θ i
    have hval : ϕ θ i = (![1, 0, 0, 0] : Fin 4 → ℝ) i := by
      simp only [ϕ, constHistory_apply]
    rw [hval]
    fin_cases i
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hact : p.IsTickActiveHistory ϕ := by
    refine ⟨hϕ_nn, Or.inl ?_⟩
    have hval : ϕ ⟨0, p.zero_mem_Icc⟩ 0 = (![1, 0, 0, 0] : Fin 4 → ℝ) 0 := by
      simp only [ϕ, constHistory_apply]
    rw [hval]
    exact zero_lt_one
  have hne : ϕ ≠ constHistory p.τ 4 p.posEquilib := fun h ↦ by
    have h1 := congrFun (DFunLike.congr_fun h ⟨0, p.zero_mem_Icc⟩) 1
    have hlhs : ϕ ⟨0, p.zero_mem_Icc⟩ 1 = (0 : ℝ) := by
      have hval : ϕ ⟨0, p.zero_mem_Icc⟩ 1 = (![1, 0, 0, 0] : Fin 4 → ℝ) 1 := by
        simp only [ϕ, constHistory_apply]
      exact hval
    have hrhs : constHistory p.τ 4 p.posEquilib ⟨0, p.zero_mem_Icc⟩ 1 = p.posEquilib 1 := by
      simp only [constHistory_apply]
    rw [hlhs, hrhs] at h1
    linarith [p.posEquilib_pos hR₀ 1]
  exact ⟨p, ϕ, hR₀, hact, hne, ((p.theorem4_1_ii_repaired hR₀).2.2.1 ϕ hact).1⟩

end RepairedTheorem41ii

end BlackLeggedTickSystem

end Papers.arxiv_2302_12613
