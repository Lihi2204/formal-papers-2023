module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Maximum Relative
   Divergence Principle for Grading Functions on Direct Products of Chains", arXiv:2303.14261,
   https://arxiv.org/abs/2303.14261. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14261.CompletelySeparable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# MRDP for Parameter-Controlled Grading Functions

Formalizes Section 6 of Alexander Dukhovny,
*Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
(`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.paramControlledGF` and `bundleRelDiv_paramControlledGF`:
  parameter-controlled grading function `F(\vec{i}) = \sum_{r=1}^R p_r F_r(i_r)` and expansion
  `\mathcal{D}(F \Vert N)\vert_W = \sum_{r=1}^R [p_r D_r - (M_r - m_r) p_r \ln p_r]`.
- `Papers.arxiv_2303_14261.paramControlledLagrange_iff_exp`,
  `existsUnique_paramControlled_multiplier`, `paramControlled_globalMax`, and
  `paramControlled_globalMax_eq_iff`: Lagrange multiplier characterization, existence and
  uniqueness of the normalization multiplier `\lambda`, and unique global optimality of
  `p^*_r = \exp(-1 + (D_r - \lambda)/(M_r - m_r))`.
- `Papers.arxiv_2303_14261.paramControlled_equalSpread`: equal-grade-spread specialization
  `p^*_r = c q^{D_r}` with `\ln q = (M - m)^{-1}` and `c^{-1} = \sum_{r=1}^R q^{D_r}`.
- `Papers.arxiv_2303_14261.nonvacuous_twoChain_bundle_witness`: concrete non-degenerate
  intended-domain witness on a `3 × 4` chain bundle (`R = 2`, `n = ![2, 3]`).

## Source correspondence

- `\label{MRDP for controlled GFs}` and `\label{probs}` (Section 6): `paramControlledGF`,
  `strictMono_paramControlledGF`, `bundleRelDiv_paramControlledGF`.
- Section 6 Lagrange system (`main.tex` lines 427–436): `paramControlledLagrange_iff_exp`,
  `existsUnique_paramControlled_multiplier`, `paramControlled_globalMax`,
  `paramControlled_globalMax_eq_iff`.
- Equal grade spread specialization (`main.tex` lines 437–444): `paramControlled_equalSpread`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2303_14261

open scoped BigOperators

/-! ### Parameter-Controlled Grading Functions -/

/-- Parameter-controlled grading function `F(\vec{i}) = \sum_{r=1}^R p_r F_r(i_r)` parameterized
by a probability distribution `p : Fin R → ℝ` over server types. -/
def paramControlledGF {R : ℕ} {n : Fin R → ℕ}
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) (p : Fin R → ℝ)
    (x : ChainBundle n) : ℝ :=
  ∑ r : Fin R, p r * F_comp r (x r)

theorem paramControlledGF_apply {R : ℕ} {n : Fin R → ℕ}
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) (p : Fin R → ℝ)
    (x : ChainBundle n) :
    paramControlledGF F_comp p x = ∑ r : Fin R, p r * F_comp r (x r) :=
  rfl

theorem strictMono_paramControlledGF {R : ℕ} {n : Fin R → ℕ}
    {F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ} {p : Fin R → ℝ}
    (hF : ∀ r : Fin R, StrictMono (F_comp r)) (hp : ∀ r : Fin R, 0 < p r) :
    StrictMono (paramControlledGF F_comp p) := by
  refine strictMono_of_completelyAdditivelySeparable
    ((isCompletelyAdditivelySeparable_iff (paramControlledGF F_comp p)
      (fun r i ↦ p r * F_comp r i)).mpr fun x ↦ paramControlledGF_apply F_comp p x)
    fun r i j hij ↦ ?_
  exact mul_lt_mul_of_pos_left (hF r hij) (hp r)

/-- **Equation (`\label{probs}`, line 422)**: When `p_r > 0` for all `r`, the relative divergence
`\mathcal{D}(F \Vert N)\vert_W` of `F(\vec{i}) = \sum_{r=1}^R p_r F_r(i_r)` equals
`\sum_{r=1}^R [p_r D_r - (M_r - m_r) p_r \ln p_r]`, where
`D_r = \mathcal{D}(F_r \Vert N_r)\vert_{W_r}`, `m_r = F_r(0)`, and `M_r = F_r(n_r)`. -/
theorem bundleRelDiv_paramControlledGF {R : ℕ} {n : Fin R → ℕ}
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) {p : Fin R → ℝ}
    (hp : ∀ r : Fin R, 0 < p r) :
    bundleRelDiv (paramControlledGF F_comp p) naturalGF =
      ∑ r : Fin R,
        (p r * chainRelDiv (F_comp r) (ordinalGF (n r)) -
          (F_comp r (Fin.last (n r)) - F_comp r 0) * p r * Real.log (p r)) := by
  rw [bundleRelDiv_completelyAdditivelySeparable_natural
    ((isCompletelyAdditivelySeparable_iff (paramControlledGF F_comp p)
      (fun r i ↦ p r * F_comp r i)).mpr fun x ↦ paramControlledGF_apply F_comp p x)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [chainRelDiv_smul_ordinal (hp r) (F_comp r)]
  ring

/-! ### Lagrange Characterization, Existence, and Global Optimality (`main.tex` lines 427–436) -/

/-- **Lagrange stationarity equivalence (`main.tex` lines 429–433)**: For `M_r - m_r > 0` and
`p_r > 0`, `D_r - (M_r - m_r)(\ln p_r + 1) - \lambda = 0` holds if and only if
`p_r = \exp(-1 + (D_r - \lambda) / (M_r - m_r))`. -/
theorem paramControlledLagrange_iff_exp {D m M p lam : ℝ} (hspan : 0 < M - m) (hp : 0 < p) :
    D - (M - m) * (Real.log p + 1) - lam = 0 ↔
      p = Real.exp (-1 + (D - lam) / (M - m)) := by
  have hne : M - m ≠ 0 := ne_of_gt hspan
  constructor
  · intro h
    have hlog : Real.log p = -1 + (D - lam) / (M - m) := by
      have h1 : (M - m) * (Real.log p + 1) = D - lam := by linarith
      have h2 : Real.log p + 1 = (D - lam) / (M - m) := (eq_div_iff hne).mpr (by linarith)
      linarith
    rw [← hlog, Real.exp_log hp]
  · intro h
    rw [h, Real.log_exp]
    field_simp [hne]
    ring

/-- **Existence and uniqueness of the Lagrange multiplier `\lambda` (`main.tex` line 435)**:
For `R ≥ 1` and positive grade spans `M_r - m_r > 0`, there exists a unique `\lambda \in \mathbb{R}`
such that `\sum_{r=1}^R \exp(-1 + (D_r - \lambda)/(M_r - m_r)) = 1`. -/
theorem existsUnique_paramControlled_multiplier {R : ℕ} (hR : 0 < R)
    (D m M : Fin R → ℝ) (hspan : ∀ r : Fin R, 0 < M r - m r) :
    ∃! lam : ℝ, ∑ r : Fin R, Real.exp (-1 + (D r - lam) / (M r - m r)) = 1 := by
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let g : ℝ → ℝ := fun lam ↦ ∑ r : Fin R, Real.exp (-1 + (D r - lam) / (M r - m r))
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_anti : StrictAnti g := by
    intro lam₁ lam₂ hlt
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ ?_
    rw [Real.exp_lt_exp]
    have hdiv : (D r - lam₂) / (M r - m r) < (D r - lam₁) / (M r - m r) :=
      div_lt_div_of_pos_right (by linarith) (hspan r)
    linarith
  let r₀ : Fin R := ⟨0, hR⟩
  have hmem_r₀ : r₀ ∈ (Finset.univ : Finset (Fin R)) := Finset.mem_univ r₀
  let lamLo : ℝ := D r₀ - (M r₀ - m r₀)
  have hg_lo : 1 ≤ g lamLo := by
    have hterm_ge : 1 ≤ Real.exp (-1 + (D r₀ - lamLo) / (M r₀ - m r₀)) := by
      have harg : -1 + (D r₀ - lamLo) / (M r₀ - m r₀) = 0 := by
        dsimp [lamLo]
        field_simp [ne_of_gt (hspan r₀)]
        ring
      rw [harg, Real.exp_zero]
    have hle_sum : Real.exp (-1 + (D r₀ - lamLo) / (M r₀ - m r₀)) ≤ g lamLo :=
      Finset.single_le_sum (f := fun r : Fin R ↦ Real.exp (-1 + (D r - lamLo) / (M r - m r)))
        (fun r _ ↦ Real.exp_nonneg _) hmem_r₀
    linarith
  let δMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun r : Fin R ↦ M r - m r)
  let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty D
  let lamHi : ℝ := dMax + δMax * (Real.log (R : ℝ) + 1)
  have hg_hi : g lamHi ≤ 1 := by
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
    have hinv_eq : (R : ℝ)⁻¹ = Real.exp (-Real.log (R : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hR_pos]
    have hterm_le : ∀ r : Fin R,
        Real.exp (-1 + (D r - lamHi) / (M r - m r)) ≤ (R : ℝ)⁻¹ := by
      intro r
      rw [hinv_eq, Real.exp_le_exp]
      have hDr : D r ≤ dMax := Finset.le_sup' D (Finset.mem_univ r)
      have hδr : M r - m r ≤ δMax := Finset.le_sup' (fun j ↦ M j - m j) (Finset.mem_univ r)
      have hnum : D r - lamHi ≤ -(δMax * (Real.log (R : ℝ) + 1)) := by
        dsimp [lamHi]
        linarith
      have hdiv1 : (D r - lamHi) / (M r - m r) ≤
          (-(δMax * (Real.log (R : ℝ) + 1))) / (M r - m r) :=
        div_le_div_of_nonneg_right hnum (le_of_lt (hspan r))
      have hdiv2 : (-(δMax * (Real.log (R : ℝ) + 1))) / (M r - m r) ≤
          -(Real.log (R : ℝ) + 1) := by
        rw [div_le_iff₀ (hspan r)]
        have hmul : (M r - m r) * (Real.log (R : ℝ) + 1) ≤ δMax * (Real.log (R : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hδr (by linarith)
        calc
          -(δMax * (Real.log (R : ℝ) + 1)) ≤ -((M r - m r) * (Real.log (R : ℝ) + 1)) :=
            neg_le_neg hmul
          _ = -(Real.log (R : ℝ) + 1) * (M r - m r) := by ring
      linarith
    calc
      g lamHi ≤ ∑ _r : Fin R, (R : ℝ)⁻¹ := Finset.sum_le_sum fun r _ ↦ hterm_le r
      _ = (R : ℝ) * (R : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hR_pos)
  have hlo_le_hi : lamLo ≤ lamHi := by
    by_contra hgt
    push Not at hgt
    have := hg_anti hgt
    linarith
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc' hlo_le_hi hg_cont.continuousOn ⟨hg_hi, hg_lo⟩
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have := hg_anti hlt
    linarith
  · rfl
  · have := hg_anti hgt
    linarith

/-- **Global optimality of the parameter-controlled exponential distribution (`main.tex`
lines 421–435)**: When `M_r - m_r > 0` and `p^*_r = \exp(-1 + (D_r - \lambda)/(M_r - m_r))`
satisfies `\sum_{r=1}^R p^*_r = 1`, `p^*` globally maximizes
`\sum_{r=1}^R [p_r D_r - (M_r - m_r) p_r \ln p_r]` over all probability vectors `p` (`p_r ≥ 0`,
`\sum_{r=1}^R p_r = 1`). -/
theorem paramControlled_globalMax {R : ℕ} (D m M p : Fin R → ℝ) (lam : ℝ)
    (hspan : ∀ r : Fin R, 0 < M r - m r)
    (hpstar_sum : ∑ r : Fin R, Real.exp (-1 + (D r - lam) / (M r - m r)) = 1)
    (hp0 : ∀ r : Fin R, 0 ≤ p r)
    (hpsum : ∑ r : Fin R, p r = 1) :
    ∑ r : Fin R, (p r * D r - (M r - m r) * p r * Real.log (p r)) ≤
      ∑ r : Fin R,
        (Real.exp (-1 + (D r - lam) / (M r - m r)) * D r -
          (M r - m r) * Real.exp (-1 + (D r - lam) / (M r - m r)) *
            Real.log (Real.exp (-1 + (D r - lam) / (M r - m r)))) := by
  let pstar : Fin R → ℝ := fun r ↦ Real.exp (-1 + (D r - lam) / (M r - m r))
  have hpstar_pos : ∀ r : Fin R, 0 < pstar r := fun r ↦ Real.exp_pos _
  have hlag : ∀ r : Fin R,
      D r - (M r - m r) * Real.log (pstar r) = (M r - m r) + lam := by
    intro r
    have h0 := (paramControlledLagrange_iff_exp (hspan r) (hpstar_pos r)).mpr rfl
    linarith
  have hpt : ∀ r : Fin R,
      (M r - m r) * (p r - pstar r) ≤
        (M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) := by
    intro r
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hspan r))
    have hlog := Real.self_sub_one_le_mul_log (x := p r / pstar r)
      (div_nonneg (hp0 r) (le_of_lt (hpstar_pos r)))
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hpstar_pos r))
    have h1 : pstar r * (p r / pstar r - 1) = p r - pstar r := by
      field_simp [ne_of_gt (hpstar_pos r)]
    have h2 : pstar r * ((p r / pstar r) * Real.log (p r / pstar r)) =
        p r * Real.log (p r) - p r * Real.log (pstar r) := by
      by_cases hpr : p r = 0
      · simp [hpr]
      · rw [Real.log_div hpr (ne_of_gt (hpstar_pos r))]
        field_simp [ne_of_gt (hpstar_pos r)]
    linarith
  have hsum_nonneg : 0 ≤ ∑ r : Fin R,
      ((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
        (M r - m r) * (p r - pstar r)) :=
    Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (hpt r)
  have hobj_diff :
      (∑ r : Fin R, (pstar r * D r - (M r - m r) * pstar r * Real.log (pstar r))) -
        (∑ r : Fin R, (p r * D r - (M r - m r) * p r * Real.log (p r))) =
      ∑ r : Fin R,
        ((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
          (M r - m r) * (p r - pstar r)) := by
    calc
      (∑ r : Fin R, (pstar r * D r - (M r - m r) * pstar r * Real.log (pstar r))) -
          (∑ r : Fin R, (p r * D r - (M r - m r) * p r * Real.log (p r)))
        = ∑ r : Fin R,
            ((pstar r * D r - (M r - m r) * pstar r * Real.log (pstar r)) -
              (p r * D r - (M r - m r) * p r * Real.log (p r))) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ r : Fin R,
            (((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
              (M r - m r) * (p r - pstar r)) + lam * (pstar r - p r)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr := hlag r
          calc
            pstar r * D r - (M r - m r) * pstar r * Real.log (pstar r) -
                (p r * D r - (M r - m r) * p r * Real.log (p r))
              = (pstar r - p r) * (D r - (M r - m r) * Real.log (pstar r)) +
                  (M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) := by ring
            _ = (pstar r - p r) * ((M r - m r) + lam) +
                  (M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) := by rw [hr]
            _ = ((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
                  (M r - m r) * (p r - pstar r)) + lam * (pstar r - p r) := by ring
      _ = (∑ r : Fin R,
            ((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
              (M r - m r) * (p r - pstar r))) +
          lam * ((∑ r : Fin R, pstar r) - (∑ r : Fin R, p r)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          exact Finset.sum_sub_distrib _ _
      _ = ∑ r : Fin R,
            ((M r - m r) * (p r * Real.log (p r) - p r * Real.log (pstar r)) -
              (M r - m r) * (p r - pstar r)) := by
          rw [hpstar_sum, hpsum, sub_self, mul_zero, add_zero]
  dsimp [pstar] at hobj_diff
  linarith

/-- **Equal grade spread specialization (`main.tex` lines 437–444)**: When all chains share the
same grade spread `M_r - m_r = \Delta > 0`, setting `q = \exp(\Delta^{-1})` (so
`\ln q = \Delta^{-1}`) and `c = (\sum_{r=1}^R q^{D_r})^{-1}`, the optimal probability
distribution is `p^*_r = c q^{D_r}`. -/
theorem paramControlled_equalSpread {R : ℕ} (hR : 0 < R) (D : Fin R → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q := Real.exp (Δ⁻¹)
    let c := (∑ r : Fin R, q ^ (D r))⁻¹
    let pstar : Fin R → ℝ := fun r ↦ c * q ^ (D r)
    Real.log q = Δ⁻¹ ∧
      (∀ r : Fin R, 0 < pstar r) ∧
      (∑ r : Fin R, pstar r = 1) ∧
      (∀ p : Fin R → ℝ, (∀ r : Fin R, 0 ≤ p r) → (∑ r : Fin R, p r = 1) →
        ∑ r : Fin R, (p r * D r - Δ * p r * Real.log (p r)) ≤
          ∑ r : Fin R, (pstar r * D r - Δ * pstar r * Real.log (pstar r))) := by
  dsimp only
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let q := Real.exp (Δ⁻¹)
  have hq : 0 < q := Real.exp_pos _
  have hlogq : Real.log q = Δ⁻¹ := Real.log_exp _
  have hsumq_pos : 0 < ∑ r : Fin R, q ^ (D r) :=
    Finset.sum_pos (fun r _ ↦ Real.rpow_pos_of_pos hq _) Finset.univ_nonempty
  let c := (∑ r : Fin R, q ^ (D r))⁻¹
  have hc : 0 < c := inv_pos.mpr hsumq_pos
  let lam := Δ * (-Real.log c - 1)
  have hexp_eq : ∀ r : Fin R,
      Real.exp (-1 + (D r - lam) / Δ) = c * q ^ (D r) := by
    intro r
    have harg : -1 + (D r - lam) / Δ = Real.log c + D r * Δ⁻¹ := by
      dsimp [lam]
      field_simp [ne_of_gt hΔ]
      ring
    rw [harg, Real.exp_add, Real.exp_log hc, mul_comm (D r) Δ⁻¹,
      Real.rpow_def_of_pos hq, hlogq]
  have hpstar_sum : ∑ r : Fin R, Real.exp (-1 + (D r - lam) / Δ) = 1 := by
    simp_rw [hexp_eq, ← Finset.mul_sum]
    dsimp [c]
    exact inv_mul_cancel₀ (ne_of_gt hsumq_pos)
  refine ⟨hlogq, fun r ↦ mul_pos hc (Real.rpow_pos_of_pos hq _), ?_, fun p hp0 hpsum ↦ ?_⟩
  · have hsum_eq : (∑ r : Fin R, c * q ^ (D r)) =
        ∑ r : Fin R, Real.exp (-1 + (D r - lam) / Δ) :=
      Finset.sum_congr rfl fun r _ ↦ (hexp_eq r).symm
    rw [hsum_eq, hpstar_sum]
  · have hmax := paramControlled_globalMax D (fun _ ↦ 0) (fun _ ↦ Δ) p lam
      (fun _ ↦ by simpa using hΔ) (by simpa using hpstar_sum) hp0 hpsum
    simp only [sub_zero] at hmax
    have hsum_eq :
        (∑ r : Fin R,
          (Real.exp (-1 + (D r - lam) / Δ) * D r -
            Δ * Real.exp (-1 + (D r - lam) / Δ) *
              Real.log (Real.exp (-1 + (D r - lam) / Δ)))) =
        ∑ r : Fin R, (c * q ^ (D r) * D r - Δ * (c * q ^ (D r)) * Real.log (c * q ^ (D r))) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hexp_eq r]
    rwa [hsum_eq] at hmax

/-! ### Non-Vacuity Witness on a Concrete Non-Degenerate Chain Bundle -/

/-- Intended-domain non-vacuity check: on a `3 × 4` chain bundle (`R = 2`, `n = ![2, 3]`,
`totalSteps n = 5`) with non-linear strictly increasing component grading functions
`F_0(i) = i^2 + i` and `F_1(j) = 2 j + 1`, the parameter-controlled grading function
`F(i, j) = p_0 F_0(i) + p_1 F_1(j)` at the optimal distribution `p^*` is strictly monotone and
satisfies the exact Section 6 relative divergence formula. -/
theorem nonvacuous_twoChain_bundle_witness :
    let n : Fin 2 → ℕ := ![2, 3]
    let F_comp : ∀ r : Fin 2, Fin (n r + 1) → ℝ := fun r i ↦
      if (r : ℕ) = 0 then (i : ℝ) ^ 2 + (i : ℝ) else 2 * (i : ℝ) + 1
    totalSteps n = 5 ∧
      (∀ r : Fin 2, StrictMono (F_comp r)) ∧
      ∃ (lam : ℝ),
        let m : Fin 2 → ℝ := fun r ↦ F_comp r 0
        let M : Fin 2 → ℝ := fun r ↦ F_comp r (Fin.last (n r))
        let D : Fin 2 → ℝ := fun r ↦ chainRelDiv (F_comp r) (ordinalGF (n r))
        let pstar : Fin 2 → ℝ := fun r ↦ Real.exp (-1 + (D r - lam) / (M r - m r))
        (∀ r : Fin 2, 0 < pstar r) ∧
        (∑ r : Fin 2, pstar r = 1) ∧
        StrictMono (paramControlledGF F_comp pstar) ∧
        bundleRelDiv (paramControlledGF F_comp pstar) naturalGF =
          ∑ r : Fin 2, (pstar r * D r - (M r - m r) * pstar r * Real.log (pstar r)) := by
  dsimp only
  let n : Fin 2 → ℕ := ![2, 3]
  let F_comp : ∀ r : Fin 2, Fin (n r + 1) → ℝ := fun r i ↦
    if (r : ℕ) = 0 then (i : ℝ) ^ 2 + (i : ℝ) else 2 * (i : ℝ) + 1
  have hsteps : totalSteps n = 5 := by
    simp [totalSteps_def, Fin.sum_univ_two, n]
  have hstrict : ∀ r : Fin 2, StrictMono (F_comp r) := by
    intro r i j hij
    fin_cases r
    · simp only [F_comp, ↓reduceIte]
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    · simp only [F_comp, one_ne_zero, ↓reduceIte]
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      linarith
  have hspan : ∀ r : Fin 2, 0 < F_comp r (Fin.last (n r)) - F_comp r 0 := by
    intro r
    apply sub_pos.mpr
    apply hstrict r
    fin_cases r <;> decide
  obtain ⟨lam, hlam, _⟩ := existsUnique_paramControlled_multiplier (by decide : 0 < 2)
    (fun r ↦ chainRelDiv (F_comp r) (ordinalGF (n r)))
    (fun r ↦ F_comp r 0) (fun r ↦ F_comp r (Fin.last (n r))) hspan
  refine ⟨hsteps, hstrict, lam, fun _ ↦ Real.exp_pos _, hlam,
    strictMono_paramControlledGF hstrict (fun _ ↦ Real.exp_pos _),
    bundleRelDiv_paramControlledGF F_comp (fun _ ↦ Real.exp_pos _)⟩

end Papers.arxiv_2303_14261
