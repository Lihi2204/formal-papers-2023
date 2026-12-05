module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2306.00201/README.md.
-/

public import Papers.arxiv_2306_00201.TemporalVariability

/-!
# Adaptive Two-Step Lagged Regularization Schedule

Formalization of Corollary 4.3 (`\label{cor:temporal}`, `temperal.tex:70-80`) and Appendix B
(`\label{sec:prof_temporal}`, `appendix.tex:12-57`) of Keyi Chen and Francesco Orabona,
*Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`), together with
counterexamples showing (1) why the additive `G` term in the first branch of Corollary 4.3 is
necessary and (2) why the nonnegativity condition `0 ≤ γ_t` cannot be omitted in time-varying
Generalized Implicit FTRL.

Rounds are 0-indexed (`t = 0, ..., T - 1`), corresponding to rounds `1, ..., T` in the paper.

## Main declarations

- `Papers.«arxiv-2306.00201».temporalGamma` and `Papers.«arxiv-2306.00201».temporalLambda`:
  single-round stability quantity `γ_t` and two-step lagged adaptive regularization weight `λ_t`,
  with `temporalGamma_def`, `temporalGamma_apply`, `temporalLambda_def`, `temporalLambda_zero`,
  `temporalLambda_one`, `temporalLambda_succ_of_one_le`, `temporalLambda_mono`,
  `temporalLambda_ge_div`, `temporalGamma_nonneg_of_isMinOn_prox`, and `temporalGamma_le_min`.
- `Papers.«arxiv-2306.00201».beta_mul_temporalLambda_le_five_fourths` and
  `Papers.«arxiv-2306.00201».beta_mul_temporalLambda_le_seven_fourths`: adaptive induction bounds
  for the two-step lagged schedule (`appendix.tex:43-51`).
- `Papers.«arxiv-2306.00201».cor_temporal_of_mem_subdifferential`,
  `Papers.«arxiv-2306.00201».cor_temporal`,
  `Papers.«arxiv-2306.00201».cor_temporal_ereal`, and
  `Papers.«arxiv-2306.00201».cor_temporal_concrete_witness`: repaired Corollary 4.3
  (`\label{cor:temporal}`) and its unconditional 1D quadratic non-vacuity witness.
- `Papers.«arxiv-2306.00201».counterexample_cor_temporal_missing_G`: explicit counterexample
  showing the necessity of the additive `G` term in the first branch of Corollary 4.3.
- `Papers.«arxiv-2306.00201».counterexample_temporalLambda_nonmonotone`: explicit counterexample
  showing that `γ_t` can be strictly negative and `λ_t` non-monotone when `λ_{t+1} > λ_t`.

## Source correspondence

Read against `arXiv:2306.00201v1`:
- `temperal.tex:70-80` (`\label{cor:temporal}`) and `appendix.tex:12-57`
  (`\label{sec:prof_temporal}`): `temporalGamma`, `temporalLambda`, `temporalGamma_le_min`,
  `beta_mul_temporalLambda_le_five_fourths`, `beta_mul_temporalLambda_le_seven_fourths`,
  `cor_temporal_of_mem_subdifferential`, `cor_temporal`, `cor_temporal_ereal`,
  `cor_temporal_concrete_witness`, `counterexample_cor_temporal_missing_G`,
  `counterexample_temporalLambda_nonmonotone`.

## Source correspondence notes

In `arXiv:2306.00201v1` (`arXiv:2306.00201`, see
`Papers/arxiv-2306.00201/README.md`):
- `temperal.tex:77` (Corollary 4.3): the first branch of the minimum is printed as
  `β⁻¹ (ℓ_1(x_1) - ℓ_T(x_{T+1}) + V_T)`, omitting the additive `G` term arising from the initial
  regularization `G * β` in `β * λ_{T+1} = G + β⁻¹ ∑_{i=1}^{T-1} γ_i` (`appendix.tex:24-30`);
  `counterexample_cor_temporal_missing_G` demonstrates that the un-repaired bound fails for `T = 1`.
- `appendix.tex:19` prints `β^2 ∑_{t=1}^T γ_t` instead of `∑_{t=1}^T γ_t`.
- `temperal.tex:73` and `appendix.tex:46-50`: nonnegativity `γ_t ≥ 0` holds in Implicit OMD
  (Campolongo & Orabona 2020) and in constant-`λ_t` FTRL (`temporalGamma_nonneg_of_isMinOn_prox`),
  whereas in time-varying Generalized Implicit FTRL with `λ_{t+1} > λ_t` and `ℓ_t = 0` one can
  have `γ_t < 0` (`counterexample_temporalLambda_nonmonotone`); `cor_temporal` therefore assumes
  `0 ≤ temporalGamma ℓ x lam p t` explicitly (and `cor_temporal_of_lambda_mono` derives it from
  `∀ t ≤ T, lam t ≤ lam (t + 1)`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Two-step lagged adaptive regularization schedule (`\label{cor:temporal}`) -/

section CorollaryTemporal

private lemma lowerSemicontinuous_const_mul {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {c : ℝ} (hc : 0 ≤ c) :
    LowerSemicontinuous (fun x ↦ c * f x) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using lowerSemicontinuous_const
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    have hset : (fun x ↦ c * f x) ⁻¹' Ioi y = f ⁻¹' Ioi (y / c) := by
      ext x
      simp only [mem_preimage, mem_Ioi, div_lt_iff₀' hpos]
    rw [hset]
    exact hf.isOpen_preimage (y / c)

/-- Single-round stability quantity
`γ_t = ℓ_t(x_t) - ℓ_t(x_{t+1}) - (λ_t / 2) p(x_{t+1} - x_t)^2` (`temperal.tex:73`). -/
def temporalGamma {E : Type*} [Sub E] (ℓ : ℕ → E → ℝ) (x : ℕ → E) (lam : ℕ → ℝ) (p : E → ℝ)
    (t : ℕ) : ℝ :=
  ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2

/-- Defining formula of `Papers.«arxiv-2306.00201».temporalGamma`. -/
theorem temporalGamma_def {E : Type*} [Sub E] (ℓ : ℕ → E → ℝ) (x : ℕ → E) (lam : ℕ → ℝ)
    (p : E → ℝ) (t : ℕ) :
    temporalGamma ℓ x lam p t =
      ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».temporalGamma`. -/
@[simp, grind =]
theorem temporalGamma_apply {E : Type*} [Sub E] (ℓ : ℕ → E → ℝ) (x : ℕ → E) (lam : ℕ → ℝ)
    (p : E → ℝ) (t : ℕ) :
    temporalGamma ℓ x lam p t =
      ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 :=
  rfl

/-- Two-step lagged adaptive regularization weight
`λ_t = β⁻² (G * β + ∑_{i < t - 1} γ_i)` (`temperal.tex:73`), giving `λ_0 = λ_1 = G / β` and
`λ_{t+1} = λ_t + γ_{t-1} / β²` for `1 ≤ t`. -/
def temporalLambda (G β : ℝ) (γ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 / β ^ 2) * (G * β + ∑ i ∈ Finset.range (t - 1), γ i)

/-- Defining formula of `Papers.«arxiv-2306.00201».temporalLambda`. -/
theorem temporalLambda_def (G β : ℝ) (γ : ℕ → ℝ) (t : ℕ) :
    temporalLambda G β γ t = (1 / β ^ 2) * (G * β + ∑ i ∈ Finset.range (t - 1), γ i) :=
  rfl

/-- Initial weight `temporalLambda G β γ 0 = G / β`. -/
@[simp, grind =]
theorem temporalLambda_zero (G β : ℝ) (γ : ℕ → ℝ) :
    temporalLambda G β γ 0 = G / β := by
  simp only [temporalLambda_def, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, add_zero]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hβ]

/-- Second weight `temporalLambda G β γ 1 = G / β`. -/
@[simp, grind =]
theorem temporalLambda_one (G β : ℝ) (γ : ℕ → ℝ) :
    temporalLambda G β γ 1 = G / β := by
  simp only [temporalLambda_def, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
  by_cases hβ : β = 0
  · simp [hβ]
  · field_simp [hβ]

/-- One-step recurrence `temporalLambda G β γ (t + 1) = temporalLambda G β γ t + γ (t - 1) / β ^ 2`
for `1 ≤ t`. -/
theorem temporalLambda_succ_of_one_le (G β : ℝ) (γ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    temporalLambda G β γ (t + 1) = temporalLambda G β γ t + γ (t - 1) / β ^ 2 := by
  rw [temporalLambda_def, temporalLambda_def, Nat.add_sub_cancel]
  have hsucc : (t - 1) + 1 = t := Nat.sub_add_cancel ht
  have hsum : ∑ i ∈ Finset.range t, γ i = (∑ i ∈ Finset.range (t - 1), γ i) + γ (t - 1) := by
    conv_lhs => rw [← hsucc]
    exact Finset.sum_range_succ γ (t - 1)
  rw [hsum]
  ring

/-- Monotonicity `temporalLambda G β γ t ≤ temporalLambda G β γ (t + 1)` when `γ` is nonnegative. -/
theorem temporalLambda_mono (G β : ℝ) {γ : ℕ → ℝ} {t : ℕ} (hγ : ∀ i < t, 0 ≤ γ i) :
    temporalLambda G β γ t ≤ temporalLambda G β γ (t + 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [temporalLambda_zero, temporalLambda_one]
  · rw [temporalLambda_succ_of_one_le G β γ ht]
    have hnn : 0 ≤ γ (t - 1) / β ^ 2 := div_nonneg (hγ (t - 1) (by omega)) (sq_nonneg β)
    linarith

/-- Equivalence `temporalLambda G β γ (t + 1) ≤ temporalLambda G β γ (t + 2) ↔ 0 ≤ γ t` for
`β ≠ 0`. -/
theorem temporalLambda_succ_le_succ_iff (G : ℝ) {β : ℝ} (hβ : β ≠ 0) (γ : ℕ → ℝ) (t : ℕ) :
    temporalLambda G β γ (t + 1) ≤ temporalLambda G β γ (t + 2) ↔ 0 ≤ γ t := by
  have hsucc := temporalLambda_succ_of_one_le G β γ (t := t + 1) (Nat.le_add_left 1 t)
  rw [Nat.add_sub_cancel] at hsucc
  rw [hsucc, le_add_iff_nonneg_right]
  exact ⟨fun h ↦ by
      by_contra hlt
      push Not at hlt
      have : γ t / β ^ 2 < 0 := div_neg_of_neg_of_pos hlt (sq_pos_of_ne_zero hβ)
      linarith,
    fun h ↦ div_nonneg h (sq_nonneg β)⟩

/-- Lower bound `G / β ≤ temporalLambda G β γ t` when `γ` is nonnegative. -/
theorem temporalLambda_ge_div (G β : ℝ) {γ : ℕ → ℝ} {t : ℕ} (hγ : ∀ i < t - 1, 0 ≤ γ i) :
    G / β ≤ temporalLambda G β γ t := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range (t - 1), γ i :=
    Finset.sum_nonneg fun i hi ↦ hγ i (Finset.mem_range.1 hi)
  rw [temporalLambda_def]
  have h0 : G / β = (1 / β ^ 2) * (G * β) := by
    by_cases hβ : β = 0
    · simp [hβ]
    · field_simp [hβ]
  rw [h0]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Nonnegativity `0 ≤ temporalGamma ℓ x lam p t` whenever `x (t + 1)` minimizes the proximal
objective `w ↦ ℓ_t(w) + (λ_t / 2) p(w - x_t)^2` on `V` (as in Implicit OMD or constant-`λ`
FTRL). -/
theorem temporalGamma_nonneg_of_isMinOn_prox {E : Type*} [AddCommGroup E] {V : Set E}
    {ℓ : ℕ → E → ℝ} {x : ℕ → E} {lam : ℕ → ℝ} {p : E → ℝ} {t : ℕ}
    (hp0 : p 0 = 0) (hx_cur : x t ∈ V)
    (hprox : IsMinOn (fun w ↦ ℓ t w + (lam t / 2) * (p (w - x t)) ^ 2) V (x (t + 1))) :
    0 ≤ temporalGamma ℓ x lam p t := by
  have hle := hprox hx_cur
  simp only [Set.mem_ofPred_eq, sub_self, hp0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hle
  rw [temporalGamma_def]
  linarith

section AdaptiveBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-round upper bound `γ_t ≤ min (β * q(g_t) / 2) (q(g_t)^2 / (2 * λ_t))`
(`appendix.tex:33-41`). -/
theorem temporalGamma_le_min {ℓ : ℕ → E → ℝ} {x g : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ}
    {G β : ℝ} {t : ℕ} (hd : TauCeti.IsDualNormPair p q)
    (hG : 0 < G) (hβ : 0 < β) (hlam_pos : 0 < lam t) (hlam_ge : G / β ≤ lam t)
    (hg_bound : q (g t) ≤ G)
    (hg_mem : g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t)) :
    temporalGamma ℓ x lam p t ≤ min (β * q (g t) / 2) ((q (g t)) ^ 2 / (2 * lam t)) := by
  have hsub := subgradient_loss_sub_le hg_mem (x (t + 1))
  have hp_symm : p (x t - x (t + 1)) = p (x (t + 1) - x t) := by
    rw [← neg_sub (x (t + 1)) (x t), hd.neg_left]
  have hholder : ⟪g t, x t - x (t + 1)⟫_ℝ ≤ p (x (t + 1) - x t) * q (g t) := by
    rw [real_inner_comm, ← hp_symm]
    exact hd.inner_le (x t - x (t + 1)) (g t)
  have hsq_nn : 0 ≤ (lam t * p (x (t + 1) - x t) - q (g t)) ^ 2 / (2 * lam t) := by positivity
  have hyoung : (q (g t)) ^ 2 / (2 * lam t) -
      (p (x (t + 1) - x t) * q (g t) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) =
      (lam t * p (x (t + 1) - x t) - q (g t)) ^ 2 / (2 * lam t) := by
    field_simp [hlam_pos.ne']
    ring
  have hbound2 : temporalGamma ℓ x lam p t ≤ (q (g t)) ^ 2 / (2 * lam t) := by
    rw [temporalGamma_def]
    linarith
  have hbound1 : (q (g t)) ^ 2 / (2 * lam t) ≤ β * q (g t) / 2 := by
    have hq_nn : 0 ≤ q (g t) := hd.nonneg_right (g t)
    have hGβ_pos : 0 < G / β := div_pos hG hβ
    have hdiv_le : (q (g t)) ^ 2 / (2 * lam t) ≤ (q (g t)) ^ 2 / (2 * (G / β)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hnum_le : (q (g t)) ^ 2 / (2 * (G / β)) ≤ (G * q (g t)) / (2 * (G / β)) := by
      gcongr
      nlinarith
    have heq : (G * q (g t)) / (2 * (G / β)) = β * q (g t) / 2 := by
      field_simp [hG.ne', hβ.ne']
    linarith
  exact le_min (hbound2.trans hbound1) hbound2

end AdaptiveBounds

private lemma adaptive_two_step_induction_five_fourths {A a : ℕ → ℝ} {G : ℝ} {K : ℕ}
    (hG : 0 < G) (hA0 : A 0 = G) (hA1 : A 1 = G)
    (hA_mono : ∀ k < K, A k ≤ A (k + 1))
    (ha_nn : ∀ k ≤ K, 0 ≤ a k) (ha_le : ∀ k ≤ K, a k ≤ G)
    (hstep : ∀ s < K, A (s + 2) ≤ A (s + 1) + min (a s / 2) ((a s) ^ 2 / (2 * A s))) :
    ∀ k ≤ K, A (k + 1) ≤ G + Real.sqrt ((5 / 4) * ∑ i ∈ Finset.range k, (a i) ^ 2) := by
  intro k hk
  induction k with
  | zero =>
    rw [hA1, Finset.range_zero, Finset.sum_empty, mul_zero, Real.sqrt_zero, add_zero]
  | succ s ih =>
    have hsK : s < K := Nat.lt_of_succ_le hk
    have ih' := ih hsK.le
    set S := ∑ i ∈ Finset.range s, (a i) ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
    have hsum_succ : ∑ i ∈ Finset.range (s + 1), (a i) ^ 2 = S + (a s) ^ 2 :=
      Finset.sum_range_succ _ s
    rw [hsum_succ]
    have hAs_ge_G : G ≤ A s := by
      rw [← hA0]
      have hrec_ge : ∀ m ≤ s, A 0 ≤ A m := fun m hm ↦ by
        induction m with
        | zero => exact le_rfl
        | succ j ihj =>
          exact (ihj (Nat.le_of_succ_le hm)).trans
            (hA_mono j (lt_of_lt_of_le (Nat.lt_of_succ_le hm) hsK.le))
      exact hrec_ge s le_rfl
    have hAs_pos : 0 < A s := hG.trans_le hAs_ge_G
    have hgap : A (s + 1) - A s ≤ G / 2 := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [hA1, hA0, sub_self]; positivity
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        have hm1 := hstep m (by omega)
        have hm2 := min_le_left (a m / 2) ((a m) ^ 2 / (2 * A m))
        linarith [ha_le m (by omega)]
    have hrec : A (s + 2) ≤ A (s + 1) + (a s) ^ 2 / (2 * A s) := by
      have h1 := hstep s hsK
      have h2 := min_le_right (a s / 2) ((a s) ^ 2 / (2 * A s))
      linarith
    by_cases hcase : A (s + 1) ≤ G + (4 / 5) * Real.sqrt ((5 / 4) * S)
    · have hdiv_le : (a s) ^ 2 / (2 * A s) ≤ (a s) ^ 2 / (2 * G) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      suffices hgoal :
          (4 / 5) * Real.sqrt ((5 / 4) * S) + (a s) ^ 2 / (2 * G) ≤
            Real.sqrt ((5 / 4) * (S + (a s) ^ 2)) by
        linarith
      refine Real.le_sqrt_of_sq_le ?_
      have hsq_S : (Real.sqrt ((5 / 4) * S)) ^ 2 = (5 / 4) * S :=
        Real.sq_sqrt (by positivity)
      have has_nn := ha_nn s hsK.le
      have has_le := ha_le s hsK.le
      have hquad1 : (a s) ^ 2 / G ≤ a s := by
        rw [div_le_iff₀ hG]
        nlinarith
      have hprod_le : (4 / 5) * Real.sqrt ((5 / 4) * S) * ((a s) ^ 2 / G) ≤
          (4 / 5) * Real.sqrt ((5 / 4) * S) * a s :=
        mul_le_mul_of_nonneg_left hquad1 (by positivity)
      have hamgm : (4 / 5) * Real.sqrt ((5 / 4) * S) * a s ≤
          (9 / 20) * S + (4 / 9) * (a s) ^ 2 := by
        have hsq_nonneg : 0 ≤ ((3 / 5) * Real.sqrt ((5 / 4) * S) - (2 / 3) * a s) ^ 2 :=
          sq_nonneg _
        nlinarith [hsq_S]
      have has_pow4 : ((a s) ^ 2 / (2 * G)) ^ 2 ≤ (1 / 4) * (a s) ^ 2 := by
        have h1 : (a s) ^ 2 / (2 * G) ≤ a s / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : 0 ≤ (a s) ^ 2 / (2 * G) := by positivity
        nlinarith
      have hexp : ((4 / 5) * Real.sqrt ((5 / 4) * S) + (a s) ^ 2 / (2 * G)) ^ 2 =
          (16 / 25) * (Real.sqrt ((5 / 4) * S)) ^ 2 +
            (4 / 5) * Real.sqrt ((5 / 4) * S) * ((a s) ^ 2 / G) +
            ((a s) ^ 2 / (2 * G)) ^ 2 := by ring
      rw [hexp, hsq_S]
      nlinarith [sq_nonneg (a s)]
    · push Not at hcase
      set R1 := Real.sqrt ((5 / 4) * S)
      set R2 := Real.sqrt ((5 / 4) * (S + (a s) ^ 2))
      have hR1_nn : 0 ≤ R1 := Real.sqrt_nonneg _
      have hR2_nn : 0 ≤ R2 := Real.sqrt_nonneg _
      have hR1_sq : R1 ^ 2 = (5 / 4) * S := Real.sq_sqrt (by positivity)
      have hR2_sq : R2 ^ 2 = (5 / 4) * (S + (a s) ^ 2) := Real.sq_sqrt (by positivity)
      have hR1_le_R2 : R1 ≤ R2 := Real.sqrt_le_sqrt (by linarith [sq_nonneg (a s)])
      have has_nn := ha_nn s hsK.le
      have has_le := ha_le s hsK.le
      have hR2_le : R2 ≤ (5 / 4) * G + R1 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have has_sq : (a s) ^ 2 ≤ G ^ 2 :=
          sq_le_sq' (by linarith) has_le
        nlinarith [hR1_sq]
      have h2As : G + (8 / 5) * R1 ≤ 2 * A s := by linarith
      have hsum_R : R2 + R1 ≤ (5 / 4) * (2 * A s) := by linarith
      have hdiff_mul : (R2 + R1) * (R2 - R1) = (5 / 4) * (a s) ^ 2 := by
        nlinarith [hR1_sq, hR2_sq]
      have hstep_R : (a s) ^ 2 / (2 * A s) ≤ R2 - R1 := by
        rw [div_le_iff₀ (by positivity)]
        have hnn_diff : 0 ≤ R2 - R1 := sub_nonneg.2 hR1_le_R2
        nlinarith
      linarith

/-- Induction bound `β * temporalLambda G β γ T ≤ G + √((5 / 4) ∑_{t < T} q(g_t)^2)` for the
two-step lagged adaptive regularization schedule (`appendix.tex:48-51`). -/
theorem beta_mul_temporalLambda_le_five_fourths {E : Type*} {γ : ℕ → ℝ} {g : ℕ → E}
    {q : E → ℝ} {G β : ℝ} {T : ℕ}
    (hG : 0 < G) (hβ : 0 < β)
    (hq_nn : ∀ t < T, 0 ≤ q (g t)) (hq_le : ∀ t < T, q (g t) ≤ G)
    (hγ_nn : ∀ t < T, 0 ≤ γ t)
    (hγ_le : ∀ t < T,
      γ t ≤ min (β * q (g t) / 2) ((q (g t)) ^ 2 / (2 * temporalLambda G β γ t))) :
    β * temporalLambda G β γ T ≤ G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2) := by
  let A : ℕ → ℝ := fun t ↦ β * temporalLambda G β γ t
  have hA0 : A 0 = G := by
    simp only [A, temporalLambda_zero]
    field_simp [hβ.ne']
  have hA1 : A 1 = G := by
    simp only [A, temporalLambda_one]
    field_simp [hβ.ne']
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · change A 0 ≤ _
    rw [hA0, Finset.range_zero, Finset.sum_empty, mul_zero, Real.sqrt_zero, add_zero]
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    have hA_mono : ∀ k < K, A k ≤ A (k + 1) := fun k hk ↦
      mul_le_mul_of_nonneg_left (temporalLambda_mono G β fun i hi ↦ hγ_nn i (by omega)) hβ.le
    have hstep : ∀ s < K,
        A (s + 2) ≤ A (s + 1) + min (q (g s) / 2) ((q (g s)) ^ 2 / (2 * A s)) := by
      intro s hs
      have hsT : s < K + 1 := Nat.lt_succ_of_lt hs
      have hsucc := temporalLambda_succ_of_one_le G β γ (t := s + 1) (by omega)
      rw [Nat.add_sub_cancel] at hsucc
      have hdiv_le : γ s / β ≤ min (q (g s) / 2) ((q (g s)) ^ 2 / (2 * A s)) := by
        refine le_min ?_ ?_
        · have h1 := (hγ_le s hsT).trans (min_le_left _ _)
          calc γ s / β ≤ (β * q (g s) / 2) / β := div_le_div_of_nonneg_right h1 hβ.le
            _ = q (g s) / 2 := by field_simp [hβ.ne']
        · have h2 := (hγ_le s hsT).trans (min_le_right _ _)
          calc γ s / β ≤ ((q (g s)) ^ 2 / (2 * temporalLambda G β γ s)) / β :=
                div_le_div_of_nonneg_right h2 hβ.le
            _ = (q (g s)) ^ 2 / (2 * A s) := by
                dsimp only [A]
                field_simp [hβ.ne']
      calc A (s + 2) = β * (temporalLambda G β γ (s + 1) + γ s / β ^ 2) := by
            dsimp only [A]; rw [hsucc]
        _ = A (s + 1) + γ s / β := by
            dsimp only [A]; field_simp [hβ.ne']
        _ ≤ A (s + 1) + min (q (g s) / 2) ((q (g s)) ^ 2 / (2 * A s)) := by linarith
    have hind := adaptive_two_step_induction_five_fourths hG hA0 hA1 hA_mono
      (fun k hk ↦ hq_nn k (Nat.lt_succ_of_le hk))
      (fun k hk ↦ hq_le k (Nat.lt_succ_of_le hk)) hstep K le_rfl
    have hsum_le : ∑ i ∈ Finset.range K, (q (g i)) ^ 2 ≤
        ∑ i ∈ Finset.range (K + 1), (q (g i)) ^ 2 := by
      rw [Finset.sum_range_succ]
      linarith [sq_nonneg (q (g K))]
    have hsqrt_le : Real.sqrt ((5 / 4) * ∑ i ∈ Finset.range K, (q (g i)) ^ 2) ≤
        Real.sqrt ((5 / 4) * ∑ i ∈ Finset.range (K + 1), (q (g i)) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

/-- Induction bound `β * temporalLambda G β γ T ≤ G + √((7 / 4) ∑_{t < T} q(g_t)^2)` for the
two-step lagged adaptive regularization schedule (`appendix.tex:43-51`). -/
theorem beta_mul_temporalLambda_le_seven_fourths {E : Type*} {γ : ℕ → ℝ} {g : ℕ → E}
    {q : E → ℝ} {G β : ℝ} {T : ℕ}
    (hG : 0 < G) (hβ : 0 < β)
    (hq_nn : ∀ t < T, 0 ≤ q (g t)) (hq_le : ∀ t < T, q (g t) ≤ G)
    (hγ_nn : ∀ t < T, 0 ≤ γ t)
    (hγ_le : ∀ t < T,
      γ t ≤ min (β * q (g t) / 2) ((q (g t)) ^ 2 / (2 * temporalLambda G β γ t))) :
    β * temporalLambda G β γ T ≤ G + Real.sqrt ((7 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2) := by
  have hS_nn : 0 ≤ ∑ t ∈ Finset.range T, (q (g t)) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg (q (g t))
  have hsqrt : Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2) ≤
      Real.sqrt ((7 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith [beta_mul_temporalLambda_le_five_fourths hG hβ hq_nn hq_le hγ_nn hγ_le]

private def exGamma (ℓ : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (G β : ℝ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t rec ↦
    temporalGamma ℓ x
      (fun s ↦ (1 / β ^ 2) * (G * β + ∑ i ∈ Finset.range (s - 1),
        if h : i < t then rec i h else 0))
      norm t

private lemma exGamma_eq (ℓ : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (G β : ℝ) (t : ℕ) :
    exGamma ℓ x G β t =
      temporalGamma ℓ x (temporalLambda G β (exGamma ℓ x G β)) norm t := by
  rw [exGamma, WellFounded.fix_eq]
  simp only [temporalGamma_def, temporalLambda_def]
  refine congrArg
    (fun s ↦ ℓ t (x t) - ℓ t (x (t + 1)) -
      ((1 / β ^ 2) * (G * β + s) / 2) * ‖x (t + 1) - x t‖ ^ 2) ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i < t := Nat.lt_of_lt_of_le (Finset.mem_range.1 hi) (Nat.sub_le t 1)
  simp [hit]

private lemma exLambda_eq (ℓ : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (G β : ℝ) :
    let lam : ℕ → ℝ := temporalLambda G β (exGamma ℓ x G β)
    ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t := by
  intro lam t
  dsimp only [lam]
  congr 1
  ext s
  exact exGamma_eq ℓ x G β s

private lemma unitIcc_halfSq_props :
    let V : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      (∀ w ∈ V, 0 ≤ ψ w) ∧ LowerSemicontinuous ψ ∧
      TauCeti.IsStronglyConvexWrt V norm 1 ψ := by
  intro V ψ
  have hV_ne : V.Nonempty := ⟨0, by simp [V]⟩
  have hV_cl : IsClosed V := isClosed_Icc
  have hV_conv : Convex ℝ V := convex_Icc (-1) 1
  have hψ_nn : ∀ w ∈ V, 0 ≤ ψ w := fun w _ ↦ by dsimp only [ψ]; positivity
  have hψ_lsc : LowerSemicontinuous ψ :=
    (by fun_prop : Continuous ψ).lowerSemicontinuous
  have hψ_sc : TauCeti.IsStronglyConvexWrt V norm 1 ψ := by
    refine ⟨hV_conv, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [ψ]
    rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (w₁ - w₂), sq_nonneg (a * (w₁ - w₂))]
  exact ⟨hV_ne, hV_cl, hV_conv, hψ_nn, hψ_lsc, hψ_sc⟩

private lemma isMinOn_giftrlObj_zero_halfSq {V : Set ℝ} {z : ℕ → ℝ} {lam : ℕ → ℝ} {x : ℕ → ℝ}
    (hlam0 : 0 ≤ lam 0) (hx0 : x 0 = 0) :
    IsMinOn (giftrlObj (fun k w ↦ lam k * ((1 / 2 : ℝ) * w ^ 2)) z 0) V (x 0) := by
  intro w _
  simp only [Set.mem_ofPred_eq, giftrlObj_zero, hx0]
  have hsq : 0 ≤ lam 0 * ((1 / 2 : ℝ) * w ^ 2) := by positivity
  linarith

private lemma isMin_restrictedConj_H_of_sc {ψ : ℝ → ℝ} {V : Set ℝ} {ℓ : ℕ → ℝ → ℝ}
    {z x : ℕ → ℝ} {lam : ℕ → ℝ} {t : ℕ}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V norm 1 ψ)
    (hx_next : x (t + 1) ∈ V)
    (hx_min : IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z (t + 1)) V (x (t + 1)))
    (hlam_pos : 0 < lam (t + 1))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t))
    (hz_sub : z t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    IsMinOn
      (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t) :=
  (isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex
    TauCeti.isDualNormPair_norm hV_ne hV_cl hx_next hx_min
    hlam_pos (lowerSemicontinuous_const_mul hψ_lsc hlam_pos.le)
    (by simpa only [mul_one] using hψ_sc.const_mul hlam_pos.le)
    hℓ_conv hℓ_lsc).2 hz_sub

private lemma isMin_giftrlHEReal_of_sc {ψ : ℝ → ℝ} {V : Set ℝ} {ℓ : ℕ → ℝ → ℝ}
    {z x : ℕ → ℝ} {lam : ℕ → ℝ} {t : ℕ}
    (hV_ne : V.Nonempty) (hV_cl : IsClosed V) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V norm 1 ψ)
    (hx_next : x (t + 1) ∈ V)
    (hx_min : IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z (t + 1)) V (x (t + 1)))
    (hlam_pos : 0 < lam (t + 1))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t))
    (hz_sub : z t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t) :=
  (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
    TauCeti.isDualNormPair_norm hV_ne hV_cl hx_next hx_min
    hlam_pos (lowerSemicontinuous_const_mul hψ_lsc hlam_pos.le)
    (by simpa only [mul_one] using hψ_sc.const_mul hlam_pos.le)
    hℓ_conv hℓ_lsc).2 hz_sub

section MainAdaptiveRegret

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired adaptive regret bound (`\label{cor:temporal}`, subgradient form): with two-step lagged
regularizers `ψ_t = λ_t ψ` (`λ_t = temporalLambda G β γ t`, `γ_t = temporalGamma ℓ x lam p t ≥ 0`),
for `1 ≤ T` and any comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ min (G + β⁻¹ (ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T))
(G + √((5/4) ∑_{t < T} q(g_t)^2)) * (ψ(u) / β + β)`. -/
theorem cor_temporal_of_mem_subdifferential {ψ : E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x g : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {G β : ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hG : 0 < G) (hβ : 0 < β)
    (hd : TauCeti.IsDualNormPair p q)
    (hψ_nonneg : ∀ w ∈ V, 0 ≤ ψ w)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p 1 ψ)
    (hlam : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam p) t)
    (hγ_nonneg : ∀ t < T, 0 ≤ temporalGamma ℓ x lam p t)
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hg_bound : ∀ t < T, q (g t) ≤ G)
    (hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
        (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2)) *
        (ψ u / β + β) := by
  set γ : ℕ → ℝ := temporalGamma ℓ x lam p
  have hlam_ge : ∀ t ≤ T, G / β ≤ lam t := fun t ht ↦ by
    rw [hlam t]
    exact temporalLambda_ge_div G β fun i hi ↦ hγ_nonneg i (by omega)
  have hlam_pos : ∀ t ≤ T, 0 < lam t := fun t ht ↦
    (div_pos hG hβ).trans_le (hlam_ge t ht)
  have hlam_mono : ∀ t < T, lam t ≤ lam (t + 1) := fun t ht ↦ by
    rw [hlam t, hlam (t + 1)]
    exact temporalLambda_mono G β fun i hi ↦ hγ_nonneg i (lt_trans hi ht)
  have hψt_sc : ∀ t < T, TauCeti.IsStronglyConvexWrt V p (lam t) (fun w ↦ lam t * ψ w) :=
    fun t ht ↦ by
      simpa only [mul_one] using hψ_sc.const_mul (hlam_pos t ht.le).le
  have hψt_mono : ∀ t < T, ∀ w ∈ V, lam t * ψ w ≤ lam (t + 1) * ψ w := fun t ht w hw ↦
    mul_le_mul_of_nonneg_right (hlam_mono t ht) (hψ_nonneg w hw)
  have hl1 := lemma_l1_of_mem_subdifferential (ψ := fun k w ↦ lam k * ψ w)
    hd.neg_left hu hx_mem hx_min hψt_sc hψt_mono hz_sub
  have hψ0_nonneg : 0 ≤ lam 0 * ψ (x 0) :=
    mul_nonneg (hlam_pos 0 (Nat.zero_le T)).le (hψ_nonneg (x 0) (hx_mem 0 (Nat.zero_le T)))
  have hγ_le : ∀ t < T,
      γ t ≤ min (β * q (g t) / 2) ((q (g t)) ^ 2 / (2 * temporalLambda G β γ t)) := by
    intro t ht
    rw [← hlam t]
    exact temporalGamma_le_min hd hG hβ (hlam_pos t ht.le) (hlam_ge t ht.le)
      (hg_bound t ht) (hg_mem t ht)
  have hsucc : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hsum_split : ∑ t ∈ Finset.range T, γ t = (∑ i ∈ Finset.range (T - 1), γ i) + γ (T - 1) := by
    conv_lhs => rw [← hsucc]
    exact Finset.sum_range_succ γ (T - 1)
  have hsum_γ_eq : ∑ t ∈ Finset.range T, γ t = β ^ 2 * lam T - G * β + γ (T - 1) := by
    rw [hsum_split, hlam T, temporalLambda_def]
    field_simp [hβ.ne']
    ring
  have hγ_last : γ (T - 1) ≤ G * β := by
    have hlast_le := (hγ_le (T - 1) (by omega)).trans (min_le_left _ _)
    have hq_last := hg_bound (T - 1) (by omega)
    nlinarith
  have hsum_γ_le : ∑ t ∈ Finset.range T, γ t ≤ β ^ 2 * lam T := by linarith
  have hreg_lam : onlineRegret T ℓ x u ≤ (β * lam T) * (ψ u / β + β) := by
    have hsum' :
        ∑ t ∈ Finset.range T,
            (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) ≤
          β ^ 2 * lam T := hsum_γ_le
    have h1 : onlineRegret T ℓ x u ≤ lam T * ψ u + β ^ 2 * lam T := by linarith
    have h2 : lam T * ψ u + β ^ 2 * lam T = (β * lam T) * (ψ u / β + β) := by
      field_simp [hβ.ne']
    linarith
  have hbranch1 :
      β * lam T ≤ G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ) := by
    have hsub_sum : ∑ i ∈ Finset.range (T - 1), γ i ≤ ∑ t ∈ Finset.range T, γ t := by
      rw [hsum_split]
      linarith [hγ_nonneg (T - 1) (by omega)]
    have hdrop :
        ∑ t ∈ Finset.range T, γ t ≤ ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hnn : 0 ≤ (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 :=
        mul_nonneg (half_pos (hlam_pos t (Finset.mem_range.1 ht).le)).le (sq_nonneg _)
      have hγ_eq : γ t = ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 :=
        rfl
      linarith
    have hvar := sum_loss_sub_next_le_temporalVariability hT
      (fun t ht ↦ hx_mem t (Finset.mem_Ico.1 ht).2.le) hbdd
    have hlam_T : β * lam T = (1 / β) * (G * β + ∑ i ∈ Finset.range (T - 1), γ i) := by
      rw [hlam T, temporalLambda_def]
      field_simp [hβ.ne']
    rw [hlam_T]
    have hmul_le : (1 / β) * (G * β + ∑ i ∈ Finset.range (T - 1), γ i) ≤
        (1 / β) * (G * β + (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdist : (1 / β) * (G * β + (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ)) =
        G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ) := by
      field_simp [hβ.ne']
    linarith
  have hbranch2 :
      β * lam T ≤ G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2) := by
    rw [hlam T]
    exact beta_mul_temporalLambda_le_five_fourths hG hβ
      (fun t _ ↦ hd.nonneg_right (g t)) hg_bound hγ_nonneg hγ_le
  have hmin_le : β * lam T ≤
      min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
        (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2)) :=
    le_min hbranch1 hbranch2
  have hfac_nn : 0 ≤ ψ u / β + β :=
    add_nonneg (div_nonneg (hψ_nonneg u hu) hβ.le) hβ.le
  exact hreg_lam.trans (mul_le_mul_of_nonneg_right hmin_le hfac_nn)

/-- Repaired adaptive regret bound (`\label{cor:temporal}`, `temperal.tex:70-80`,
`appendix.tex:12-57`): under the hypotheses of `\label{lemma:l1}` on a Hilbert space `E` with
`q(g_t) ≤ G` and `γ_t ≥ 0`,
`onlineRegret T ℓ x u ≤ min (G + β⁻¹ (ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T))
(G + √((5/4) ∑_{t < T} q(g_t)^2)) * (ψ(u) / β + β)`. -/
theorem cor_temporal [CompleteSpace E] {ψ : E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x g : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {G β : ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hG : 0 < G) (hβ : 0 < β)
    (hd : TauCeti.IsDualNormPair p q)
    (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hψ_nonneg : ∀ w ∈ V, 0 ≤ ψ w)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p 1 ψ)
    (hlam : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam p) t)
    (hγ_nonneg : ∀ t < T, 0 ≤ temporalGamma ℓ x lam p t)
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hg_bound : ∀ t < T, q (g t) ≤ G)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
        (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2)) *
        (ψ u / β + β) := by
  have hlam_ge : ∀ t ≤ T, G / β ≤ lam t := fun t ht ↦ by
    rw [hlam t]
    exact temporalLambda_ge_div G β fun i hi ↦ hγ_nonneg i (by omega)
  have hlam_pos : ∀ t ≤ T, 0 < lam t := fun t ht ↦
    (div_pos hG hβ).trans_le (hlam_ge t ht)
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (lowerSemicontinuous_const_mul hψ_lsc (hlam_pos (t + 1) ht).le)
      (by simpa only [mul_one] using hψ_sc.const_mul (hlam_pos (t + 1) ht).le)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact cor_temporal_of_mem_subdifferential hT hG hβ hd hψ_nonneg hψ_sc hlam hγ_nonneg
    hu hx_mem hx_min hg_mem hg_bound hz_sub hbdd

/-- Repaired adaptive regret bound (`\label{cor:temporal}`, `temperal.tex:70-80`,
`appendix.tex:12-57`, extended-real `H_t` form): when `z_t` globally minimizes
`giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t` on a Hilbert space `E` with `q(g_t) ≤ G` and
`γ_t ≥ 0`,
`onlineRegret T ℓ x u ≤ min (G + β⁻¹ (ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T))
(G + √((5/4) ∑_{t < T} q(g_t)^2)) * (ψ(u) / β + β)`. -/
theorem cor_temporal_ereal [CompleteSpace E] {ψ : E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x g : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {G β : ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hG : 0 < G) (hβ : 0 < β)
    (hd : TauCeti.IsDualNormPair p q)
    (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hψ_nonneg : ∀ w ∈ V, 0 ≤ ψ w)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p 1 ψ)
    (hlam : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam p) t)
    (hγ_nonneg : ∀ t < T, 0 ≤ temporalGamma ℓ x lam p t)
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hg_bound : ∀ t < T, q (g t) ≤ G)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
        (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2)) *
        (ψ u / β + β) := by
  have hlam_ge : ∀ t ≤ T, G / β ≤ lam t := fun t ht ↦ by
    rw [hlam t]
    exact temporalLambda_ge_div G β fun i hi ↦ hγ_nonneg i (by omega)
  have hlam_pos : ∀ t ≤ T, 0 < lam t := fun t ht ↦
    (div_pos hG hβ).trans_le (hlam_ge t ht)
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (lowerSemicontinuous_const_mul hψ_lsc (hlam_pos (t + 1) ht).le)
      (by simpa only [mul_one] using hψ_sc.const_mul (hlam_pos (t + 1) ht).le)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact cor_temporal_of_mem_subdifferential hT hG hβ hd hψ_nonneg hψ_sc hlam hγ_nonneg
    hu hx_mem hx_min hg_mem hg_bound hz_sub hbdd

/-- Companion form of `Papers.«arxiv-2306.00201».cor_temporal` assuming Lemma 4.1's literal
regularization monotonicity hypothesis `∀ t ≤ T, lam t ≤ lam (t + 1)` (which implies
`0 ≤ temporalGamma ℓ x lam p t` for all `t < T` under the two-step lagged schedule). -/
theorem cor_temporal_of_lambda_mono [CompleteSpace E] {ψ : E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x g : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {G β : ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hG : 0 < G) (hβ : 0 < β)
    (hd : TauCeti.IsDualNormPair p q)
    (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hψ_nonneg : ∀ w ∈ V, 0 ≤ ψ w)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p 1 ψ)
    (hlam : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam p) t)
    (hlam_mono : ∀ t ≤ T, lam t ≤ lam (t + 1))
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hg_bound : ∀ t < T, q (g t) ≤ G)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
        (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, (q (g t)) ^ 2)) *
        (ψ u / β + β) := by
  have hγ_nonneg : ∀ t < T, 0 ≤ temporalGamma ℓ x lam p t := by
    intro t ht
    rw [← temporalLambda_succ_le_succ_iff G hβ.ne' (temporalGamma ℓ x lam p) t,
      ← hlam (t + 1), ← hlam (t + 2)]
    exact hlam_mono (t + 1) ht
  exact cor_temporal hT hG hβ hd hV_nonempty hV_closed hψ_nonneg hψ_lsc hψ_sc hlam hγ_nonneg
    hu hx_mem hx_min hg_mem hg_bound hℓ_conv hℓ_lsc hz_min hbdd

/-- Unconditional non-degenerate joint-hypothesis witness for `\label{cor:temporal}` on
`E = ℝ`, `V = [-1, 1]`, `ψ(w) = w^2 / 2`, `G = 2`, `β = 1`, `T = 2`, `ℓ_t(w) = w`, and
`u = -1`: simultaneously satisfies all hypotheses of
`Papers.«arxiv-2306.00201».cor_temporal` and `Papers.«arxiv-2306.00201».cor_temporal_ereal`
with `λ_0 = λ_1 = 2`, `γ_0 = 1 / 4 > 0`, `λ_2 = 9 / 4 > λ_1`, `γ_1 = 77 / 324 > 0`, and
`onlineRegret 2 ℓ x u = 3 / 2`, and deduces both adaptive regret conclusions directly. -/
theorem cor_temporal_concrete_witness :
    let V : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ w
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else if t = 1 then -1 / 2 else -8 / 9
    let z : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 1
    let G : ℝ := 2
    let β : ℝ := 1
    let T : ℕ := 2
    let u : ℝ := -1
    ∃ lam : ℕ → ℝ,
      1 ≤ T ∧ 0 < G ∧ 0 < β ∧
      TauCeti.IsDualNormPair (norm : ℝ → ℝ) norm ∧
      V.Nonempty ∧ IsClosed V ∧
      (∀ w ∈ V, 0 ≤ ψ w) ∧ LowerSemicontinuous ψ ∧
      TauCeti.IsStronglyConvexWrt V norm 1 ψ ∧
      (∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t) ∧
      (∀ t < T, 0 ≤ temporalGamma ℓ x lam norm t) ∧
      u ∈ V ∧ (∀ t ≤ T, x t ∈ V) ∧
      (∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t)) ∧
      (∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      (∀ t < T, ‖g t‖ ≤ G) ∧
      (∀ t < T, ConvexOn ℝ Set.univ (ℓ t)) ∧ (∀ t < T, LowerSemicontinuous (ℓ t)) ∧
      (∀ t < T, IsMinOn
        (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
          TauCeti.fenchelConjugate (innerₗ ℝ) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t)) ∧
      (∀ t < T, IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t)) ∧
      (∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) ∧
      lam 0 = 2 ∧ lam 1 = 2 ∧
      temporalGamma ℓ x lam norm 0 = 1 / 4 ∧
      0 < temporalGamma ℓ x lam norm 0 ∧
      lam 2 = 9 / 4 ∧ lam 1 < lam 2 ∧
      temporalGamma ℓ x lam norm 1 = 77 / 324 ∧
      0 < temporalGamma ℓ x lam norm 1 ∧
      onlineRegret T ℓ x u = 3 / 2 ∧
      onlineRegret T ℓ x u ≤
        min (G + (1 / β) * (ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ))
          (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2)) *
          (ψ u / β + β) := by
  intro V ψ ℓ x z g G β T u
  let lam : ℕ → ℝ := temporalLambda G β (exGamma ℓ x G β)
  refine ⟨lam, ?_⟩
  obtain ⟨hV_ne, hV_cl, _, hψ_nn, hψ_lsc, hψ_sc⟩ := unitIcc_halfSq_props
  have hlam_eq : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t :=
    exLambda_eq ℓ x G β
  have hlam0 : lam 0 = 2 := by simp [lam, G, β]
  have hlam1 : lam 1 = 2 := by simp [lam, G, β]
  have hγ0 : temporalGamma ℓ x lam norm 0 = 1 / 4 := by
    simp only [temporalGamma_def, hlam0, ℓ, x, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    norm_num
  have hγ0_pos : 0 < temporalGamma ℓ x lam norm 0 := by linarith [hγ0]
  have hlam2 : lam 2 = 9 / 4 := by
    have hsucc := temporalLambda_succ_of_one_le G β (temporalGamma ℓ x lam norm) (t := 1) le_rfl
    rw [← hlam_eq 2, ← hlam_eq 1, Nat.sub_self, hlam1, hγ0] at hsucc
    dsimp only [β] at hsucc
    linarith
  have hlam1_lt_lam2 : lam 1 < lam 2 := by linarith
  have hγ1 : temporalGamma ℓ x lam norm 1 = 77 / 324 := by
    simp only [temporalGamma_def, hlam1, ℓ, x, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hγ1_pos : 0 < temporalGamma ℓ x lam norm 1 := by linarith [hγ1]
  have hγ_nn : ∀ t < T, 0 ≤ temporalGamma ℓ x lam norm t := by
    intro t ht
    interval_cases t
    · exact hγ0_pos.le
    · exact hγ1_pos.le
  have hu_mem : u ∈ V := by simp [V, u]
  have hx_mem : ∀ t ≤ T, x t ∈ V := by
    intro t ht
    interval_cases t <;> simp [V, x] <;> norm_num
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t) := by
    intro t ht
    interval_cases t
    · exact isMinOn_giftrlObj_zero_halfSq (by linarith) (by simp [x])
    · intro w _
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_one, hlam1, ψ, x, z,
        one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one]
      nlinarith [sq_nonneg (w + 1 / 2)]
    · intro w _
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_succ, Finset.sum_range_zero,
        hlam2, ψ, x, z, h20, h21, ↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one, zero_add]
      nlinarith [sq_nonneg (w + 8 / 9)]
  have hg_sub : ∀ s : ℕ, ∀ y : ℝ,
      g s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ s w : EReal)) y := by
    intro s y
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp [g, ℓ, innerₗ_apply_apply]
  have hg_bound : ∀ t < T, ‖g t‖ ≤ G := by
    intro t _
    simp [g, G]
  have hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t) := fun _ _ ↦
    ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by dsimp only [ℓ]; simp [smul_eq_mul]⟩
  have hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t) := fun t _ ↦
    (by fun_prop : Continuous (ℓ t)).lowerSemicontinuous
  have hz_min_conj : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t) := by
    intro t ht
    have hlam_pos : 0 < lam (t + 1) := by interval_cases t <;> linarith [hlam1, hlam2]
    exact isMin_restrictedConj_H_of_sc hV_ne hV_cl hψ_lsc hψ_sc
      (hx_mem (t + 1) ht) (hx_min (t + 1) ht) hlam_pos (hℓ_conv t ht) (hℓ_lsc t ht)
      (by simpa only [z, g] using hg_sub t (x (t + 1)))
  have hz_min_ereal :
      ∀ t < T, IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t) := by
    intro t ht
    have hlam_pos : 0 < lam (t + 1) := by interval_cases t <;> linarith [hlam1, hlam2]
    exact isMin_giftrlHEReal_of_sc hV_ne hV_cl hψ_lsc hψ_sc
      (hx_mem (t + 1) ht) (hx_min (t + 1) ht) hlam_pos (hℓ_conv t ht) (hℓ_lsc t ht)
      (by simpa only [z, g] using hg_sub t (x (t + 1)))
  have hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V) := by
    intro t _
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    simp [ℓ]
  have hreg : onlineRegret T ℓ x u = 3 / 2 := by
    simp only [onlineRegret_def, T, Finset.sum_range_succ, Finset.sum_range_zero, ℓ, x, u,
      one_ne_zero, ↓reduceIte, zero_add]
    norm_num
  have hcor := cor_temporal (by decide) (by norm_num) (by norm_num)
    TauCeti.isDualNormPair_norm hV_ne hV_cl hψ_nn hψ_lsc hψ_sc hlam_eq hγ_nn
    hu_mem hx_mem hx_min (fun t _ ↦ hg_sub t (x t)) hg_bound hℓ_conv hℓ_lsc
    hz_min_conj hbdd
  have hcor_ereal := cor_temporal_ereal (by decide) (by norm_num) (by norm_num)
    TauCeti.isDualNormPair_norm hV_ne hV_cl hψ_nn hψ_lsc hψ_sc hlam_eq hγ_nn
    hu_mem hx_mem hx_min (fun t _ ↦ hg_sub t (x t)) hg_bound hℓ_conv hℓ_lsc
    hz_min_ereal hbdd
  exact ⟨by decide, by norm_num, by norm_num, TauCeti.isDualNormPair_norm,
    hV_ne, hV_cl, hψ_nn, hψ_lsc, hψ_sc, hlam_eq, hγ_nn, hu_mem, hx_mem, hx_min,
    fun t _ ↦ hg_sub t (x t), hg_bound, hℓ_conv, hℓ_lsc, hz_min_conj, hz_min_ereal, hbdd,
    hlam0, hlam1, hγ0, hγ0_pos, hlam2, hlam1_lt_lam2, hγ1, hγ1_pos, hreg,
    (fun _ h ↦ h) hcor hcor_ereal⟩

end MainAdaptiveRegret

end CorollaryTemporal

/-! ### Counterexamples for `\label{cor:temporal}` -/

section Counterexample

/-- Concrete counterexample showing that omitting the additive `G` term from the first branch of
`\label{cor:temporal}` (`temperal.tex:77`) renders the stated regret inequality false even for
`T = 1`, `E = ℝ`, `V = [-1, 1]`, `ψ(w) = w^2 / 2`, `G = 10`, `β = 1`, `ℓ_0(w) = w`, and
`u = -1`. -/
theorem counterexample_cor_temporal_missing_G :
    let V : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ w
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else -(1 / 10 : ℝ)
    let z : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 1
    let G : ℝ := 10
    let β : ℝ := 1
    let T : ℕ := 1
    let u : ℝ := -1
    ∃ lam : ℕ → ℝ,
      V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      (∀ w ∈ V, 0 ≤ ψ w) ∧ LowerSemicontinuous ψ ∧
      TauCeti.IsStronglyConvexWrt V norm 1 ψ ∧
      (∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t) ∧
      (∀ t < T, 0 ≤ temporalGamma ℓ x lam norm t) ∧
      u ∈ V ∧ (∀ t ≤ T, x t ∈ V) ∧
      (∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t)) ∧
      (∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      (∀ t < T, ‖g t‖ ≤ G) ∧
      (∀ t < T, ConvexOn ℝ Set.univ (ℓ t)) ∧
      (∀ t < T, LowerSemicontinuous (ℓ t)) ∧
      (∀ t < T, IsMinOn
        (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
          TauCeti.fenchelConjugate (innerₗ ℝ) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t)) ∧
      (∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) ∧
      onlineRegret T ℓ x u = 1 ∧
      min ((1 / β) * (ℓ 0 (x 0) - ℓ 0 (x 1) + temporalVariability V 1 ℓ))
          (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range 1, ‖g t‖ ^ 2)) *
        (ψ u / β + β) < 1 := by
  intro V ψ ℓ x z g G β T u
  let lam : ℕ → ℝ := temporalLambda G β (exGamma ℓ x G β)
  refine ⟨lam, ?_⟩
  obtain ⟨hV_ne, hV_cl, hV_conv, hψ_nn, hψ_lsc, hψ_sc⟩ := unitIcc_halfSq_props
  have hlam_eq : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t :=
    exLambda_eq ℓ x G β
  have hlam0 : lam 0 = 10 := by simp [lam, G, β]
  have hlam1 : lam 1 = 10 := by simp [lam, G, β]
  have hγ0 : temporalGamma ℓ x lam norm 0 = 1 / 20 := by
    simp only [temporalGamma_def, hlam0, ℓ, x, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    norm_num
  have hγ_nn : ∀ t < T, 0 ≤ temporalGamma ℓ x lam norm t := by
    intro t ht
    interval_cases t
    linarith [hγ0]
  have hu_mem : u ∈ V := by simp [V, u]
  have hx_mem : ∀ t ≤ T, x t ∈ V := by
    intro t ht
    interval_cases t <;> simp [V, x]; norm_num
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t) := by
    intro t ht
    interval_cases t
    · exact isMinOn_giftrlObj_zero_halfSq (by linarith) (by simp [x])
    · intro w _
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_one, hlam1, ψ, x, z,
        one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one]
      nlinarith [sq_nonneg (w + 1 / 10)]
  have hg_sub : ∀ s : ℕ, ∀ y : ℝ,
      g s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ s w : EReal)) y := by
    intro s y
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp [g, ℓ, innerₗ_apply_apply]
  have hg_bound : ∀ t < T, ‖g t‖ ≤ G := by
    intro t _
    simp [g, G]
  have hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t) := fun _ _ ↦
    ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by dsimp only [ℓ]; simp [smul_eq_mul]⟩
  have hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t) := fun t _ ↦
    (by fun_prop : Continuous (ℓ t)).lowerSemicontinuous
  have hz_min : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (fun y ↦ lam (t + 1) * ψ y) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t) := by
    intro t ht
    have hlam_pos : 0 < lam (t + 1) := by
      interval_cases t
      linarith [hlam1]
    refine (isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex
      TauCeti.isDualNormPair_norm hV_ne hV_cl (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      hlam_pos (lowerSemicontinuous_const_mul hψ_lsc hlam_pos.le)
      (by simpa only [mul_one] using hψ_sc.const_mul hlam_pos.le)
      (hℓ_conv t ht) (hℓ_lsc t ht)).2 ?_
    simpa only [z, g] using hg_sub t (x (t + 1))
  have hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V) := by
    intro t ht
    simp [T] at ht
  have hreg : onlineRegret T ℓ x u = 1 := by
    simp only [onlineRegret_def, T, Finset.sum_range_one, ℓ, x, ↓reduceIte, u]
    norm_num
  have hbad :
      min ((1 / β) * (ℓ 0 (x 0) - ℓ 0 (x 1) + temporalVariability V 1 ℓ))
          (G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range 1, ‖g t‖ ^ 2)) *
        (ψ u / β + β) < 1 := by
    have h1 : (1 / β) * (ℓ 0 (x 0) - ℓ 0 (x 1) + temporalVariability V 1 ℓ) = 1 / 10 := by
      simp only [β, ℓ, x, ↓reduceIte, one_ne_zero, temporalVariability_one]
      norm_num
    have h2 : 1 / 10 ≤ G + Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range 1, ‖g t‖ ^ 2) := by
      have hsq_nn : 0 ≤ Real.sqrt ((5 / 4) * ∑ t ∈ Finset.range 1, ‖g t‖ ^ 2) :=
        Real.sqrt_nonneg _
      dsimp only [G]
      linarith
    have h3 : ψ u / β + β = 3 / 2 := by
      simp only [ψ, u, β]
      norm_num
    rw [h1, min_eq_left h2, h3]
    norm_num
  exact ⟨hV_ne, hV_cl, hV_conv, hψ_nn, hψ_lsc, hψ_sc, hlam_eq, hγ_nn, hu_mem, hx_mem, hx_min,
    fun t _ ↦ hg_sub t (x t), hg_bound, hℓ_conv, hℓ_lsc, hz_min, hbdd, hreg, hbad⟩

/-- Concrete counterexample showing that in time-varying Generalized Implicit FTRL
(`temperal.tex:73`, `appendix.tex:46`), `γ_t` need not remain nonnegative and `λ_t` need not be
monotone without an explicit `0 ≤ γ_t` hypothesis: on `E = ℝ`, `V = [-1, 1]`,
`ψ(w) = w^2 / 2`, `G = 1`, `β = 1`, `T = 2`, `ℓ_0(w) = -w`, and `ℓ_1(w) = 0`, one has
`λ_0 = λ_1 = 1`, `x_0 = 0`, `x_1 = 1`, `γ_0 = 1 / 2`, `λ_2 = 3 / 2`, `x_2 = 2 / 3`,
`γ_1 = -1 / 18 < 0`, and `λ_3 = 13 / 9 < 3 / 2 = λ_2`. -/
theorem counterexample_temporalLambda_nonmonotone :
    let V : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun t w ↦ if t = 0 then -w else 0
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else if t = 1 then 1 else 2 / 3
    let z : ℕ → ℝ := fun t ↦ if t = 0 then -1 else 0
    let g : ℕ → ℝ := fun t ↦ if t = 0 then -1 else 0
    let G : ℝ := 1
    let β : ℝ := 1
    let T : ℕ := 2
    ∃ lam : ℕ → ℝ,
      V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
      (∀ w ∈ V, 0 ≤ ψ w) ∧ LowerSemicontinuous ψ ∧
      TauCeti.IsStronglyConvexWrt V norm 1 ψ ∧
      (∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t) ∧
      (∀ t ≤ T, x t ∈ V) ∧
      (∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t)) ∧
      (∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      (∀ t < T, ‖g t‖ ≤ G) ∧
      (∀ t < T, ConvexOn ℝ Set.univ (ℓ t)) ∧
      (∀ t < T, LowerSemicontinuous (ℓ t)) ∧
      (∀ t < T, IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t)) ∧
      (∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) ∧
      lam 0 = 1 ∧ lam 1 = 1 ∧ lam 2 = 3 / 2 ∧
      temporalGamma ℓ x lam norm 0 = 1 / 2 ∧
      temporalGamma ℓ x lam norm 1 = -1 / 18 ∧
      temporalGamma ℓ x lam norm 1 < 0 ∧
      lam 3 = 13 / 9 ∧
      lam 3 < lam 2 := by
  intro V ψ ℓ x z g G β T
  let lam : ℕ → ℝ := temporalLambda G β (exGamma ℓ x G β)
  refine ⟨lam, ?_⟩
  obtain ⟨hV_ne, hV_cl, hV_conv, hψ_nn, hψ_lsc, hψ_sc⟩ := unitIcc_halfSq_props
  have hlam_eq : ∀ t, lam t = temporalLambda G β (temporalGamma ℓ x lam norm) t :=
    exLambda_eq ℓ x G β
  have hlam0 : lam 0 = 1 := by simp [lam, G, β]
  have hlam1 : lam 1 = 1 := by simp [lam, G, β]
  have hγ0 : temporalGamma ℓ x lam norm 0 = 1 / 2 := by
    simp only [temporalGamma_def, hlam0, ℓ, x, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    norm_num
  have hlam2 : lam 2 = 3 / 2 := by
    have hsucc := temporalLambda_succ_of_one_le G β (temporalGamma ℓ x lam norm) (t := 1) le_rfl
    rw [← hlam_eq 2, ← hlam_eq 1, Nat.sub_self, hlam1, hγ0] at hsucc
    dsimp only [β] at hsucc
    linarith
  have hγ1 : temporalGamma ℓ x lam norm 1 = -1 / 18 := by
    simp only [temporalGamma_def, hlam1, ℓ, x, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have hlam3 : lam 3 = 13 / 9 := by
    have hsucc := temporalLambda_succ_of_one_le G β (temporalGamma ℓ x lam norm) (t :=
      2) (by decide)
    rw [← hlam_eq 3, ← hlam_eq 2, show 2 - 1 = 1 from rfl, hlam2, hγ1] at hsucc
    dsimp only [β] at hsucc
    linarith
  have hx_mem : ∀ t ≤ T, x t ∈ V := by
    intro t ht
    interval_cases t <;> simp [V, x]; norm_num
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj (fun k w ↦ lam k * ψ w) z t) V (x t) := by
    intro t ht
    interval_cases t
    · exact isMinOn_giftrlObj_zero_halfSq (by linarith) (by simp [x])
    · intro w _
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_one, hlam1, ψ, x, z,
        one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (w - 1)]
    · intro w _
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_succ, Finset.sum_range_zero,
        hlam2, ψ, x, z, h20, h21, one_ne_zero, ↓reduceIte, RCLike.inner_apply,
        conj_trivial, mul_zero, zero_add, add_zero]
      nlinarith [sq_nonneg (w - 2 / 3)]
  have hg_sub : ∀ s : ℕ, ∀ y : ℝ,
      g s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ s w : EReal)) y := by
    intro s y
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    by_cases hs : s = 0 <;> simp [g, ℓ, hs, innerₗ_apply_apply]
  have hg_bound : ∀ t < T, ‖g t‖ ≤ G := by
    intro t ht
    interval_cases t <;> simp [g, G]
  have hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t) := by
    intro t ht
    interval_cases t
    · exact ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by
        dsimp only [ℓ]; simp only [↓reduceIte, smul_eq_mul]; ring_nf; rfl⟩
    · exact ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by dsimp only [ℓ]; simp⟩
  have hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t) := fun t _ ↦
    (by dsimp only [ℓ]; split_ifs <;> fun_prop : Continuous (ℓ t)).lowerSemicontinuous
  have hz_min : ∀ t < T, IsMinOn (giftrlHEReal (fun k w ↦ lam k * ψ w) V ℓ z t) Set.univ (z t) := by
    intro t ht
    have hlam_pos : 0 < lam (t + 1) := by
      interval_cases t <;> linarith [hlam1, hlam2]
    refine (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
      TauCeti.isDualNormPair_norm hV_ne hV_cl (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      hlam_pos (lowerSemicontinuous_const_mul hψ_lsc hlam_pos.le)
      (by simpa only [mul_one] using hψ_sc.const_mul hlam_pos.le)
      (hℓ_conv t ht) (hℓ_lsc t ht)).2 ?_
    simpa only [z, g] using hg_sub t (x (t + 1))
  have hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V) := by
    intro t ht
    obtain ⟨_, ht2⟩ := Finset.mem_Ico.1 ht
    dsimp only [T] at ht2
    interval_cases t
    refine ⟨1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simp only [ℓ, one_ne_zero, ↓reduceIte, Nat.sub_self, zero_sub, neg_neg]
    exact (Set.mem_Icc.1 hw).2
  exact ⟨hV_ne, hV_cl, hV_conv, hψ_nn, hψ_lsc, hψ_sc, hlam_eq, hx_mem, hx_min,
    fun t _ ↦ hg_sub t (x t), hg_bound, hℓ_conv, hℓ_lsc, hz_min, hbdd,
    hlam0, hlam1, hlam2, hγ0, hγ1, by rw [hγ1]; norm_num, hlam3,
    by rw [hlam2, hlam3]; norm_num⟩

end Counterexample

end Papers.arxiv_2306_00201
end
end
