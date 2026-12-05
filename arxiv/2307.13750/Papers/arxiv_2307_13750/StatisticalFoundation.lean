module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2307_13750.Defs

/-!
# Deterministic Sparsistency and General Backward-Mapping Deviation

This module formalizes Theorem 2 (estimation error and exact support/change-point recovery for
`(ProxGL)`) from Section 4 and Definition 3, Assumption 1, and Proposition 3 (general
high-probability backward-mapping deviation) from Section 6 of Salar Fattahi and Andrés Gómez,
*"Solution Path of Time-varying Markov Random Fields with Discrete Regularization"*
(`arXiv:2307.13750v1`).

## Main declarations

- `estimation_error_of_proxGLOptimal`: Theorem 2, part 1 (`eq_error`), bounding
  $\|\widehat{\theta}_t - \theta^\star_t\|_\infty \le 2 \lambda_t$.
- `sparsistency_smooth_of_proxGLOptimal`: Theorem 2, part 2 (`eq_sparse_q`), proving exact support
  recovery for $(q, D)$-smoothly-changing MRFs under $D / (1 + D) < \gamma \le 1$.
- `sparsistency_sparse_of_proxGLOptimal`: Theorem 2, part 3 (`eq_sparse_0`), proving simultaneous
  support and temporal-difference support recovery for $q = 0$ and $0 < \gamma < 1$.
- `minNonzeroMag`, `minSparsistencySignal`: minimum nonzero parameter and temporal-difference
  signal thresholds $\bar\theta_t$, $\Delta\bar\theta_t$, and $\theta^{\min}_t$.
- `IsLocallyLipschitzBackMap`, `HasExpTailBound`, `backward_mapping_deviation`: local Lipschitzness
  (Definition 3), coordinatewise exponential tail bound (Assumption 1), and Proposition 3.

## Source correspondence

- Theorem `thm_constrained` (`main_arXiv.tex:403-426`) -> `estimation_error_of_proxGLOptimal`,
  `sparsistency_smooth_of_proxGLOptimal`, `sparsistency_sparse_of_proxGLOptimal`
- Definition `asp_lip` (`main_arXiv.tex:721-723`) -> `IsLocallyLipschitzBackMap`
- Assumption `asp_exp` (`main_arXiv.tex:728-733`) -> `HasExpTailBound`
- Proposition `lem_back_dev` (`main_arXiv.tex:741-746`) -> `backward_mapping_deviation`

## Formalization notes

- In `thm_constrained` (`main_arXiv.tex:414,418`), the proof (`main_arXiv.tex:459`) interchanges
  the weights $\gamma$ and $1 - \gamma$ from `(ProxGL)`, yielding $0 < \gamma < 1 / (1 + D)$
  instead of $D / (1 + D) < \gamma \le 1$, and states weak inequalities
  $2\lambda_t \le \min_{i \in \mathcal{S}_t} |\theta^\star_{t;i}|$ (and on $\mathcal{D}_t$) where
  strict inequalities are required to rule out zero-threshold ties.
- In `lem_back_dev` (`main_arXiv.tex:744`), the statement omits the prefactor $c'$ from the
  probability lower bound $1 - c' p^{-\tau}$ derived in its proof (`main_arXiv.tex:754`).
  Counterexamples for all items above are formalized in `Counterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open MeasureTheory Set
open scoped BigOperators

/-! ### Theorem 2: Deterministic estimation error and sparsistency -/

/-- Theorem 2, part 1 (`thm_constrained`, Equation `eq_error`): under condition `(A1)`
($\|\theta^\star_t - \widetilde{F}^*(\widehat{\mu}_t)\|_\infty \le \lambda_t$), any optimal
`(ProxGL)` solution satisfies $\|\widehat{\theta}_t - \theta^\star_t\|_\infty \le 2 \lambda_t$ at
every time step. -/
theorem estimation_error_of_proxGLOptimal {T : ℕ} {ι : Type*} [Fintype ι] {γ q : ℝ}
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θStar θHat : Fin (T + 1) → ι → ℝ}
    (hA1 : IsProxGLFeasible center lam θStar)
    (hOpt : IsProxGLOptimal γ q center lam θHat) :
    ∀ t : Fin (T + 1), ‖θHat t - θStar t‖ ≤ 2 * lam t := by
  intro t
  calc
    ‖θHat t - θStar t‖ = ‖(θHat t - center t) - (θStar t - center t)‖ := by abel_nf
    _ ≤ ‖θHat t - center t‖ + ‖θStar t - center t‖ := norm_sub_le _ _
    _ ≤ lam t + lam t := add_le_add (hOpt.1 t) (hA1 t)
    _ = 2 * lam t := by ring

private lemma support_subset_of_signal_gt {T : ℕ} {ι : Type*} [Fintype ι]
    {lam : Fin (T + 1) → ℝ} {θStar θHat : Fin (T + 1) → ι → ℝ}
    (herr : ∀ t : Fin (T + 1), ‖θHat t - θStar t‖ ≤ 2 * lam t)
    (hsig : ∀ t : Fin (T + 1), ∀ i ∈ Function.support (θStar t), 2 * lam t < |θStar t i|)
    (t : Fin (T + 1)) :
    Function.support (θStar t) ⊆ Function.support (θHat t) := by
  intro i hi
  rw [Function.mem_support]
  have hdiff : |θHat t i - θStar t i| ≤ 2 * lam t :=
    (norm_le_pi_norm (θHat t - θStar t) i).trans (herr t)
  have htri : |θStar t i| - |θHat t i - θStar t i| ≤ |θHat t i| := by
    have h1 := abs_sub_abs_le_abs_sub (θStar t i) (θStar t i - θHat t i)
    rw [sub_sub_cancel, abs_sub_comm] at h1
    exact h1
  have hpos : 0 < |θHat t i| := by linarith [hsig t i hi]
  exact abs_pos.mp hpos

/-- Theorem 2, part 2 (`thm_constrained`, Equation `eq_sparse_q`, repaired): for a
$(q, D)$-smoothly-changing MRF ($q \ge 1$, $D \ge 0$), under `(A1)`, strict signal separation
$2 \lambda_t < |\theta^\star_{t;i}|$ on $\mathrm{supp}(\theta^\star_t)$, and the repaired weight
regime $D / (1 + D) < \gamma \le 1$, any optimal `(ProxGL)` solution recovers the exact support
$\mathrm{supp}(\widehat{\theta}_t) = \mathrm{supp}(\theta^\star_t)$ for all $t = 0, \dots, T$. -/
theorem sparsistency_smooth_of_proxGLOptimal {T : ℕ} {ι : Type*} [Fintype ι] {γ q D : ℝ}
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θStar θHat : Fin (T + 1) → ι → ℝ}
    (hA1 : IsProxGLFeasible center lam θStar)
    (hOpt : IsProxGLOptimal γ q center lam θHat)
    (hSmooth : IsSmoothlyChanging q D θStar)
    (hq : 1 ≤ q)
    (hγ_lo : D / (1 + D) < γ)
    (hγ_hi : γ ≤ 1)
    (hsig : ∀ t : Fin (T + 1), ∀ i ∈ Function.support (θStar t), 2 * lam t < |θStar t i|) :
    ∀ t : Fin (T + 1), Function.support (θHat t) = Function.support (θStar t) := by
  classical
  have herr := estimation_error_of_proxGLOptimal hA1 hOpt
  have hsub_star : ∀ t, Function.support (θStar t) ⊆ Function.support (θHat t) :=
    support_subset_of_signal_gt herr hsig
  have hD_nonneg : 0 ≤ D := hSmooth.1
  have hγ_pos : 0 < γ := lt_of_le_of_lt (div_nonneg hD_nonneg (by linarith)) hγ_lo
  have h1mγ_nonneg : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_hi
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hlam : ∀ t, 0 ≤ lam t := hA1.lam_nonneg
  have hcoordOpt := (isProxGLOptimal_iff_forall_coord hlam).mp hOpt
  intro t₀
  refine Set.Subset.antisymm ?_ (hsub_star t₀)
  intro i hi_hat
  by_contra hi_not_star
  have hcoord_ineq := (hcoordOpt i).2 (fun t ↦ θStar t i) fun t ↦ hA1.abs_sub_le t i
  rw [coordProxGLObjective_def, coordProxGLObjective_def] at hcoord_ineq
  have htemp_hat_nonneg :
      0 ≤ (1 - γ) * ∑ s : Fin T, temporalPenalty q (θHat s.succ i - θHat s.castSucc i) :=
    mul_nonneg h1mγ_nonneg (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq_pos.le _)
  have htemp_star_le :
      (∑ s : Fin T, temporalPenalty q (θStar s.succ i - θStar s.castSucc i)) ≤ D := by
    simp_rw [temporalPenalty_of_pos hq_pos]
    exact hSmooth.2 i
  have htemp_star_mul :
      (1 - γ) * (∑ s : Fin T, temporalPenalty q (θStar s.succ i - θStar s.castSucc i)) ≤
        (1 - γ) * D :=
    mul_le_mul_of_nonneg_left htemp_star_le h1mγ_nonneg
  have hterm_ge : ∀ t : Fin (T + 1),
      temporalPenalty 0 (θStar t i) ≤ temporalPenalty 0 (θHat t i) := by
    intro t
    by_cases hs : θStar t i = 0
    · simp [hs, temporalPenalty_nonneg le_rfl]
    · have hh : θHat t i ≠ 0 := hsub_star t hs
      rw [temporalPenalty_zero_left_of_ne_zero hs, temporalPenalty_zero_left_of_ne_zero hh]
  have hterm_strict : temporalPenalty 0 (θStar t₀ i) + 1 ≤ temporalPenalty 0 (θHat t₀ i) := by
    have hs0 : θStar t₀ i = 0 := by simpa [Function.mem_support] using hi_not_star
    have hh0 : θHat t₀ i ≠ 0 := hi_hat
    simp [hs0, temporalPenalty_zero_left_of_ne_zero hh0]
  have hsum_gap :
      (∑ t : Fin (T + 1), temporalPenalty 0 (θStar t i)) + 1 ≤
        ∑ t : Fin (T + 1), temporalPenalty 0 (θHat t i) := by
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun t ↦ temporalPenalty 0 (θStar t i)) (Finset.mem_univ t₀)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun t ↦ temporalPenalty 0 (θHat t i)) (Finset.mem_univ t₀)
    have herase :
        ∑ t ∈ Finset.univ.erase t₀, temporalPenalty 0 (θStar t i) ≤
          ∑ t ∈ Finset.univ.erase t₀, temporalPenalty 0 (θHat t i) :=
      Finset.sum_le_sum fun t _ ↦ hterm_ge t
    linarith
  have hmul_gap :
      γ * (∑ t : Fin (T + 1), temporalPenalty 0 (θStar t i)) + γ ≤
        γ * (∑ t : Fin (T + 1), temporalPenalty 0 (θHat t i)) := by
    nlinarith
  have hγ_le : γ ≤ (1 - γ) * D := by linarith
  have h1pD_pos : 0 < 1 + D := by linarith
  have hγ_lt : (1 - γ) * D < γ := by
    have := (div_lt_iff₀ h1pD_pos).mp hγ_lo
    linarith
  linarith

/-- Theorem 2, part 3 (`thm_constrained`, Equation `eq_sparse_0`, repaired and generalized to omit
the unused $D_0$ bound): under `(A1)`, strict signal separation on both $\mathcal{S}_t$ and
$\mathcal{D}_t$, and any $0 < \gamma < 1$, any optimal `(ProxGL)` solution with $q = 0$ recovers
both $\mathrm{supp}(\widehat{\theta}_t) = \mathrm{supp}(\theta^\star_t)$ and
$\mathrm{supp}(\widehat{\theta}_t - \widehat{\theta}_{t-1}) =
\mathrm{supp}(\theta^\star_t - \theta^\star_{t-1})$. -/
theorem sparsistency_sparse_of_proxGLOptimal {T : ℕ} {ι : Type*} [Fintype ι] {γ : ℝ}
    {center : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    {θStar θHat : Fin (T + 1) → ι → ℝ}
    (hA1 : IsProxGLFeasible center lam θStar)
    (hOpt : IsProxGLOptimal γ 0 center lam θHat)
    (hγ_lo : 0 < γ)
    (hγ_hi : γ < 1)
    (hsig : ∀ t : Fin (T + 1), ∀ i ∈ Function.support (θStar t), 2 * lam t < |θStar t i|)
    (hdiff_sig : ∀ s : Fin T,
      ∀ i ∈ Function.support (θStar s.succ - θStar s.castSucc),
        2 * lam s.succ + 2 * lam s.castSucc < |θStar s.succ i - θStar s.castSucc i|) :
    (∀ t : Fin (T + 1), Function.support (θHat t) = Function.support (θStar t)) ∧
      (∀ s : Fin T, Function.support (θHat s.succ - θHat s.castSucc) =
        Function.support (θStar s.succ - θStar s.castSucc)) := by
  have herr := estimation_error_of_proxGLOptimal hA1 hOpt
  have hsub_star : ∀ t, Function.support (θStar t) ⊆ Function.support (θHat t) :=
    support_subset_of_signal_gt herr hsig
  have hsub_diff : ∀ s : Fin T,
      Function.support (θStar s.succ - θStar s.castSucc) ⊆
        Function.support (θHat s.succ - θHat s.castSucc) := by
    intro s i hi
    rw [Function.mem_support, Pi.sub_apply]
    have he1 : |θHat s.succ i - θStar s.succ i| ≤ 2 * lam s.succ :=
      (norm_le_pi_norm (θHat s.succ - θStar s.succ) i).trans (herr s.succ)
    have he0 : |θHat s.castSucc i - θStar s.castSucc i| ≤ 2 * lam s.castSucc :=
      (norm_le_pi_norm (θHat s.castSucc - θStar s.castSucc) i).trans (herr s.castSucc)
    have htri : |θStar s.succ i - θStar s.castSucc i| -
        |θHat s.succ i - θStar s.succ i| - |θHat s.castSucc i - θStar s.castSucc i| ≤
          |θHat s.succ i - θHat s.castSucc i| := by
      have hdecomp : θStar s.succ i - θStar s.castSucc i =
          (θHat s.succ i - θHat s.castSucc i) - (θHat s.succ i - θStar s.succ i) +
            (θHat s.castSucc i - θStar s.castSucc i) := by ring
      have h1 := abs_add_le
        ((θHat s.succ i - θHat s.castSucc i) - (θHat s.succ i - θStar s.succ i))
        (θHat s.castSucc i - θStar s.castSucc i)
      have h2 := abs_sub (θHat s.succ i - θHat s.castSucc i) (θHat s.succ i - θStar s.succ i)
      rw [← hdecomp] at h1
      linarith
    have hpos : 0 < |θHat s.succ i - θHat s.castSucc i| := by linarith [hdiff_sig s i hi]
    exact abs_pos.mp hpos
  have hglob := hOpt.2 θStar hA1
  rw [proxGLObjective_def, proxGLObjective_def, absRegularizer_def, absRegularizer_def,
    temporalRegularizer_zero_eq_sum_ncard_diff,
    temporalRegularizer_zero_eq_sum_ncard_diff] at hglob
  have hcard_S : ∀ t : Fin (T + 1),
      (Set.ncard (Function.support (θStar t)) : ℝ) ≤
        (Set.ncard (Function.support (θHat t)) : ℝ) := by
    intro t
    exact_mod_cast Set.ncard_le_ncard (hsub_star t)
  have hcard_D : ∀ s : Fin T,
      (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ) ≤
        (Set.ncard (Function.support (θHat s.succ - θHat s.castSucc)) : ℝ) := by
    intro s
    exact_mod_cast Set.ncard_le_ncard (hsub_diff s)
  have hsum_S_le :
      (∑ t : Fin (T + 1), (Set.ncard (Function.support (θStar t)) : ℝ)) ≤
        ∑ t : Fin (T + 1), (Set.ncard (Function.support (θHat t)) : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ hcard_S t
  have hsum_D_le :
      (∑ s : Fin T, (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ)) ≤
        ∑ s : Fin T, (Set.ncard (Function.support (θHat s.succ - θHat s.castSucc)) : ℝ) :=
    Finset.sum_le_sum fun s _ ↦ hcard_D s
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ_hi
  have hsum_S_eq :
      (∑ t : Fin (T + 1), (Set.ncard (Function.support (θHat t)) : ℝ)) =
        ∑ t : Fin (T + 1), (Set.ncard (Function.support (θStar t)) : ℝ) := by
    nlinarith
  have hsum_D_eq :
      (∑ s : Fin T, (Set.ncard (Function.support (θHat s.succ - θHat s.castSucc)) : ℝ)) =
        ∑ s : Fin T, (Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) : ℝ) := by
    nlinarith
  have hall_S := (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hcard_S t)).mp hsum_S_eq.symm
  have hall_D := (Finset.sum_eq_sum_iff_of_le (fun s _ ↦ hcard_D s)).mp hsum_D_eq.symm
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · have hc : Set.ncard (Function.support (θStar t)) = Set.ncard (Function.support (θHat t)) := by
      exact_mod_cast hall_S t (Finset.mem_univ t)
    exact (Set.eq_of_subset_of_ncard_le (hsub_star t) hc.ge).symm
  · have hc : Set.ncard (Function.support (θStar s.succ - θStar s.castSucc)) =
        Set.ncard (Function.support (θHat s.succ - θHat s.castSucc)) := by
      exact_mod_cast hall_D s (Finset.mem_univ s)
    exact (Set.eq_of_subset_of_ncard_le (hsub_diff s) hc.ge).symm

/-! ### Minimum nonzero signal thresholds -/

/-- Minimum nonzero parameter magnitude $\bar\theta_t =
\min_{i \in \mathcal{S}_t} |\theta^\star_{t;i}|$ as an extended nonnegative real (`⊤` when
$\theta^\star_t = 0$, making $2 \lambda_t < \bar\theta_t$ hold vacuously). -/
noncomputable def minNonzeroMag {ι : Type*} (v : ι → ℝ) : ENNReal :=
  ⨅ i ∈ Function.support v, ENNReal.ofReal |v i|

lemma minNonzeroMag_def {ι : Type*} (v : ι → ℝ) :
    minNonzeroMag v = ⨅ i ∈ Function.support v, ENNReal.ofReal |v i| :=
  rfl

lemma ofReal_lt_minNonzeroMag_iff {ι : Type*} [Finite ι] {v : ι → ℝ} {r : ℝ} :
    ENNReal.ofReal r < minNonzeroMag v ↔ ∀ i ∈ Function.support v, r < |v i| := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  unfold minNonzeroMag
  constructor
  · intro h i hi
    have hle : (⨅ j ∈ Function.support v, ENNReal.ofReal |v j|) ≤ ENNReal.ofReal |v i| :=
      iInf₂_le i hi
    exact (ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hi)).mp (lt_of_lt_of_le h hle)
  · intro h
    let suppFin : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
    by_cases hne : suppFin.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image suppFin (fun i ↦ |v i|) hne
      have hi₀_supp : i₀ ∈ Function.support v := by
        simpa [suppFin, Function.mem_support] using hi₀
      have hgt : ENNReal.ofReal r < ENNReal.ofReal |v i₀| :=
        (ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hi₀_supp)).mpr (h i₀ hi₀_supp)
      refine lt_of_lt_of_le hgt (le_iInf₂ fun j hj ↦ ENNReal.ofReal_le_ofReal ?_)
      exact hmin j (by simpa [suppFin, Function.mem_support] using hj)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : Function.support v = ∅ := by
        ext j
        have hj : j ∉ suppFin := by simp [hne]
        simpa [suppFin, Function.mem_support] using hj
      simp [hempty, ENNReal.ofReal_lt_top]

/-- Repaired combined signal threshold $\theta^{\min}_t$ accounting for the parameter support at
step $t$ and every adjacent temporal difference involving step $t$. -/
noncomputable def minSparsistencySignal {T : ℕ} {ι : Type*}
    (θStar : Fin (T + 1) → ι → ℝ) (t : Fin (T + 1)) : ENNReal :=
  min (minNonzeroMag (θStar t))
    (min
      (⨅ (s : Fin T) (_ : s.succ = t), minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2)
      (⨅ (s : Fin T) (_ : s.castSucc = t), minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2))

lemma minSparsistencySignal_def {T : ℕ} {ι : Type*}
    (θStar : Fin (T + 1) → ι → ℝ) (t : Fin (T + 1)) :
    minSparsistencySignal θStar t =
      min (minNonzeroMag (θStar t))
        (min
          (⨅ (s : Fin T) (_ : s.succ = t), minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2)
          (⨅ (s : Fin T) (_ : s.castSucc = t),
            minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2)) :=
  rfl

/-- If $2 \lambda_t < \theta^{\min}_t$ holds at every step $t$, then both support and temporal
difference separation hypotheses of `sparsistency_sparse_of_proxGLOptimal` hold. -/
lemma signal_bounds_of_lt_minSparsistencySignal {T : ℕ} {ι : Type*} [Finite ι]
    {θStar : Fin (T + 1) → ι → ℝ} {lam : Fin (T + 1) → ℝ}
    (hsig : ∀ t : Fin (T + 1), ENNReal.ofReal (2 * lam t) < minSparsistencySignal θStar t) :
    (∀ t : Fin (T + 1), ∀ i ∈ Function.support (θStar t), 2 * lam t < |θStar t i|) ∧
      (∀ s : Fin T, ∀ i ∈ Function.support (θStar s.succ - θStar s.castSucc),
        2 * lam s.succ + 2 * lam s.castSucc < |θStar s.succ i - θStar s.castSucc i|) := by
  refine ⟨fun t ↦ ?_, fun s i hi ↦ ?_⟩
  · exact ofReal_lt_minNonzeroMag_iff.mp
      (lt_of_lt_of_le (hsig t) (min_le_left _ _))
  · have h1 : ENNReal.ofReal (2 * lam s.succ) <
        minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2 := by
      refine lt_of_lt_of_le (hsig s.succ) ?_
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        ((iInf_le _ s).trans (iInf_le _ rfl)))
    have h2 : ENNReal.ofReal (2 * lam s.castSucc) <
        minNonzeroMag (θStar s.succ - θStar s.castSucc) / 2 := by
      refine lt_of_lt_of_le (hsig s.castSucc) ?_
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((iInf_le _ s).trans (iInf_le _ rfl)))
    have hle_mag : minNonzeroMag (θStar s.succ - θStar s.castSucc) ≤
        ENNReal.ofReal |θStar s.succ i - θStar s.castSucc i| :=
      iInf₂_le i hi
    have h1' : ENNReal.ofReal (2 * lam s.succ) <
        ENNReal.ofReal (|θStar s.succ i - θStar s.castSucc i| / 2) := by
      refine lt_of_lt_of_le h1 ?_
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_right hle_mag 2
    have h2' : ENNReal.ofReal (2 * lam s.castSucc) <
        ENNReal.ofReal (|θStar s.succ i - θStar s.castSucc i| / 2) := by
      refine lt_of_lt_of_le h2 ?_
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_right hle_mag 2
    have hhalf_pos : 0 < |θStar s.succ i - θStar s.castSucc i| / 2 :=
      half_pos (abs_pos.mpr hi)
    have hr1 : 2 * lam s.succ < |θStar s.succ i - θStar s.castSucc i| / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff hhalf_pos).mp h1'
    have hr2 : 2 * lam s.castSucc < |θStar s.succ i - θStar s.castSucc i| / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff hhalf_pos).mp h2'
    linarith

/-! ### Section 6: Local Lipschitzness, exponential tail bound, and Proposition 3 -/

/-- Definition 3 (`asp_lip`): an approximate backward mapping $\widetilde{F}^*$ is
$(L, \alpha)$-locally Lipschitz around $\mu^\star$ on domain $\mathcal{R}$ if $L, \alpha > 0$ and
$\|\widetilde{F}^*(\mu) - \widetilde{F}^*(\mu')\|_\infty \le L \|\mu - \mu'\|_\infty$ for all
$\mu, \mu' \in \mathcal{R}$ with $\|\mu - \mu^\star\|_\infty \le \alpha$ and
$\|\mu' - \mu^\star\|_\infty \le \alpha$. -/
def IsLocallyLipschitzBackMap {ι : Type*} [Fintype ι] (R : Set (ι → ℝ)) (μStar : ι → ℝ)
    (L α : ℝ) (FStarTilde : (ι → ℝ) → (ι → ℝ)) : Prop :=
  0 < L ∧ 0 < α ∧
    ∀ μ ∈ R, ‖μ - μStar‖ ≤ α →
      ∀ μ' ∈ R, ‖μ' - μStar‖ ≤ α →
        ‖FStarTilde μ - FStarTilde μ'‖ ≤ L * ‖μ - μ'‖

@[simp]
lemma isLocallyLipschitzBackMap_iff {ι : Type*} [Fintype ι] {R : Set (ι → ℝ)} {μStar : ι → ℝ}
    {L α : ℝ} {FStarTilde : (ι → ℝ) → (ι → ℝ)} :
    IsLocallyLipschitzBackMap R μStar L α FStarTilde ↔
      0 < L ∧ 0 < α ∧
        ∀ μ ∈ R, ‖μ - μStar‖ ≤ α →
          ∀ μ' ∈ R, ‖μ' - μStar‖ ≤ α →
            ‖FStarTilde μ - FStarTilde μ'‖ ≤ L * ‖μ - μ'‖ :=
  Iff.rfl

/-- Assumption 1 (`asp_exp`): coordinatewise sub-Gaussian tail bound on $(0, v]$,
$\mathbb{P}(|\widehat{\mu}_i - \mu^\star_i| \ge \delta) \le c' \exp(-c N \delta^2)$ for all
$\delta \in (0, v]$ and all coordinates $i$. -/
def HasExpTailBound {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (μHat : Ω → ι → ℝ) (μStar : ι → ℝ) (c c' v : ℝ) : Prop :=
  0 < c ∧ 0 < c' ∧ 0 < v ∧
    ∀ i : ι, ∀ δ : ℝ, 0 < δ → δ ≤ v →
      P.real {ω | δ ≤ |μHat ω i - μStar i|} ≤ c' * Real.exp (-c * (N : ℝ) * δ ^ 2)

@[simp]
lemma hasExpTailBound_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {μHat : Ω → ι → ℝ} {μStar : ι → ℝ} {c c' v : ℝ} :
    HasExpTailBound P N μHat μStar c c' v ↔
      0 < c ∧ 0 < c' ∧ 0 < v ∧
        ∀ i : ι, ∀ δ : ℝ, 0 < δ → δ ≤ v →
          P.real {ω | δ ≤ |μHat ω i - μStar i|} ≤ c' * Real.exp (-c * (N : ℝ) * δ ^ 2) :=
  Iff.rfl

/-- Proposition 3 (`lem_back_dev`, repaired to retain the prefactor $c'$ from its proof): under
Assumption 1 (`HasExpTailBound`) and $(L, \alpha)$-local Lipschitzness of $\widetilde{F}^*$ around
$\mu^\star \in \mathcal{R}$, for any $\tau \ge 0$ and sample size
$N \ge \frac{1 + \tau}{c \min(v^2, \alpha^2)} \log p$ (with $p = |\iota| \ge 2$), the backward
mapping deviation is bounded by $\Delta_t + \sqrt{\frac{(1 + \tau) L^2}{c} \frac{\log p}{N}}$ with
probability at least $1 - c' p^{-\tau}$. -/
theorem backward_mapping_deviation {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι]
    (hp : 2 ≤ Fintype.card ι)
    {N : ℕ} {μHat : Ω → ι → ℝ} {μStar θStar : ι → ℝ}
    {R : Set (ι → ℝ)} {FStarTilde : (ι → ℝ) → (ι → ℝ)}
    {c c' v L α τ : ℝ}
    (hMeas : ∀ i : ι, AEMeasurable (fun ω ↦ μHat ω i) P)
    (hTail : HasExpTailBound P N μHat μStar c c' v)
    (hLip : IsLocallyLipschitzBackMap R μStar L α FStarTilde)
    (hμStar : μStar ∈ R)
    (hμHatR : ∀ᵐ ω ∂P, μHat ω ∈ R)
    (hτ : 0 ≤ τ)
    (hN : (1 + τ) / (c * min (v ^ 2) (α ^ 2)) * Real.log (Fintype.card ι) ≤ (N : ℝ)) :
    1 - c' * (Fintype.card ι : ℝ) ^ (-τ) ≤
      P.real {ω | ‖θStar - FStarTilde (μHat ω)‖ ≤
        backwardApproxBias θStar FStarTilde μStar +
          Real.sqrt (((1 + τ) * L ^ 2 / c) * (Real.log (Fintype.card ι) / (N : ℝ)))} := by
  obtain ⟨hc, hc', hv, hTailBound⟩ := hTail
  obtain ⟨hL, hα, hLipBound⟩ := hLip
  have hp_ge2_cast : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.ofNat_le_cast.mpr hp
  set p : ℝ := (Fintype.card ι : ℝ)
  have hp_pos : 0 < p := by linarith
  have hlog_pos : 0 < Real.log p := Real.log_pos (by linarith)
  have hmin_pos : 0 < min (v ^ 2) (α ^ 2) := lt_min (sq_pos_of_pos hv) (sq_pos_of_pos hα)
  have hcmin_pos : 0 < c * min (v ^ 2) (α ^ 2) := mul_pos hc hmin_pos
  have hN_pos : 0 < (N : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos (by linarith) hcmin_pos) hlog_pos) hN
  set δ : ℝ := Real.sqrt (((1 + τ) / c) * (Real.log p / (N : ℝ)))
  have hδ_pos : 0 < δ :=
    Real.sqrt_pos.mpr (mul_pos (div_pos (by linarith) hc) (div_pos hlog_pos hN_pos))
  have hδ_sq : δ ^ 2 = ((1 + τ) / c) * (Real.log p / (N : ℝ)) :=
    Real.sq_sqrt (mul_pos (div_pos (by linarith) hc) (div_pos hlog_pos hN_pos)).le
  have hδ_sq_le_min : δ ^ 2 ≤ min (v ^ 2) (α ^ 2) := by
    rw [hδ_sq]
    have hmul := mul_le_mul_of_nonneg_right hN hcmin_pos.le
    have hcancel :
        (1 + τ) / (c * min (v ^ 2) (α ^ 2)) * Real.log p * (c * min (v ^ 2) (α ^ 2)) =
          (1 + τ) * Real.log p := by
      field_simp [hcmin_pos.ne']
    rw [hcancel] at hmul
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hc hN_pos)]
    linarith
  have hδ_le_v : δ ≤ v := by
    have : δ ^ 2 ≤ v ^ 2 := hδ_sq_le_min.trans (min_le_left _ _)
    nlinarith
  have hδ_le_α : δ ≤ α := by
    have : δ ^ 2 ≤ α ^ 2 := hδ_sq_le_min.trans (min_le_right _ _)
    nlinarith
  let badCoord : ι → Set Ω := fun i ↦ {ω | δ ≤ |μHat ω i - μStar i|}
  let badR : Set Ω := {ω | μHat ω ∉ R}
  let bad : Set Ω := (⋃ i : ι, badCoord i) ∪ badR
  have hbadCoord_null : ∀ i : ι, NullMeasurableSet (badCoord i) P := by
    intro i
    exact ((hMeas i).sub_const (μStar i)).norm.nullMeasurable measurableSet_Ici
  have hbadR_zero : P badR = 0 := by
    simpa [badR, ae_iff] using hμHatR
  have hbadR_null : NullMeasurableSet badR P := NullMeasurableSet.of_null hbadR_zero
  have hbad_null : NullMeasurableSet bad P :=
    (NullMeasurableSet.iUnion hbadCoord_null).union hbadR_null
  have hexp_eq : Real.exp (-c * (N : ℝ) * δ ^ 2) = p ^ (-(1 + τ)) := by
    have harg : -c * (N : ℝ) * δ ^ 2 = -(1 + τ) * Real.log p := by
      rw [hδ_sq]
      field_simp [hc.ne', hN_pos.ne']
    rw [harg, Real.rpow_def_of_pos hp_pos]
    ring_nf
  have hbad_real_le : P.real bad ≤ c' * p ^ (-τ) := by
    have hunion1 : P bad ≤ P (⋃ i : ι, badCoord i) + P badR := measure_union_le _ _
    rw [hbadR_zero, add_zero] at hunion1
    have hunion2 : P (⋃ i : ι, badCoord i) ≤ ∑ i : ι, P (badCoord i) :=
      measure_iUnion_fintype_le P badCoord
    have hle_enn : P bad ≤ ∑ i : ι, P (badCoord i) := hunion1.trans hunion2
    have hfin_sum : (∑ i : ι, P (badCoord i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _
    have hreal_sum : P.real bad ≤ ∑ i : ι, P.real (badCoord i) := by
      unfold Measure.real
      exact (ENNReal.toReal_mono hfin_sum hle_enn).trans_eq
        (ENNReal.toReal_sum fun i _ ↦ measure_ne_top P _)
    have hcoord_le : ∀ i : ι, P.real (badCoord i) ≤ c' * p ^ (-(1 + τ)) := by
      intro i
      have htb := hTailBound i δ hδ_pos hδ_le_v
      rwa [hexp_eq] at htb
    calc
      P.real bad ≤ ∑ _i : ι, c' * p ^ (-(1 + τ)) :=
        hreal_sum.trans (Finset.sum_le_sum fun i _ ↦ hcoord_le i)
      _ = p * (c' * p ^ (-(1 + τ))) := by simp [p]
      _ = c' * (p ^ (1 : ℝ) * p ^ (-(1 + τ))) := by rw [Real.rpow_one]; ring
      _ = c' * p ^ (-τ) := by
        rw [← Real.rpow_add hp_pos]
        ring_nf
  let target : Set Ω := {ω | ‖θStar - FStarTilde (μHat ω)‖ ≤
    backwardApproxBias θStar FStarTilde μStar +
      Real.sqrt (((1 + τ) * L ^ 2 / c) * (Real.log p / (N : ℝ)))}
  have hsub_good : badᶜ ⊆ target := by
    intro ω hω
    simp only [bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    have hωR : μHat ω ∈ R := not_not.mp hω.2
    have hωNorm : ‖μHat ω - μStar‖ ≤ δ := by
      refine (pi_norm_le_iff_of_nonneg hδ_pos.le).mpr fun i ↦ ?_
      have hi := hω.1 i
      simp only [badCoord, Set.mem_ofPred_eq, not_le] at hi
      exact hi.le
    have hLδ_eq : L * δ = Real.sqrt (((1 + τ) * L ^ 2 / c) * (Real.log p / (N : ℝ))) := by
      calc
        L * δ = Real.sqrt (L ^ 2) * Real.sqrt (((1 + τ) / c) * (Real.log p / (N : ℝ))) := by
          rw [Real.sqrt_sq hL.le]
        _ = Real.sqrt (L ^ 2 * (((1 + τ) / c) * (Real.log p / (N : ℝ)))) :=
          (Real.sqrt_mul (sq_nonneg L) _).symm
        _ = Real.sqrt (((1 + τ) * L ^ 2 / c) * (Real.log p / (N : ℝ))) := by
          congr 1
          ring
    calc
      ‖θStar - FStarTilde (μHat ω)‖
          = ‖(θStar - FStarTilde μStar) + (FStarTilde μStar - FStarTilde (μHat ω))‖ := by abel_nf
      _ ≤ ‖θStar - FStarTilde μStar‖ + ‖FStarTilde μStar - FStarTilde (μHat ω)‖ := norm_add_le _ _
      _ = backwardApproxBias θStar FStarTilde μStar + ‖FStarTilde (μHat ω) - FStarTilde μStar‖ := by
        rw [backwardApproxBias_def, norm_sub_rev (FStarTilde μStar) (FStarTilde (μHat ω))]
      _ ≤ backwardApproxBias θStar FStarTilde μStar + L * ‖μHat ω - μStar‖ :=
        add_le_add le_rfl (hLipBound (μHat ω) hωR (hωNorm.trans hδ_le_α) μStar hμStar
          (by simp [hα.le]))
      _ ≤ backwardApproxBias θStar FStarTilde μStar + L * δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hωNorm hL.le)
      _ = backwardApproxBias θStar FStarTilde μStar +
          Real.sqrt (((1 + τ) * L ^ 2 / c) * (Real.log p / (N : ℝ))) := by rw [hLδ_eq]
  have hcompl_eq : P.real badᶜ = 1 - P.real bad := by
    rw [measureReal_def, measure_compl₀ hbad_null (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def]
  have hmono : P.real badᶜ ≤ P.real target :=
    measureReal_mono hsub_good (measure_ne_top P _)
  linarith

end Papers.arxiv_2307_13750
