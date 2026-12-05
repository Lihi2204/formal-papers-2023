module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Multi-predator Lotka-Volterra nondimensionalization and competitive exclusion

This module formalizes the multi-predator Holling type II Lotka-Volterra system, its
nondimensionalization, and the sufficient condition for competitive exclusion of one predator
by another from the "Coexistence of predators" subsection of Niklas L. P. Lundström and
Gunnar J. Söderbacka, "Analytical approximations of Lotka-Volterra integrals"
(arXiv:2311.03069, CC0 1.0), with positive parameters $a_k, m_k, \lambda_k > 0$, nonnegativity
on $[0, \infty)$, $\lambda_i < 1$, and $x_j(0) > 0$ as explicit standing domain hypotheses,
together with a concrete global two-predator trajectory witness via `ODE.globalSolution`.

## Main declarations

* `Papers.arxiv_2311_03069.multiPredator_nondim`: nondimensionalization of the $n$-predator
  Holling type II
  system with parameter positivity and predator sign preservation.
* `Papers.arxiv_2311_03069.exclusionRatio`: parameter ratio
  $L = \frac{\lambda_i (1 - \lambda_j)}{\lambda_j (1 - \lambda_i)}$ in the exclusion criterion.
* `Papers.arxiv_2311_03069.exists_linear_dominance_of_exclusion`: algebraic linear dominance of
  Holling
  type II response functions on $[0, 1]$ under the exclusion inequality.
* `Papers.arxiv_2311_03069.prey_eventually_le_one`: eventual entry and invariance of $s \le 1$
  when an
  active predator satisfies $\lambda_j < 1$.
* `Papers.arxiv_2311_03069.biomass_bounded_of_prey_le_one`: uniform upper bound on total
  weighted biomass
  $s + \sum_k x_k / m_k$ and on predator biomasses once $s \le 1$.
* `Papers.arxiv_2311_03069.predator_extinction_exp_decay` /
  `Papers.arxiv_2311_03069.predator_extinction_of_exclusion`:
  exponential decay and convergence $x_i(\tau) \to 0$ as $\tau \to \infty$.
* `Papers.arxiv_2311_03069.exists_two_predator_extinction_witness`: concrete global two-predator
  trajectory
  on $[0, \infty)$ constructed via `ODE.globalSolution` satisfying every hypothesis above.

## Source correspondence

* `LV_2024_05.tex` lines 1094–1129:
  `Papers.arxiv_2311_03069.multiPredator_nondim`.
* `LV_2024_05.tex` lines 1164–1169 (`\begin{statement}`, Söderbacka & Petrov 2019):
  `Papers.arxiv_2311_03069.exclusionRatio`,
  `Papers.arxiv_2311_03069.exists_linear_dominance_of_exclusion`,
  `Papers.arxiv_2311_03069.prey_eventually_le_one`,
  `Papers.arxiv_2311_03069.biomass_bounded_of_prey_le_one`,
  `Papers.arxiv_2311_03069.predator_extinction_exp_decay`,
  `Papers.arxiv_2311_03069.predator_extinction_of_exclusion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Set Topology
open scoped NNReal

/-! ### Multi-predator nondimensionalization -/

/-- Nondimensionalization of the dimensional $n$-predator Holling type II Lotka-Volterra system:
under $\tau = r t$, $s(\tau) = S(\tau / r) / K$, and $x_k(\tau) = \frac{q_k}{r K} X_k(\tau / r)$
with $a_k = A_k / K$, $m_k = (p_k - d_k) / r$, and $\lambda_k = \frac{d_k A_k}{K (p_k - d_k)}$,
a differentiable dimensional solution at $t = \tau / r$ yields a nondimensional solution at $\tau$
with positive rescaled parameters and sign-preserving predator rescalings. -/
theorem multiPredator_nondim {n : ℕ} {r K τ : ℝ} {p q d A : Fin n → ℝ}
    {S : ℝ → ℝ} {X : Fin n → ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K)
    (hq : ∀ k, 0 < q k) (hd : ∀ k, 0 < d k) (hA : ∀ k, 0 < A k) (hdp : ∀ k, d k < p k)
    (hSA : ∀ k, S (τ / r) + A k ≠ 0)
    (hS : HasDerivAt S
      (r * S (τ / r) * (1 - S (τ / r) / K) -
        ∑ k, q k * (S (τ / r) / (S (τ / r) + A k)) * X k (τ / r)) (τ / r))
    (hX : ∀ k, HasDerivAt (X k)
      (p k * (S (τ / r) / (S (τ / r) + A k)) * X k (τ / r) - d k * X k (τ / r)) (τ / r)) :
    let s : ℝ → ℝ := fun u ↦ S (u / r) / K
    let x : Fin n → ℝ → ℝ := fun k u ↦ (q k / (r * K)) * X k (u / r)
    let a : Fin n → ℝ := fun k ↦ A k / K
    let m : Fin n → ℝ := fun k ↦ (p k - d k) / r
    let lam : Fin n → ℝ := fun k ↦ d k * A k / (K * (p k - d k))
    HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ ∧
    (∀ k, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ) ∧
    (∀ k, 0 < a k ∧ 0 < m k ∧ 0 < lam k) ∧
    (∀ k, 0 ≤ x k τ ↔ 0 ≤ X k (τ / r)) := by
  intro s x a m lam
  have hr0 := hr.ne'; have hK0 := hK.ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) τ := by
    simpa [one_div] using (hasDerivAt_id τ).div_const r
  have hsa0 : ∀ k, s τ + a k ≠ 0 := fun k hk ↦
    hSA k ((div_eq_zero_iff.mp (by simpa [s, a, add_div] using hk)).resolve_right hK0)
  refine ⟨((hS.comp τ hdiv).div_const K).congr_deriv ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ mul_nonneg_iff_of_pos_left (div_pos (hq k) (mul_pos hr hK))⟩
  · have hsum : (∑ k, q k * (S (τ / r) / (S (τ / r) + A k)) * X k (τ / r)) * (1 / r) / K =
        (∑ k, x k τ / (s τ + a k)) * s τ := by
      rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 := hSA k; have hk2 := hsa0 k
      dsimp only [s, x, a] at hk2 ⊢; field_simp [hr0, hK0, hk1, hk2]
    have hlead : r * S (τ / r) * (1 - S (τ / r) / K) * (1 / r) / K = (1 - s τ) * s τ := by
      dsimp only [s]; field_simp [hr0, hK0]
    linear_combination hlead - hsum
  · refine (((hX k).comp τ hdiv).const_mul (q k / (r * K))).congr_deriv ?_
    have hk1 := hSA k; have hk2 := hsa0 k; have hpd0 : p k - d k ≠ 0 := sub_ne_zero.mpr (hdp k).ne'
    dsimp only [s, x, a, m, lam] at hk2 ⊢; field_simp [hr0, hK0, hk1, hk2, hpd0]; ring
  · have hpd : 0 < p k - d k := sub_pos.mpr (hdp k)
    exact ⟨div_pos (hA k) hK, div_pos hpd hr, div_pos (mul_pos (hd k) (hA k)) (mul_pos hK hpd)⟩

/-! ### Exclusion ratio and algebraic comparison -/

/-- The parameter ratio $L = \frac{\lambda_i (1 - \lambda_j)}{\lambda_j (1 - \lambda_i)}$
appearing in the multi-predator competitive exclusion criterion. -/
noncomputable def exclusionRatio (lam_i lam_j : ℝ) : ℝ :=
  (lam_i * (1 - lam_j)) / (lam_j * (1 - lam_i))

/-- Definitional unfolding of `exclusionRatio`. -/
theorem exclusionRatio_def (lam_i lam_j : ℝ) :
    exclusionRatio lam_i lam_j = (lam_i * (1 - lam_j)) / (lam_j * (1 - lam_i)) := by rfl

@[simp, grind =]
theorem exclusionRatio_apply (lam_i lam_j : ℝ) :
    exclusionRatio lam_i lam_j = (lam_i * (1 - lam_j)) / (lam_j * (1 - lam_i)) := by rfl

/-- Under the competitive exclusion condition
$a_j > \frac{a_i}{L + a_i (L - 1)}$ with $0 < \lambda_j < \lambda_i < 1$ and $a_i, a_j > 0$,
there exist constants $c > 0$ and $\delta > 0$ such that the Holling type II per-capita response
functions satisfy $\frac{s - \lambda_i}{s + a_i} - c \frac{s - \lambda_j}{s + a_j} \le -\delta$
uniformly on $[0, 1]$. -/
theorem exists_linear_dominance_of_exclusion {lam_i lam_j a_i a_j : ℝ}
    (hlam_j : 0 < lam_j) (hlam_lt : lam_j < lam_i) (hlam_i : lam_i < 1)
    (ha_i : 0 < a_i) (ha_j : 0 < a_j)
    (hexcl : a_i / (exclusionRatio lam_i lam_j + a_i * (exclusionRatio lam_i lam_j - 1)) < a_j) :
    ∃ c > 0, ∃ δ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (s - lam_i) / (s + a_i) - c * ((s - lam_j) / (s + a_j)) ≤ -δ := by
  have hlam_i_pos : 0 < lam_i := hlam_j.trans hlam_lt
  have h1mi : 0 < 1 - lam_i := sub_pos.mpr hlam_i
  rcases le_or_gt a_j a_i with hle | hlt
  · set L := exclusionRatio lam_i lam_j
    have hL_gt_one : 1 < L := by
      have h1 : L - 1 = (lam_i - lam_j) / (lam_j * (1 - lam_i)) := by
        dsimp only [L]; rw [exclusionRatio_def]; field_simp [hlam_j.ne', h1mi.ne']; ring
      linarith [h1 ▸ div_pos (sub_pos.mpr hlam_lt) (mul_pos hlam_j h1mi)]
    have hnum_neg : a_i * lam_j * (1 - lam_i) -
        a_j * (lam_i * (1 - lam_j) + a_i * (lam_i - lam_j)) < 0 := by
      have hmul := mul_lt_mul_of_pos_right
        ((div_lt_iff₀ (by nlinarith : 0 < L + a_i * (L - 1))).mp hexcl) (mul_pos hlam_j h1mi)
      have hrhs : a_j * (L + a_i * (L - 1)) * (lam_j * (1 - lam_i)) =
          a_j * (lam_i * (1 - lam_j) + a_i * (lam_i - lam_j)) := by
        dsimp only [L]; rw [exclusionRatio_def]; field_simp [hlam_j.ne', h1mi.ne']; ring
      linarith
    set c : ℝ := ((a_i + lam_i) / (a_i * (1 + a_i))) / ((a_j + lam_j) / (a_j * (1 + a_j)))
    set δ : ℝ := -(((-lam_i / a_i) * ((1 - lam_j) / (1 + a_j)) -
      ((1 - lam_i) / (1 + a_i)) * (-lam_j / a_j)) / ((a_j + lam_j) / (a_j * (1 + a_j))))
    have hδ_pos : 0 < δ := by
      have htop_neg : (-lam_i / a_i) * ((1 - lam_j) / (1 + a_j)) -
          ((1 - lam_i) / (1 + a_i)) * (-lam_j / a_j) < 0 := by
        have hid : (-lam_i / a_i) * ((1 - lam_j) / (1 + a_j)) -
            ((1 - lam_i) / (1 + a_i)) * (-lam_j / a_j) =
            (a_i * lam_j * (1 - lam_i) - a_j * (lam_i * (1 - lam_j) + a_i * (lam_i - lam_j))) /
              (a_i * a_j * (1 + a_i) * (1 + a_j)) := by
          field_simp [ha_i.ne', ha_j.ne', (by positivity : (1 + a_i) ≠ 0),
            (by positivity : (1 + a_j) ≠ 0)]; ring
        exact hid ▸ div_neg_of_neg_of_pos hnum_neg (by positivity)
      dsimp only [δ]; rw [neg_pos]; exact div_neg_of_neg_of_pos htop_neg (by positivity)
    refine ⟨c, by dsimp only [c]; positivity, δ, hδ_pos, fun s hs ↦ ?_⟩
    have hsai : 0 < s + a_i := by linarith [hs.1]
    have hsaj : 0 < s + a_j := by linarith [hs.1]
    have hid : (s - lam_i) / (s + a_i) - c * ((s - lam_j) / (s + a_j)) + δ =
        s * (s - 1) * (a_i - a_j) * (a_i + lam_i) / (a_i * (1 + a_i) * (s + a_i) * (s + a_j)) := by
      dsimp only [c, δ]; field_simp [ha_i.ne', ha_j.ne', hsai.ne', hsaj.ne',
        (by positivity : (1 + a_i) ≠ 0), (by positivity : (1 + a_j) ≠ 0),
        (by positivity : (a_j + lam_j) ≠ 0)]; ring
    have hnonpos : s * (s - 1) * (a_i - a_j) * (a_i + lam_i) /
        (a_i * (1 + a_i) * (s + a_i) * (s + a_j)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr hs.2)) (sub_nonneg.mpr hle))
        (by positivity)) (by positivity)
    linarith
  · set c : ℝ := ((lam_i + a_i) * (lam_j + a_j)) / (lam_j + a_i) ^ 2
    set δ : ℝ := (lam_i - lam_j) / (lam_j + a_i)
    refine ⟨c, by dsimp only [c]; positivity, δ, div_pos (sub_pos.mpr hlam_lt) (by positivity),
      fun s hs ↦ ?_⟩
    have hsai : 0 < s + a_i := by linarith [hs.1]
    have hsaj : 0 < s + a_j := by linarith [hs.1]
    have hid : (s - lam_i) / (s + a_i) - c * ((s - lam_j) / (s + a_j)) + δ =
        -(((a_j - a_i) * (lam_i + a_i)) / ((lam_j + a_i) ^ 2 * (s + a_i) * (s + a_j))) *
          (s - lam_j) ^ 2 := by
      dsimp only [c, δ]; field_simp [hsai.ne', hsaj.ne', (by positivity : (lam_j + a_i) ≠ 0)]; ring
    have : 0 < a_j - a_i := sub_pos.mpr hlt
    nlinarith [sq_nonneg (s - lam_j), (by positivity :
      0 ≤ ((a_j - a_i) * (lam_i + a_i)) / ((lam_j + a_i) ^ 2 * (s + a_i) * (s + a_j)))]

/-! ### Auxiliary one-dimensional ODE invariance lemmas -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (hnonpos : ∀ t > a, f' t ≤ 0) :
    AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (hf t ht.le).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact hnonpos t ht)

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (hnonneg : ∀ t > a, 0 ≤ f' t) :
    MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact (hf t ht.le).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact hnonneg t ht)

private lemma le_of_hasDerivAt_nonpos_above {f f' : ℝ → ℝ} {τ₀ B : ℝ}
    (hf : ∀ τ ≥ τ₀, HasDerivAt f (f' τ) τ) (hB : f τ₀ ≤ B)
    (hstep : ∀ τ > τ₀, B < f τ → f' τ ≤ 0) : ∀ τ ≥ τ₀, f τ ≤ B := by
  intro τ₁ hτ₁; by_contra hgt; push Not at hgt
  have hf_cont : ContinuousOn f (Set.Icc τ₀ τ₁) :=
    fun t ht ↦ (hf t ht.1).continuousAt.continuousWithinAt
  let T : Set ℝ := Set.Icc τ₀ τ₁ ∩ f ⁻¹' Set.Iic B
  have hT_bdd : BddAbove T := ⟨τ₁, fun _ ht ↦ ht.1.2⟩
  have ht₀_mem : sSup T ∈ T :=
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
      ⟨τ₀, ⟨le_rfl, hτ₁⟩, hB⟩ hT_bdd
  have hanti : AntitoneOn f (Set.Icc (sSup T) τ₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc (sSup T) τ₁)
      (hf_cont.mono (Set.Icc_subset_Icc_left ht₀_mem.1.1))
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hf t (ht₀_mem.1.1.trans ht.1.le)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    refine hstep t (lt_of_le_of_lt ht₀_mem.1.1 ht.1) (by
      by_contra hle; push Not at hle
      exact not_le_of_gt ht.1 (le_csSup hT_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩))
  exact not_le_of_gt hgt
    ((hanti ⟨le_rfl, ht₀_mem.1.2⟩ ⟨ht₀_mem.1.2, le_rfl⟩ ht₀_mem.1.2).trans ht₀_mem.2)

private lemma nonneg_of_hasDerivAt_nonneg_below {f f' : ℝ → ℝ}
    (hf : ∀ τ ≥ 0, HasDerivAt f (f' τ) τ) (hf0 : 0 ≤ f 0)
    (hstep : ∀ τ > 0, f τ < 0 → 0 ≤ f' τ) : ∀ τ ≥ 0, 0 ≤ f τ :=
  fun τ hτ ↦ neg_nonpos.mp (le_of_hasDerivAt_nonpos_above (B := 0)
    (fun t ht ↦ (hf t ht).fun_neg) (by simpa using hf0)
    (fun t ht hgt ↦ neg_nonpos.mpr (hstep t ht (neg_pos.mp hgt))) τ hτ)

private lemma pos_of_hasDerivAt_mul {y g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hy : ∀ τ ≥ 0, HasDerivAt y (g τ * y τ) τ) (hy0 : 0 < y 0) : ∀ τ ≥ 0, 0 < y τ := by
  let g_ext : ℝ → ℝ := fun u ↦ g (max u 0)
  have hg_ext : Continuous g_ext :=
    hg.comp_continuous (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  let G : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, g_ext u
  have hG : ∀ τ : ℝ, HasDerivAt G (g_ext τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 τ)
      (hg_ext.stronglyMeasurableAtFilter _ _) hg_ext.continuousAt
  let h : ℝ → ℝ := fun τ ↦ y τ * Real.exp (-G τ)
  have hh_deriv : ∀ τ ≥ 0, HasDerivAt h 0 τ := fun τ hτ ↦ by
    have hGe : HasDerivAt (fun t ↦ Real.exp (-G t)) (Real.exp (-G τ) * (-g τ)) τ := by
      simpa [g_ext, max_eq_left hτ] using (hG τ).fun_neg.exp
    exact ((hy τ hτ).mul hGe).congr_deriv (by ring)
  have hh_mono := monotoneOn_Ici_of_hasDerivAt_nonneg hh_deriv (fun _ _ ↦ le_rfl)
  have hh_anti := antitoneOn_Ici_of_hasDerivAt_nonpos hh_deriv (fun _ _ ↦ le_rfl)
  intro τ hτ
  have hconst : h τ = h 0 := le_antisymm (hh_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hτ hτ)
    (hh_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hτ hτ)
  exact pos_of_mul_pos_left (by change 0 < h τ; rw [hconst]; simpa [h, G] using hy0)
    (Real.exp_pos (-G τ)).le

/-! ### Global invariance, boundedness, and competitive exclusion -/

/-- Any nonnegative global solution of the nondimensional multi-predator system with an initially
present predator $j$ satisfying $\lambda_j < 1$ eventually enters and remains in the region
$s(\tau) \le 1$. -/
theorem prey_eventually_le_one {n : ℕ} {a m lam : Fin n → ℝ}
    {s : ℝ → ℝ} {x : Fin n → ℝ → ℝ} (j : Fin n)
    (ha : ∀ k, 0 < a k) (hm : 0 < m j) (hlam : lam j < 1) (hxj0 : 0 < x j 0)
    (hs_nn : ∀ τ ≥ 0, 0 ≤ s τ) (hx_nn : ∀ k, ∀ τ ≥ 0, 0 ≤ x k τ)
    (hs : ∀ τ ≥ 0, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ)
    (hxj : ∀ τ ≥ 0, HasDerivAt (x j) (m j * ((s τ - lam j) / (s τ + a j)) * x j τ) τ) :
    ∃ τ₀ ≥ 0, ∀ τ ≥ τ₀, s τ ≤ 1 := by
  have hexists : ∃ τ₀ ≥ 0, s τ₀ ≤ 1 := by
    by_contra hall; push Not at hall
    have hs_anti := antitoneOn_Ici_of_hasDerivAt_nonpos hs fun t ht ↦ by
      have hsum_nn : 0 ≤ ∑ k, x k t / (s t + a k) := Finset.sum_nonneg fun k _ ↦
        div_nonneg (hx_nn k t ht.le) (by linarith [hs_nn t ht.le, ha k])
      nlinarith [hall t ht.le]
    have hxj_mono := monotoneOn_Ici_of_hasDerivAt_nonneg hxj fun t ht ↦
      mul_nonneg (mul_nonneg hm.le (div_nonneg (by linarith [hall t ht.le])
        (by linarith [hall t ht.le, ha j]))) (hx_nn j t ht.le)
    let ε : ℝ := x j 0 / (s 0 + a j)
    have hs0_gt : 1 < s 0 := hall 0 le_rfl
    have hε : 0 < ε := div_pos hxj0 (by linarith [ha j])
    let g : ℝ → ℝ := fun t ↦ s t + ε * t
    have hg_anti : AntitoneOn g (Set.Ici 0) := antitoneOn_Ici_of_hasDerivAt_nonpos
      (fun t ht ↦ (hs t ht).add (by simpa using (hasDerivAt_id t).const_mul ε)) fun t ht ↦ by
      have hst_gt : 1 < s t := hall t ht.le
      have hst_le : s t ≤ s 0 := hs_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht.le
      have hxjt_ge : x j 0 ≤ x j t := hxj_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht.le
      have hsum_ge := Finset.single_le_sum (f := fun k ↦ x k t / (s t + a k))
        (fun k _ ↦ div_nonneg (hx_nn k t ht.le) (by linarith [hs_nn t ht.le, ha k]))
        (Finset.mem_univ j)
      have hfrac_ge : ε ≤ x j t / (s t + a j) :=
        (div_le_div_of_nonneg_left hxj0.le (by linarith [ha j]) (by linarith)).trans
          (div_le_div_of_nonneg_right hxjt_ge (by linarith [ha j]))
      nlinarith
    have hT_nn : 0 ≤ s 0 / ε := div_nonneg (by linarith) hε.le
    have hle := hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hT_nn hT_nn
    have hval : g (s 0 / ε) = s (s 0 / ε) + s 0 := by dsimp only [g]; rw [mul_div_cancel₀ _ hε.ne']
    linarith [show g 0 = s 0 by simp [g], hall (s 0 / ε) hT_nn]
  rcases hexists with ⟨τ₀, hτ₀, hsτ₀⟩
  refine ⟨τ₀, hτ₀, le_of_hasDerivAt_nonpos_above
    (fun τ hτ ↦ hs τ (hτ₀.trans hτ)) hsτ₀ fun τ hτ hgt ↦ ?_⟩
  have hτ0 : 0 ≤ τ := hτ₀.trans hτ.le
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
    div_nonneg (hx_nn k τ hτ0) (by linarith [hs_nn τ hτ0, ha k] : 0 ≤ s τ + a k)]

/-- Once the prey biomass stays in $[0, 1]$ on $[\tau_0, \infty)$, the total weighted biomass
$E(\tau) = s(\tau) + \sum_k x_k(\tau) / m_k$ is uniformly bounded above by
$\max(E(\tau_0), (1 + \mu)^2 / (4 \mu))$ where
$\mu = \min_k \frac{m_k \lambda_k}{1 + a_k} > 0$, yielding a uniform upper bound on $x_j$. -/
theorem biomass_bounded_of_prey_le_one {n : ℕ} {a m lam : Fin n → ℝ}
    {s : ℝ → ℝ} {x : Fin n → ℝ → ℝ} {τ₀ : ℝ} (j : Fin n)
    (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) (hlam : ∀ k, 0 < lam k)
    (hs_nn : ∀ τ ≥ τ₀, 0 ≤ s τ) (hs_le : ∀ τ ≥ τ₀, s τ ≤ 1)
    (hx_nn : ∀ k, ∀ τ ≥ τ₀, 0 ≤ x k τ)
    (hs : ∀ τ ≥ τ₀, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ)
    (hx : ∀ k, ∀ τ ≥ τ₀, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ) :
    let μ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun k ↦ m k * lam k / (1 + a k))
    0 < μ ∧
    (∀ τ ≥ τ₀, s τ + ∑ k, x k τ / m k ≤
      max (s τ₀ + ∑ k, x k τ₀ / m k) ((1 + μ) ^ 2 / (4 * μ))) ∧
    ∃ M > 0, ∀ τ ≥ τ₀, x j τ ≤ M := by
  intro μ
  have hμ_pos : 0 < μ :=
    (Finset.lt_inf'_iff (H := ⟨j, Finset.mem_univ j⟩)).mpr fun k _ ↦
      div_pos (mul_pos (hm k) (hlam k)) (by linarith [ha k])
  let E : ℝ → ℝ := fun τ ↦ s τ + ∑ k, x k τ / m k
  let E' : ℝ → ℝ := fun τ ↦ (1 - s τ) * s τ - ∑ k, (lam k / (s τ + a k)) * x k τ
  have hE_deriv : ∀ τ ≥ τ₀, HasDerivAt E (E' τ) τ := fun τ hτ ↦ by
    refine ((hs τ hτ).add (HasDerivAt.fun_sum fun k _ ↦ (hx k τ hτ).div_const (m k))).congr_deriv ?_
    have hcancel : ∑ k, (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) / m k =
        (∑ k, x k τ / (s τ + a k)) * s τ - ∑ k, (lam k / (s τ + a k)) * x k τ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp [(hm k).ne', (by linarith [hs_nn τ hτ, ha k] : s τ + a k ≠ 0)]
    dsimp only [E']; rw [hcancel]; ring
  set B : ℝ := max (E τ₀) ((1 + μ) ^ 2 / (4 * μ))
  have hE_le : ∀ τ ≥ τ₀, E τ ≤ B := by
    refine le_of_hasDerivAt_nonpos_above hE_deriv (le_max_left _ _) fun τ hτ hgt ↦ ?_
    have hτ_le : τ₀ ≤ τ := hτ.le
    have hsum_bound : μ * ∑ k, x k τ / m k ≤ ∑ k, (lam k / (s τ + a k)) * x k τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hrate : μ / m k ≤ lam k / (s τ + a k) :=
        calc
          μ / m k ≤ (m k * lam k / (1 + a k)) / m k :=
            div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (hm k).le
          _ = lam k / (1 + a k) := by
            field_simp [(hm k).ne', (by linarith [ha k] : (1 + a k) ≠ 0)]
          _ ≤ lam k / (s τ + a k) := div_le_div_of_nonneg_left (hlam k).le
            (by linarith [hs_nn τ hτ_le, ha k]) (by linarith [hs_le τ hτ_le])
      linarith [mul_le_mul_of_nonneg_right hrate (hx_nn k τ hτ_le),
        show μ / m k * x k τ = μ * (x k τ / m k) by ring]
    have hdiff : E' τ + μ * E τ ≤ (1 + μ) ^ 2 / 4 := by
      dsimp only [E, E']; nlinarith [sq_nonneg (s τ - (1 + μ) / 2)]
    have hμE : (1 + μ) ^ 2 / 4 ≤ μ * E τ := by
      have h2 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hgt.le) hμ_pos.le
      have h3 : μ * ((1 + μ) ^ 2 / (4 * μ)) = (1 + μ) ^ 2 / 4 := by field_simp [hμ_pos.ne']
      linarith
    linarith
  refine ⟨hμ_pos, hE_le, m j * B,
    mul_pos (hm j) (lt_of_lt_of_le (by positivity) (le_max_right _ _)), fun τ hτ ↦ ?_⟩
  have hxj_div : x j τ / m j ≤ E τ := by
    have hterm := Finset.single_le_sum (f := fun k ↦ x k τ / m k)
      (fun k _ ↦ div_nonneg (hx_nn k τ hτ) (hm k).le) (Finset.mem_univ j)
    dsimp only [E]; linarith [hs_nn τ hτ]
  calc
    x j τ = m j * (x j τ / m j) := by field_simp [(hm j).ne']
    _ ≤ m j * B := mul_le_mul_of_nonneg_left (hxj_div.trans (hE_le τ hτ)) (hm j).le

/-- Exponential decay of an excluded predator in the nondimensional $n$-predator Holling type II
Lotka-Volterra system: under the exclusion criterion with $0 < \lambda_j < \lambda_i < 1$,
positive parameters, nonnegative global solution on $[0, \infty)$, and $x_j(0) > 0$, there exist
constants $C > 0$ and $\gamma > 0$ such that $x_i(\tau) \le C e^{-\gamma \tau}$ for all
$\tau \ge 0$. -/
theorem predator_extinction_exp_decay {n : ℕ} {a m lam : Fin n → ℝ}
    {s : ℝ → ℝ} {x : Fin n → ℝ → ℝ} {i j : Fin n}
    (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) (hlam : ∀ k, 0 < lam k)
    (hlam_lt : lam j < lam i) (hlam_one : lam i < 1)
    (hexcl : a i / (exclusionRatio (lam i) (lam j) +
      a i * (exclusionRatio (lam i) (lam j) - 1)) < a j)
    (hxj0 : 0 < x j 0)
    (hs_nn : ∀ τ ≥ 0, 0 ≤ s τ) (hx_nn : ∀ k, ∀ τ ≥ 0, 0 ≤ x k τ)
    (hs : ∀ τ ≥ 0, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ)
    (hx : ∀ k, ∀ τ ≥ 0, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ) :
    ∃ C > 0, ∃ γ > 0, ∀ τ ≥ 0, x i τ ≤ C * Real.exp (-γ * τ) := by
  rcases exists_linear_dominance_of_exclusion (hlam j) hlam_lt hlam_one (ha i) (ha j) hexcl with
    ⟨c, hc_pos, δ, hδ_pos, hdom⟩
  rcases prey_eventually_le_one j ha (hm j) (hlam_lt.trans hlam_one) hxj0 hs_nn hx_nn hs (hx j) with
    ⟨τ₀, hτ₀, hs_le⟩
  rcases biomass_bounded_of_prey_le_one j ha hm hlam
    (fun τ hτ ↦ hs_nn τ (hτ₀.trans hτ)) hs_le (fun k τ hτ ↦ hx_nn k τ (hτ₀.trans hτ))
    (fun τ hτ ↦ hs τ (hτ₀.trans hτ)) (fun k τ hτ ↦ hx k τ (hτ₀.trans hτ)) with
    ⟨_, _, M, _, hxj_le⟩
  have hs_cont : ContinuousOn s (Set.Ici 0) :=
    fun τ hτ ↦ (hs τ hτ).continuousAt.continuousWithinAt
  have hxj_pos : ∀ τ ≥ 0, 0 < x j τ := pos_of_hasDerivAt_mul
    (continuousOn_const.mul ((hs_cont.sub continuousOn_const).div (hs_cont.add continuousOn_const)
      fun τ hτ ↦ by change s τ + a j ≠ 0; linarith [hs_nn τ hτ, ha j])) (hx j) hxj0
  let α : ℝ := c * m i / m j; let γ : ℝ := m i * δ
  have hα_pos : 0 < α := div_pos (mul_pos hc_pos (hm i)) (hm j)
  have hγ_pos : 0 < γ := mul_pos (hm i) hδ_pos
  let u : ℝ → ℝ := fun τ ↦ x i τ * (x j τ) ^ (-α) * Real.exp (γ * τ)
  have hu_nn : ∀ τ ≥ 0, 0 ≤ u τ := fun τ hτ ↦
    mul_nonneg (mul_nonneg (hx_nn i τ hτ) (Real.rpow_nonneg (hxj_pos τ hτ).le _))
      (Real.exp_pos _).le
  have hu_deriv : ∀ τ ≥ τ₀, HasDerivAt u (m i * ((s τ - lam i) / (s τ + a i) -
      c * ((s τ - lam j) / (s τ + a j)) + δ) * u τ) τ := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := hτ₀.trans hτ; have hxjp : 0 < x j τ := hxj_pos τ hτ0
    have hrpow : HasDerivAt (fun t ↦ (x j t) ^ (-α))
        ((-α) * (x j τ) ^ (-α - 1) * (m j * ((s τ - lam j) / (s τ + a j)) * x j τ)) τ :=
      (Real.hasDerivAt_rpow_const (Or.inl hxjp.ne')).comp τ (hx j τ hτ0)
    have hexp : HasDerivAt (fun t ↦ Real.exp (γ * t)) (Real.exp (γ * τ) * γ) τ :=
      (by simpa using (hasDerivAt_id τ).const_mul γ : HasDerivAt (fun t : ℝ ↦ γ * t) γ τ).exp
    refine (((hx i τ hτ0).mul hrpow).mul hexp).congr_deriv ?_
    have hpow_mul : (x j τ) ^ (-α - 1) * x j τ = (x j τ) ^ (-α) := by
      rw [← Real.rpow_add_one hxjp.ne']; ring_nf
    have hαmj : α * m j = c * m i := div_mul_cancel₀ (c * m i) (hm j).ne'
    dsimp only [u, γ, Pi.mul_apply]
    linear_combination
      (-(α * m j) * ((s τ - lam j) / (s τ + a j)) * x i τ * Real.exp (m i * δ * τ)) * hpow_mul +
      (-((s τ - lam j) / (s τ + a j)) * x i τ * (x j τ) ^ (-α) * Real.exp (m i * δ * τ)) * hαmj
  have hu_anti : AntitoneOn u (Set.Ici τ₀) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hu_deriv fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := hτ₀.trans hτ.le
      have hdom_τ : (s τ - lam i) / (s τ + a i) - c * ((s τ - lam j) / (s τ + a j)) + δ ≤ 0 := by
        linarith [hdom (s τ) ⟨hs_nn τ hτ0, hs_le τ hτ.le⟩]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hm i).le hdom_τ)
        (hu_nn τ hτ0)
  have hex_cancel : ∀ τ, Real.exp (γ * τ) * Real.exp (-γ * τ) = 1 := fun τ ↦ by
    rw [← Real.exp_add, show γ * τ + -γ * τ = 0 by ring, Real.exp_zero]
  have htail : ∀ τ ≥ τ₀, x i τ ≤ (u τ₀ * M ^ α) * Real.exp (-γ * τ) := fun τ hτ ↦ by
    have hxjp : 0 < x j τ := hxj_pos τ (hτ₀.trans hτ)
    have hmul := mul_le_mul_of_nonneg_right (hu_anti (le_rfl : τ₀ ∈ Set.Ici τ₀) hτ hτ)
      (mul_pos (Real.rpow_pos_of_pos hxjp α) (Real.exp_pos (-γ * τ))).le
    have hrp : (x j τ) ^ (-α) * (x j τ) ^ α = 1 := by
      rw [← Real.rpow_add hxjp, neg_add_cancel, Real.rpow_zero]
    have hlhs : u τ * ((x j τ) ^ α * Real.exp (-γ * τ)) = x i τ := by
      dsimp only [u]; linear_combination
        x i τ * Real.exp (γ * τ) * Real.exp (-γ * τ) * hrp + x i τ * hex_cancel τ
    rw [hlhs] at hmul
    have hpow := Real.rpow_le_rpow hxjp.le (hxj_le τ hτ) hα_pos.le
    exact (by linarith : x i τ ≤ (u τ₀ * (x j τ) ^ α) * Real.exp (-γ * τ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hu_nn τ₀ hτ₀))
        (Real.exp_pos _).le)
  rcases isCompact_Icc.exists_bound_of_continuousOn (ContinuousOn.mul
      (fun τ hτ ↦ (hx i τ hτ.1).continuousAt.continuousWithinAt)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn (fun τ ↦ x i τ * Real.exp (γ * τ)) (Set.Icc 0 τ₀)) with ⟨K₁, hK₁⟩
  let C : ℝ := max (max K₁ (u τ₀ * M ^ α)) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), γ, hγ_pos, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ τ₀ with hle | hgt
  · have hleC : x i τ * Real.exp (γ * τ) ≤ C :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK₁ τ ⟨hτ, hle⟩)).trans
        ((le_max_left K₁ _).trans (le_max_left _ 1))
    linarith [mul_le_mul_of_nonneg_right hleC (Real.exp_pos (-γ * τ)).le,
      show x i τ * Real.exp (γ * τ) * Real.exp (-γ * τ) = x i τ by
        rw [mul_assoc, hex_cancel τ, mul_one]]
  · exact (htail τ hgt.le).trans
      (mul_le_mul_of_nonneg_right ((le_max_right K₁ _).trans (le_max_left _ 1)) (Real.exp_pos _).le)

/-- Competitive exclusion in the nondimensional $n$-predator Holling type II Lotka-Volterra
system: under $0 < \lambda_j < \lambda_i < 1$ and $a_j > \frac{a_i}{L + a_i (L - 1)}$ with
$L = \frac{\lambda_i (1 - \lambda_j)}{\lambda_j (1 - \lambda_i)}$, any nonnegative global
solution with $x_j(0) > 0$ satisfies $x_i(\tau) \to 0$ as $\tau \to \infty$. -/
theorem predator_extinction_of_exclusion {n : ℕ} {a m lam : Fin n → ℝ}
    {s : ℝ → ℝ} {x : Fin n → ℝ → ℝ} {i j : Fin n}
    (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) (hlam : ∀ k, 0 < lam k)
    (hlam_lt : lam j < lam i) (hlam_one : lam i < 1)
    (hexcl : a i / (exclusionRatio (lam i) (lam j) +
      a i * (exclusionRatio (lam i) (lam j) - 1)) < a j) (hxj0 : 0 < x j 0)
    (hs_nn : ∀ τ ≥ 0, 0 ≤ s τ) (hx_nn : ∀ k, ∀ τ ≥ 0, 0 ≤ x k τ)
    (hs : ∀ τ ≥ 0, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ)
    (hx : ∀ k, ∀ τ ≥ 0, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ) :
    Filter.Tendsto (x i) Filter.atTop (nhds 0) := by
  rcases predator_extinction_exp_decay ha hm hlam hlam_lt hlam_one hexcl hxj0 hs_nn hx_nn hs hx
    with ⟨C, _, γ, hγ_pos, hdecay⟩
  have hneg := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos) tendsto_id
  exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun τ hτ ↦ hx_nn i τ hτ⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun τ hτ ↦ hdecay τ hτ⟩)
    (by simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C)

/-! ### Concrete global two-predator witness -/

private def clamp (lo hi t : ℝ) : ℝ := max lo (min hi t)
private lemma clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (t : ℝ) :
    lo ≤ clamp lo hi t ∧ clamp lo hi t ≤ hi := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
private lemma clamp_eq_self {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) : clamp lo hi t = t := by
  dsimp only [clamp]; rw [min_eq_right hhi, max_eq_right hlo]
private lemma clamp_eq_left {lo hi t : ℝ} (h : lo ≤ hi) (ht : t ≤ lo) : clamp lo hi t = lo := by
  dsimp only [clamp]; rw [min_eq_right (ht.trans h), max_eq_left ht]
private lemma clamp_eq_right {lo hi t : ℝ} (h : lo ≤ hi) (ht : hi ≤ t) : clamp lo hi t = hi := by
  dsimp only [clamp]; rw [min_eq_left ht, max_eq_right h]

private lemma abs_clamp_sub_le (lo hi t₁ t₂ : ℝ) :
    |clamp lo hi t₁ - clamp lo hi t₂| ≤ |t₁ - t₂| := by
  have hmin : |min hi t₁ - min hi t₂| ≤ |t₁ - t₂| := by
    rw [abs_le]; rcases le_total hi t₁ with h1 | h1 <;> rcases le_total hi t₂ with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
  have hmax : |max lo (min hi t₁) - max lo (min hi t₂)| ≤ |min hi t₁ - min hi t₂| := by
    rw [abs_le]; rcases le_total lo (min hi t₁) with h1 | h1 <;>
      rcases le_total lo (min hi t₂) with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;>
      constructor <;> linarith [le_abs_self (min hi t₁ - min hi t₂),
        neg_le_abs (min hi t₁ - min hi t₂)]
  exact hmax.trans hmin

private noncomputable def twoPredatorClampedVF (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let sc := clamp 0 1 p.1; let yc := clamp 0 3 p.2.1; let zc := clamp 0 3 p.2.2
  ((1 - sc - yc / (sc + 1) - zc / (sc + 1)) * sc,
    ((sc - 1 / 2) / (sc + 1)) * yc, ((sc - 1 / 4) / (sc + 1)) * zc)

private lemma abs_holling_mul_sub_le {lam s₁ s₂ w₁ w₂ d : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2) (hs₁ : 0 ≤ s₁ ∧ s₁ ≤ 1) (hs₂ : 0 ≤ s₂ ∧ s₂ ≤ 1)
    (hw₂ : 0 ≤ w₂ ∧ w₂ ≤ 3) (hds : |s₁ - s₂| ≤ d) (hdw : |w₁ - w₂| ≤ d) :
    |((s₁ - lam) / (s₁ + 1)) * w₁ - ((s₂ - lam) / (s₂ + 1)) * w₂| ≤ 9 * d := by
  have hden : 1 ≤ (s₁ + 1) * (s₂ + 1) := by nlinarith
  have hd_nn : 0 ≤ d := (abs_nonneg _).trans hds
  have hid : ((s₁ - lam) / (s₁ + 1)) * w₁ - ((s₂ - lam) / (s₂ + 1)) * w₂ =
      ((s₁ - lam) / (s₁ + 1)) * (w₁ - w₂) +
        (1 + lam) * ((s₁ - s₂) / ((s₁ + 1) * (s₂ + 1))) * w₂ := by
    field_simp [(by linarith : s₁ + 1 ≠ 0), (by linarith : s₂ + 1 ≠ 0)]; ring
  rw [hid]
  have hA : |((s₁ - lam) / (s₁ + 1)) * (w₁ - w₂)| ≤ d := by
    rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < s₁ + 1)]
    have h1 : |s₁ - lam| / (s₁ + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith [abs_nonneg (w₁ - w₂)]
  have hB : |(1 + lam) * ((s₁ - s₂) / ((s₁ + 1) * (s₂ + 1))) * w₂| ≤ (9 / 2) * d := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + lam), abs_div,
      abs_of_pos (by linarith : 0 < (s₁ + 1) * (s₂ + 1)), abs_of_nonneg hw₂.1]
    have h1 : |s₁ - s₂| / ((s₁ + 1) * (s₂ + 1)) ≤ d := (div_le_self (abs_nonneg _) hden).trans hds
    have h0 : 0 ≤ |s₁ - s₂| / ((s₁ + 1) * (s₂ + 1)) := by positivity
    have h2 : (1 + lam) * (|s₁ - s₂| / ((s₁ + 1) * (s₂ + 1))) ≤ (3 / 2) * d := by nlinarith
    nlinarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma lipschitzWith_twoPredatorClampedVF : LipschitzWith 9 twoPredatorClampedVF := by
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  rw [show ((9 : ℝ≥0) : ℝ) = 9 by norm_num]; set d := dist p₁ p₂
  have hd1 : |p₁.1 - p₂.1| ≤ d := by rw [← Real.dist_eq]; exact le_max_left _ _
  have hd23 : dist p₁.2 p₂.2 ≤ d := le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
  have hd2 : |p₁.2.1 - p₂.2.1| ≤ d :=
    (by rw [← Real.dist_eq]; exact le_max_left _ _ : |p₁.2.1 - p₂.2.1| ≤ dist p₁.2 p₂.2).trans hd23
  have hd3 : |p₁.2.2 - p₂.2.2| ≤ d :=
    (by rw [← Real.dist_eq]; exact le_max_right _ _ : |p₁.2.2 - p₂.2.2| ≤ dist p₁.2 p₂.2).trans hd23
  set sc₁ := clamp 0 1 p₁.1; set sc₂ := clamp 0 1 p₂.1
  set yc₁ := clamp 0 3 p₁.2.1; set yc₂ := clamp 0 3 p₂.2.1
  set zc₁ := clamp 0 3 p₁.2.2; set zc₂ := clamp 0 3 p₂.2.2
  have hsc₁ := clamp_mem (by norm_num : (0 : ℝ) ≤ 1) p₁.1
  have hsc₂ := clamp_mem (by norm_num : (0 : ℝ) ≤ 1) p₂.1
  have hyc₂ := clamp_mem (by norm_num : (0 : ℝ) ≤ 3) p₂.2.1
  have hzc₂ := clamp_mem (by norm_num : (0 : ℝ) ≤ 3) p₂.2.2
  have hds := (abs_clamp_sub_le 0 1 p₁.1 p₂.1).trans hd1
  have hdy := (abs_clamp_sub_le 0 3 p₁.2.1 p₂.2.1).trans hd2
  have hdz := (abs_clamp_sub_le 0 3 p₁.2.2 p₂.2.2).trans hd3
  have hcomp1 : |(1 - sc₁ - yc₁ / (sc₁ + 1) - zc₁ / (sc₁ + 1)) * sc₁ -
      (1 - sc₂ - yc₂ / (sc₂ + 1) - zc₂ / (sc₂ + 1)) * sc₂| ≤ 9 * d := by
    have hfrac : |sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1)| ≤ d := by
      have hid : sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1) = (sc₁ - sc₂) / ((sc₁ + 1) * (sc₂ + 1)) := by
        field_simp [(by linarith : sc₁ + 1 ≠ 0), (by linarith : sc₂ + 1 ≠ 0)]; ring
      rw [hid, abs_div, abs_of_pos (by nlinarith : 0 < (sc₁ + 1) * (sc₂ + 1))]
      exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hds
    have hid : (1 - sc₁ - yc₁ / (sc₁ + 1) - zc₁ / (sc₁ + 1)) * sc₁ -
        (1 - sc₂ - yc₂ / (sc₂ + 1) - zc₂ / (sc₂ + 1)) * sc₂ =
        (sc₁ - sc₂) * (1 - sc₁ - sc₂) - (((yc₁ - yc₂) + (zc₁ - zc₂)) * (sc₁ / (sc₁ + 1)) +
          (yc₂ + zc₂) * (sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1))) := by
      field_simp [(by linarith : sc₁ + 1 ≠ 0), (by linarith : sc₂ + 1 ≠ 0)]; ring
    rw [hid]
    have hA : |(sc₁ - sc₂) * (1 - sc₁ - sc₂)| ≤ d := by
      rw [abs_mul]; have h1 : |1 - sc₁ - sc₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (sc₁ - sc₂)]
    have hB : |((yc₁ - yc₂) + (zc₁ - zc₂)) * (sc₁ / (sc₁ + 1))| ≤ 2 * d := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hsc₁.1 (by linarith))]
      have h1 : sc₁ / (sc₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : |(yc₁ - yc₂) + (zc₁ - zc₂)| ≤ 2 * d := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg ((yc₁ - yc₂) + (zc₁ - zc₂))]
    have hC : |(yc₂ + zc₂) * (sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1))| ≤ 6 * d := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1))]
    have hadd := abs_add_le (((yc₁ - yc₂) + (zc₁ - zc₂)) * (sc₁ / (sc₁ + 1)))
      ((yc₂ + zc₂) * (sc₁ / (sc₁ + 1) - sc₂ / (sc₂ + 1)))
    exact (abs_sub _ _).trans (by linarith)
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨by simpa [twoPredatorClampedVF, Real.dist_eq] using hcomp1, ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨by simpa [twoPredatorClampedVF, Real.dist_eq] using
      abs_holling_mul_sub_le (by norm_num) (by norm_num) hsc₁ hsc₂ hyc₂ hds hdy,
    by simpa [twoPredatorClampedVF, Real.dist_eq] using
      abs_holling_mul_sub_le (by norm_num) (by norm_num) hsc₁ hsc₂ hzc₂ hds hdz⟩

/-- Concrete intended-domain witness for `predator_extinction_of_exclusion`: for two predators with
$a = (1, 1)$, $m = (1, 1)$, and $\lambda = (1/2, 1/4)$ starting at
$(s(0), x_0(0), x_1(0)) = (1/2, 1/4, 1/4)$, there exists a nonnegative global solution on
$[0, \infty)$ of the unmodified nondimensional two-predator system along which $x_0(\tau) \to 0$
as $\tau \to \infty$. -/
theorem exists_two_predator_extinction_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let m : Fin 2 → ℝ := ![1, 1]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    ∃ (s : ℝ → ℝ) (x : Fin 2 → ℝ → ℝ),
      s 0 = 1 / 2 ∧ x 0 0 = 1 / 4 ∧ x 1 0 = 1 / 4 ∧
      (∀ τ ≥ 0, 0 ≤ s τ) ∧ (∀ k, ∀ τ ≥ 0, 0 ≤ x k τ) ∧
      (∀ τ ≥ 0, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ) ∧
      (∀ k, ∀ τ ≥ 0, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ) ∧
      Filter.Tendsto (x 0) Filter.atTop (nhds 0) := by
  intro a m lam
  let γ := ODE.globalSolution twoPredatorClampedVF lipschitzWith_twoPredatorClampedVF
    (1 / 2, 1 / 4, 1 / 4)
  have hγ0 : γ 0 = (1 / 2, 1 / 4, 1 / 4) := ODE.globalSolution_zero _ _ _
  have hγ_d := ODE.hasDerivAt_globalSolution twoPredatorClampedVF
    lipschitzWith_twoPredatorClampedVF (1 / 2, 1 / 4, 1 / 4)
  let s : ℝ → ℝ := fun τ ↦ (γ τ).1; let y : ℝ → ℝ := fun τ ↦ (γ τ).2.1
  let z : ℝ → ℝ := fun τ ↦ (γ τ).2.2
  have hs0 : s 0 = 1 / 2 := by simp [s, hγ0]
  have hy0 : y 0 = 1 / 4 := (by simp [y, hγ0]); have hz0 : z 0 = 1 / 4 := by simp [z, hγ0]
  have hs_d : ∀ τ, HasDerivAt s (twoPredatorClampedVF (γ τ)).1 τ := fun τ ↦ (hγ_d τ).fst
  have hy_d : ∀ τ, HasDerivAt y (twoPredatorClampedVF (γ τ)).2.1 τ := fun τ ↦ (hγ_d τ).snd.fst
  have hz_d : ∀ τ, HasDerivAt z (twoPredatorClampedVF (γ τ)).2.2 τ := fun τ ↦ (hγ_d τ).snd.snd
  have hs_le1 : ∀ τ ≥ 0, s τ ≤ 1 :=
    le_of_hasDerivAt_nonpos_above (fun τ _ ↦ hs_d τ) (by linarith) fun τ _ hgt ↦ by
      change (1 - clamp 0 1 (s τ) - clamp 0 3 (y τ) / (clamp 0 1 (s τ) + 1) -
        clamp 0 3 (z τ) / (clamp 0 1 (s τ) + 1)) * clamp 0 1 (s τ) ≤ 0
      rw [clamp_eq_right (by norm_num) hgt.le]
      linarith [(clamp_mem (by norm_num : (0 : ℝ) ≤ 3) (y τ)).1,
        (clamp_mem (by norm_num : (0 : ℝ) ≤ 3) (z τ)).1]
  have hs_nn : ∀ τ ≥ 0, 0 ≤ s τ := nonneg_of_hasDerivAt_nonneg_below (fun τ _ ↦ hs_d τ)
    (by linarith) fun τ _ hlt ↦ by
      change 0 ≤ (1 - clamp 0 1 (s τ) - clamp 0 3 (y τ) / (clamp 0 1 (s τ) + 1) -
        clamp 0 3 (z τ) / (clamp 0 1 (s τ) + 1)) * clamp 0 1 (s τ)
      rw [clamp_eq_left (by norm_num) hlt.le]; norm_num
  have hy_nn : ∀ τ ≥ 0, 0 ≤ y τ := nonneg_of_hasDerivAt_nonneg_below (fun τ _ ↦ hy_d τ)
    (by linarith) fun τ _ hlt ↦ by
      change 0 ≤ ((clamp 0 1 (s τ) - 1 / 2) / (clamp 0 1 (s τ) + 1)) * clamp 0 3 (y τ)
      rw [clamp_eq_left (by norm_num) hlt.le]; norm_num
  have hz_nn : ∀ τ ≥ 0, 0 ≤ z τ := nonneg_of_hasDerivAt_nonneg_below (fun τ _ ↦ hz_d τ)
    (by linarith) fun τ _ hlt ↦ by
      change 0 ≤ ((clamp 0 1 (s τ) - 1 / 4) / (clamp 0 1 (s τ) + 1)) * clamp 0 3 (z τ)
      rw [clamp_eq_left (by norm_num) hlt.le]; norm_num
  have hE_le3 : ∀ τ ≥ 0, s τ + y τ + z τ ≤ 3 :=
    le_of_hasDerivAt_nonpos_above (fun τ _ ↦ ((hs_d τ).add (hy_d τ)).add (hz_d τ)) (by linarith)
      fun τ hτ hgt ↦ by
        have hsc := clamp_eq_self (hs_nn τ hτ.le) (hs_le1 τ hτ.le)
        set yc := clamp 0 3 (y τ); set zc := clamp 0 3 (z τ)
        have hyc_nn := (clamp_mem (by norm_num : (0 : ℝ) ≤ 3) (y τ)).1
        have hzc_nn := (clamp_mem (by norm_num : (0 : ℝ) ≤ 3) (z τ)).1
        have hsum_ge2 : 2 ≤ yc + zc := by
          have : min 3 (y τ) ≤ yc := le_max_right 0 (min 3 (y τ))
          have : min 3 (z τ) ≤ zc := le_max_right 0 (min 3 (z τ))
          rcases le_total 3 (y τ) with hy3 | hy3 <;> rcases le_total 3 (z τ) with hz3 | hz3 <;>
            simp only [min_eq_left, min_eq_right, hy3, hz3] at * <;> linarith [hs_le1 τ hτ.le]
        have hid : (twoPredatorClampedVF (γ τ)).1 + (twoPredatorClampedVF (γ τ)).2.1 +
            (twoPredatorClampedVF (γ τ)).2.2 =
            (1 - s τ) * s τ - ((1 / 2) / (s τ + 1)) * yc - ((1 / 4) / (s τ + 1)) * zc := by
          change (1 - clamp 0 1 (s τ) - yc / (clamp 0 1 (s τ) + 1) - zc / (clamp 0 1 (s τ) + 1)) *
              clamp 0 1 (s τ) + ((clamp 0 1 (s τ) - 1 / 2) / (clamp 0 1 (s τ) + 1)) * yc +
            ((clamp 0 1 (s τ) - 1 / 4) / (clamp 0 1 (s τ) + 1)) * zc = _
          rw [hsc]; field_simp [(by linarith [hs_nn τ hτ.le] : s τ + 1 ≠ 0)]; ring
        rw [hid]
        have hden_pos : 0 < s τ + 1 := by linarith [hs_nn τ hτ.le]
        nlinarith [sq_nonneg (s τ - 1 / 2),
          (le_div_iff₀ hden_pos).mpr (by linarith [hs_le1 τ hτ.le] : (1 / 8) * (s τ + 1) ≤ 1 / 2),
          (le_div_iff₀ hden_pos).mpr (by linarith [hs_le1 τ hτ.le] : (1 / 8) * (s τ + 1) ≤ 1 / 4)]
  have hbox : ∀ τ ≥ 0,
      clamp 0 1 (s τ) = s τ ∧ clamp 0 3 (y τ) = y τ ∧ clamp 0 3 (z τ) = z τ := fun τ hτ ↦
    ⟨clamp_eq_self (hs_nn τ hτ) (hs_le1 τ hτ),
      clamp_eq_self (hy_nn τ hτ) (by linarith [hE_le3 τ hτ, hs_nn τ hτ, hz_nn τ hτ]),
      clamp_eq_self (hz_nn τ hτ) (by linarith [hE_le3 τ hτ, hs_nn τ hτ, hy_nn τ hτ])⟩
  let x : Fin 2 → ℝ → ℝ := ![y, z]
  have hx_nn : ∀ k, ∀ τ ≥ 0, 0 ≤ x k τ := fun k τ hτ ↦ by
    fin_cases k; exacts [hy_nn τ hτ, hz_nn τ hτ]
  have hs_ode : ∀ τ ≥ 0, HasDerivAt s ((1 - s τ - ∑ k, x k τ / (s τ + a k)) * s τ) τ := by
    intro τ hτ; rcases hbox τ hτ with ⟨hsc, hyc, hzc⟩; refine (hs_d τ).congr_deriv ?_
    change (1 - clamp 0 1 (s τ) - clamp 0 3 (y τ) / (clamp 0 1 (s τ) + 1) -
      clamp 0 3 (z τ) / (clamp 0 1 (s τ) + 1)) * clamp 0 1 (s τ) = _
    rw [hsc, hyc, hzc, Fin.sum_univ_two]
    simp only [x, a, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hx_ode : ∀ k, ∀ τ ≥ 0, HasDerivAt (x k) (m k * ((s τ - lam k) / (s τ + a k)) * x k τ) τ := by
    intro k τ hτ; rcases hbox τ hτ with ⟨hsc, hyc, hzc⟩; fin_cases k
    · refine (hy_d τ).congr_deriv ?_
      change ((clamp 0 1 (s τ) - 1 / 2) / (clamp 0 1 (s τ) + 1)) * clamp 0 3 (y τ) = _
      rw [hsc, hyc]; simp [x, a, m, lam]
    · refine (hz_d τ).congr_deriv ?_
      change ((clamp 0 1 (s τ) - 1 / 4) / (clamp 0 1 (s τ) + 1)) * clamp 0 3 (z τ) = _
      rw [hsc, hzc]; simp [x, a, m, lam]
  refine ⟨s, x, hs0, hy0, hz0, hs_nn, hx_nn, hs_ode, hx_ode,
    predator_extinction_of_exclusion (i := 0) (j := 1)
      (fun k ↦ by fin_cases k <;> norm_num [a]) (fun k ↦ by fin_cases k <;> norm_num [m])
      (fun k ↦ by fin_cases k <;> norm_num [lam]) (by norm_num [lam]) (by norm_num [lam]) ?_
      (by rw [show x 1 0 = z 0 from rfl, hz0]; norm_num) hs_nn hx_nn hs_ode hx_ode⟩
  simp only [a, lam, exclusionRatio_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Papers.arxiv_2311_03069

end
