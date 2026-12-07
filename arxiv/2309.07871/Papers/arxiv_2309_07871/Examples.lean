module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Kiran Rokade, and Francesca
   Parise, "Gradient Dynamics in Linear Quadratic Network Games with Time-Varying Connectivity
   and Population Fluctuation", arXiv:2309.07871 (v2), https://arxiv.org/abs/2309.07871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2309_07871.DynamicPopulation

/-!
# Normalized Suboptimality Gap and Two-Category Dynamic Pricing Game

This module formalizes Section 5 (`\label{sec:num_exp}`) of Al Taha, Rokade, and Parise
(`arXiv:2309.07871v2`), connecting the general convergence and high-probability $\varepsilon$-Nash
theorems of Sections 2–4 to the normalized suboptimality gap metric (`\label{eq:epsilon_k}`) and
the $N$-seller two-category online dynamic pricing game:

1. **Best-response cost and normalized suboptimality gap (`\label{eq:epsilon_k}`)**:
   `Papers.arxiv_2309_07871.bestResponseCost` defines
   $J_i^\star(\tilde{A}) := \inf_{s_i \in \mathcal{S}_i} J_i(s_i, s_{-i}, \tilde{A})$ and
   `Papers.arxiv_2309_07871.normalizedSuboptimalityGap` defines
   $$\bar{\epsilon}(s, A^k) := \max_{i \in \mathcal{N}}
     \left|\frac{J_i(s_i, s_{-i}, A^k) - J_i^\star(A^k)}{J_i^\star(A^k)}\right|.$$
   We characterize Nash and $\varepsilon$-Nash equilibria via `bestResponseCost` and prove that
   any $\varepsilon$-Nash profile ($\varepsilon \ge 0$) with $|J_i^\star(A^k)| \ge c > 0$ has
   normalized suboptimality gap at most $\varepsilon / c$.
2. **Section 5 two-category online market model**:
   For any population size $N \ge 1$ (`[NeZero N]`) and seller category assignment
   `cat : Fin N → Bool`, we formalize the numerical experiment parameters of Section 5:
   $M = 100$ daily customers, price sensitivity $\eta = 1$, network interaction strength
   $\alpha = 0.8$ ($\alpha_{\mathrm{LQ}} = -80$), within-category co-purchasing probability
   $\bar{a}_{11} = \bar{a}_{22} = 0.8$, cross-category probability
   $\bar{a}_{12} = \bar{a}_{21} = 0.3$, maximum category demands $\bar{d}_1 = 2$ and
   $\bar{d}_2 = 10$, participation probability $\bar{p} = 0.9$ ($\bar{P} = 0.9 \mathbb{I}_N$),
   compact convex price intervals $\mathcal{S}_i = [0, s_{\max}]$, and harmonic step sizes
   $\tau^k = \frac{1}{L(k+1)}$.
3. **Convergence and $\varepsilon_{N,\delta}$-Nash guarantees for the market game**:
   We prove that Assumption 1 (`IsLQUniqueEqAssump`) holds uniformly for all $N \ge 1$ on both
   $\bar{A}$ and $\bar{A}\bar{P}$, and instantiate Propositions 1 and 2 and Corollaries 1 and 2
   on the two-category market game.

## Main declarations

* `bestResponseCost`: player $i$'s best-response cost $J_i^\star(\tilde{A})$.
* `Papers.arxiv_2309_07871.normalizedSuboptimalityGap`: largest normalized suboptimality gap
  $\bar{\epsilon}(s, A^k)$ (`\label{eq:epsilon_k}`).
* `Papers.arxiv_2309_07871.isLQEpsNashEquilibrium_iff_bestResponseCost`,
  `Papers.arxiv_2309_07871.normalizedSuboptimalityGap_le_of_epsNash`: equilibrium and suboptimality
  gap characterizations.
* `Papers.arxiv_2309_07871.twoCategoryQ`, `Papers.arxiv_2309_07871.twoCategoryTheta`,
  `Papers.arxiv_2309_07871.twoCategoryAbar`, `Papers.arxiv_2309_07871.twoCategoryPbar`,
  `Papers.arxiv_2309_07871.twoCategoryPriceSet`, `Papers.arxiv_2309_07871.twoCategoryStepSize`:
  Section 5 two-category market game parameters.
* `Papers.arxiv_2309_07871.twoCategory_isLQUniqueEqAssump`,
  `Papers.arxiv_2309_07871.twoCategory_isLQUniqueEqAssump_mul_diag`: uniform equilibrium uniqueness
  for all $N \ge 1$.
* `Papers.arxiv_2309_07871.twoCategory_tendsto_dynNetGradDyn_ae`,
  `Papers.arxiv_2309_07871.twoCategory_epsNash_dynNet`,
  `Papers.arxiv_2309_07871.twoCategory_tendsto_dynPopGradDyn_ae`,
  `Papers.arxiv_2309_07871.twoCategory_epsNash_dynPop`: Section 5 convergence and suboptimality
  results.

## Source correspondence

Anchored to `ms.tex` (`arXiv:2309.07871v2`):

* `\label{eq:epsilon_k}` (`ms.tex` lines 393–398): `bestResponseCost`,
  `normalizedSuboptimalityGap`, `isLQEpsNashEquilibrium_iff_bestResponseCost`,
  `isLQNashEquilibrium_iff_bestResponseCost`, `normalizedSuboptimalityGap_eq_zero_of_nash`,
  `normalizedSuboptimalityGap_le_of_epsNash`.
* Section 5 (`\label{sec:num_exp}`, `ms.tex` lines 357–410, Figures 1–2): `twoCategoryQ`,
  `twoCategoryTheta`, `twoCategoryAbar`, `twoCategoryPbar`, `twoCategoryPriceSet`,
  `twoCategoryStepSize`, `twoCategory_isLQUniqueEqAssump`,
  `twoCategory_isLQUniqueEqAssump_mul_diag`, `twoCategory_tendsto_dynNetGradDyn_ae`,
  `twoCategory_epsNash_dynNet`, `twoCategory_tendsto_dynPopGradDyn_ae`,
  `twoCategory_epsNash_dynPop`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix NNReal ENNReal InnerProductSpace Matrix.Norms.L2Operator ProbabilityTheory

namespace Papers.arxiv_2309_07871

/-! ### 1. Best-Response Cost and Normalized Suboptimality Gap -/

/-- Best-response cost $J_i^\star(\tilde{A}) := \inf_{s_i \in \mathcal{S}_i}
J_i(s_i, s_{-i}, \tilde{A})$ incurred by player $i$ when best-responding to $s_{-i}$
(`\label{eq:epsilon_k}`). -/
noncomputable def bestResponseCost {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (s : NetworkStrategy N n) : ℝ :=
  sInf ((fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) '' S i)

/-- Definitional expansion of `bestResponseCost`. -/
theorem bestResponseCost_def {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (i : Fin N)
    (s : NetworkStrategy N n) :
    bestResponseCost Q θ α Atilde S i s =
      sInf ((fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) '' S i) :=
  rfl

/-- Continuity of $s_i \mapsto J_i(s_i, s_{-i}, \tilde{A})$ for fixed $s_{-i}$ and $\tilde{A}$. -/
theorem continuous_lqCost_left {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (s : NetworkStrategy N n) :
    Continuous (fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) := by
  classical
  have heq :
      (fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) =
        fun si ↦ (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
          inner ℝ si (θ i + (α / (N : ℝ)) •
            (Atilde i i • si + ∑ j ∈ Finset.univ.erase i, Atilde i j • s j)) := by
    ext si
    rw [lqCost_def]
    refine congrArg (fun v ↦ (1 / 2 : ℝ) * inner ℝ si ((Q i).toEuclideanLin si) -
      inner ℝ si (θ i + (α / (N : ℝ)) • v)) ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ Atilde i j • Function.update (WithLp.ofLp s) i si j) (Finset.mem_univ i),
      Function.update_self]
    refine congrArg (Atilde i i • si + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hQ : Continuous (fun si : EuclideanSpace ℝ (Fin n) ↦ (Q i).toEuclideanLin si) :=
    (Q i).toEuclideanLin.toContinuousLinearMap.continuous
  have hlin : Continuous (fun si : EuclideanSpace ℝ (Fin n) ↦
      θ i + (α / (N : ℝ)) •
        (Atilde i i • si + ∑ j ∈ Finset.univ.erase i, Atilde i j • s j)) :=
    continuous_const.add
      ((((continuous_const (y := Atilde i i)).smul continuous_id).add continuous_const).const_smul
        (α / (N : ℝ)))
  exact (continuous_const.mul (continuous_id.inner hQ)).sub (continuous_id.inner hlin)

/-- On a compact strategy set $\mathcal{S}_i$, the image of $s_i \mapsto J_i(s_i, s_{-i},
\tilde{A})$ is bounded below. -/
theorem bddBelow_lqCost_image {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} (hcomp : IsCompact (S i)) (s : NetworkStrategy N n) :
    BddBelow ((fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) '' S i) :=
  (hcomp.image (continuous_lqCost_left Q θ α Atilde i s)).bddBelow

/-- Every feasible deviation $s_i \in \mathcal{S}_i$ incurs cost at least `bestResponseCost`. -/
theorem bestResponseCost_le {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} (hcomp : IsCompact (S i)) (s : NetworkStrategy N n)
    {si : EuclideanSpace ℝ (Fin n)} (hsi : si ∈ S i) :
    bestResponseCost Q θ α Atilde S i s ≤ lqCost Q θ α Atilde i si s :=
  csInf_le (bddBelow_lqCost_image Q θ α Atilde hcomp s) ⟨si, hsi, rfl⟩

/-- When $\mathcal{S}_i$ is nonempty and compact, `bestResponseCost` is attained at some
$s_i^\star \in \mathcal{S}_i$. -/
theorem exists_bestResponseCost_eq {N n : ℕ}
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Atilde : Matrix (Fin N) (Fin N) ℝ) {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin N} (hne : (S i).Nonempty) (hcomp : IsCompact (S i)) (s : NetworkStrategy N n) :
    ∃ si_star ∈ S i, lqCost Q θ α Atilde i si_star s = bestResponseCost Q θ α Atilde S i s := by
  have himg : ((fun si : EuclideanSpace ℝ (Fin n) ↦ lqCost Q θ α Atilde i si s) '' S i).Nonempty :=
    hne.image _
  obtain ⟨si_star, hsi_star, heq⟩ :=
    (hcomp.image (continuous_lqCost_left Q θ α Atilde i s)).sInf_mem himg
  exact ⟨si_star, hsi_star, heq⟩

/-- Characterization of $\varepsilon$-Nash equilibrium in terms of `bestResponseCost`: $\bar{s}$ is
an $\varepsilon$-Nash equilibrium if and only if $\bar{s}_i \in \mathcal{S}_i$ and
$J_i(\bar{s}_i, \bar{s}_{-i}, \tilde{A}) \le J_i^\star(\tilde{A}) + \varepsilon$ for all $i$. -/
theorem isLQEpsNashEquilibrium_iff_bestResponseCost {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Atilde : Matrix (Fin N) (Fin N) ℝ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    {ε : ℝ} {sbar : NetworkStrategy N n} :
    IsLQEpsNashEquilibrium Q θ α Atilde S ε sbar ↔
      (∀ i, sbar i ∈ S i) ∧
        ∀ i, lqCost Q θ α Atilde i (sbar i) sbar ≤ bestResponseCost Q θ α Atilde S i sbar + ε := by
  rw [isLQEpsNashEquilibrium_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h si hsi ↦ ?_⟩
  · have hlb : lqCost Q θ α Atilde i (sbar i) sbar - ε ≤
        bestResponseCost Q θ α Atilde S i sbar := by
      refine le_csInf ((hne i).image _) ?_
      rintro _ ⟨si, hsi, rfl⟩
      linarith [h si hsi]
    linarith
  · linarith [bestResponseCost_le Q θ α Atilde (hcomp i) sbar hsi]

/-- Characterization of Nash equilibrium in terms of `bestResponseCost`: $\bar{s}$ is a Nash
equilibrium if and only if $\bar{s}_i \in \mathcal{S}_i$ and
$J_i(\bar{s}_i, \bar{s}_{-i}, \tilde{A}) = J_i^\star(\tilde{A})$ for all $i$. -/
theorem isLQNashEquilibrium_iff_bestResponseCost {N n : ℕ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Atilde : Matrix (Fin N) (Fin N) ℝ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    {sbar : NetworkStrategy N n} :
    IsLQNashEquilibrium Q θ α Atilde S sbar ↔
      (∀ i, sbar i ∈ S i) ∧
        ∀ i, lqCost Q θ α Atilde i (sbar i) sbar = bestResponseCost Q θ α Atilde S i sbar := by
  rw [isLQNashEquilibrium_iff_eps_zero,
    isLQEpsNashEquilibrium_iff_bestResponseCost hne hcomp]
  refine and_congr_right fun hsbar ↦ forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by linarith⟩
  have hle := bestResponseCost_le Q θ α Atilde (hcomp i) sbar (hsbar i)
  linarith

/-- Largest normalized suboptimality gap across players (`\label{eq:epsilon_k}`):
$$\bar{\epsilon}(s, A^k) := \max_{i \in \mathcal{N}}
  \left|\frac{J_i(s_i, s_{-i}, A^k) - J_i^\star(A^k)}{J_i^\star(A^k)}\right|.$$ -/
noncomputable def normalizedSuboptimalityGap {N n : ℕ} [NeZero N]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (s : NetworkStrategy N n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
    |(lqCost Q θ α Ak i (s i) s - bestResponseCost Q θ α Ak S i s) /
      bestResponseCost Q θ α Ak S i s|

/-- Definitional expansion of `normalizedSuboptimalityGap`. -/
theorem normalizedSuboptimalityGap_def {N n : ℕ} [NeZero N]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (s : NetworkStrategy N n) :
    normalizedSuboptimalityGap Q θ α Ak S s =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin N ↦
        |(lqCost Q θ α Ak i (s i) s - bestResponseCost Q θ α Ak S i s) /
          bestResponseCost Q θ α Ak S i s| :=
  rfl

/-- `normalizedSuboptimalityGap` is always nonnegative. -/
theorem normalizedSuboptimalityGap_nonneg {N n : ℕ} [NeZero N]
    (Q : Fin N → Matrix (Fin n) (Fin n) ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (Ak : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin N → Set (EuclideanSpace ℝ (Fin n))) (s : NetworkStrategy N n) :
    0 ≤ normalizedSuboptimalityGap Q θ α Ak S s := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  exact (abs_nonneg _).trans (Finset.le_sup' (fun i : Fin N ↦
    |(lqCost Q θ α Ak i (s i) s - bestResponseCost Q θ α Ak S i s) /
      bestResponseCost Q θ α Ak S i s|) (Finset.mem_univ i₀))

/-- Upper-bound characterization of `normalizedSuboptimalityGap`. -/
theorem normalizedSuboptimalityGap_le_iff {N n : ℕ} [NeZero N]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Ak : Matrix (Fin N) (Fin N) ℝ}
    {S : Fin N → Set (EuclideanSpace ℝ (Fin n))} {s : NetworkStrategy N n} {r : ℝ} :
    normalizedSuboptimalityGap Q θ α Ak S s ≤ r ↔
      ∀ i : Fin N,
        |(lqCost Q θ α Ak i (s i) s - bestResponseCost Q θ α Ak S i s) /
          bestResponseCost Q θ α Ak S i s| ≤ r := by
  simp [normalizedSuboptimalityGap]

/-- Any Nash equilibrium of the stage game $\mathcal{G}(Q, \theta, \alpha, A^k)$ has zero
normalized suboptimality gap. -/
theorem normalizedSuboptimalityGap_eq_zero_of_nash {N n : ℕ} [NeZero N]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Ak : Matrix (Fin N) (Fin N) ℝ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    {sbar : NetworkStrategy N n} (hsbar : IsLQNashEquilibrium Q θ α Ak S sbar) :
    normalizedSuboptimalityGap Q θ α Ak S sbar = 0 := by
  refine le_antisymm ?_ (normalizedSuboptimalityGap_nonneg Q θ α Ak S sbar)
  rw [normalizedSuboptimalityGap_le_iff]
  intro i
  have heq := ((isLQNashEquilibrium_iff_bestResponseCost hne hcomp).mp hsbar).2 i
  simp [heq]

/-- Any $\varepsilon$-Nash equilibrium ($\varepsilon \ge 0$) of the stage game whose best-response
costs satisfy $|J_i^\star(A^k)| \ge c > 0$ has normalized suboptimality gap at most
$\varepsilon / c$. -/
theorem normalizedSuboptimalityGap_le_of_epsNash {N n : ℕ} [NeZero N]
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} {θ : Fin N → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {Ak : Matrix (Fin N) (Fin N) ℝ} {S : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c)
    {sbar : NetworkStrategy N n} (hsbar : IsLQEpsNashEquilibrium Q θ α Ak S ε sbar)
    (hbest_lb : ∀ i : Fin N, c ≤ |bestResponseCost Q θ α Ak S i sbar|) :
    normalizedSuboptimalityGap Q θ α Ak S sbar ≤ ε / c := by
  rw [normalizedSuboptimalityGap_le_iff]
  intro i
  have hmem := ((isLQEpsNashEquilibrium_iff_bestResponseCost hne hcomp).mp hsbar).1 i
  have hgap_ub := ((isLQEpsNashEquilibrium_iff_bestResponseCost hne hcomp).mp hsbar).2 i
  have hgap_lb := bestResponseCost_le Q θ α Ak (hcomp i) sbar hmem
  have habs_num : |lqCost Q θ α Ak i (sbar i) sbar - bestResponseCost Q θ α Ak S i sbar| ≤ ε := by
    rw [abs_of_nonneg (sub_nonneg.mpr hgap_lb)]
    linarith
  have hden_pos : 0 < |bestResponseCost Q θ α Ak S i sbar| := hc.trans_le (hbest_lb i)
  rw [abs_div]
  calc |lqCost Q θ α Ak i (sbar i) sbar - bestResponseCost Q θ α Ak S i sbar| /
          |bestResponseCost Q θ α Ak S i sbar|
      ≤ ε / |bestResponseCost Q θ α Ak S i sbar| :=
        div_le_div_of_nonneg_right habs_num hden_pos.le
    _ ≤ ε / c := div_le_div_of_nonneg_left hε hc (hbest_lb i)

/-! ### 2. Section 5 Two-Category Online Dynamic Pricing Model -/

/-- Number of daily arriving customers $M = 100$ in Section 5 (`\label{sec:num_exp}`). -/
def twoCategoryNumCustomers : ℕ := 100

/-- Price sensitivity $\eta = 1$ in Section 5 (`\label{sec:num_exp}`). -/
def twoCategoryPriceSensitivity : ℝ := 1

/-- Network effect strength $\alpha = 0.8$ in the demand function of Section 5
(`\label{sec:num_exp}`). -/
noncomputable def twoCategoryNetworkStrength : ℝ := 4 / 5

/-- Equivalent LQ game interaction coefficient $\alpha_{\mathrm{LQ}} = -M \eta \alpha = -80$
for the Section 5 market game. -/
noncomputable def twoCategoryAlphaLQ : ℝ := -80

/-- Maximum customer demand $\bar{d}_1 = 2$ (for `false`, category 1) and $\bar{d}_2 = 10$
(for `true`, category 2) in Section 5 (`\label{sec:num_exp}`). -/
noncomputable def twoCategoryDemandBar : Bool → ℝ
  | false => 2
  | true => 10

/-- Category-level co-purchasing probabilities $\bar{a}_{11} = \bar{a}_{22} = 0.8$ and
$\bar{a}_{12} = \bar{a}_{21} = 0.3$ in Section 5 (`\label{sec:num_exp}`). -/
noncomputable def twoCategoryCoPurchaseProb (m l : Bool) : ℝ :=
  if m = l then (4 / 5 : ℝ) else (3 / 10 : ℝ)

/-- Cost matrices $Q_i = 2 M \eta \mathbb{I}_1 = 200 \mathbb{I}_1$ for an $N$-seller two-category
market game. -/
noncomputable def twoCategoryQ (N : ℕ) : Fin N → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ (200 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Demand heterogeneity vector $\theta_i = M \bar{d}_{\mathrm{cat}(i)} \in \mathbb{R}^1$ for
seller category assignment `cat : Fin N → Bool`. -/
noncomputable def twoCategoryTheta {N : ℕ} (cat : Fin N → Bool) :
    Fin N → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (100 : ℝ) * twoCategoryDemandBar (cat i)

/-- Expected loopless co-purchasing matrix $\bar{A} \in [0, 1]^{N \times N}$ with $\bar{A}_{ii} = 0$
and $\bar{A}_{ij} = \bar{a}_{\mathrm{cat}(i), \mathrm{cat}(j)}$ for $i \neq j$. -/
noncomputable def twoCategoryAbar {N : ℕ} (cat : Fin N → Bool) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else twoCategoryCoPurchaseProb (cat i) (cat j)

/-- Compact convex price interval $\mathcal{S}_i = [0, s_{\max}] \subseteq \mathbb{R}^1$ ($s_{\max}
\ge 0$) for each seller in the Section 5 market game. -/
def twoCategoryPriceSet (sMax : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) sMax}

/-- Seller daily participation probability $\bar{p} = 0.9$ in Section 5 (`\label{sec:num_exp}`). -/
noncomputable def twoCategoryParticipationProb : ℝ := 9 / 10

/-- Diagonal expected participation matrix $\bar{P} = \bar{p} \mathbb{I}_N = 0.9 \mathbb{I}_N$ in
Section 5 (`\label{sec:num_exp}`). -/
noncomputable def twoCategoryPbar (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  twoCategoryParticipationProb • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Harmonic step-size schedule $\tau^k = \frac{1}{L (k + 1)}$ ($k \ge 0$, corresponding to
$\tau_k = 1 / (L k)$ for $k \ge 1$) used in Section 5 (`\label{sec:num_exp}`). -/
noncomputable def twoCategoryStepSize (L : ℝ) (k : ℕ) : ℝ :=
  1 / (L * ((k : ℝ) + 1))

/-- Exact match between the LQ cost of `(twoCategoryQ N, twoCategoryTheta cat,
twoCategoryAlphaLQ)` and the online market cost `marketCost` with $M = 100, \eta = 1, \alpha = 0.8$.
-/
theorem twoCategoryCost_eq_marketCost {N : ℕ} (cat : Fin N → Bool)
    (Ak : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (si : ℝ) (s : NetworkStrategy N 1) :
    lqCost (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ Ak i
        (WithLp.toLp 2 fun _ : Fin 1 ↦ si) s =
      marketCost twoCategoryNumCustomers (fun r ↦ twoCategoryDemandBar (cat r))
        twoCategoryPriceSensitivity twoCategoryNetworkStrength Ak i si (fun r ↦ (s r).ofLp 0) := by
  have hQ : twoCategoryQ N =
      fun _ ↦ (2 * (twoCategoryNumCustomers : ℝ) * twoCategoryPriceSensitivity) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r l m
    simp [twoCategoryQ, twoCategoryNumCustomers, twoCategoryPriceSensitivity]
    norm_num
  have hθ : twoCategoryTheta cat =
      fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦
        (twoCategoryNumCustomers : ℝ) * twoCategoryDemandBar (cat r)) := by
    ext r l
    simp [twoCategoryTheta, twoCategoryNumCustomers]
  have hα : twoCategoryAlphaLQ =
      -(twoCategoryNumCustomers : ℝ) * twoCategoryPriceSensitivity *
        twoCategoryNetworkStrength := by
    simp [twoCategoryAlphaLQ, twoCategoryNumCustomers, twoCategoryPriceSensitivity,
      twoCategoryNetworkStrength]
    norm_num
  rw [hQ, hθ, hα, marketCost_eq_lqCost]

/-- Consistency check: for $N = 2$ and `cat = ![false, true]`, `twoCategoryAbar cat` equals
`demoMarketAbar`. -/
theorem twoCategoryAbar_fin2_eq_demoMarketAbar :
    twoCategoryAbar ![false, true] = demoMarketAbar := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoCategoryAbar, twoCategoryCoPurchaseProb, demoMarketAbar]

/-- Consistency check: for $N = 2$ and `cat = ![false, true]`, `twoCategoryTheta cat` equals
`demoMarketTheta`. -/
theorem twoCategoryTheta_fin2_eq_demoMarketTheta :
    twoCategoryTheta ![false, true] = demoMarketTheta := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    (simp [twoCategoryTheta, twoCategoryDemandBar, demoMarketTheta]; norm_num)

/-- Each cost matrix `twoCategoryQ N i = 200 • 1` is positive definite. -/
theorem posDef_twoCategoryQ (N : ℕ) (i : Fin N) : (twoCategoryQ N i).PosDef := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  simpa [twoCategoryQ] using h1.smul (by norm_num : (0 : ℝ) < 200)

/-- `twoCategoryAbar cat` is a loopless $[0, 1]$-valued adjacency matrix for any `cat`. -/
theorem isNonnegNoSelfLoopMatrix_twoCategoryAbar {N : ℕ} (cat : Fin N → Bool) :
    IsNonnegNoSelfLoopMatrix (twoCategoryAbar cat) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by simp [twoCategoryAbar]⟩
  simp only [twoCategoryAbar, twoCategoryCoPurchaseProb, Matrix.of_apply]
  split_ifs <;> constructor <;> norm_num

/-- `twoCategoryPbar N = 0.9 • 1` satisfies `IsDiagPosProbMatrix`. -/
theorem isDiagPosProbMatrix_twoCategoryPbar (N : ℕ) :
    IsDiagPosProbMatrix (twoCategoryPbar N) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ by simp [twoCategoryPbar, twoCategoryParticipationProb, hij]⟩
  simp only [twoCategoryPbar, twoCategoryParticipationProb, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Set.mem_Ioc]
  constructor <;> norm_num

/-- `twoCategoryPriceSet sMax` satisfies Assumption 1(i) (`IsLQStrategySetAssump`) whenever
$s_{\max} \ge 0$. -/
theorem twoCategory_isLQStrategySetAssump {N : ℕ} {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    IsLQStrategySetAssump (fun _ : Fin N ↦ twoCategoryPriceSet sMax)
      (twoCategoryPriceSet sMax) := by
  have heq : twoCategoryPriceSet sMax =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
        Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 sMax) := by
    ext x
    simp only [twoCategoryPriceSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_one]
    refine ⟨fun hx ↦ ⟨fun _ ↦ x.ofLp 0, hx, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      rfl
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have hne : (twoCategoryPriceSet sMax).Nonempty :=
    ⟨0, by simp [twoCategoryPriceSet, hsMax]⟩
  have hconv : Convex ℝ (twoCategoryPriceSet sMax) := by
    intro x hx y hy a b ha hb hab
    simp only [twoCategoryPriceSet, Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2, hab]⟩
  have hcomp : IsCompact (twoCategoryPriceSet sMax) := by
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  exact ⟨fun _ ↦ ⟨hne, hconv, hcomp⟩, hcomp, fun _ ↦ Set.Subset.rfl⟩

/-- Exact formula $s_{\max} = \max_{s \in [0, s_{\max}]} \|s\|_2$ for `twoCategoryPriceSet sMax`
when $s_{\max} \ge 0$. -/
theorem strategyMaxNorm_twoCategoryPriceSet {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    strategyMaxNorm (twoCategoryPriceSet sMax) = sMax := by
  have hS := twoCategory_isLQStrategySetAssump (N := 1) hsMax
  refine le_antisymm ?_ ?_
  · refine csSup_le ((hS.1 0).1.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [twoCategoryPriceSet, Set.mem_ofPred_eq, Set.mem_Icc] at hx
    have hnorm : ‖x‖ = |x.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
        abs_abs]
    rw [hnorm, abs_of_nonneg hx.1]
    exact hx.2
  · let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ sMax
    have hx₀ : x₀ ∈ twoCategoryPriceSet sMax := by
      simp [x₀, twoCategoryPriceSet, hsMax]
    have hnorm₀ : ‖x₀‖ = sMax := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [x₀, Real.norm_eq_abs, Real.sqrt_sq hsMax]
    exact hnorm₀ ▸ norm_le_strategyMaxNorm hS.2.1 hx₀

/-- Uniform equilibrium uniqueness (Assumption 1, `IsLQUniqueEqAssump`) for the Section 5
two-category market game for ANY population size $N \ge 1$ (`[NeZero N]`) and category
assignment `cat : Fin N → Bool`. -/
theorem twoCategory_isLQUniqueEqAssump {N : ℕ} [NeZero N] (cat : Fin N → Bool)
    {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    IsLQUniqueEqAssump (twoCategoryQ N) twoCategoryAlphaLQ (twoCategoryAbar cat)
      (fun i ↦ (posDef_twoCategoryQ N i).1)
      (fun _ : Fin N ↦ twoCategoryPriceSet sMax) (twoCategoryPriceSet sMax) := by
  refine ⟨twoCategory_isLQStrategySetAssump hsMax, ?_⟩
  rw [isLQSpectralAssump_iff]
  have hQeq : blockDiagMatrix (twoCategoryQ N) =
      (200 : ℝ) • (1 : Matrix (Fin N × Fin 1) (Fin N × Fin 1) ℝ) := by
    ext ⟨i, l⟩ ⟨j, r⟩
    fin_cases l
    fin_cases r
    rcases eq_or_ne i j with rfl | hij
    · simp [blockDiagMatrix_apply, twoCategoryQ]
    · simp [blockDiagMatrix_apply, hij]
  have hmin :
      minEigenvalue (isHermitian_blockDiagMatrix fun i ↦ (posDef_twoCategoryQ N i).1) = 200 := by
    have h1 := minEigenvalue_smul_one (ι := Fin N × Fin 1) 200
    convert h1 using 2
  have hnorm : ‖twoCategoryAbar cat‖ ≤ (N : ℝ) := by
    simpa using l2_opNorm_le_of_mem_Icc (isNonnegNoSelfLoopMatrix_twoCategoryAbar cat).1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hα : |twoCategoryAlphaLQ| = 80 := by
    simp only [twoCategoryAlphaLQ]
    norm_num
  have hbound : (|twoCategoryAlphaLQ| / (N : ℝ)) * ‖twoCategoryAbar cat‖ ≤ 80 := by
    rw [hα]
    calc (80 / (N : ℝ)) * ‖twoCategoryAbar cat‖
        ≤ (80 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 80 := by field_simp [hN_pos.ne']
  rw [hmin]
  linarith

/-- Uniform equilibrium uniqueness (Assumption 1) on the expected dynamic-population network
$\bar{A}\bar{P}$ ($\bar{P} = 0.9 \mathbb{I}_N$) for ANY $N \ge 1$. -/
theorem twoCategory_isLQUniqueEqAssump_mul_diag {N : ℕ} [NeZero N] (cat : Fin N → Bool)
    {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    IsLQUniqueEqAssump (twoCategoryQ N) twoCategoryAlphaLQ
      (twoCategoryAbar cat * twoCategoryPbar N)
      (fun i ↦ (posDef_twoCategoryQ N i).1)
      (fun _ : Fin N ↦ twoCategoryPriceSet sMax) (twoCategoryPriceSet sMax) :=
  isLQUniqueEqAssump_mul_diag (isDiagPosProbMatrix_twoCategoryPbar N)
    (twoCategory_isLQUniqueEqAssump cat hsMax)

/-- The harmonic step-size schedule `twoCategoryStepSize L` ($\tau^k = \frac{1}{L (k + 1)}$)
satisfies Assumption 2 (`IsLQStepSizeAssump`) whenever $0 < L$. -/
theorem twoCategory_isLQStepSizeAssump {L : ℝ} (hL : 0 < L) :
    IsLQStepSizeAssump (twoCategoryStepSize L) :=
  isLQStepSizeAssump_one_div_mul_succ hL

/-! ### 3. Section 5 Convergence and $\varepsilon_{N,\delta}$-Nash Guarantees -/

/-- Section 5 static-population convergence (`\label{sec:num_exp}`, Figure 1 top): for any
$N \ge 1$, daily customer co-purchasing matrices $A^k$ with mean `twoCategoryAbar cat`, and
harmonic step sizes $\tau^k = \frac{1}{L (k + 1)}$, the projected gradient price updates converge
almost surely to the unique Nash equilibrium $\bar{s}$ of the expected market game. -/
theorem twoCategory_tendsto_dynNetGradDyn_ae {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cat : Fin N → Bool) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k))
    (hA_indep : ProbabilityTheory.iIndepFun A μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = twoCategoryAbar cat i j)
    {s₀ : NetworkStrategy N 1}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet (fun _ : Fin N ↦ twoCategoryPriceSet sMax)) :
    let hAssump := twoCategory_isLQUniqueEqAssump cat hsMax
    let L := lipschitzConstF (twoCategoryQ N) twoCategoryAlphaLQ (twoCategoryAbar cat)
      (fun i ↦ (posDef_twoCategoryQ N i).1)
    ∃! sbar : NetworkStrategy N 1,
      IsLQNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
        (twoCategoryAbar cat) (fun _ : Fin N ↦ twoCategoryPriceSet sMax) sbar ∧
      ∀ᵐ ω ∂μ, Tendsto
        (dynNetGradDyn (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
          (fun m ↦ A m ω) (fun _ : Fin N ↦ twoCategoryPriceSet sMax)
          (fun i ↦ (hAssump.1.1 i).1)
          (fun i ↦ (hAssump.1.1 i).2.2.isComplete)
          (fun i ↦ (hAssump.1.1 i).2.1) (twoCategoryStepSize L) s₀)
        atTop (𝓝 sbar) := by
  intro hAssump L
  have hL : 0 < L := lipschitzConstF_pos hAssump.2
  exact tendsto_dynNetGradDyn_ae (twoCategoryTheta cat) twoCategoryAlphaLQ
    (posDef_twoCategoryQ N) hA_meas hA_indep hA_mat hA_mean hAssump
    (twoCategory_isLQStepSizeAssump hL) hs₀

/-- Section 5 static-population high-probability $\varepsilon_{N,\delta}$-Nash guarantee: with
probability at least $1 - \delta$, the expected-market equilibrium $\bar{s}$ is an
$\varepsilon_{N,\delta}$-Nash equilibrium of the day-$k$ market game over $A^k$, where
$\varepsilon_{N,\delta} = 160 s_{\max}^2 \sqrt{\frac{\ln(2 N / \delta)}{2 N}}$. -/
theorem twoCategory_epsNash_dynNet {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cat : Fin N → Bool) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {A : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k))
    (hA_row_indep : ∀ k i, ProbabilityTheory.iIndepFun (fun j ω ↦ A k ω i j) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = twoCategoryAbar cat i j)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sbar : NetworkStrategy N 1,
      IsLQNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
        (twoCategoryAbar cat) (fun _ : Fin N ↦ twoCategoryPriceSet sMax) sbar ∧
      1 - δ ≤ μ.real {ω | IsLQEpsNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat)
        twoCategoryAlphaLQ (A k ω) (fun _ : Fin N ↦ twoCategoryPriceSet sMax)
        (160 * sMax ^ 2 * Real.sqrt (Real.log (2 * (N : ℝ) / δ) / (2 * (N : ℝ)))) sbar} := by
  have hbound_eq :
      epsNashBound N 1 twoCategoryAlphaLQ (strategyMaxNorm (twoCategoryPriceSet sMax)) δ =
        160 * sMax ^ 2 * Real.sqrt (Real.log (2 * (N : ℝ) / δ) / (2 * (N : ℝ))) := by
    rw [strategyMaxNorm_twoCategoryPriceSet hsMax, epsNashBound]
    have hα : |twoCategoryAlphaLQ| = 80 := by
      simp only [twoCategoryAlphaLQ]
      norm_num
    rw [hα]
    norm_num
  simpa only [hbound_eq] using epsNash_dynNet_real_le (twoCategoryTheta cat) twoCategoryAlphaLQ
    (posDef_twoCategoryQ N) hA_meas hA_row_indep hA_mat hA_mean
    (twoCategory_isLQUniqueEqAssump cat hsMax) k hδ

/-- Section 5 dynamic-population convergence (`\label{sec:num_exp}`, Figure 2 top): with seller
participation probability $\bar{p} = 0.9$ ($\bar{P} = 0.9 \mathbb{I}_N$) and harmonic step sizes
$\tau^k = \frac{1}{L (k + 1)}$, the compensated projected gradient price updates converge almost
surely to the unique Nash equilibrium $\bar{s}$ of the expected market game over $\bar{A}\bar{P}$.
-/
theorem twoCategory_tendsto_dynPopGradDyn_ae {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cat : Fin N → Bool) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    (hAP_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ (A k ω, P k ω)) μ)
    (hA_indep_P : ∀ k, ProbabilityTheory.IndepFun (A k) (P k) μ)
    (hP_diag_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ P k ω i i) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hP_mat : ∀ k, ∀ᵐ ω ∂μ, IsDiagIndicatorMatrix (P k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = twoCategoryAbar cat i j)
    (hP_mean : ∀ k i, ∫ ω, P k ω i i ∂μ = twoCategoryPbar N i i)
    {s₀ : NetworkStrategy N 1}
    (hs₀ : s₀ ∈ GameTheory.piLpStrategySet (fun _ : Fin N ↦ twoCategoryPriceSet sMax)) :
    let hAssump := twoCategory_isLQUniqueEqAssump_mul_diag cat hsMax
    let L := lipschitzConstF (twoCategoryQ N) twoCategoryAlphaLQ
      (twoCategoryAbar cat * twoCategoryPbar N) (fun i ↦ (posDef_twoCategoryQ N i).1)
    ∃! sbar : NetworkStrategy N 1,
      IsLQNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
        (twoCategoryAbar cat * twoCategoryPbar N)
        (fun _ : Fin N ↦ twoCategoryPriceSet sMax) sbar ∧
      ∀ᵐ ω ∂μ, Tendsto
        (dynPopGradDyn (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
          (fun m ↦ A m ω) (fun m ↦ P m ω) (twoCategoryPbar N)
          (fun _ : Fin N ↦ twoCategoryPriceSet sMax)
          (fun i ↦ (hAssump.1.1 i).1)
          (fun i ↦ (hAssump.1.1 i).2.2.isComplete)
          (fun i ↦ (hAssump.1.1 i).2.1) (twoCategoryStepSize L) s₀)
        atTop (𝓝 sbar) := by
  intro hAssump L
  have hL : 0 < L := lipschitzConstF_pos hAssump.2
  have hθ : ∀ i : Fin N, ‖twoCategoryTheta cat i‖ ≤ 1000 := by
    intro i
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [twoCategoryTheta, Real.norm_eq_abs, sq_abs]
    cases cat i <;> simp [twoCategoryDemandBar] <;> norm_num
  exact tendsto_dynPopGradDyn_ae (twoCategoryTheta cat) twoCategoryAlphaLQ
    (posDef_twoCategoryQ N) hA_meas hP_meas hAP_indep hA_indep_P hP_diag_indep
    hA_mat hP_mat hA_mean hP_mean (isDiagPosProbMatrix_twoCategoryPbar N) hAssump
    (twoCategory_isLQStepSizeAssump hL) hθ hs₀

/-- Section 5 dynamic-population high-probability $\varepsilon_{N,\delta}$-Nash guarantee: with
probability at least $1 - \delta$, the expected-market equilibrium $\bar{s}$ over $\bar{A}\bar{P}$
is an $\varepsilon_{N,\delta}$-Nash equilibrium of the day-$k$ market game over $A^k P^k$. -/
theorem twoCategory_epsNash_dynPop {N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (cat : Fin N → Bool) {sMax : ℝ} (hsMax : 0 ≤ sMax)
    {A P : ℕ → Ω → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : ∀ k, Measurable (A k)) (hP_meas : ∀ k, Measurable (P k))
    (hA_indep_P : ∀ k, ProbabilityTheory.IndepFun (A k) (P k) μ)
    (hA_row_indep : ∀ k i, ProbabilityTheory.iIndepFun (fun j ω ↦ A k ω i j) μ)
    (hP_diag_indep : ∀ k, ProbabilityTheory.iIndepFun (fun i ω ↦ P k ω i i) μ)
    (hA_mat : ∀ k, ∀ᵐ ω ∂μ, IsNonnegNoSelfLoopMatrix (A k ω))
    (hP_mat : ∀ k, ∀ᵐ ω ∂μ, IsDiagIndicatorMatrix (P k ω))
    (hA_mean : ∀ k i j, ∫ ω, A k ω i j ∂μ = twoCategoryAbar cat i j)
    (hP_mean : ∀ k i, ∫ ω, P k ω i i ∂μ = twoCategoryPbar N i i)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃! sbar : NetworkStrategy N 1,
      IsLQNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat) twoCategoryAlphaLQ
        (twoCategoryAbar cat * twoCategoryPbar N)
        (fun _ : Fin N ↦ twoCategoryPriceSet sMax) sbar ∧
      1 - δ ≤ μ.real {ω | IsLQEpsNashEquilibrium (twoCategoryQ N) (twoCategoryTheta cat)
        twoCategoryAlphaLQ (A k ω * P k ω) (fun _ : Fin N ↦ twoCategoryPriceSet sMax)
        (160 * sMax ^ 2 * Real.sqrt (Real.log (2 * (N : ℝ) / δ) / (2 * (N : ℝ)))) sbar} := by
  have hbound_eq :
      epsNashBound N 1 twoCategoryAlphaLQ (strategyMaxNorm (twoCategoryPriceSet sMax)) δ =
        160 * sMax ^ 2 * Real.sqrt (Real.log (2 * (N : ℝ) / δ) / (2 * (N : ℝ))) := by
    rw [strategyMaxNorm_twoCategoryPriceSet hsMax, epsNashBound]
    have hα : |twoCategoryAlphaLQ| = 80 := by
      simp only [twoCategoryAlphaLQ]
      norm_num
    rw [hα]
    norm_num
  simpa only [hbound_eq] using epsNash_dynPop_real_le (twoCategoryTheta cat) twoCategoryAlphaLQ
    (posDef_twoCategoryQ N) hA_meas hP_meas hA_indep_P hA_row_indep hP_diag_indep
    hA_mat hP_mat hA_mean hP_mean (isDiagPosProbMatrix_twoCategoryPbar N)
    (twoCategory_isLQUniqueEqAssump cat hsMax) k hδ

end Papers.arxiv_2309_07871
