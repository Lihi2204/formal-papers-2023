module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander J. Zaslavski, "Global Convergence of Algorithms Based on Unions of Nonexpansive Maps",
arXiv:2304.09537, https://arxiv.org/abs/2304.09537. Source paper dedicated to the public domain
under CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without
warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Paracontraction

/-!
# Global Convergence of Paracontracting Union Iterates

This module formalizes Sections 2--5 of Alexander J. Zaslavski,
"Global Convergence of Algorithms Based on Unions of Nonexpansive Maps" (`arXiv:2304.09537`):

- Auxiliary uniform strict descent on compact closed balls around $\theta$ (`lemma_3_1`).
- Boundedness, finite $\varepsilon$-exceedance cardinality, and asymptotic vanishing of step lengths
  for arbitrary initial points (`theorem_2_1`, with $\varepsilon > 0$ generalization
  `theorem_2_1_pos`).
- Global convergence of iterates $x_{t+1} \in T(x_t)$ to a limit $x_* \in C$, eventual selector
  inclusion $\phi(x_t) \subseteq \phi(x_*)$, active-operator fixed-point stabilization
  $T_i(x_*) = x_*$ (`theorem_2_2`), and weak fixed-point membership $x_* \in F(T)$
  (`mem_unionFixedPointsOn_of_theorem_2_2`).

## Main declarations

- `Papers.arxiv_2304_09537.lemma_3_1`: uniform strict descent on
  $C \cap \overline{B}(\theta, M)$ (Section 3).
- `Papers.arxiv_2304_09537.theorem_2_1_pos`, `Papers.arxiv_2304_09537.theorem_2_1`:
  global boundedness, finite $\varepsilon$-step bound, and
  $\lim_{t \to \infty} \mathrm{dist}(x_t, x_{t+1}) = 0$ (Theorems in Sections 2 and 4).
- `Papers.arxiv_2304_09537.theorem_2_2`,
  `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_2_2`:
  global convergence of paracontracting union iterates, eventual selector inclusion, and active
  operator fixed-point stabilization (Theorems in Sections 2 and 5).

## Source correspondence

- `main.tex` (Sections 2--5):
  - Section 3 (`\begin{lemma}`, lines 163--171): `Papers.arxiv_2304_09537.lemma_3_1`.
  - Section 2 / Section 4 (`\begin{theorem}`, lines 128--139, 192--233):
    `Papers.arxiv_2304_09537.theorem_2_1`, generalized via
    `Papers.arxiv_2304_09537.theorem_2_1_pos`.
  - Section 2 / Section 5 (`\begin{theorem}`, lines 144--153, 235--278):
    `Papers.arxiv_2304_09537.theorem_2_2`,
    `Papers.arxiv_2304_09537.mem_unionFixedPointsOn_of_theorem_2_2`.
  - Note: in Section 2 and Section 4 of `main.tex`, the iterate condition $x_{t+1} \in F(x_t)$
    is a typographical slip for $x_{t+1} \in T(x_t)$ (as confirmed by the proof at line 207 citing
    equation (2) defining $T(x)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09537

open Filter Set Topology

/-- **Compact uniform strict descent**: on a metric space $X$ with $C \subseteq X$ and
$\theta \in X$ having compact intersections $\overline{B}(\theta, R) \cap C$ for all $R > 0$,
let $(T_i)$ be a finite nonempty family of operators continuous and paracontracting on $C$.
For any $M, \varepsilon > 0$ and any common fixed point $z_* \in C$ with $T_i(z_*) = z_*$ for all
$i$, there exists $\delta > 0$ such that
$\mathrm{dist}(z_*, T_s(x)) \le \mathrm{dist}(z_*, x) - \delta$ for every $s$ and every
$x \in C \cap \overline{B}(\theta, M)$ with $\mathrm{dist}(x, T_s(x)) > \varepsilon$. -/
theorem lemma_3_1 {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {z_star : X} (hz_mem : z_star ∈ C) (hz_fix : ∀ i, T i z_star = z_star) :
    ∃ δ > 0, ∀ s : Fin m, ∀ x ∈ C ∩ Metric.closedBall θ M,
      ε < dist x (T s x) → dist z_star (T s x) ≤ dist z_star x - δ := by
  have hK : IsCompact (C ∩ Metric.closedBall θ M) := by
    simpa only [Set.inter_comm] using hA1 M hM
  exact exists_pos_dist_le_sub_of_isCompact Set.inter_subset_left hK hT_cont hT_para
    ⟨hz_mem, hz_fix⟩ hε

private lemma union_step_dist_le {X : Type*} [MetricSpace X] {C : Set X} {m : ℕ}
    {T : Fin m → X → X} (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)} {z_star : X} (hz : z_star ∈ commonFixedPointsOn C T)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C) (hx_step : ∀ t, x (t + 1) ∈ unionOperator T φ (x t))
    (t : ℕ) : dist z_star (x (t + 1)) ≤ dist z_star (x t) := by
  obtain ⟨s, _, hs_eq⟩ := mem_unionOperator_iff.mp (hx_step t)
  rw [← hs_eq]
  exact (hT_para s).dist_le ⟨hz.1, hz.2 s⟩ (hx_mem t)

private lemma union_orbit_bounds {X : Type*} [MetricSpace X] {C : Set X} {θ : X} {m : ℕ}
    {T : Fin m → X → X} (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)} {M : ℝ} {z_star : X}
    (hz : z_star ∈ commonFixedPointsOn C T ∩ Metric.closedBall θ M)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C) (hx0 : dist (x 0) θ ≤ M)
    (hx_step : ∀ t, x (t + 1) ∈ unionOperator T φ (x t)) (t : ℕ) :
    dist z_star (x t) ≤ 2 * M ∧ dist (x t) θ ≤ 3 * M := by
  have hanti : Antitone (fun k ↦ dist z_star (x k)) :=
    antitone_nat_of_succ_le (union_step_dist_le hT_para hz.1 hx_mem hx_step)
  have hz0 : dist z_star (x 0) ≤ 2 * M := by
    have hz_ball : dist z_star θ ≤ M := Metric.mem_closedBall.mp hz.2
    calc dist z_star (x 0) ≤ dist z_star θ + dist θ (x 0) := dist_triangle _ _ _
      _ = dist z_star θ + dist (x 0) θ := by rw [dist_comm θ (x 0)]
      _ ≤ M + M := add_le_add hz_ball hx0
      _ = 2 * M := by ring
  have hzt : dist z_star (x t) ≤ 2 * M := (hanti (Nat.zero_le t)).trans hz0
  have hxt : dist (x t) θ ≤ 3 * M := by
    have hz_ball : dist z_star θ ≤ M := Metric.mem_closedBall.mp hz.2
    calc dist (x t) θ ≤ dist (x t) z_star + dist z_star θ := dist_triangle _ _ _
      _ = dist z_star (x t) + dist z_star θ := by rw [dist_comm]
      _ ≤ 2 * M + M := add_le_add hzt hz_ball
      _ = 3 * M := by ring
  exact ⟨hzt, hxt⟩

/-- **Global step-size and trajectory bound (general $\varepsilon > 0$)**: on a metric space $X$
with $C \subseteq X$ and $\theta \in X$ having compact $\overline{B}(\theta, R) \cap C$ for all
$R > 0$, let $(T_i)$ be a finite nonempty family of operators continuous and paracontracting on $C$,
and let $\phi$ be a finite-set selector. Given $M, \varepsilon > 0$ with
$\overline{F}(T) \cap \overline{B}(\theta, M) \ne \emptyset$, there exists $Q \ge 1$ such that
every union-operator trajectory $(x_t) \subset C$ starting in $\overline{B}(\theta, M)$ stays in
$\overline{B}(\theta, 3M)$ and exceeds step size $\varepsilon$ at most $Q$ times. -/
theorem theorem_2_1_pos {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    (φ : X → Finset (Fin m))
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hF : (commonFixedPointsOn C T ∩ Metric.closedBall θ M).Nonempty) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ x : ℕ → X, (∀ t, x t ∈ C) → dist (x 0) θ ≤ M →
        (∀ t, x (t + 1) ∈ unionOperator T φ (x t)) →
        (∀ t, dist (x t) θ ≤ 3 * M) ∧
          Set.encard {t : ℕ | ε < dist (x t) (x (t + 1))} ≤ (Q : ℕ∞) := by
  obtain ⟨z_star, hz_common, hz_ball⟩ := hF
  obtain ⟨δ, hδ, hdescent⟩ := lemma_3_1 hA1 hT_cont hT_para
    (show 0 < 3 * M by positivity) hε hz_common.1 hz_common.2
  let Q : ℕ := Nat.ceil (2 * M / δ) + 1
  have hQ_one : 1 ≤ Q := Nat.succ_le_succ (Nat.zero_le _)
  have hQ_ge : 2 * M / δ ≤ (Q : ℝ) := by
    have hceil : 2 * M / δ ≤ (Nat.ceil (2 * M / δ) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 * M / δ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_succ _
    exact hceil.trans hle
  refine ⟨Q, hQ_one, fun x hx_mem hx0 hx_step ↦ ?_⟩
  have hbounds : ∀ t, dist z_star (x t) ≤ 2 * M ∧ dist (x t) θ ≤ 3 * M :=
    union_orbit_bounds hT_para ⟨hz_common, hz_ball⟩ hx_mem hx0 hx_step
  refine ⟨fun t ↦ (hbounds t).2, ?_⟩
  classical
  refine encard_setOf_le_of_forall_card_filter_range_le
    (fun t ↦ ε < dist (x t) (x (t + 1))) fun n ↦ ?_
  let S : Finset ℕ := (Finset.range n).filter (fun t ↦ ε < dist (x t) (x (t + 1)))
  have hdrop : ∀ t ∈ S, δ ≤ dist z_star (x t) - dist z_star (x (t + 1)) := fun t ht ↦ by
    have hgt : ε < dist (x t) (x (t + 1)) := (Finset.mem_filter.mp ht).2
    obtain ⟨s, _, hs_eq⟩ := mem_unionOperator_iff.mp (hx_step t)
    have hx_in : x t ∈ C ∩ Metric.closedBall θ (3 * M) :=
      ⟨hx_mem t, Metric.mem_closedBall.mpr (hbounds t).2⟩
    have hgt_s : ε < dist (x t) (T s (x t)) := by rwa [hs_eq]
    have hle := hdescent s (x t) hx_in hgt_s
    rw [hs_eq] at hle
    linarith
  have hnonneg : ∀ t ∈ Finset.range n,
      0 ≤ dist z_star (x t) - dist z_star (x (t + 1)) := fun t _ ↦
    sub_nonneg.mpr (union_step_dist_le hT_para hz_common hx_mem hx_step t)
  have hsum : (S.card : ℝ) * δ ≤ 2 * M := by
    calc (S.card : ℝ) * δ = ∑ _ ∈ S, δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, (dist z_star (x t) - dist z_star (x (t + 1))) := Finset.sum_le_sum hdrop
      _ ≤ ∑ t ∈ Finset.range n, (dist z_star (x t) - dist z_star (x (t + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦
            hnonneg t ht
      _ = dist z_star (x 0) - dist z_star (x n) := Finset.sum_range_sub' _ n
      _ ≤ 2 * M := by linarith [(hbounds 0).1, dist_nonneg (x := z_star) (y := x n)]
  have hcard_real : (S.card : ℝ) ≤ (Q : ℝ) :=
    ((le_div_iff₀ hδ).mpr hsum).trans hQ_ge
  exact Nat.cast_le.mp hcard_real

/-- **Global step-size and trajectory bound**: on a metric space $X$ with $C \subseteq X$ and
$\theta \in X$ having compact intersections $\overline{B}(\theta, R) \cap C$ for all $R > 0$,
let $(T_i)$ be a finite nonempty family of operators continuous and paracontracting on $C$, and let
$\phi$ be a finite-set selector. Under $M > 0$, $\varepsilon \in (0, 1)$, and
$\overline{F}(T) \cap \overline{B}(\theta, M) \ne \emptyset$, there exists $Q \ge 1$ such that
for every trajectory $(x_t)_{t \in \mathbb{N}} \subset C$ with $\mathrm{dist}(x_0, \theta) \le M$
and $x_{t+1} \in T(x_t)$, one has $\mathrm{dist}(x_t, \theta) \le 3M$ for all $t$,
$\mathrm{Card}(\{t : \mathrm{dist}(x_t, x_{t+1}) > \varepsilon\}) \le Q$, and
$\lim_{t \to \infty} \mathrm{dist}(x_t, x_{t+1}) = 0$. -/
theorem theorem_2_1 {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    (φ : X → Finset (Fin m))
    {M ε : ℝ} (hM : 0 < M) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hF : (commonFixedPointsOn C T ∩ Metric.closedBall θ M).Nonempty) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ x : ℕ → X, (∀ t, x t ∈ C) → dist (x 0) θ ≤ M →
        (∀ t, x (t + 1) ∈ unionOperator T φ (x t)) →
        (∀ t, dist (x t) θ ≤ 3 * M) ∧
          Set.encard {t : ℕ | ε < dist (x t) (x (t + 1))} ≤ (Q : ℕ∞) ∧
          Tendsto (fun t ↦ dist (x t) (x (t + 1))) atTop (𝓝 0) := by
  obtain ⟨Q, hQ1, hmain⟩ := theorem_2_1_pos hA1 hT_cont hT_para φ hM hε.1 hF
  refine ⟨Q, hQ1, fun x hx_mem hx0 hx_step ↦ ?_⟩
  obtain ⟨hbound, hencard⟩ := hmain x hx_mem hx0 hx_step
  refine ⟨hbound, hencard, ?_⟩
  refine tendsto_zero_of_forall_pos_encard_le (fun _ ↦ dist_nonneg) fun ε' hε' ↦ ?_
  obtain ⟨Q', _, hmain'⟩ := theorem_2_1_pos hA1 hT_cont hT_para φ hM hε'.1 hF
  exact ⟨Q', (hmain' x hx_mem hx0 hx_step).2⟩

/-- **Global convergence of paracontracting union iterates**: on a metric space $X$ with
$C \subseteq X$ and $\theta \in X$ having compact intersections
$\overline{B}(\theta, R) \cap C$ for all $R > 0$, let $(T_i)$ be a finite nonempty family of
operators continuous and paracontracting on $C$ with $\overline{F}(T) \ne \emptyset$, and let
$\phi$ be an upper semicontinuous finite-set selector on $C$. Then for any trajectory
$(x_t)_{t \in \mathbb{N}} \subset C$ satisfying $x_{t+1} \in T(x_t)$, there exist $x_* \in C$
and $t_0 \ge 1$ such that $\lim_{t \to \infty} x_t = x_*$, $\phi(x_t) \subseteq \phi(x_*)$ for
all $t \ge t_0$, and whenever $t \ge t_0$, $i \in \phi(x_t)$, and $x_{t+1} = T_i(x_t)$, we have
$T_i(x_*) = x_*$. -/
theorem theorem_2_2 {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)}
    (hA3 : IsSelectorUpperSemicontinuousOn C φ)
    (hF_bar : (commonFixedPointsOn C T).Nonempty)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C)
    (hx_step : ∀ t, x (t + 1) ∈ unionOperator T φ (x t)) :
    ∃ x_star ∈ C, ∃ t₀ : ℕ, 1 ≤ t₀ ∧
      Tendsto x atTop (𝓝 x_star) ∧
      ∀ t ≥ t₀, φ (x t) ⊆ φ x_star ∧
        ∀ i ∈ φ (x t), x (t + 1) = T i (x t) → T i x_star = x_star := by
  classical
  obtain ⟨z₀, hz₀⟩ := hF_bar
  let M : ℝ := max 1 (max (dist (x 0) θ) (dist z₀ θ))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx0 : dist (x 0) θ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hz0_ball : z₀ ∈ Metric.closedBall θ M :=
    Metric.mem_closedBall.mpr ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Q, _, h21⟩ := theorem_2_1 hA1 hT_cont hT_para φ hM
    (ε := 1 / 2) (by norm_num) ⟨z₀, hz₀, hz0_ball⟩
  obtain ⟨hx_bound, _, hx_diff⟩ := h21 x hx_mem hx0 hx_step
  have hK : IsCompact (Metric.closedBall θ (3 * M) ∩ C) := hA1 (3 * M) (by positivity)
  have hxK : ∀ t, x t ∈ Metric.closedBall θ (3 * M) ∩ C := fun t ↦
    ⟨Metric.mem_closedBall.mpr (hx_bound t), hx_mem t⟩
  obtain ⟨x_star, hx_starK, ψ, hψ, hψ_lim⟩ := hK.tendsto_subseq hxK
  have hx_starC : x_star ∈ C := hx_starK.2
  let I₂ : Finset (Fin m) := (φ x_star).filter (fun i ↦ T i x_star ≠ x_star)
  have hI₂_pos : ∀ i ∈ I₂, 0 < dist x_star (T i x_star) := fun i hi ↦
    dist_pos.mpr (Ne.symm (Finset.mem_filter.mp hi).2)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hI₂_gt⟩ :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ i ∈ I₂, 2 * δ₀ < dist x_star (T i x_star) := by
    by_cases hne : I₂.Nonempty
    · let m₂ : ℝ := I₂.inf' hne (fun i ↦ dist x_star (T i x_star))
      have hm₂_pos : 0 < m₂ := (Finset.lt_inf'_iff hne).mpr hI₂_pos
      refine ⟨min (1 / 2) (m₂ / 3), lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num), fun i hi ↦ ?_⟩
      have hm₂_le : m₂ ≤ dist x_star (T i x_star) :=
        Finset.inf'_le (fun j ↦ dist x_star (T j x_star)) hi
      have hmin : min (1 / 2) (m₂ / 3) ≤ m₂ / 3 := min_le_right _ _
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun i hi ↦ ?_⟩
      exact (hne ⟨i, hi⟩).elim
  obtain ⟨δ_sel, hδ_sel_pos, hδ_sel⟩ := hA3 x_star hx_starC
  have hcont_I₂ : ∀ i ∈ I₂, ∃ δ > 0,
      ∀ y ∈ Metric.closedBall x_star δ ∩ C, δ₀ < dist y (T i y) := fun i hi ↦ by
    have hcont_dist : ContinuousWithinAt (fun y ↦ dist y (T i y)) C x_star :=
      continuousWithinAt_id.dist ((hT_cont i).continuousWithinAt hx_starC)
    have hlt_ev : ∀ᶠ y in 𝓝[C] x_star, δ₀ < dist y (T i y) :=
      hcont_dist.eventually (lt_mem_nhds (by linarith [hI₂_gt i hi]))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hlt_ev
    refine ⟨r / 2, half_pos hr_pos, fun y hy ↦ hr ⟨?_, hy.2⟩⟩
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy.1).trans_lt (half_lt_self hr_pos))
  choose δ_map hδ_map_pos hδ_map using hcont_I₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_sel, hδ₁_map⟩ :
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₀ ∧ δ₁ ≤ δ_sel ∧
        ∀ (i : Fin m) (hi : i ∈ I₂), δ₁ ≤ δ_map i hi := by
    by_cases hne : I₂.Nonempty
    · let d₂ : ℝ := I₂.attach.inf' (Finset.attach_nonempty_iff.mpr hne)
        (fun j ↦ δ_map j.1 j.2)
      have hd₂_pos : 0 < d₂ :=
        (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_map_pos j.1 j.2
      refine ⟨min (min (δ₀ / 2) δ_sel) d₂, lt_min (lt_min (half_pos hδ₀_pos) hδ_sel_pos) hd₂_pos,
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos),
        (min_le_left _ _).trans (min_le_right _ _), fun i hi ↦ ?_⟩
      exact (min_le_right _ _).trans
        (Finset.inf'_le (fun j ↦ δ_map j.1 j.2) (Finset.mem_attach _ ⟨i, hi⟩))
    · refine ⟨min (δ₀ / 2) δ_sel, lt_min (half_pos hδ₀_pos) hδ_sel_pos,
        (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos), min_le_right _ _, fun i hi ↦ ?_⟩
      exact (hne ⟨i, hi⟩).elim
  obtain ⟨q₁, hq₁⟩ :=
    eventually_atTop.mp (hx_diff.eventually (Metric.ball_mem_nhds 0 (half_pos hδ₀_pos)))
  have hstep_lemma : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) δ₁ → ∀ t ≥ q₁, dist (x t) x_star ≤ ε →
      φ (x t) ⊆ φ x_star ∧
      (∀ i ∈ φ (x t), x (t + 1) = T i (x t) → T i x_star = x_star) ∧
      dist (x (t + 1)) x_star ≤ ε := by
    intro ε hε t htq hxt_le
    have hx_ball_sel : x t ∈ Metric.closedBall x_star δ_sel ∩ C :=
      ⟨Metric.mem_closedBall.mpr (hxt_le.trans (hε.2.le.trans hδ₁_sel)), hx_mem t⟩
    have hφ_sub : φ (x t) ⊆ φ x_star := hδ_sel (x t) hx_ball_sel
    have hdiff_t : dist (x t) (x (t + 1)) ≤ δ₀ / 2 := by
      have hb := hq₁ t htq
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hb
      exact hb.le
    have hactive : ∀ i ∈ φ (x t), x (t + 1) = T i (x t) → T i x_star = x_star := by
      intro i hi heq
      by_contra hne_fix
      have hi_star : i ∈ φ x_star := hφ_sub hi
      have hi₂ : i ∈ I₂ := Finset.mem_filter.mpr ⟨hi_star, hne_fix⟩
      have hx_ball_i : x t ∈ Metric.closedBall x_star (δ_map i hi₂) ∩ C :=
        ⟨Metric.mem_closedBall.mpr (hxt_le.trans (hε.2.le.trans (hδ₁_map i hi₂))), hx_mem t⟩
      have hgt_δ₀ := hδ_map i hi₂ (x t) hx_ball_i
      rw [← heq] at hgt_δ₀
      linarith
    obtain ⟨s, hs_mem, hs_eq⟩ := mem_unionOperator_iff.mp (hx_step t)
    have hs_fix : T s x_star = x_star := hactive s hs_mem hs_eq.symm
    have hnext_le : dist (x (t + 1)) x_star ≤ ε := by
      rw [← hs_eq, dist_comm]
      exact ((hT_para s).dist_le ⟨hx_starC, hs_fix⟩ (hx_mem t)).trans (by rwa [dist_comm])
    exact ⟨hφ_sub, hactive, hnext_le⟩
  have hind : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) δ₁ → ∀ t₀ ≥ q₁, dist (x t₀) x_star ≤ ε →
      ∀ t ≥ t₀, dist (x t) x_star ≤ ε := by
    intro ε hε t₀ ht₀ hx_init t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simpa using hx_init
    | succ k ih =>
      rw [← add_assoc]
      exact (hstep_lemma hε (t₀ + k) (by omega) (ih (by omega))).2.2
  have htend : Tendsto x atTop (𝓝 x_star) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (δ₁ / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hδ₁_pos)
    have hε'_lt_δ₁ : ε' < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨K, hK_lim⟩ := Metric.tendsto_atTop.mp hψ_lim ε' hε'_pos
    let k := max K q₁
    have hψ_ge : ψ k ≥ q₁ := (le_max_right K q₁).trans (hψ.id_le k)
    have hinit : dist (x (ψ k)) x_star ≤ ε' := (hK_lim k (le_max_left K q₁)).le
    refine ⟨ψ k, fun t ht ↦ ?_⟩
    exact (hind ⟨hε'_pos, hε'_lt_δ₁⟩ (ψ k) hψ_ge hinit t ht).trans_lt hε'_lt
  have hhalf_mem : (δ₁ / 2) ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend (δ₁ / 2) (half_pos hδ₁_pos)
  let t₀ : ℕ := max (max K₀ q₁) 1
  have ht₀_ge_one : 1 ≤ t₀ := le_max_right _ _
  refine ⟨x_star, hx_starC, t₀, ht₀_ge_one, htend, fun t ht ↦ ?_⟩
  have ht_ge_q₁ : t ≥ q₁ := ((le_max_right K₀ q₁).trans (le_max_left _ _)).trans ht
  have ht_ge_K₀ : t ≥ K₀ := ((le_max_left K₀ q₁).trans (le_max_left _ _)).trans ht
  have hstep := hstep_lemma hhalf_mem t ht_ge_q₁ (hK₀ t ht_ge_K₀).le
  exact ⟨hstep.1, hstep.2.1⟩

/-- **Weak fixed-point convergence for paracontracting union iterates**: under the hypotheses
of `theorem_2_2`, the limit $x_*$ belongs to the weak fixed-point set
$F(T) = \{z \in C \mid z \in T(z)\}$. -/
theorem mem_unionFixedPointsOn_of_theorem_2_2 {X : Type*} [MetricSpace X] {C : Set X} {θ : X}
    (hA1 : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall θ R ∩ C))
    {m : ℕ} [NeZero m] {T : Fin m → X → X}
    (hT_cont : ∀ i, ContinuousOn (T i) C)
    (hT_para : ∀ i, IsParacontractingOn C (T i))
    {φ : X → Finset (Fin m)}
    (hA3 : IsSelectorUpperSemicontinuousOn C φ)
    (hF_bar : (commonFixedPointsOn C T).Nonempty)
    {x : ℕ → X} (hx_mem : ∀ t, x t ∈ C)
    (hx_step : ∀ t, x (t + 1) ∈ unionOperator T φ (x t)) :
    ∃ x_star ∈ unionFixedPointsOn C T φ, Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_starC, t₀, _, htend, hstab⟩ :=
    theorem_2_2 hA1 hT_cont hT_para hA3 hF_bar hx_mem hx_step
  obtain ⟨hsub, hact⟩ := hstab t₀ le_rfl
  obtain ⟨i, hi, heq⟩ := mem_unionOperator_iff.mp (hx_step t₀)
  exact ⟨x_star, ⟨hx_starC, i, hsub hi, hact i hi heq.symm⟩, htend⟩

end Papers.arxiv_2304_09537
