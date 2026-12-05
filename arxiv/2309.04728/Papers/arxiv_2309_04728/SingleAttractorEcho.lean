module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04728.MinimumEcho
public import Papers.arxiv_2309_04728.AttractionTube
public import Papers.arxiv_2309_04728.HyperbolicAttractor
public import Papers.arxiv_2309_04728.RunLengthSubshift
public import Papers.arxiv_2309_04728.EchoIndex
public import Papers.arxiv_2309_04728.SkewProduct

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Echo Index One under Single-Attractor Forcing

This module formalizes Theorem 2.4 from Section 2.2 of Peter Ashwin and
Andrea Ceni, *"Transitions in echo index and dependence on input repetitions"*, `arXiv:2309.04728`,
under standard Lean axioms:
- Under Assumption 2.1, if mode $f_{i_0}$ possesses a single hyperbolically attracting fixed point
  $x_{i_0}^0$ satisfying $h(f_{i_0}^m(X), \{x_{i_0}^0\}) \to 0$ as $m \to \infty$, then there
  exists a minimum repetition threshold $m_{\min} \ge 2$ such that every recurrent min-max input
  sequence $\mathbf{v}$ with $m_{i_0}^- \ge m_{\min}$ and bounded non-$i_0$ block lengths (in
  particular, every two-symbol sequence in $\mathcal{U}(m^-, m^+)$ with $m_{i_0}^- \ge m_{\min}$
  and $m_j^+ < \infty$ for $j \ne i_0$) admits a unique entire attractor sequence, satisfies the
  Echo State Property, and has echo index $\mathcal{I}(\mathbf{v}) = 1$.

## Main declarations

* `exists_unique_entireAttractorSeq_of_single_attractor`: uniqueness of the entire attractor
  sequence when $f_{i_0}$ has a single attractor and $\mathbf{v}$ visits $i_0$ in the arbitrarily
  distant past.
* `tendsto_asymHausdorffDist_singleton_iff`: equivalence between $h(g^m(X), \{x^*\}) \to 0$ and
  uniform convergence of $g^m(x) \to x^*$ across $x \in X$.
* `echoIndex_eq_one_of_bounded_nonSymbol_gap`: Theorem 2.4 for general
  alphabets under bounded non-$i_0$ gaps.
* `echoIndex_eq_one_of_card_le_two`: specialization of Theorem 2.4 to two-symbol alphabets
  $|U| \le 2$ with $m_j^+ < \infty$ for $j \ne i_0$.

## Source correspondence

* `Transitions-in-echo-index.tex` (`arXiv:2309.04728`):
  - Section 2.2 (Theorem 2.4, , lines 374–381):
    `exists_unique_entireAttractorSeq_of_single_attractor`,
    `echoIndex_eq_one_of_bounded_nonSymbol_gap`, `echoIndex_eq_one_of_card_le_two`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_04728

open SymbolicDynamics.FullShift

/-! ### Unique entire attractor sequence and uniform Hausdorff attraction -/

section SingleAttractorPrelims

/-- When mode `i₀` has a single hyperbolic attractor (`h.numAttractors i₀ = 1`) and `v` visits
`i₀` in the arbitrarily distant past, `v` admits a unique entire attractor sequence. -/
theorem exists_unique_entireAttractorSeq_of_single_attractor {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (hnum : h.numAttractors i₀ = 1) {v : ℤ → U}
    (hvisit : ∀ K : ℤ, ∃ t : ℤ, t ≤ K ∧ v t = i₀) :
    ∃! A : ∀ t : ℤ, Fin (h.numAttractors (v t)), h.IsEntireAttractorSeq v A := by
  obtain ⟨A, hA⟩ := h.nonempty_entireAttractorSeq v
  refine ⟨A, hA, fun A' hA' ↦ ?_⟩
  ext t
  obtain ⟨k, hkt, hvk⟩ := hvisit t
  have hk_eq : A' k = A k := by
    apply Fin.ext
    have h1 : (A' k : ℕ) < 1 := by rw [← hnum, ← hvk]; exact (A' k).2
    have h2 : (A k : ℕ) < 1 := by rw [← hnum, ← hvk]; exact (A k).2
    omega
  exact congrArg Fin.val
    (AssumptionUASPS.IsEntireAttractorSeq.eq_of_eq_at h hA' hA hk_eq hkt)

/-- On a nonempty compact metric set `X` with continuous `g : E → E`, convergence of the
asymmetric Hausdorff semidistance $h(g^m(X), \{x^*\}) \to 0$ is equivalent to uniform convergence
$\sup_{x \in X} d(g^m(x), x^*) \to 0$. -/
theorem tendsto_asymHausdorffDist_singleton_iff {E : Type*} [MetricSpace E]
    {X : Set E} (hne : X.Nonempty) (hcpt : IsCompact X) {g : E → E} (hg : Continuous g)
    (xStar : E) :
    Tendsto (fun m : ℕ ↦ asymHausdorffDist (g^[m] '' X) {xStar}) atTop (nhds 0) ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ x ∈ X, dist (g^[m] x) xStar < ε := by
  simp only [asymHausdorffDist_singleton, Metric.tendsto_atTop]
  constructor
  · intro ht ε hε
    obtain ⟨M, hM⟩ := ht (ε / 2) (half_pos hε)
    refine ⟨M, fun m hm x hx ↦ ?_⟩
    have hm_lt := hM m hm
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (pointPullbackDist_nonneg (g^[m] '' X) xStar)] at hm_lt
    have hle := dist_le_pointPullbackDist (hcpt.image (hg.iterate m)).isBounded
      (Set.mem_image_of_mem _ hx) xStar
    linarith
  · intro hunif ε hε
    obtain ⟨M, hM⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pointPullbackDist_nonneg (g^[m] '' X) xStar)]
    have hle : pointPullbackDist (g^[m] '' X) xStar ≤ ε / 2 := by
      refine pointPullbackDist_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hM m hm x hx).le
    linarith

end SingleAttractorPrelims

/-! ### Uniform contraction and Theorem 2.4 -/

section Theorem2_4

private lemma exists_common_lipschitz_on_X {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (i : U), ∀ x ∈ X, ∀ y ∈ X, dist (F i x) (F i y) ≤ L * dist x y := by
  obtain ⟨R, hR⟩ := h.isCompact_domain.isBounded.subset_ball (0 : E)
  have hsingle : ∀ i : U, ∃ Li : ℝ, 0 ≤ Li ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖F i x - F i y‖ ≤ Li * ‖x - y‖ := by
    intro i
    have hcont : ContinuousOn (fun z : E ↦ ‖fderiv ℝ (F i) z‖) (Metric.closedBall (0 : E) R) :=
      ((h.contDiff i).continuous_fderiv one_ne_zero).norm.continuousOn
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont
    let Li : ℝ := max C 0
    refine ⟨Li, le_max_right C 0, fun x hx y hy ↦ ?_⟩
    have hlip := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (h.contDiff i).differentiable one_ne_zero z)
      (fun z hz ↦ le_trans (by simpa using hC z (Metric.ball_subset_closedBall hz))
        (le_max_left C 0))
      (hR hy) (hR hx)
    simpa [dist_eq_norm] using hlip
  choose L_of _ hL_spec using hsingle
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty L_of), le_max_left _ _,
    fun i x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact le_trans (hL_spec i x hx y hy)
    (mul_le_mul_of_nonneg_right
      (le_trans (Finset.le_sup' L_of (Finset.mem_univ i)) (le_max_right _ _))
      (norm_nonneg _))

private lemma dist_cocycle_le_pow {X U : Type*} [PseudoMetricSpace X]
    {f : X → U → X} {L : ℝ} (hL0 : 0 ≤ L)
    (hlip : ∀ (i : U) (x y : X), dist (f x i) (f y i) ≤ L * dist x y)
    (v : ℤ → U) (n : ℕ) (x y : X) :
    dist (cocycle f n v x) (cocycle f n v y) ≤ L ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycle_succ, cocycle_succ, pow_succ']
    calc
      dist (f (cocycle f n v x) (v n)) (f (cocycle f n v y) (v n))
          ≤ L * dist (cocycle f n v x) (cocycle f n v y) := hlip _ _ _
      _ ≤ L * (L ^ n * dist x y) := mul_le_mul_of_nonneg_left ih hL0
      _ = L * L ^ n * dist x y := by ring

private lemma exists_i0_run_in_window {U : Type*} [TopologicalSpace U] [DiscreteTopology U]
    {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} {i₀ : U} {m_min L_gap : ℕ}
    (hm_min : m_min ≤ mMinus i₀)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    (hgap : ∀ (a b : ℤ), a ≤ b → (∀ t ∈ Set.Icc a b, v t ≠ i₀) → (b - a + 1).toNat ≤ L_gap)
    {a b : ℤ} (hab : 2 * (m_min : ℤ) + (L_gap : ℤ) ≤ b - a + 1) :
    ∃ s : ℤ, a ≤ s ∧ s + (m_min : ℤ) - 1 ≤ b ∧
      ∀ t ∈ Set.Icc s (s + (m_min : ℤ) - 1), v t = i₀ := by
  classical
  have hex0 : ∃ d : ℕ, d ≤ L_gap ∧ v (a + (d : ℤ)) = i₀ := by
    by_contra! hall
    have hle := hgap a (a + (L_gap : ℤ)) (by omega) fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = a + (d : ℤ) := ⟨(t - a).toNat, by omega⟩
      exact hall d (by omega)
    omega
  let d₀ := Nat.find hex0
  have hd₀_le : d₀ ≤ L_gap := (Nat.find_spec hex0).1
  have hd₀_eq : v (a + (d₀ : ℤ)) = i₀ := (Nat.find_spec hex0).2
  by_cases hd₀_zero : d₀ = 0
  · have hva : v a = i₀ := by simpa [hd₀_zero] using hd₀_eq
    by_cases hrun_a : ∀ d : ℕ, d < m_min → v (a + (d : ℤ)) = i₀
    · refine ⟨a, le_rfl, by omega, fun t ht ↦ ?_⟩
      rw [Set.mem_Icc] at ht
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = a + (d : ℤ) := ⟨(t - a).toNat, by omega⟩
      exact hrun_a d (by omega)
    · push Not at hrun_a
      let p := Nat.find hrun_a
      have hp_lt : p < m_min := (Nat.find_spec hrun_a).1
      have hp_ne : v (a + (p : ℤ)) ≠ i₀ := (Nat.find_spec hrun_a).2
      have hex1 : ∃ d : ℕ, d ≤ L_gap ∧ v (a + (p : ℤ) + (d : ℤ)) = i₀ := by
        by_contra! hall
        have hle := hgap (a + (p : ℤ)) (a + (p : ℤ) + (L_gap : ℤ)) (by omega) fun t ht ↦ by
          rw [Set.mem_Icc] at ht
          obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = a + (p : ℤ) + (d : ℤ) :=
            ⟨(t - (a + (p : ℤ))).toNat, by omega⟩
          exact hall d (by omega)
        omega
      let d₁ := Nat.find hex1
      have hd₁_le : d₁ ≤ L_gap := (Nat.find_spec hex1).1
      have hd₁_eq : v (a + (p : ℤ) + (d₁ : ℤ)) = i₀ := (Nat.find_spec hex1).2
      have hd₁_pos : 0 < d₁ := by
        by_contra! hz
        have : d₁ = 0 := by omega
        rw [this, Nat.cast_zero, add_zero] at hd₁_eq
        exact hp_ne hd₁_eq
      let s : ℤ := a + (p : ℤ) + (d₁ : ℤ)
      have hs_prev : v (s - 1) ≠ i₀ := by
        have hidx : s - 1 = a + (p : ℤ) + ((d₁ - 1 : ℕ) : ℤ) := by
          dsimp [s]; omega
        rw [hidx]
        exact fun heq ↦ Nat.find_min hex1 (by omega : d₁ - 1 < d₁) ⟨by omega, heq⟩
      refine ⟨s, by omega, by omega, fun t ht ↦ ?_⟩
      rw [Set.mem_Icc] at ht
      by_contra hne
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s + (d : ℤ) := ⟨(t - s).toNat, by omega⟩
      have hex_end : ∃ q : ℕ, v (s + (q : ℤ)) ≠ i₀ := ⟨d, hne⟩
      let q := Nat.find hex_end
      have hq_ne : v (s + (q : ℤ)) ≠ i₀ := Nat.find_spec hex_end
      have hq_pos : 0 < q := by
        by_contra! hz
        have : q = 0 := by omega
        rw [this, Nat.cast_zero, add_zero] at hq_ne
        exact hq_ne hd₁_eq
      have hmin := runLengthSubshift_min_run_length hv (a := s) (b := s + (q : ℤ) - 1) (i := i₀)
        (by omega) (fun u hu ↦ by
          rw [Set.mem_Icc] at hu
          obtain ⟨r, rfl⟩ : ∃ r : ℕ, u = s + (r : ℤ) := ⟨(u - s).toNat, by omega⟩
          exact Classical.not_not.mp (Nat.find_min hex_end (by omega)))
        hs_prev (by
          have hidx : s + (q : ℤ) - 1 + 1 = s + (q : ℤ) := by ring
          rwa [hidx])
      have hq_le : q ≤ d := Nat.find_min' hex_end hne
      omega
  · let s : ℤ := a + (d₀ : ℤ)
    have hs_prev : v (s - 1) ≠ i₀ := by
      have hidx : s - 1 = a + ((d₀ - 1 : ℕ) : ℤ) := by dsimp [s]; omega
      rw [hidx]
      exact fun heq ↦ Nat.find_min hex0 (by omega : d₀ - 1 < d₀) ⟨by omega, heq⟩
    refine ⟨s, by omega, by omega, fun t ht ↦ ?_⟩
    rw [Set.mem_Icc] at ht
    by_contra hne
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s + (d : ℤ) := ⟨(t - s).toNat, by omega⟩
    have hex_end : ∃ q : ℕ, v (s + (q : ℤ)) ≠ i₀ := ⟨d, hne⟩
    let q := Nat.find hex_end
    have hq_ne : v (s + (q : ℤ)) ≠ i₀ := Nat.find_spec hex_end
    have hq_pos : 0 < q := by
      by_contra! hz
      have : q = 0 := by omega
      rw [this, Nat.cast_zero, add_zero] at hq_ne
      exact hq_ne hd₀_eq
    have hmin := runLengthSubshift_min_run_length hv (a := s) (b := s + (q : ℤ) - 1) (i := i₀)
      (by omega) (fun u hu ↦ by
        rw [Set.mem_Icc] at hu
        obtain ⟨r, rfl⟩ : ∃ r : ℕ, u = s + (r : ℤ) := ⟨(u - s).toNat, by omega⟩
        exact Classical.not_not.mp (Nat.find_min hex_end (by omega)))
      hs_prev (by
        have hidx : s + (q : ℤ) - 1 + 1 = s + (q : ℤ) := by ring
        rwa [hidx])
    have hq_le : q ≤ d := Nat.find_min' hex_end hne
    omega

private lemma iterate_ball_contract {E : Type*} [NormedAddCommGroup E]
    {X : Set E} {g : E → E} {xStar : E} {r L : ℝ} {n₀ : ℕ} (hL : 1 ≤ L) (hn₀ : 1 ≤ n₀)
    (hX_inv : MapsTo g X X)
    (hmap_n₀ : MapsTo (g^[n₀]) (Metric.ball xStar r) (Metric.ball xStar r))
    (hlip_n₀ : ∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
      dist (g^[n₀] x) (g^[n₀] y) ≤ (1 / 2 : ℝ) * dist x y)
    (hlip_1 : ∀ x ∈ X, ∀ y ∈ X, dist (g x) (g y) ≤ L * dist x y)
    (m : ℕ) {x y : E} (hxX : x ∈ X) (hyX : y ∈ X)
    (hx : x ∈ Metric.ball xStar r) (hy : y ∈ Metric.ball xStar r) :
    dist (g^[m] x) (g^[m] y) ≤ L ^ n₀ * (1 / 2 : ℝ) ^ (m / n₀) * dist x y := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : ∀ (q : ℕ) (z w : E), z ∈ Metric.ball xStar r → w ∈ Metric.ball xStar r →
      g^[q * n₀] z ∈ Metric.ball xStar r ∧
      dist (g^[q * n₀] z) (g^[q * n₀] w) ≤ (1 / 2 : ℝ) ^ q * dist z w := by
    intro q
    induction q with
    | zero =>
      intro z w hz _
      simp only [zero_mul, Function.iterate_zero, id_eq, pow_zero, one_mul]
      exact ⟨hz, le_rfl⟩
    | succ q ih =>
      intro z w hz hw
      obtain ⟨hzm, hzd⟩ := ih z w hz hw
      obtain ⟨hwm, _⟩ := ih w z hw hz
      have hsucc : (q + 1) * n₀ = n₀ + q * n₀ := by ring
      rw [hsucc, Function.iterate_add_apply, Function.iterate_add_apply]
      refine ⟨hmap_n₀ hzm, ?_⟩
      calc
        dist (g^[n₀] (g^[q * n₀] z)) (g^[n₀] (g^[q * n₀] w))
            ≤ (1 / 2 : ℝ) * dist (g^[q * n₀] z) (g^[q * n₀] w) := hlip_n₀ _ hzm _ hwm
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q * dist z w) :=
              mul_le_mul_of_nonneg_left hzd (by norm_num)
        _ = (1 / 2 : ℝ) ^ (q + 1) * dist z w := by rw [pow_succ']; ring
  have hrem_lip : ∀ (k : ℕ) (z w : E), z ∈ X → w ∈ X →
      dist (g^[k] z) (g^[k] w) ≤ L ^ k * dist z w := by
    intro k
    induction k with
    | zero => intro z w _ _; simp
    | succ k ih =>
      intro z w hz hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc
        dist (g (g^[k] z)) (g (g^[k] w))
            ≤ L * dist (g^[k] z) (g^[k] w) :=
              hlip_1 _ (hX_inv.iterate k hz) _ (hX_inv.iterate k hw)
        _ ≤ L * (L ^ k * dist z w) := mul_le_mul_of_nonneg_left (ih z w hz hw) hL0
        _ = L * L ^ k * dist z w := by ring
  let q := m / n₀
  let rem := m % n₀
  have hmq : m = rem + q * n₀ := by
    dsimp [q, rem]
    rw [mul_comm, Nat.add_comm]
    exact (Nat.div_add_mod m n₀).symm
  conv_lhs => rw [hmq, Function.iterate_add_apply, Function.iterate_add_apply]
  have hrem_lt : rem < n₀ := Nat.mod_lt m (by omega)
  calc
    dist (g^[rem] (g^[q * n₀] x)) (g^[rem] (g^[q * n₀] y))
        ≤ L ^ rem * dist (g^[q * n₀] x) (g^[q * n₀] y) :=
          hrem_lip rem _ _ (hX_inv.iterate _ hxX) (hX_inv.iterate _ hyX)
    _ ≤ L ^ n₀ * ((1 / 2 : ℝ) ^ q * dist x y) :=
          mul_le_mul (pow_le_pow_right₀ hL hrem_lt.le) (h1 q x y hx hy).2
            dist_nonneg (pow_nonneg hL0 _)
    _ = L ^ n₀ * (1 / 2 : ℝ) ^ q * dist x y := by ring

private lemma cocycle_eq_fiberMap_iterate {X U : Type*} (f : X → U → X) {u : ℤ → U} {i : U}
    {n : ℕ} (hu : ∀ m < n, u (m : ℤ) = i) (x : X) :
    cocycle f n u x = (fiberMap f i)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cocycle_succ, Function.iterate_succ_apply', ih fun m hm ↦ hu m (Nat.lt_succ_of_lt hm),
      hu n (Nat.lt_succ_self n), fiberMap_apply]

private noncomputable def nextI0RunStart {U : Type*} (v : ℤ → U) (i₀ : U) (m_min : ℕ)
    (s₀ : ℤ) : ℤ := by
  classical
  exact if hsw : ∃ d : ℕ, v (s₀ + (m_min : ℤ) + (d : ℤ)) ≠ i₀ then
    let e : ℤ := s₀ + (m_min : ℤ) + (Nat.find hsw : ℤ)
    if hret : ∃ q : ℕ, v (e + 1 + (q : ℤ)) = i₀ then
      e + 1 + (Nat.find hret : ℤ)
    else
      s₀ + (m_min : ℤ)
  else
    s₀ + (m_min : ℤ)

private lemma nextI0RunStart_spec {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (i0_idx : Fin (h.numAttractors i₀))
    {r L : ℝ} {hn₀ M₁ m_min L_gap : ℕ}
    (hL1 : 1 ≤ L) (hn₀1 : 1 ≤ hn₀) (hm_ge2 : 2 ≤ m_min) (hM₁_le : M₁ ≤ m_min)
    (hmap_n₀ : MapsTo ((F i₀)^[hn₀])
      (Metric.ball (h.attractor i₀ i0_idx) r) (Metric.ball (h.attractor i₀ i0_idx) r))
    (hlip_n₀ : ∀ x ∈ Metric.ball (h.attractor i₀ i0_idx) r,
      ∀ y ∈ Metric.ball (h.attractor i₀ i0_idx) r,
        dist ((F i₀)^[hn₀] x) ((F i₀)^[hn₀] y) ≤ (1 / 2 : ℝ) * dist x y)
    (hlip_X : ∀ (i : U), ∀ x ∈ X, ∀ y ∈ X, dist (F i x) (F i y) ≤ L * dist x y)
    (hM₁ : ∀ m ≥ M₁, ∀ x ∈ X, dist ((F i₀)^[m] x) (h.attractor i₀ i0_idx) < r)
    (hcycle_half : (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * L ^ (M₁ + hn₀ + L_gap) ≤ 1 / 2)
    {mMinus : U → ℕ} {mPlus : U → WithTop ℕ} (hmMin : m_min ≤ mMinus i₀)
    {v : ℤ → U} (hv : v ∈ runLengthSubshift mMinus mPlus)
    (hgap : ∀ (a b : ℤ), a ≤ b → (∀ t ∈ Set.Icc a b, v t ≠ i₀) → (b - a + 1).toNat ≤ L_gap)
    {s₀ : ℤ} (hs₀ : ∀ t ∈ Set.Icc s₀ (s₀ + (m_min : ℤ) - 1), v t = i₀) :
    let s₁ := nextI0RunStart v i₀ m_min s₀
    let p₀ := s₀ + (M₁ : ℤ)
    let p₁ := s₁ + (M₁ : ℤ)
    s₀ + (m_min : ℤ) ≤ s₁ ∧
    (∀ t ∈ Set.Icc s₁ (s₁ + (m_min : ℤ) - 1), v t = i₀) ∧
    (∀ y : X, (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) y).1 ∈
      Metric.ball (h.attractor i₀ i0_idx) r) ∧
    ∀ (y₁ y₂ : X),
      y₁.1 ∈ Metric.ball (h.attractor i₀ i0_idx) r →
      y₂.1 ∈ Metric.ball (h.attractor i₀ i0_idx) r →
      dist (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) y₁)
        (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) y₂) ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by
  classical
  let xStar : E := h.attractor i₀ i0_idx
  have hL0 : 0 ≤ L := by linarith
  have hlip_dom : ∀ (i : U) (x y : X), dist (h.domainMap x i) (h.domainMap y i) ≤ L * dist x y :=
    fun i x y ↦ hlip_X i x.1 x.2 y.1 y.2
  dsimp only [nextI0RunStart]
  split_ifs with hsw hret
  · set e : ℤ := s₀ + (m_min : ℤ) + (Nat.find hsw : ℤ)
    have he_ne : v e ≠ i₀ := Nat.find_spec hsw
    have he_run : ∀ t ∈ Set.Icc s₀ (e - 1), v t = i₀ := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_cases hlt : t ≤ s₀ + (m_min : ℤ) - 1
      · exact hs₀ t (Set.mem_Icc.mpr ⟨ht.1, hlt⟩)
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s₀ + (m_min : ℤ) + (d : ℤ) :=
          ⟨(t - (s₀ + (m_min : ℤ))).toNat, by omega⟩
        exact Classical.not_not.mp (Nat.find_min hsw (by omega))
    set q := Nat.find hret
    set s₁ : ℤ := e + 1 + (q : ℤ)
    have hs₁_eq : v s₁ = i₀ := Nat.find_spec hret
    have hgap_seg : ∀ t ∈ Set.Icc e (s₁ - 1), v t ≠ i₀ := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_cases hte : t = e
      · rw [hte]; exact he_ne
      · obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = e + 1 + (u : ℤ) := ⟨(t - (e + 1)).toNat, by omega⟩
        exact Nat.find_min hret (by omega)
    have hgap_len : (s₁ - e).toNat ≤ L_gap := by
      have h1 := hgap e (s₁ - 1) (by omega) hgap_seg; omega
    have hs₁_prev : v (s₁ - 1) ≠ i₀ := hgap_seg (s₁ - 1) (Set.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hs₁_run : ∀ t ∈ Set.Icc s₁ (s₁ + (m_min : ℤ) - 1), v t = i₀ := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_contra hne
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s₁ + (d : ℤ) := ⟨(t - s₁).toNat, by omega⟩
      have hex_end : ∃ u : ℕ, v (s₁ + (u : ℤ)) ≠ i₀ := ⟨d, hne⟩
      let u := Nat.find hex_end
      have hu_ne : v (s₁ + (u : ℤ)) ≠ i₀ := Nat.find_spec hex_end
      have hu_pos : 0 < u := by
        by_contra! hz; have : u = 0 := by omega
        rw [this, Nat.cast_zero, add_zero] at hu_ne; exact hu_ne hs₁_eq
      have hmin := runLengthSubshift_min_run_length hv (a := s₁) (b := s₁ + (u : ℤ) - 1) (i := i₀)
        (by omega) (fun w hw ↦ by
          rw [Set.mem_Icc] at hw
          obtain ⟨r, rfl⟩ : ∃ r : ℕ, w = s₁ + (r : ℤ) := ⟨(w - s₁).toNat, by omega⟩
          exact Classical.not_not.mp (Nat.find_min hex_end (by omega)))
        hs₁_prev (by
          have hidx : s₁ + (u : ℤ) - 1 + 1 = s₁ + (u : ℤ) := by ring
          rwa [hidx])
      have hu_le : u ≤ d := Nat.find_min' hex_end hne
      omega
    let p₀ : ℤ := s₀ + (M₁ : ℤ)
    let p₁ : ℤ := s₁ + (M₁ : ℤ)
    have hp_pull : ∀ y : X,
        (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) y).1 ∈ Metric.ball xStar r := by
      intro y
      have hsum_p : (p₁ - p₀).toNat = M₁ + (s₁ - p₀).toNat := by dsimp [p₀, p₁]; omega
      have hsh_p : shift ((s₁ - p₀).toNat : ℤ) (shift p₀ v) = shift s₁ v := by
        rw [← shift_add]; congr 1; dsimp [p₀]; omega
      rw [hsum_p, cocycle_add, hsh_p, Metric.mem_ball]
      have hconst : ∀ m < M₁, shift s₁ v (m : ℤ) = i₀ := fun m hm ↦ by
        rw [shift_apply]; exact hs₁_run (s₁ + (m : ℤ)) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
      exact hM₁ M₁ le_rfl _ (cocycle h.domainMap (s₁ - p₀).toNat (shift p₀ v) y).2
    refine ⟨by omega, hs₁_run, hp_pull, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    let L₁ : ℕ := (e - p₀).toNat
    let L₂ : ℕ := (s₁ - e).toNat
    have hL₁_ge : m_min - M₁ ≤ L₁ := by dsimp [L₁, p₀]; omega
    have hsum_12 : (s₁ - p₀).toNat = L₂ + L₁ := by dsimp [L₁, L₂, p₀]; omega
    have hsum_all : (p₁ - p₀).toNat = M₁ + (L₂ + L₁) := by
      have : (p₁ - p₀).toNat = M₁ + (s₁ - p₀).toNat := by dsimp [p₀, p₁]; omega
      omega
    have hsh_1 : shift (L₁ : ℤ) (shift p₀ v) = shift e v := by
      rw [← shift_add]; congr 1; dsimp [L₁, p₀]; omega
    have hsh_2 : shift (L₂ : ℤ) (shift e v) = shift s₁ v := by
      rw [← shift_add]; congr 1; dsimp [L₂]; omega
    have hsh_12 : shift ((L₂ + L₁ : ℕ) : ℤ) (shift p₀ v) = shift s₁ v := by
      rw [← shift_add]; congr 1; dsimp [L₁, L₂, p₀]; omega
    have hcoc_e : ∀ y : X, (cocycle h.domainMap L₁ (shift p₀ v) y).1 = (F i₀)^[L₁] y.1 := by
      intro y
      have hconst : ∀ m < L₁, shift p₀ v (m : ℤ) = i₀ := fun m hm ↦ by
        rw [shift_apply]
        exact he_run (p₀ + (m : ℤ)) (Set.mem_Icc.mpr ⟨by dsimp [p₀]; omega, by omega⟩)
      rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
    dsimp only [p₀] at hsh_1 hsh_12
    rw [hsum_all, cocycle_add, cocycle_add, cocycle_add, cocycle_add, hsh_1, hsh_12]
    have hd_e : dist (cocycle h.domainMap L₁ (shift p₀ v) y₁)
        (cocycle h.domainMap L₁ (shift p₀ v) y₂) ≤
        L ^ hn₀ * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * dist y₁ y₂ := by
      rw [Subtype.dist_eq, hcoc_e y₁, hcoc_e y₂]
      have hcontr := iterate_ball_contract hL1 hn₀1 (h.mapsTo_domain i₀) hmap_n₀ hlip_n₀
        (hlip_X i₀) L₁ y₁.2 y₂.2 hy₁ hy₂
      rw [← Subtype.dist_eq] at hcontr
      have hpow_half : (1 / 2 : ℝ) ^ (L₁ / hn₀) ≤ (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right hL₁_ge)
      calc
        dist ((F i₀)^[L₁] y₁.1) ((F i₀)^[L₁] y₂.1)
            ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ (L₁ / hn₀) * dist y₁ y₂ := hcontr
        _ ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * dist y₁ y₂ := by gcongr
    have hd_s₁ : dist (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₁))
        (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₂)) ≤
        L ^ L_gap * (L ^ hn₀ * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * dist y₁ y₂) := by
      calc
        dist (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₁))
            (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₂))
            ≤ L ^ L₂ * dist (cocycle h.domainMap L₁ (shift p₀ v) y₁)
                (cocycle h.domainMap L₁ (shift p₀ v) y₂) :=
              dist_cocycle_le_pow hL0 hlip_dom (shift e v) L₂ _ _
        _ ≤ L ^ L_gap * (L ^ hn₀ * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * dist y₁ y₂) := by
              gcongr
    calc
      dist (cocycle h.domainMap M₁ (shift s₁ v)
            (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₁)))
          (cocycle h.domainMap M₁ (shift s₁ v)
            (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₂)))
          ≤ L ^ M₁ *
              dist (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₁))
                (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift p₀ v) y₂)) :=
            dist_cocycle_le_pow hL0 hlip_dom (shift s₁ v) M₁ _ _
      _ ≤ L ^ M₁ *
            (L ^ L_gap * (L ^ hn₀ * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * dist y₁ y₂)) :=
            mul_le_mul_of_nonneg_left hd_s₁ (by positivity)
      _ = ((1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * L ^ (M₁ + hn₀ + L_gap)) * dist y₁ y₂ := by
            rw [pow_add, pow_add]; ring
      _ ≤ (1 / 2 : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_right hcycle_half dist_nonneg
  · exfalso
    set e : ℤ := s₀ + (m_min : ℤ) + (Nat.find hsw : ℤ)
    have hle := hgap e (e + (L_gap : ℤ)) (by omega) fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = e + (u : ℤ) := ⟨(t - e).toNat, by omega⟩
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simpa using Nat.find_spec hsw
      · have hidx : e + (u : ℤ) = e + 1 + ((u - 1 : ℕ) : ℤ) := by omega
        rw [hidx]; exact fun heq ↦ hret ⟨u - 1, heq⟩
    omega
  · have hall_i₀ : ∀ t : ℤ, s₀ ≤ t → v t = i₀ := by
      intro t ht
      by_cases hlt : t ≤ s₀ + (m_min : ℤ) - 1
      · exact hs₀ t (Set.mem_Icc.mpr ⟨ht, hlt⟩)
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s₀ + (m_min : ℤ) + (d : ℤ) :=
          ⟨(t - (s₀ + (m_min : ℤ))).toNat, by omega⟩
        by_contra hne; exact hsw ⟨d, hne⟩
    let p₀ : ℤ := s₀ + (M₁ : ℤ)
    let p₁ : ℤ := s₀ + (m_min : ℤ) + (M₁ : ℤ)
    have hdiff_eq : (p₁ - p₀).toNat = m_min := by dsimp [p₀, p₁]; omega
    rw [hdiff_eq]
    have hcoc_m : ∀ y : X, (cocycle h.domainMap m_min (shift p₀ v) y).1 = (F i₀)^[m_min] y.1 := by
      intro y
      have hconst : ∀ m < m_min, shift p₀ v (m : ℤ) = i₀ := fun m hm ↦ by
        rw [shift_apply]; exact hall_i₀ (p₀ + (m : ℤ)) (by dsimp [p₀]; omega)
      rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
    have hm_ball : ∀ y : X, (cocycle h.domainMap m_min (shift p₀ v) y).1 ∈ Metric.ball xStar r := by
      intro y; rw [Metric.mem_ball, hcoc_m y]; exact hM₁ m_min hM₁_le y.1 y.2
    refine ⟨by omega, fun t ht ↦ hall_i₀ t (le_trans (by omega) (Set.mem_Icc.mp ht).1),
      hm_ball, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    rw [Subtype.dist_eq, hcoc_m y₁, hcoc_m y₂]
    have hcontr := iterate_ball_contract hL1 hn₀1 (h.mapsTo_domain i₀) hmap_n₀ hlip_n₀
      (hlip_X i₀) m_min y₁.2 y₂.2 hy₁ hy₂
    rw [← Subtype.dist_eq] at hcontr
    have h1 : (1 : ℝ) ≤ L ^ (M₁ + L_gap) := one_le_pow₀ hL1
    have hpow_m : (1 / 2 : ℝ) ^ (m_min / hn₀) ≤ (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (Nat.sub_le _ _))
    have hhalf2 : L ^ hn₀ * (1 / 2 : ℝ) ^ (m_min / hn₀) ≤ 1 / 2 := by
      calc
        L ^ hn₀ * (1 / 2 : ℝ) ^ (m_min / hn₀)
            ≤ L ^ (M₁ + hn₀ + L_gap) * (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) :=
              mul_le_mul (pow_le_pow_right₀ hL1 (by omega)) hpow_m
                (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * L ^ (M₁ + hn₀ + L_gap) := by ring
        _ ≤ 1 / 2 := hcycle_half
    calc
      dist ((F i₀)^[m_min] y₁.1) ((F i₀)^[m_min] y₂.1)
          ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ (m_min / hn₀) * dist y₁ y₂ := hcontr
      _ ≤ (1 / 2 : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_right hhalf2 dist_nonneg

private lemma cocycle_sub_nextI0RunStart_contract {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U]
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (i0_idx : Fin (h.numAttractors i₀))
    {r L : ℝ} {hn₀ m_min L_gap : ℕ}
    (hL1 : 1 ≤ L) (hn₀1 : 1 ≤ hn₀)
    (hmap_n₀ : MapsTo ((F i₀)^[hn₀])
      (Metric.ball (h.attractor i₀ i0_idx) r) (Metric.ball (h.attractor i₀ i0_idx) r))
    (hlip_n₀ : ∀ x ∈ Metric.ball (h.attractor i₀ i0_idx) r,
      ∀ y ∈ Metric.ball (h.attractor i₀ i0_idx) r,
        dist ((F i₀)^[hn₀] x) ((F i₀)^[hn₀] y) ≤ (1 / 2 : ℝ) * dist x y)
    (hlip_X : ∀ (i : U), ∀ x ∈ X, ∀ y ∈ X, dist (F i x) (F i y) ≤ L * dist x y)
    {v : ℤ → U}
    (hgap : ∀ (a b : ℤ), a ≤ b → (∀ t ∈ Set.Icc a b, v t ≠ i₀) → (b - a + 1).toNat ≤ L_gap)
    {s₀ s_start u : ℤ} (hs₀_le : s₀ ≤ s_start) (hs_le_end : s_start ≤ s₀ + (m_min : ℤ))
    (hs₀ : ∀ t ∈ Set.Icc s₀ (s₀ + (m_min : ℤ) - 1), v t = i₀)
    (hsu : s_start ≤ u) (hu_le : u ≤ nextI0RunStart v i₀ m_min s₀)
    {w₁ w₂ : X}
    (hw₁ : w₁.1 ∈ Metric.ball (h.attractor i₀ i0_idx) r)
    (hw₂ : w₂.1 ∈ Metric.ball (h.attractor i₀ i0_idx) r) :
    dist (cocycle h.domainMap (u - s_start).toNat (shift s_start v) w₁)
      (cocycle h.domainMap (u - s_start).toNat (shift s_start v) w₂) ≤
      L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ (((u - s_start).toNat - L_gap) / hn₀) * dist w₁ w₂ := by
  classical
  have hL0 : 0 ≤ L := by linarith
  have hlip_dom : ∀ (i : U) (x y : X), dist (h.domainMap x i) (h.domainMap y i) ≤ L * dist x y :=
    fun i x y ↦ hlip_X i x.1 x.2 y.1 y.2
  dsimp only [nextI0RunStart] at hu_le
  split_ifs at hu_le with hsw hret
  · set e : ℤ := s₀ + (m_min : ℤ) + (Nat.find hsw : ℤ)
    have he_ne : v e ≠ i₀ := Nat.find_spec hsw
    have he_run : ∀ t ∈ Set.Icc s₀ (e - 1), v t = i₀ := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_cases hlt : t ≤ s₀ + (m_min : ℤ) - 1
      · exact hs₀ t (Set.mem_Icc.mpr ⟨ht.1, hlt⟩)
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s₀ + (m_min : ℤ) + (d : ℤ) :=
          ⟨(t - (s₀ + (m_min : ℤ))).toNat, by omega⟩
        exact Classical.not_not.mp (Nat.find_min hsw (by omega))
    set q := Nat.find hret
    set s₁ : ℤ := e + 1 + (q : ℤ)
    have hgap_seg : ∀ t ∈ Set.Icc e (s₁ - 1), v t ≠ i₀ := by
      intro t ht; rw [Set.mem_Icc] at ht
      by_cases hte : t = e
      · rw [hte]; exact he_ne
      · obtain ⟨w, rfl⟩ : ∃ w : ℕ, t = e + 1 + (w : ℤ) := ⟨(t - (e + 1)).toNat, by omega⟩
        exact Nat.find_min hret (by omega)
    have hgap_len : (s₁ - e).toNat ≤ L_gap := by
      have h1 := hgap e (s₁ - 1) (by omega) hgap_seg; omega
    by_cases hue : u ≤ e
    · let d : ℕ := (u - s_start).toNat
      have hcoc_u : ∀ y : X, (cocycle h.domainMap d (shift s_start v) y).1 = (F i₀)^[d] y.1 := by
        intro y
        have hconst : ∀ m < d, shift s_start v (m : ℤ) = i₀ := fun m hm ↦ by
          rw [shift_apply]
          exact he_run (s_start + (m : ℤ)) (Set.mem_Icc.mpr ⟨by omega, by dsimp [d] at hm; omega⟩)
        rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
      rw [Subtype.dist_eq, hcoc_u w₁, hcoc_u w₂]
      have hcontr := iterate_ball_contract hL1 hn₀1 (h.mapsTo_domain i₀) hmap_n₀ hlip_n₀
        (hlip_X i₀) d w₁.2 w₂.2 hw₁ hw₂
      rw [← Subtype.dist_eq] at hcontr
      have hpow_L : L ^ hn₀ ≤ L ^ (hn₀ + L_gap) := pow_le_pow_right₀ hL1 (by omega)
      have hpow_half : (1 / 2 : ℝ) ^ (d / hn₀) ≤ (1 / 2 : ℝ) ^ ((d - L_gap) / hn₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (Nat.sub_le d L_gap))
      calc
        dist ((F i₀)^[d] w₁.1) ((F i₀)^[d] w₂.1)
            ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ (d / hn₀) * dist w₁ w₂ := hcontr
        _ ≤ L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ ((d - L_gap) / hn₀) * dist w₁ w₂ := by gcongr
    · push Not at hue
      let L₁ : ℕ := (e - s_start).toNat
      let L₂ : ℕ := (u - e).toNat
      have hsum : (u - s_start).toNat = L₂ + L₁ := by dsimp [L₁, L₂]; omega
      have hL₂_le : L₂ ≤ L_gap := by dsimp [L₂]; omega
      have hsub_le : (u - s_start).toNat - L_gap ≤ L₁ := by dsimp [L₁]; omega
      have hsh : shift (L₁ : ℤ) (shift s_start v) = shift e v := by
        rw [← shift_add]; congr 1; dsimp [L₁]; omega
      have hcoc_e : ∀ y : X, (cocycle h.domainMap L₁ (shift s_start v) y).1 = (F i₀)^[L₁] y.1 := by
        intro y
        have hconst : ∀ m < L₁, shift s_start v (m : ℤ) = i₀ := fun m hm ↦ by
          rw [shift_apply]
          exact he_run (s_start + (m : ℤ)) (Set.mem_Icc.mpr ⟨by omega, by dsimp [L₁] at hm; omega⟩)
        rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
      rw [hsum, cocycle_add, cocycle_add, hsh]
      have hd_e : dist (cocycle h.domainMap L₁ (shift s_start v) w₁)
          (cocycle h.domainMap L₁ (shift s_start v) w₂) ≤
          L ^ hn₀ * (1 / 2 : ℝ) ^ ((L₂ + L₁ - L_gap) / hn₀) * dist w₁ w₂ := by
        rw [Subtype.dist_eq, hcoc_e w₁, hcoc_e w₂]
        have hcontr := iterate_ball_contract hL1 hn₀1 (h.mapsTo_domain i₀) hmap_n₀ hlip_n₀
          (hlip_X i₀) L₁ w₁.2 w₂.2 hw₁ hw₂
        rw [← Subtype.dist_eq] at hcontr
        rw [hsum] at hsub_le
        have hpow_half : (1 / 2 : ℝ) ^ (L₁ / hn₀) ≤
            (1 / 2 : ℝ) ^ ((L₂ + L₁ - L_gap) / hn₀) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right hsub_le)
        calc
          dist ((F i₀)^[L₁] w₁.1) ((F i₀)^[L₁] w₂.1)
              ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ (L₁ / hn₀) * dist w₁ w₂ := hcontr
          _ ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ ((L₂ + L₁ - L_gap) / hn₀) * dist w₁ w₂ := by
                gcongr
      calc
        dist (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift s_start v) w₁))
            (cocycle h.domainMap L₂ (shift e v) (cocycle h.domainMap L₁ (shift s_start v) w₂))
            ≤ L ^ L₂ * dist (cocycle h.domainMap L₁ (shift s_start v) w₁)
                (cocycle h.domainMap L₁ (shift s_start v) w₂) :=
              dist_cocycle_le_pow hL0 hlip_dom (shift e v) L₂ _ _
        _ ≤ L ^ L_gap *
              (L ^ hn₀ * (1 / 2 : ℝ) ^ ((L₂ + L₁ - L_gap) / hn₀) * dist w₁ w₂) := by
              gcongr
        _ = L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ ((L₂ + L₁ - L_gap) / hn₀) *
              dist w₁ w₂ := by rw [pow_add]; ring
  · exfalso
    set e : ℤ := s₀ + (m_min : ℤ) + (Nat.find hsw : ℤ)
    have hle := hgap e (e + (L_gap : ℤ)) (by omega) fun t ht ↦ by
      rw [Set.mem_Icc] at ht
      obtain ⟨w, rfl⟩ : ∃ w : ℕ, t = e + (w : ℤ) := ⟨(t - e).toNat, by omega⟩
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simpa using Nat.find_spec hsw
      · have hidx : e + (w : ℤ) = e + 1 + ((w - 1 : ℕ) : ℤ) := by omega
        rw [hidx]; exact fun heq ↦ hret ⟨w - 1, heq⟩
    omega
  · have hall_i₀ : ∀ t : ℤ, s₀ ≤ t → v t = i₀ := by
      intro t ht
      by_cases hlt : t ≤ s₀ + (m_min : ℤ) - 1
      · exact hs₀ t (Set.mem_Icc.mpr ⟨ht, hlt⟩)
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = s₀ + (m_min : ℤ) + (d : ℤ) :=
          ⟨(t - (s₀ + (m_min : ℤ))).toNat, by omega⟩
        by_contra hne; exact hsw ⟨d, hne⟩
    let d : ℕ := (u - s_start).toNat
    have hcoc_u : ∀ y : X, (cocycle h.domainMap d (shift s_start v) y).1 = (F i₀)^[d] y.1 := by
      intro y
      have hconst : ∀ m < d, shift s_start v (m : ℤ) = i₀ := fun m hm ↦ by
        rw [shift_apply]; exact hall_i₀ (s_start + (m : ℤ)) (by omega)
      rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
    rw [Subtype.dist_eq, hcoc_u w₁, hcoc_u w₂]
    have hcontr := iterate_ball_contract hL1 hn₀1 (h.mapsTo_domain i₀) hmap_n₀ hlip_n₀
      (hlip_X i₀) d w₁.2 w₂.2 hw₁ hw₂
    rw [← Subtype.dist_eq] at hcontr
    have hpow_L : L ^ hn₀ ≤ L ^ (hn₀ + L_gap) := pow_le_pow_right₀ hL1 (by omega)
    have hpow_half : (1 / 2 : ℝ) ^ (d / hn₀) ≤ (1 / 2 : ℝ) ^ ((d - L_gap) / hn₀) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (Nat.sub_le d L_gap))
    calc
      dist ((F i₀)^[d] w₁.1) ((F i₀)^[d] w₂.1)
          ≤ L ^ hn₀ * (1 / 2 : ℝ) ^ (d / hn₀) * dist w₁ w₂ := hcontr
      _ ≤ L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ ((d - L_gap) / hn₀) * dist w₁ w₂ := by gcongr

private lemma uniform_pullback_diam_tendsto_zero {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (hnum : h.numAttractors i₀ = 1)
    (hattr_lim : Tendsto
      (fun m : ℕ ↦ asymHausdorffDist ((F i₀)^[m] '' X) {h.attractor i₀ ⟨0, by omega⟩})
      atTop (nhds 0))
    (L_gap : ℕ) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ {mMinus : U → ℕ} {mPlus : U → WithTop ℕ},
        m_min ≤ mMinus i₀ →
        ∀ {v : ℤ → U}, v ∈ runLengthSubshift mMinus mPlus →
        (∀ (a b : ℤ), a ≤ b → (∀ t ∈ Set.Icc a b, v t ≠ i₀) → (b - a + 1).toNat ≤ L_gap) →
        ∀ δ > 0, ∃ N : ℕ, ∀ (k : ℤ) (n : ℕ), N ≤ n → ∀ y₁ y₂ : X,
          dist (cocycle h.domainMap n (shift (k - (n : ℤ)) v) y₁)
            (cocycle h.domainMap n (shift (k - (n : ℤ)) v) y₂) < δ := by
  let i0_idx : Fin (h.numAttractors i₀) := ⟨0, by omega⟩
  let xStar : E := h.attractor i₀ i0_idx
  obtain ⟨r, hn₀, hr0, hn₀1, hcont_n₀⟩ :=
    exists_ball_iterate_contracting (h.hyperbolic i₀ i0_idx) (ρ := 1 / 2)
      (by norm_num) (by norm_num)
  obtain ⟨hmap_n₀, _, hlip_n₀_norm, _⟩ := hcont_n₀ hn₀ le_rfl
  have hlip_n₀ : ∀ x ∈ Metric.ball xStar r, ∀ y ∈ Metric.ball xStar r,
      dist ((F i₀)^[hn₀] x) ((F i₀)^[hn₀] y) ≤ (1 / 2 : ℝ) * dist x y := by
    intro x hx y hy
    simpa [dist_eq_norm] using hlip_n₀_norm x hx y hy
  obtain ⟨L, hL1, hlip_X⟩ := exists_common_lipschitz_on_X h
  have hlip_dom : ∀ (i : U) (x y : X), dist (h.domainMap x i) (h.domainMap y i) ≤ L * dist x y :=
    fun i x y ↦ hlip_X i x.1 x.2 y.1 y.2
  have hL0 : 0 ≤ L := by linarith
  have hunif_attr := (tendsto_asymHausdorffDist_singleton_iff h.nonempty_domain
    h.isCompact_domain (h.contDiff i₀).continuous xStar).mp hattr_lim
  obtain ⟨M₁, hM₁⟩ := hunif_attr r hr0
  let B_pad : ℕ := M₁ + hn₀ + L_gap
  have ht_q : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q * L ^ B_pad) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (L ^ B_pad)
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp ht_q (1 / 2 : ℝ) (by norm_num)
  have hQ_bound : (1 / 2 : ℝ) ^ Q * L ^ B_pad ≤ 1 / 2 := by
    have := hQ Q le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this.le
  let m_min : ℕ := max 2 (M₁ + max Q 1 * hn₀)
  have hm_ge2 : 2 ≤ m_min := le_max_left 2 _
  have hm_sub_ge : max Q 1 * hn₀ ≤ m_min - M₁ := by
    have := le_max_right 2 (M₁ + max Q 1 * hn₀); omega
  have hM₁_le_m : M₁ ≤ m_min := by
    have := le_max_right 2 (M₁ + max Q 1 * hn₀); omega
  have hhn₀_le_m : hn₀ ≤ m_min :=
    le_trans (Nat.le_mul_of_pos_left hn₀
      (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1))))
      (le_trans hm_sub_ge (Nat.sub_le m_min M₁))
  have hm_geQ : Q ≤ (m_min - M₁) / hn₀ :=
    le_trans (le_max_left Q 1) ((Nat.le_div_iff_mul_le (by omega)).mpr hm_sub_ge)
  have hcycle_half : (1 / 2 : ℝ) ^ ((m_min - M₁) / hn₀) * L ^ B_pad ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_geQ) (by positivity)) hQ_bound
  refine ⟨m_min, hm_ge2, fun {mMinus} {mPlus} hmMin {v} hv hgap δ hδ ↦ ?_⟩
  let C_end : ℝ := L ^ (m_min + L_gap) * (2 * r)
  have ht_r : Tendsto (fun R : ℕ ↦ (1 / 2 : ℝ) ^ R * C_end) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const C_end
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp ht_r δ hδ
  have hR_lt : (1 / 2 : ℝ) ^ R * C_end < δ := by
    have := hR R le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  let step : ℤ → ℤ := nextI0RunStart v i₀ m_min
  let chk : ℤ → ℤ := fun p ↦ step (p - (M₁ : ℤ)) + (M₁ : ℤ)
  have hchk_all : ∀ s₀ : ℤ,
      (∀ t ∈ Set.Icc s₀ (s₀ + (m_min : ℤ) - 1), v t = i₀) →
      let p₀ := s₀ + (M₁ : ℤ)
      let s₁ := step s₀
      s₀ + (m_min : ℤ) ≤ s₁ ∧
      (∀ t ∈ Set.Icc s₁ (s₁ + (m_min : ℤ) - 1), v t = i₀) ∧
      chk p₀ = s₁ + (M₁ : ℤ) ∧
      (∀ y : X, (cocycle h.domainMap (chk p₀ - p₀).toNat (shift p₀ v) y).1 ∈ Metric.ball xStar r) ∧
      ∀ (y₁ y₂ : X), y₁.1 ∈ Metric.ball xStar r → y₂.1 ∈ Metric.ball xStar r →
        dist (cocycle h.domainMap (chk p₀ - p₀).toNat (shift p₀ v) y₁)
          (cocycle h.domainMap (chk p₀ - p₀).toNat (shift p₀ v) y₂) ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by
    intro s₀ hs₀
    have hsp := nextI0RunStart_spec h i0_idx hL1 hn₀1 hm_ge2 hM₁_le_m hmap_n₀ hlip_n₀ hlip_X
      hM₁ hcycle_half hmMin hv hgap hs₀
    have hchk_eq : chk (s₀ + (M₁ : ℤ)) = step s₀ + (M₁ : ℤ) := by
      dsimp [chk, step]; congr 2; omega
    refine ⟨hsp.1, hsp.2.1, hchk_eq, ?_, ?_⟩
    · intro y; rw [hchk_eq]; exact hsp.2.2.1 y
    · intro y₁ y₂ hy₁ hy₂; rw [hchk_eq]; exact hsp.2.2.2 y₁ y₂ hy₁ hy₂
  let M_lag : ℕ := M₁ + L_gap
  have hseg_chk : ∀ (s₀ u : ℤ),
      (∀ t ∈ Set.Icc s₀ (s₀ + (m_min : ℤ) - 1), v t = i₀) →
      s₀ + (M₁ : ℤ) ≤ u → u ≤ chk (s₀ + (M₁ : ℤ)) →
      ∀ (w₁ w₂ : X), w₁.1 ∈ Metric.ball xStar r → w₂.1 ∈ Metric.ball xStar r →
        dist (cocycle h.domainMap (u - (s₀ + (M₁ : ℤ))).toNat (shift (s₀ + (M₁ : ℤ)) v) w₁)
          (cocycle h.domainMap (u - (s₀ + (M₁ : ℤ))).toNat (shift (s₀ + (M₁ : ℤ)) v) w₂) ≤
          L ^ B_pad * (1 / 2 : ℝ) ^ (((u - (s₀ + (M₁ : ℤ))).toNat - M_lag) / hn₀) *
            dist w₁ w₂ := by
    intro s₀ u hs₀ hpu huchk w₁ w₂ hw₁ hw₂
    let p₀ : ℤ := s₀ + (M₁ : ℤ)
    let s₁ : ℤ := step s₀
    have hchk_eq : chk p₀ = s₁ + (M₁ : ℤ) := by dsimp [chk, p₀, s₁, step]; congr 2; omega
    rw [hchk_eq] at huchk
    by_cases hus₁ : u ≤ s₁
    · have hseg := cocycle_sub_nextI0RunStart_contract h i0_idx hL1 hn₀1 hmap_n₀ hlip_n₀ hlip_X
        hgap (by omega) (by omega) hs₀ hpu hus₁ hw₁ hw₂
      have hL_le : L ^ (hn₀ + L_gap) ≤ L ^ B_pad := pow_le_pow_right₀ hL1 (by dsimp [B_pad]; omega)
      have hpow_le :
          (1 / 2 : ℝ) ^ (((u - p₀).toNat - L_gap) / hn₀) ≤
            (1 / 2 : ℝ) ^ (((u - p₀).toNat - M_lag) / hn₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.div_le_div_right (Nat.sub_le_sub_left (by dsimp [M_lag]; omega) _))
      calc
        dist (cocycle h.domainMap (u - p₀).toNat (shift p₀ v) w₁)
            (cocycle h.domainMap (u - p₀).toNat (shift p₀ v) w₂)
            ≤ L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ (((u - p₀).toNat - L_gap) / hn₀) *
                dist w₁ w₂ := hseg
        _ ≤ L ^ B_pad * (1 / 2 : ℝ) ^ (((u - p₀).toNat - M_lag) / hn₀) * dist w₁ w₂ := by gcongr
    · push Not at hus₁
      have hs₁_ge : p₀ ≤ s₁ := by
        have := (hchk_all s₀ hs₀).1; dsimp [p₀, s₁]; omega
      have hseg1 := cocycle_sub_nextI0RunStart_contract h i0_idx hL1 hn₀1 hmap_n₀ hlip_n₀ hlip_X
        hgap (by dsimp [p₀]; omega) (by dsimp [p₀]; omega) hs₀ hs₁_ge le_rfl hw₁ hw₂
      let D₁ : ℕ := (s₁ - p₀).toNat
      let D₂ : ℕ := (u - s₁).toNat
      have hsum_d : (u - p₀).toNat = D₂ + D₁ := by dsimp [D₁, D₂]; omega
      have hD₂_le : D₂ ≤ M₁ := by dsimp [D₂]; omega
      have hsub_d : (u - p₀).toNat - M_lag ≤ D₁ - L_gap := by dsimp [D₁, M_lag]; omega
      rw [hsum_d] at hsub_d
      have hsh_d : shift (D₁ : ℤ) (shift p₀ v) = shift s₁ v := by
        rw [← shift_add]; congr 1; dsimp [D₁]; omega
      rw [hsum_d, cocycle_add, cocycle_add, hsh_d]
      have hpow_d :
          (1 / 2 : ℝ) ^ ((D₁ - L_gap) / hn₀) ≤
            (1 / 2 : ℝ) ^ ((D₂ + D₁ - M_lag) / hn₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right hsub_d)
      calc
        dist (cocycle h.domainMap D₂ (shift s₁ v) (cocycle h.domainMap D₁ (shift p₀ v) w₁))
            (cocycle h.domainMap D₂ (shift s₁ v) (cocycle h.domainMap D₁ (shift p₀ v) w₂))
            ≤ L ^ D₂ * dist (cocycle h.domainMap D₁ (shift p₀ v) w₁)
                (cocycle h.domainMap D₁ (shift p₀ v) w₂) :=
              dist_cocycle_le_pow hL0 hlip_dom (shift s₁ v) D₂ _ _
        _ ≤ L ^ M₁ * (L ^ (hn₀ + L_gap) * (1 / 2 : ℝ) ^ ((D₂ + D₁ - M_lag) / hn₀) *
              dist w₁ w₂) := by
              gcongr
              exact le_trans hseg1 (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_d (by positivity)) dist_nonneg)
        _ = L ^ B_pad * (1 / 2 : ℝ) ^ ((D₂ + D₁ - M_lag) / hn₀) * dist w₁ w₂ := by
              dsimp [B_pad]; rw [pow_add, pow_add]; ring
  let R1 : ℕ := max R 1
  have hR1_pos : 0 < R1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right R 1)
  have hR1_lt : (1 / 2 : ℝ) ^ R1 * C_end < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left R 1)) (by positivity)) hR_lt
  let C_pig : ℝ := L ^ B_pad * (L ^ B_pad * (2 * r))
  have ht_pig : Tendsto
      (fun len : ℕ ↦ C_pig * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun len : ℕ ↦ (len / R1 - M_lag) / hn₀) atTop atTop :=
      (Nat.tendsto_div_const_atTop (by omega)).comp
        ((tendsto_sub_atTop_nat M_lag).comp (Nat.tendsto_div_const_atTop hR1_pos.ne'))
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hdiv).const_mul C_pig
  obtain ⟨M_pig, hM_pig⟩ := Metric.tendsto_atTop.mp ht_pig δ hδ
  have hM_pig_lt : ∀ len : ℕ, M_pig ≤ len →
      C_pig * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) < δ := by
    intro len hlen
    have := hM_pig len hlen
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hlong_ball : ∀ (s₁ : ℤ) (len : ℕ), M_pig ≤ len →
      (∀ t ∈ Set.Icc s₁ (s₁ + (m_min : ℤ) - 1), v t = i₀) →
      ∀ (w₁ w₂ : X), w₁.1 ∈ Metric.ball xStar r → w₂.1 ∈ Metric.ball xStar r →
        dist (cocycle h.domainMap len (shift (s₁ + (M₁ : ℤ)) v) w₁)
          (cocycle h.domainMap len (shift (s₁ + (M₁ : ℤ)) v) w₂) < δ := by
    intro s₁ len hlen hs₁ w₁ w₂ hw₁ hw₂
    let p₁ : ℤ := s₁ + (M₁ : ℤ)
    have hiter_chk : ∀ j : ℕ, ∃ sj : ℤ,
        chk^[j] p₁ = sj + (M₁ : ℤ) ∧
        p₁ ≤ chk^[j] p₁ ∧
        (∀ t ∈ Set.Icc sj (sj + (m_min : ℤ) - 1), v t = i₀) ∧
        chk^[j] p₁ + (m_min : ℤ) ≤ chk^[j + 1] p₁ ∧
        (cocycle h.domainMap (chk^[j] p₁ - p₁).toNat (shift p₁ v) w₁).1 ∈ Metric.ball xStar r ∧
        (cocycle h.domainMap (chk^[j] p₁ - p₁).toNat (shift p₁ v) w₂).1 ∈ Metric.ball xStar r ∧
        dist (cocycle h.domainMap (chk^[j] p₁ - p₁).toNat (shift p₁ v) w₁)
          (cocycle h.domainMap (chk^[j] p₁ - p₁).toNat (shift p₁ v) w₂) ≤
          (1 / 2 : ℝ) ^ j * (2 * r) := by
      intro j
      induction j with
      | zero =>
        refine ⟨s₁, rfl, le_rfl, hs₁, ?_, by simpa using hw₁, by simpa using hw₂, ?_⟩
        · obtain ⟨hstep_ge, _, hchk_eq, _, _⟩ := hchk_all s₁ hs₁
          change chk p₁ ≥ p₁ + (m_min : ℤ)
          rw [hchk_eq]; dsimp [p₁]; omega
        · simp only [Function.iterate_zero, id_eq, sub_self, Int.toNat_zero, cocycle_zero, pow_zero,
            one_mul, Subtype.dist_eq]
          have h1 : dist w₁.1 xStar < r := Metric.mem_ball.mp hw₁
          have h2 : dist w₂.1 xStar < r := Metric.mem_ball.mp hw₂
          linarith [dist_triangle w₁.1 xStar w₂.1, dist_comm xStar w₂.1]
      | succ j ih =>
        obtain ⟨sj, hcp_eq, hge_p₁, hsj_run, hnext_le, hb1, hb2, hdist⟩ := ih
        obtain ⟨hstep_ge, hnext_run, hchk_sj, hpull_sj, hcontr_sj⟩ := hchk_all sj hsj_run
        refine ⟨step sj, ?_, ?_, hnext_run, ?_, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hcp_eq]; exact hchk_sj
        · omega
        · obtain ⟨hstep2, _, hchk_next, _, _⟩ := hchk_all (step sj) hnext_run
          have h1 : chk^[j + 1 + 1] p₁ = chk (step sj + (M₁ : ℤ)) := by
            rw [Function.iterate_succ_apply' (n := j + 1), Function.iterate_succ_apply', hcp_eq,
              hchk_sj]
          rw [h1, hchk_next, Function.iterate_succ_apply', hcp_eq, hchk_sj]; omega
        · have hsum : (chk^[j + 1] p₁ - p₁).toNat =
              (chk^[j + 1] p₁ - chk^[j] p₁).toNat + (chk^[j] p₁ - p₁).toNat := by omega
          have hsh : shift ((chk^[j] p₁ - p₁).toNat : ℤ) (shift p₁ v) = shift (chk^[j] p₁) v := by
            rw [← shift_add]; congr 1; omega
          have hnext_eq : chk^[j + 1] p₁ = chk (sj + (M₁ : ℤ)) := by
            rw [Function.iterate_succ_apply', hcp_eq]
          rw [hsum, cocycle_add, hsh, hcp_eq, hnext_eq]; exact hpull_sj _
        · have hsum : (chk^[j + 1] p₁ - p₁).toNat =
              (chk^[j + 1] p₁ - chk^[j] p₁).toNat + (chk^[j] p₁ - p₁).toNat := by omega
          have hsh : shift ((chk^[j] p₁ - p₁).toNat : ℤ) (shift p₁ v) = shift (chk^[j] p₁) v := by
            rw [← shift_add]; congr 1; omega
          have hnext_eq : chk^[j + 1] p₁ = chk (sj + (M₁ : ℤ)) := by
            rw [Function.iterate_succ_apply', hcp_eq]
          rw [hsum, cocycle_add, hsh, hcp_eq, hnext_eq]; exact hpull_sj _
        · have hsum : (chk^[j + 1] p₁ - p₁).toNat =
              (chk^[j + 1] p₁ - chk^[j] p₁).toNat + (chk^[j] p₁ - p₁).toNat := by omega
          have hsh : shift ((chk^[j] p₁ - p₁).toNat : ℤ) (shift p₁ v) = shift (chk^[j] p₁) v := by
            rw [← shift_add]; congr 1; omega
          have hnext_eq : chk^[j + 1] p₁ = chk (sj + (M₁ : ℤ)) := by
            rw [Function.iterate_succ_apply', hcp_eq]
          rw [hsum, cocycle_add, cocycle_add, hsh, hcp_eq, hnext_eq, pow_succ']
          have hb1' : (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₁).1 ∈
              Metric.ball xStar r := by rwa [← hcp_eq]
          have hb2' : (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₂).1 ∈
              Metric.ball xStar r := by rwa [← hcp_eq]
          calc
            dist (cocycle h.domainMap (chk (sj + (M₁ : ℤ)) - (sj + (M₁ : ℤ))).toNat
                  (shift (sj + (M₁ : ℤ)) v)
                  (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₁))
                (cocycle h.domainMap (chk (sj + (M₁ : ℤ)) - (sj + (M₁ : ℤ))).toNat
                  (shift (sj + (M₁ : ℤ)) v)
                  (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₂))
                ≤ (1 / 2 : ℝ) *
                    dist (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₁)
                      (cocycle h.domainMap (sj + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₂) :=
                  hcontr_sj _ _ hb1' hb2'
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (2 * r)) := by
                  rw [← hcp_eq]; exact mul_le_mul_of_nonneg_left hdist (by norm_num)
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j * (2 * r) := by ring
    have hex_r : ∃ r_idx : ℕ, p₁ + (len : ℤ) < chk^[r_idx + 1] p₁ := by
      have hlin : ∀ m : ℕ, p₁ + (m : ℤ) ≤ chk^[m] p₁ := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 := (hiter_chk m).choose_spec.2.2.2.1
          push_cast; omega
      refine ⟨len + 1, ?_⟩
      exact lt_of_lt_of_le (by omega : p₁ + (len : ℤ) < p₁ + ((len + 1 + 1 : ℕ) : ℤ))
        (hlin (len + 1 + 1))
    classical
    let r_idx := Nat.find hex_r
    have hr_gt : p₁ + (len : ℤ) < chk^[r_idx + 1] p₁ := Nat.find_spec hex_r
    have hr_le : chk^[r_idx] p₁ ≤ p₁ + (len : ℤ) := by
      rcases Nat.eq_zero_or_pos r_idx with hz | hpos
      · simp [hz]
      · have hnot := Nat.find_min hex_r (Nat.sub_lt hpos Nat.zero_lt_one)
        have hidx : r_idx - 1 + 1 = r_idx := Nat.sub_add_cancel hpos
        rw [hidx] at hnot; omega
    obtain ⟨sr, hsr_eq, hr_ge, hsr_run, _, hr_b1, hr_b2, hr_dist⟩ := hiter_chk r_idx
    have hsum_r : len = (p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat +
        (chk^[r_idx] p₁ - p₁).toNat := by omega
    have hsh_r : shift ((chk^[r_idx] p₁ - p₁).toNat : ℤ) (shift p₁ v) =
        shift (chk^[r_idx] p₁) v := by
      rw [← shift_add]; congr 1; omega
    by_cases hr_big : R1 ≤ r_idx
    · rw [hsum_r, cocycle_add, cocycle_add, hsh_r]
      have hr_le_chk : p₁ + (len : ℤ) ≤ chk (sr + (M₁ : ℤ)) := by
        have h1 := hr_gt.le
        rwa [Function.iterate_succ_apply', hsr_eq] at h1
      have hseg := hseg_chk sr (p₁ + (len : ℤ)) hsr_run (by rw [← hsr_eq]; exact hr_le)
        hr_le_chk (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁)
        (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂)
        hr_b1 hr_b2
      rw [← hsr_eq] at hseg
      have hhalf_le :
          (1 / 2 : ℝ) ^ (((p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat - M_lag) / hn₀) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hL_le : L ^ B_pad ≤ L ^ (m_min + L_gap) := by
        refine pow_le_pow_right₀ hL1 ?_
        have h1 : hn₀ ≤ max Q 1 * hn₀ := Nat.le_mul_of_pos_left hn₀
          (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1)))
        dsimp [B_pad]; omega
      have hpow_r : (1 / 2 : ℝ) ^ r_idx ≤ (1 / 2 : ℝ) ^ R1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_big
      calc
        dist (cocycle h.domainMap (p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat
              (shift (chk^[r_idx] p₁) v)
              (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁))
            (cocycle h.domainMap (p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat
              (shift (chk^[r_idx] p₁) v)
              (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂))
            ≤ L ^ B_pad *
                (1 / 2 : ℝ) ^ (((p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat - M_lag) / hn₀) *
                dist (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁)
                  (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂) := hseg
        _ ≤ L ^ (m_min + L_gap) * 1 * ((1 / 2 : ℝ) ^ R1 * (2 * r)) := by
              gcongr
              exact le_trans hr_dist (mul_le_mul_of_nonneg_right hpow_r (by positivity))
        _ = (1 / 2 : ℝ) ^ R1 * C_end := by dsimp [C_end]; ring
        _ < δ := hR1_lt
    · push Not at hr_big
      have hmono_chk : ∀ a b : ℕ, a ≤ b → chk^[a] p₁ ≤ chk^[b] p₁ := by
        intro a b hab
        suffices hmon : ∀ d : ℕ, chk^[a] p₁ ≤ chk^[a + d] p₁ by
          have hidx : a + (b - a) = b := by omega
          simpa [hidx] using hmon (b - a)
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          have hidx : a + (d + 1) = (a + d) + 1 := by ring
          rw [hidx]; have := (hiter_chk (a + d)).choose_spec.2.2.2.1; omega
      let segLen : ℕ → ℕ := fun j ↦
        (min (p₁ + (len : ℤ)) (chk^[j + 1] p₁) - chk^[j] p₁).toNat
      have hsum_seg : ∑ j ∈ Finset.range (r_idx + 1), segLen j = len := by
        suffices hpref : ∀ m : ℕ, m ≤ r_idx + 1 →
            ∑ j ∈ Finset.range m, segLen j =
              (min (p₁ + (len : ℤ)) (chk^[m] p₁) - p₁).toNat by
          have h1 := hpref (r_idx + 1) le_rfl
          rw [min_eq_left hr_gt.le] at h1; simpa using h1
        intro m hm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm (Nat.le_of_succ_le hm)]
          dsimp [segLen]
          have hm_ge := (hiter_chk m).choose_spec.2.1
          have hm_le : chk^[m] p₁ ≤ p₁ + (len : ℤ) := by
            by_cases hmr : m = r_idx
            · subst hmr; exact hr_le
            · exact le_trans (hmono_chk m r_idx (by omega)) hr_le
          have hm1_ge : chk^[m] p₁ ≤ chk^[m + 1] p₁ := by
            have h1 := (hiter_chk m).choose_spec.2.2.2.1; omega
          rw [min_eq_right hm_le]
          have h3 : ∀ x y z : ℤ, x ≤ y → y ≤ z → (y - x).toNat + (z - y).toNat = (z - x).toNat :=
            fun x y z hxy hyz ↦ by omega
          exact h3 p₁ (chk^[m] p₁) (min (p₁ + (len : ℤ)) (chk^[m + 1] p₁))
            hm_ge (le_min hm_le hm1_ge)
      have hex_j₀ : ∃ j₀ ∈ Finset.range (r_idx + 1), len / R1 ≤ segLen j₀ := by
        by_contra! hall
        have hlt_sum : ∑ j ∈ Finset.range (r_idx + 1), segLen j <
            ∑ _ ∈ Finset.range (r_idx + 1), (len / R1) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ ?_
          intro j hj; exact hall j hj
        rw [hsum_seg, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt_sum
        have hle_len : (r_idx + 1) * (len / R1) ≤ len :=
          le_trans (Nat.mul_le_mul_right _ hr_big) (Nat.mul_div_le len R1)
        exact Nat.lt_irrefl len (lt_of_lt_of_le hlt_sum hle_len)
      obtain ⟨j₀, hj₀_mem, hj₀_len⟩ := hex_j₀
      have hj₀_le_r : j₀ ≤ r_idx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀_mem)
      obtain ⟨sj₀, hsj₀_eq, hj₀_ge, hsj₀_run, hj₀_step_le, hj₀_b1, hj₀_b2, hj₀_dist⟩ :=
        hiter_chk j₀
      have hj₀_mono : chk^[j₀] p₁ ≤ chk^[j₀ + 1] p₁ := by omega
      let u₀ : ℤ := min (p₁ + (len : ℤ)) (chk^[j₀ + 1] p₁)
      have hu₀_ge : chk^[j₀] p₁ ≤ u₀ :=
        le_min (le_trans (hmono_chk j₀ r_idx hj₀_le_r) hr_le) hj₀_mono
      have hu₀_le_chk : u₀ ≤ chk (sj₀ + (M₁ : ℤ)) := by
        have h1 : u₀ ≤ chk^[j₀ + 1] p₁ := min_le_right _ _
        rwa [Function.iterate_succ_apply', hsj₀_eq] at h1
      have hseg_j₀ := hseg_chk sj₀ u₀ hsj₀_run (by rw [← hsj₀_eq]; exact hu₀_ge)
        hu₀_le_chk (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₁)
        (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₂)
        hj₀_b1 hj₀_b2
      rw [← hsj₀_eq] at hseg_j₀
      have hpow_j₀ : (1 / 2 : ℝ) ^ (((u₀ - chk^[j₀] p₁).toNat - M_lag) / hn₀) ≤
          (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.div_le_div_right (Nat.sub_le_sub_right hj₀_len M_lag))
      have hdist_u₀ : dist (cocycle h.domainMap (u₀ - p₁).toNat (shift p₁ v) w₁)
          (cocycle h.domainMap (u₀ - p₁).toNat (shift p₁ v) w₂) ≤
          L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r) := by
        have hsum_u : (u₀ - p₁).toNat =
            (u₀ - chk^[j₀] p₁).toNat + (chk^[j₀] p₁ - p₁).toNat := by omega
        have hsh_u : shift ((chk^[j₀] p₁ - p₁).toNat : ℤ) (shift p₁ v) =
            shift (chk^[j₀] p₁) v := by
          rw [← shift_add]; congr 1; omega
        rw [hsum_u, cocycle_add, cocycle_add, hsh_u]
        have hhalf_j₀ : (1 / 2 : ℝ) ^ j₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          dist (cocycle h.domainMap (u₀ - chk^[j₀] p₁).toNat (shift (chk^[j₀] p₁) v)
                (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₁))
              (cocycle h.domainMap (u₀ - chk^[j₀] p₁).toNat (shift (chk^[j₀] p₁) v)
                (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₂))
              ≤ L ^ B_pad *
                  (1 / 2 : ℝ) ^ (((u₀ - chk^[j₀] p₁).toNat - M_lag) / hn₀) *
                  dist (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₁)
                    (cocycle h.domainMap (chk^[j₀] p₁ - p₁).toNat (shift p₁ v) w₂) := hseg_j₀
          _ ≤ L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (1 * (2 * r)) := by
              gcongr
              exact le_trans hj₀_dist (mul_le_mul_of_nonneg_right hhalf_j₀ (by positivity))
          _ = L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r) := by ring
      by_cases hjr : j₀ = r_idx
      · have hu₀_eq : u₀ = p₁ + (len : ℤ) := by subst hjr; exact min_eq_left hr_gt.le
        have hlen_eq : (u₀ - p₁).toNat = len := by rw [hu₀_eq]; omega
        rw [← hlen_eq]
        have hL_ge1 : (1 : ℝ) ≤ L ^ B_pad := one_le_pow₀ hL1
        have hle_cpig :
            L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r) ≤
              C_pig * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) := by
          calc
            L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r)
                = 1 * (L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r)) := by ring
            _ ≤ L ^ B_pad * (L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r)) :=
                  mul_le_mul_of_nonneg_right hL_ge1 (by positivity)
            _ = C_pig * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) := by dsimp [C_pig]; ring
        exact lt_of_le_of_lt (le_trans hdist_u₀ hle_cpig) (hM_pig_lt len hlen)
      · have hj₀_lt_r : j₀ < r_idx := lt_of_le_of_ne hj₀_le_r hjr
        have hu₀_eq : u₀ = chk^[j₀ + 1] p₁ :=
          min_eq_right (le_trans (hmono_chk (j₀ + 1) r_idx (by omega)) hr_le)
        have hmid_contr :
            dist (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁)
              (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂) ≤
              dist (cocycle h.domainMap (u₀ - p₁).toNat (shift p₁ v) w₁)
                (cocycle h.domainMap (u₀ - p₁).toNat (shift p₁ v) w₂) := by
          suffices hmon : ∀ d : ℕ,
              dist (cocycle h.domainMap (chk^[j₀ + 1 + d] p₁ - p₁).toNat (shift p₁ v) w₁)
                (cocycle h.domainMap (chk^[j₀ + 1 + d] p₁ - p₁).toNat (shift p₁ v) w₂) ≤
                dist (cocycle h.domainMap (chk^[j₀ + 1] p₁ - p₁).toNat (shift p₁ v) w₁)
                  (cocycle h.domainMap (chk^[j₀ + 1] p₁ - p₁).toNat (shift p₁ v) w₂) by
            have hidx : j₀ + 1 + (r_idx - (j₀ + 1)) = r_idx := by omega
            have h1 := hmon (r_idx - (j₀ + 1))
            rw [hidx, ← hu₀_eq] at h1; exact h1
          intro d
          induction d with
          | zero => simp
          | succ d ihd =>
            set m_cur := j₀ + 1 + d
            have hidx : j₀ + 1 + (d + 1) = m_cur + 1 := by dsimp [m_cur]; ring
            rw [hidx]
            obtain ⟨sm, hsm_eq, hm_ge, hm_run, hm_next_le, hm_b1, hm_b2, _⟩ := hiter_chk m_cur
            obtain ⟨_, _, hchk_sm, _, hm_contr⟩ := hchk_all sm hm_run
            have hsum_m : (chk^[m_cur + 1] p₁ - p₁).toNat =
                (chk^[m_cur + 1] p₁ - chk^[m_cur] p₁).toNat +
                (chk^[m_cur] p₁ - p₁).toNat := by omega
            have hsh_m : shift ((chk^[m_cur] p₁ - p₁).toNat : ℤ) (shift p₁ v) =
                shift (chk^[m_cur] p₁) v := by
              rw [← shift_add]; congr 1; omega
            have hnext_sm : chk^[m_cur + 1] p₁ = chk (sm + (M₁ : ℤ)) := by
              rw [Function.iterate_succ_apply', hsm_eq]
            rw [hsum_m, cocycle_add, cocycle_add, hsh_m, hsm_eq, hnext_sm]
            have hm_b1' : (cocycle h.domainMap (sm + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₁).1 ∈
                Metric.ball xStar r := by rwa [← hsm_eq]
            have hm_b2' : (cocycle h.domainMap (sm + (M₁ : ℤ) - p₁).toNat (shift p₁ v) w₂).1 ∈
                Metric.ball xStar r := by rwa [← hsm_eq]
            have hstep_le := mul_le_mul_of_nonneg_right
              (le_trans (hm_contr _ _ hm_b1' hm_b2')
                (mul_le_of_le_one_left dist_nonneg (by norm_num)))
              (zero_le_one : (0 : ℝ) ≤ 1)
            rw [mul_one, mul_one] at hstep_le
            rw [hsm_eq] at ihd
            exact le_trans hstep_le ihd
        rw [hsum_r, cocycle_add, cocycle_add, hsh_r]
        have hr_le_chk : p₁ + (len : ℤ) ≤ chk (sr + (M₁ : ℤ)) := by
          have h1 := hr_gt.le
          rwa [Function.iterate_succ_apply', hsr_eq] at h1
        have hseg := hseg_chk sr (p₁ + (len : ℤ)) hsr_run (by rw [← hsr_eq]; exact hr_le)
          hr_le_chk (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁)
          (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂)
          hr_b1 hr_b2
        rw [← hsr_eq] at hseg
        have hhalf_le :
            (1 / 2 : ℝ) ^ (((p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat - M_lag) / hn₀) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        calc
          dist (cocycle h.domainMap (p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat
                (shift (chk^[r_idx] p₁) v)
                (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁))
              (cocycle h.domainMap (p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat
                (shift (chk^[r_idx] p₁) v)
                (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂))
              ≤ L ^ B_pad *
                  (1 / 2 : ℝ) ^ (((p₁ + (len : ℤ) - chk^[r_idx] p₁).toNat - M_lag) / hn₀) *
                  dist (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₁)
                    (cocycle h.domainMap (chk^[r_idx] p₁ - p₁).toNat (shift p₁ v) w₂) := hseg
          _ ≤ L ^ B_pad * 1 *
                (L ^ B_pad * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) * (2 * r)) := by
              gcongr; exact le_trans hmid_contr hdist_u₀
          _ = C_pig * (1 / 2 : ℝ) ^ ((len / R1 - M_lag) / hn₀) := by dsimp [C_pig]; ring
          _ < δ := hM_pig_lt len hlen
  let K_exp : ℕ := max B_pad M_pig
  let δ_sub : ℝ := δ / (L ^ K_exp + 1)
  have hδ_sub : 0 < δ_sub := div_pos hδ (by positivity)
  have ht_direct : Tendsto
      (fun D : ℕ ↦ L ^ B_pad * (1 / 2 : ℝ) ^ ((D - M_lag) / hn₀) * (2 * r))
      atTop (nhds 0) := by
    have hdiv : Tendsto (fun D : ℕ ↦ (D - M_lag) / hn₀) atTop atTop :=
      (Nat.tendsto_div_const_atTop (by omega)).comp (tendsto_sub_atTop_nat M_lag)
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hdiv).const_mul (L ^ B_pad)).mul_const (2 * r)
  obtain ⟨M_dir, hM_dir⟩ := Metric.tendsto_atTop.mp ht_direct δ_sub hδ_sub
  have hM_dir_lt : ∀ D : ℕ, M_dir ≤ D →
      L ^ B_pad * (1 / 2 : ℝ) ^ ((D - M_lag) / hn₀) * (2 * r) < δ_sub := by
    intro D hD
    have := hM_dir D hD
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  refine ⟨2 * m_min + L_gap + m_min + M_dir + M_pig, fun k n hn y₁ y₂ ↦ ?_⟩
  set t : ℤ := k - (n : ℤ)
  obtain ⟨s₀, hts₀, hs₀_end, hs₀_run⟩ :=
    exists_i0_run_in_window hmMin hv hgap (a := t) (b := t + (2 * m_min + L_gap : ℤ) - 1) (by omega)
  let p₀ : ℤ := s₀ + (M₁ : ℤ)
  have hcoc_p₀ : ∀ y : X,
      (cocycle h.domainMap M₁ (shift s₀ v) y).1 = (F i₀)^[M₁] y.1 := by
    intro y
    have hconst : ∀ m < M₁, shift s₀ v (m : ℤ) = i₀ := fun m hm ↦ by
      rw [shift_apply]; exact hs₀_run (s₀ + (m : ℤ)) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [cocycle_eq_fiberMap_iterate h.domainMap hconst, AssumptionUASPS.coe_fiberMap_iterate]
  have hp₀_ball : ∀ y : X,
      (cocycle h.domainMap (p₀ - t).toNat (shift t v) y).1 ∈ Metric.ball xStar r := by
    intro y
    have hsum_m : (p₀ - t).toNat = M₁ + (s₀ - t).toNat := by dsimp [p₀]; omega
    have hsh_m : shift ((s₀ - t).toNat : ℤ) (shift t v) = shift s₀ v := by
      rw [← shift_add]; congr 1; omega
    rw [hsum_m, cocycle_add, hsh_m, Metric.mem_ball, hcoc_p₀]
    exact hM₁ M₁ le_rfl _ (cocycle h.domainMap (s₀ - t).toNat (shift t v) y).2
  let w₁_mid := cocycle h.domainMap (p₀ - t).toNat (shift t v) y₁
  let w₂_mid := cocycle h.domainMap (p₀ - t).toNat (shift t v) y₂
  have hw_mid_dist : dist w₁_mid w₂_mid ≤ 2 * r := by
    rw [Subtype.dist_eq]
    have h1 : dist w₁_mid.1 xStar < r := Metric.mem_ball.mp (hp₀_ball y₁)
    have h2 : dist w₂_mid.1 xStar < r := Metric.mem_ball.mp (hp₀_ball y₂)
    linarith [dist_triangle w₁_mid.1 xStar w₂_mid.1, dist_comm xStar w₂_mid.1]
  let s₁ := step s₀
  let p₁ := chk p₀
  obtain ⟨hs₁_ge_mid, hs₁_run, hp₁_eq, hchk_ball_all, _⟩ := hchk_all s₀ hs₀_run
  have hn_p₀ : n = (k - p₀).toNat + (p₀ - t).toNat := by dsimp [p₀, t] at *; omega
  have hsh_p₀ : shift ((p₀ - t).toNat : ℤ) (shift t v) = shift p₀ v := by
    rw [← shift_add]; congr 1; omega
  have hlt_from_sub : δ_sub < δ := by
    dsimp [δ_sub]; rw [div_lt_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ L ^ K_exp := one_le_pow₀ hL1; nlinarith
  by_cases hkp₁ : k ≤ p₁
  · rw [hn_p₀, cocycle_add, cocycle_add, hsh_p₀]
    have hseg := hseg_chk s₀ k hs₀_run (by omega) hkp₁ w₁_mid w₂_mid
      (hp₀_ball y₁) (hp₀_ball y₂)
    calc
      dist (cocycle h.domainMap (k - p₀).toNat (shift p₀ v) w₁_mid)
          (cocycle h.domainMap (k - p₀).toNat (shift p₀ v) w₂_mid)
          ≤ L ^ B_pad * (1 / 2 : ℝ) ^ (((k - p₀).toNat - M_lag) / hn₀) *
              dist w₁_mid w₂_mid := hseg
      _ ≤ L ^ B_pad * (1 / 2 : ℝ) ^ (((k - p₀).toNat - M_lag) / hn₀) * (2 * r) :=
            mul_le_mul_of_nonneg_left hw_mid_dist (by positivity)
      _ < δ_sub := hM_dir_lt (k - p₀).toNat (by dsimp [p₀]; omega)
      _ < δ := hlt_from_sub
  · push Not at hkp₁
    let u₁ := cocycle h.domainMap (p₁ - t).toNat (shift t v) y₁
    let u₂ := cocycle h.domainMap (p₁ - t).toNat (shift t v) y₂
    have hu_ball : ∀ y : X,
        (cocycle h.domainMap (p₁ - t).toNat (shift t v) y).1 ∈ Metric.ball xStar r := fun y ↦ by
      have hsum_p₁ : (p₁ - t).toNat = (p₁ - p₀).toNat + (p₀ - t).toNat := by
        dsimp [p₁] at *; rw [hp₁_eq]; dsimp [p₀]; omega
      have hsh_p₁ : shift ((p₀ - t).toNat : ℤ) (shift t v) = shift p₀ v := by
        rw [← shift_add]; congr 1; omega
      rw [hsum_p₁, cocycle_add, hsh_p₁]; exact hchk_ball_all _
    have hn_p₁ : n = (k - p₁).toNat + (p₁ - t).toNat := by
      dsimp [p₁, t] at *; rw [hp₁_eq]; dsimp [p₀] at *; omega
    have hsh_p₁ : shift ((p₁ - t).toNat : ℤ) (shift t v) = shift p₁ v := by
      rw [← shift_add]; congr 1; omega
    rw [hn_p₁, cocycle_add, cocycle_add, hsh_p₁]
    by_cases hmpig : M_pig ≤ (k - p₁).toNat
    · have hp₁_s₁ : p₁ = s₁ + (M₁ : ℤ) := hp₁_eq
      simpa [← hp₁_s₁] using hlong_ball s₁ (k - p₁).toNat hmpig hs₁_run
        u₁ u₂ (hu_ball y₁) (hu_ball y₂)
    · push Not at hmpig
      have hsum_p₁_p₀ : (p₁ - t).toNat = (p₁ - p₀).toNat + (p₀ - t).toNat := by
        dsimp [p₁] at *; rw [hp₁_eq]; dsimp [p₀] at *; omega
      have hu1_eq : u₁ = cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) w₁_mid := by
        dsimp [u₁, w₁_mid]; rw [hsum_p₁_p₀, cocycle_add, hsh_p₀]
      have hu2_eq : u₂ = cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) w₂_mid := by
        dsimp [u₂, w₂_mid]; rw [hsum_p₁_p₀, cocycle_add, hsh_p₀]
      have hu_dist : dist u₁ u₂ < δ_sub := by
        rw [hu1_eq, hu2_eq]
        have hseg := hseg_chk s₀ p₁ hs₀_run (by dsimp [p₀, p₁]; rw [hp₁_eq]; omega) le_rfl
          w₁_mid w₂_mid (hp₀_ball y₁) (hp₀_ball y₂)
        calc
          dist (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) w₁_mid)
              (cocycle h.domainMap (p₁ - p₀).toNat (shift p₀ v) w₂_mid)
              ≤ L ^ B_pad * (1 / 2 : ℝ) ^ (((p₁ - p₀).toNat - M_lag) / hn₀) *
                  dist w₁_mid w₂_mid := hseg
          _ ≤ L ^ B_pad * (1 / 2 : ℝ) ^ (((p₁ - p₀).toNat - M_lag) / hn₀) *
                (2 * r) := mul_le_mul_of_nonneg_left hw_mid_dist (by positivity)
          _ < δ_sub := hM_dir_lt (p₁ - p₀).toNat
                (by dsimp [p₁] at *; rw [hp₁_eq]; dsimp [p₀] at *; omega)
      have hpow_k : L ^ (k - p₁).toNat ≤ L ^ K_exp :=
        pow_le_pow_right₀ hL1 (le_trans (Nat.le_of_lt hmpig) (le_max_right _ _))
      have hLpos : 0 < L ^ K_exp + 1 := by positivity
      calc
        dist (cocycle h.domainMap (k - p₁).toNat (shift p₁ v) u₁)
            (cocycle h.domainMap (k - p₁).toNat (shift p₁ v) u₂)
            ≤ L ^ (k - p₁).toNat * dist u₁ u₂ :=
              dist_cocycle_le_pow hL0 hlip_dom (shift p₁ v) (k - p₁).toNat u₁ u₂
        _ ≤ L ^ K_exp * δ_sub := mul_le_mul hpow_k hu_dist.le dist_nonneg (by positivity)
        _ = (L ^ K_exp * δ) / (L ^ K_exp + 1) := mul_div_assoc' _ _ _
        _ < ((L ^ K_exp + 1) * δ) / (L ^ K_exp + 1) :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) hδ) hLpos
        _ = δ := mul_div_cancel_left₀ δ hLpos.ne'

/-- **Theorem 2.4 (, bounded-gap form)**: under Assumption 2.1, if symbol
$i_0 \in U$ has a unique attractor ($L(i_0) = 1$) with $h(f_{i_0}^m(X), \{x_{i_0}^0\}) \to 0$
and every contiguous block avoiding $i_0$ has length at most $L_{\mathrm{gap}}$, then there
exists $m_{\min} \ge 2$ such that $m_i^- \ge m_{\min}$ implies $\mathcal{I}(\mathbf{v}) = 1$. -/
theorem echoIndex_eq_one_of_bounded_nonSymbol_gap {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] [TopologicalSpace U] [DiscreteTopology U]
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (hnum : h.numAttractors i₀ = 1)
    (hattr_lim : Tendsto
      (fun m : ℕ ↦ asymHausdorffDist ((F i₀)^[m] '' X) {h.attractor i₀ ⟨0, by omega⟩})
      atTop (nhds 0))
    (L_gap : ℕ) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ {mMinus : U → ℕ} {mPlus : U → WithTop ℕ},
        (∀ i : U, m_min ≤ mMinus i) →
        ∀ {v : ℤ → U}, v ∈ runLengthSubshift mMinus mPlus →
        (∀ a b : ℤ, a ≤ b → (∀ t ∈ Set.Icc a b, v t ≠ i₀) → (b - a + 1).toNat ≤ L_gap) →
        ∀ {μX : Measure X} [Measure.IsOpenPosMeasure μX],
          echoIndex h.domainMap μX v = 1 := by
  obtain ⟨m₁, hm₁_2, hlem22⟩ := exists_uaes_of_entireAttractorSeq h
  obtain ⟨m₂, hm₂_2, hdiam⟩ := uniform_pullback_diam_tendsto_zero h hnum hattr_lim L_gap
  refine ⟨max m₁ m₂, le_trans hm₁_2 (le_max_left m₁ m₂),
    fun {mMinus} {mPlus} hmMin {v} hv hgap {μX} _ ↦ ?_⟩
  have hvisit : ∀ K : ℤ, ∃ t : ℤ, t ≤ K ∧ v t = i₀ := by
    intro K; by_contra! hno
    have hle := hgap (K - (L_gap : ℤ)) K (by omega) fun t ht ↦ hno t (Set.mem_Icc.mp ht).2
    omega
  obtain ⟨A, hA_seq, _⟩ := exists_unique_entireAttractorSeq_of_single_attractor h hnum hvisit
  obtain ⟨x, hx_uaes, _⟩ := hlem22 (fun i ↦ le_trans (le_max_left m₁ m₂) (hmMin i)) hv hA_seq
  have hatt_univ : IsPullbackAttractedTo h.domainMap v x (fun _ ↦ Set.univ) := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hdiam (le_trans (le_max_right m₁ m₂) (hmMin i₀)) hv hgap δ hδ
    refine ⟨N, fun k n hn y _ ↦ ?_⟩
    have hxk_eq : cocycle h.domainMap n (shift (k - (n : ℤ)) v) (x (k - (n : ℤ))) = x k := by
      have h1 := (hx_uaes.1.apply_add_nat (k - (n : ℤ)) n).symm
      have hidx : k - (n : ℤ) + (n : ℤ) = k := by ring
      rwa [hidx] at h1
    rw [← hxk_eq]; exact hN k n hn y (x (k - (n : ℤ)))
  have hinj1 : Function.Injective (fun _ : Fin 1 ↦ x) := Function.injective_of_subsingleton _
  have hfam : IsEchoIndexFamily h.domainMap μX v 1 (fun _ : Fin 1 ↦ x) :=
    ⟨hinj1, fun _ ↦ hx_uaes,
      ⟨fun _ _ ↦ Set.univ, fun _ ↦ hatt_univ, fun _ ↦ by simp [Set.iUnion_const]⟩⟩
  exact le_antisymm (echoIndex_le_of_isEchoIndexFamily hfam)
    (le_echoIndex_of_card_uaes (μ := μX) hinj1 fun _ ↦ hx_uaes)

/-- **Theorem 2.4**: for a two-symbol (or smaller) alphabet
$\mathrm{card}(U) \le 2$, if symbol $i_0 \in U$ has a unique hyperbolic attractor ($L(i_0) = 1$)
with $h(f_{i_0}^m(X), \{x_{i_0}^0\}) \to 0$ and every other symbol $j \ne i_0$ has a finite upper
repetition bound $m_j^+ < \infty$, then for $m_i^- \ge m_{\min}$, $\mathcal{I}(\mathbf{v}) = 1$. -/
theorem echoIndex_eq_one_of_card_le_two {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype U] [Nonempty U] [TopologicalSpace U] [DiscreteTopology U]
    (hcard : Fintype.card U ≤ 2)
    {X : Set E} {F : U → E → E} (h : AssumptionUASPS μ X F)
    {i₀ : U} (hnum : h.numAttractors i₀ = 1)
    (hattr_lim : Tendsto
      (fun m : ℕ ↦ asymHausdorffDist ((F i₀)^[m] '' X) {h.attractor i₀ ⟨0, by omega⟩})
      atTop (nhds 0))
    {mPlus : U → WithTop ℕ} (hfin : ∀ j : U, j ≠ i₀ → mPlus j ≠ ⊤) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ {mMinus : U → ℕ},
        (∀ i : U, m_min ≤ mMinus i) →
        ∀ {v : ℤ → U}, v ∈ runLengthSubshift mMinus mPlus →
        ∀ {μX : Measure X} [Measure.IsOpenPosMeasure μX],
          echoIndex h.domainMap μX v = 1 := by
  obtain ⟨m_min, hm_ge2, hthm⟩ := echoIndex_eq_one_of_bounded_nonSymbol_gap h hnum hattr_lim
    ((Fintype.card U - 1) * maxOtherRep i₀ mPlus)
  have hbnd : ∀ j ≠ i₀, ∃ B : ℕ, mPlus j ≤ (B : WithTop ℕ) := by
    intro j hj
    cases hm : mPlus j with
    | top => exact absurd hm (hfin j hj)
    | coe B => exact ⟨B, le_rfl⟩
  exact ⟨m_min, hm_ge2, fun {mMinus} hmMin {v} hv {μX} _ ↦
    hthm hmMin hv fun a b hab hno ↦ nonSymbolBlock_length_le_of_card_le_two hcard hbnd hv hab hno⟩

end Theorem2_4
end Papers.arxiv_2309_04728
end

