module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Benítez-Babilonia, R. Felipe, L. Rubio,
   "Some results of fixed point of non-expansive mappings on asymmetric spaces",
   arXiv:2305.08856, https://arxiv.org/abs/2305.08856. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_08856/README.md.
-/

public import Papers.arxiv_2305_08856.MetricContractions
public import Papers.arxiv_2305_08856.NormalStructure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 5 (Part 2): Fixed Point Theorems for $f$-Non-Expansive Mappings

This module formalizes the second part of Section 5 (`main.tex:584–752`) of L. Benítez-Babilonia,
R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive mappings on asymmetric
spaces* (`arXiv:2305.08856v1`), under standard Lean axioms:

- **Theorem 5.5** (`\label{res2}`, `main.tex:586–606`): Schauder-type fixed point theorem on
  nonempty $f$-compact convex sets (`exists_fixedPoint_schauder_type`).
- **Theorem 5.6** (`\label{Teo3}`, `main.tex:610–632`): Fixed point theorem when $(T - I)(K)$ is
  $f$-closed (`exists_fixedPoint_of_isForwardClosed_sub_id`).
- **Lemma 5.7** (`\label{SAPF}`, `main.tex:635–664`): Existence of a fixed-point
  $f$-approximating sequence (`IsFixedPointForwardApproxSeq`,
  `exists_fixedPointForwardApproxSeq`).
- **Lemma 5.8** (`\label{GK}`, `main.tex:668–735`): Goebel-Karlovitz type lemma for minimal
  $T$-invariant sets (`tendsto_asymmetricDiam_of_isMinimalTInvariant`), proved using compactness
  in $\tau_w^f$ under standard Lean axioms.
- **Theorem 5.9** (`\label{Kirk}`, `main.tex:737–752`): Kirk-type fixed point theorem for
  $f$-non-expansive mappings on weakly $f$-compact convex sets with forward normal structure
  (`exists_fixedPoint_kirk_type`).
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-! ### Private shared contraction-approximation and real-analysis helpers -/

private theorem tendsto_one_div_add_two_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using h2.mul_const c

/-- Anchor-shifted contraction fixed points for an $f$-non-expansive self-map $T$ on a nonempty
$f$-complete convex subset $K \subseteq X$: for $a_0 \in K$, each
$S_n(x) = (1 - \frac{1}{n+2}) T x + \frac{1}{n+2} a_0$ has a fixed point $x_n \in K$. -/
private theorem exists_anchor_contraction_fixedPoints (p : Metric.AsymmetricNorm X) {K : Set X}
    (hKcomp : IsForwardCompleteSet p.quasiMetric K) (hKconv : Convex ℝ K) {a₀ : X} (ha₀ : a₀ ∈ K)
    {T : X → X} (hTK : IsTInvariant T K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) :
    ∃ x : ℕ → X, (∀ n, x n ∈ K) ∧
      ∀ n, x n = (1 - 1 / ((n : ℝ) + 2)) • T (x n) + (1 / ((n : ℝ) + 2)) • a₀ := by
  have hstep : ∀ n : ℕ, ∃ z ∈ K,
      z = (1 - 1 / ((n : ℝ) + 2)) • T z + (1 / ((n : ℝ) + 2)) • a₀ := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 1 := by
      dsimp [t]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have h1t_lt : 1 - t < 1 := by linarith
    let S : X → X := fun z ↦ (1 - t) • T z + t • a₀
    have hSK : Set.MapsTo S K K := fun z hz ↦
      hKconv (isTInvariant_iff_mapsTo.mp hTK hz) ha₀ h1t_pos.le ht_pos.le (by ring)
    have hScontr : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
        ∀ u ∈ K, ∀ v ∈ K, p.quasiMetric (S u) (S v) ≤ k * p.quasiMetric u v := by
      refine ⟨1 - t, h1t_pos.le, h1t_lt, fun u hu v hv ↦ ?_⟩
      change p (S v - S u) ≤ (1 - t) * p (v - u)
      have hsub : S v - S u = (1 - t) • (T v - T u) := by
        dsimp [S]; rw [smul_sub]; abel
      rw [hsub, p.map_smul_of_nonneg h1t_pos.le]
      exact mul_le_mul_of_nonneg_left (isForwardNonexpansiveOn_iff.mp hTne u hu v hv) h1t_pos.le
    obtain ⟨z, ⟨hzK, hzfix⟩, _⟩ :=
      existsUnique_fixedPoint_on_of_isForwardContraction ⟨a₀, ha₀⟩ hKcomp hSK hScontr hfb
    exact ⟨z, hzK, hzfix.symm⟩
  choose x hxK hxfix using hstep
  exact ⟨x, hxK, hxfix⟩

private theorem exists_strictMono_of_forall_exists {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P (φ m) := by
  choose f hfge hfP using h
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hfge (φ m + 1))
  have hP : ∀ m, P (φ m) := fun m ↦ by
    cases m with
    | zero => exact hfP 0
    | succ m => exact hfP (φ m + 1)
  exact ⟨φ, hmono, hP⟩

/-! ### Theorem 5.5: Schauder-type theorem -/

/-- **Theorem 5.5** (`\label{res2}`, `main.tex:586–606`, Schauder-type theorem): if $K \subseteq X$
is a nonempty $f$-compact convex subset of an asymmetric normed space $(X, p)$, $T : K \to K$ is
$f$-non-expansive, and $f$-convergence implies $b$-convergence, then $T$ has a fixed point in
$K$. -/
theorem exists_fixedPoint_schauder_type (p : Metric.AsymmetricNorm X) {K : Set X}
    (hKne : K.Nonempty) (hKcomp : IsForwardCompact p.quasiMetric K) (hKconv : Convex ℝ K)
    {T : X → X} (hTK : IsTInvariant T K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) : ∃ u ∈ K, T u = u := by
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨x, hxK, hxfix⟩ := exists_anchor_contraction_fixedPoints p hKcomp.isForwardCompleteSet
    hKconv hx₀ hTK hTne hfb
  have hseq := hKcomp.isSeqForwardCompact
  rw [isSeqForwardCompact_def] at hseq
  obtain ⟨u, huK, φ, hφ, hTsub⟩ := hseq (fun n ↦ T (x n))
    (fun n ↦ isTInvariant_iff_mapsTo.mp hTK (hxK n))
  have hxsub : ForwardConvergesTo p.quasiMetric (fun j ↦ x (φ j)) u := by
    rw [forwardConvergesTo_iff]
    refine squeeze_zero (g := fun j ↦ p (T (x (φ j)) - u) + (1 / ((j : ℝ) + 2)) * p (x₀ - u))
      (fun j ↦ p.nonneg _) (fun j ↦ ?_) ?_
    · change p (x (φ j) - u) ≤
        p (T (x (φ j)) - u) + (1 / ((j : ℝ) + 2)) * p (x₀ - u)
      let t : ℝ := 1 / ((φ j : ℝ) + 2)
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 / ((j : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hφ.id_le j) 2)
      have h1t_nn : 0 ≤ 1 - t := by
        have : t ≤ 1 := by
          dsimp [t]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ j)]
        linarith
      have hdecomp : x (φ j) - u = (1 - t) • (T (x (φ j)) - u) + t • (x₀ - u) := by
        conv_lhs => rw [hxfix (φ j)]
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
      rw [hdecomp]
      calc p ((1 - t) • (T (x (φ j)) - u) + t • (x₀ - u))
          ≤ p ((1 - t) • (T (x (φ j)) - u)) + p (t • (x₀ - u)) := p.map_add_le _ _
        _ = (1 - t) * p (T (x (φ j)) - u) + t * p (x₀ - u) := by
            rw [p.map_smul_of_nonneg h1t_nn, p.map_smul_of_nonneg ht_pos.le]
        _ ≤ 1 * p (T (x (φ j)) - u) + (1 / ((j : ℝ) + 2)) * p (x₀ - u) :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith) (p.nonneg _))
              (mul_le_mul_of_nonneg_right ht_le (p.nonneg _))
        _ = p (T (x (φ j)) - u) + (1 / ((j : ℝ) + 2)) * p (x₀ - u) := by rw [one_mul]
    · simpa using (forwardConvergesTo_iff.mp hTsub).add (tendsto_one_div_add_two_mul (p (x₀ - u)))
  have hTsub' : ForwardConvergesTo p.quasiMetric (fun j ↦ T (x (φ j))) (T u) := by
    rw [forwardConvergesTo_iff]
    refine squeeze_zero (fun j ↦ p.nonneg _)
      (fun j ↦ isForwardNonexpansiveOn_iff.mp hTne u huK (x (φ j)) (hxK (φ j)))
      (forwardConvergesTo_iff.mp hxsub)
  have heq : u = T u := ForwardConvergesTo.unique_of_forwardImpBackward hfb hTsub hTsub'
  exact ⟨u, huK, heq.symm⟩

/-! ### Theorem 5.6 and Lemma 5.7 -/

private theorem exists_sub_id_forwardConvergesTo_zero (p : Metric.AsymmetricNorm X)
    (hban : IsForwardBanach p) {K : Set X} (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    (hKcl : IsForwardClosed p.quasiMetric K) (hKbd : IsForwardBounded p K) {T : X → X}
    (hTK : IsTInvariant T K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) :
    ∃ x : ℕ → X, (∀ n, x n ∈ K) ∧
      ForwardConvergesTo p.quasiMetric (fun n ↦ T (x n) - x n) 0 := by
  obtain ⟨a₀, ha₀⟩ := hKne
  obtain ⟨b, M, _, hbsub⟩ := isForwardBounded_iff.mp hKbd
  obtain ⟨x, hxK, hxfix⟩ := exists_anchor_contraction_fixedPoints p
    (hKcl.isForwardCompleteSet (isForwardBanach_iff.mp hban)) hKconv ha₀ hTK hTne hfb
  refine ⟨x, hxK, forwardConvergesTo_iff.mpr ?_⟩
  refine squeeze_zero (fun n ↦ p.nonneg _) (fun n ↦ ?_)
    (tendsto_one_div_add_two_mul (M + p (b - a₀)))
  change p (T (x n) - x n - 0) ≤ (1 / ((n : ℝ) + 2)) * (M + p (b - a₀))
  rw [sub_zero]
  have hsub : T (x n) - x n = (1 / ((n : ℝ) + 2)) • (T (x n) - a₀) := by
    conv_lhs => rhs; rw [hxfix n]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hTn_bd : p (T (x n) - b) < M :=
    mem_forwardOpenBall.mp (hbsub (isTInvariant_iff_mapsTo.mp hTK (hxK n)))
  have htri : p (T (x n) - a₀) ≤ M + p (b - a₀) := by
    rw [show T (x n) - a₀ = (T (x n) - b) + (b - a₀) by abel]
    linarith [p.map_add_le (T (x n) - b) (b - a₀)]
  rw [hsub, p.map_smul_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left htri (by positivity)

/-- **Theorem 5.6** (`\label{Teo3}`, `main.tex:610–632`): let $(X, p)$ be an $f$-Banach space and
$K \subseteq X$ be nonempty, $f$-closed, $f$-bounded, and convex. If $T : K \to K$ is
$f$-non-expansive, $(T - I)(K)$ is $f$-closed, and $f$-convergence implies $b$-convergence, then
$T$ has a fixed point in $K$. -/
theorem exists_fixedPoint_of_isForwardClosed_sub_id (p : Metric.AsymmetricNorm X)
    (hban : IsForwardBanach p) {K : Set X} (hKcl : IsForwardClosed p.quasiMetric K)
    (hKbd : IsForwardBounded p K) (hKconv : Convex ℝ K) (hKne : K.Nonempty) {T : X → X}
    (hTK : IsTInvariant T K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hTIcl : IsForwardClosed p.quasiMetric ((fun x ↦ T x - x) '' K))
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) : ∃ x ∈ K, T x = x := by
  obtain ⟨x, hxK, hconv⟩ :=
    exists_sub_id_forwardConvergesTo_zero p hban hKne hKconv hKcl hKbd hTK hTne hfb
  have h0mem : (0 : X) ∈ (fun z ↦ T z - z) '' K :=
    hTIcl.mem_of_forwardConvergesTo (fun n ↦ ⟨x n, hxK n, rfl⟩) hconv
  obtain ⟨z, hzK, hz0⟩ := h0mem
  exact ⟨z, hzK, sub_eq_zero.mp hz0⟩

/-- A sequence $\{x_n\} \subset K$ is a *fixed-point $f$-approximating sequence* for $T$ in $K$
(`\label{SAPF}`, `main.tex:638–641`) if $\|x_n - T x_n| \to 0$. -/
def IsFixedPointForwardApproxSeq (p : Metric.AsymmetricNorm X) (K : Set X) (T : X → X)
    (x : ℕ → X) : Prop :=
  (∀ n, x n ∈ K) ∧ Tendsto (fun n ↦ p (x n - T (x n))) atTop (𝓝 0)

theorem isFixedPointForwardApproxSeq_def (p : Metric.AsymmetricNorm X) (K : Set X) (T : X → X)
    (x : ℕ → X) :
    IsFixedPointForwardApproxSeq p K T x =
      ((∀ n, x n ∈ K) ∧ Tendsto (fun n ↦ p (x n - T (x n))) atTop (𝓝 0)) := by rfl

@[simp] theorem isFixedPointForwardApproxSeq_iff {p : Metric.AsymmetricNorm X} {K : Set X}
    {T : X → X} {x : ℕ → X} :
    IsFixedPointForwardApproxSeq p K T x ↔
      (∀ n, x n ∈ K) ∧ Tendsto (fun n ↦ p (x n - T (x n))) atTop (𝓝 0) := by exact Iff.rfl

/-- **Lemma 5.7** (`\label{SAPF}`, `main.tex:635–664`): under $f$-Banach completeness and
$f$-convergence $\Rightarrow$ $b$-convergence, every $f$-non-expansive self-map $T : K \to K$ on
a nonempty, convex, $f$-closed, $f$-bounded set $K$ admits a fixed-point $f$-approximating
sequence. -/
theorem exists_fixedPointForwardApproxSeq (p : Metric.AsymmetricNorm X) (hban : IsForwardBanach p)
    {K : Set X} (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    (hKcl : IsForwardClosed p.quasiMetric K) (hKbd : IsForwardBounded p K) {T : X → X}
    (hTK : IsTInvariant T K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) :
    ∃ x : ℕ → X, IsFixedPointForwardApproxSeq p K T x := by
  obtain ⟨x, hxK, hconv⟩ :=
    exists_sub_id_forwardConvergesTo_zero p hban hKne hKconv hKcl hKbd hTK hTne hfb
  have hback := backwardConvergesTo_iff.mp
    (forwardImpBackwardConvergence_iff.mp hfb (fun n ↦ T (x n) - x n) 0 hconv)
  refine ⟨x, hxK, ?_⟩
  simpa [Metric.AsymmetricNorm.quasiMetric_apply, sub_eq_add_neg, add_comm] using hback

/-! ### Lemma 5.8: Goebel-Karlovitz type lemma -/

private theorem gk_levelSet_props (p : Metric.AsymmetricNorm X) {K : Set X} {T : X → X}
    {x : ℕ → X} (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hmin : IsMinimalTInvariant p T K) (happrox : IsFixedPointForwardApproxSeq p K T x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (s : ℝ) :
    let L : Set X := {w ∈ K | ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, p (x (φ m) - w) ≤ s + ε}
    IsForwardClosed p.quasiMetric L ∧ Convex ℝ L ∧ IsTInvariant T L := by
  obtain ⟨_, hKcl, hKconv, hKT, _⟩ := isMinimalTInvariant_iff.mp hmin
  intro L
  refine ⟨?_, ?_, ?_⟩
  · rw [isForwardClosed_iff]
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    rw [← isOpen_compl_iff, ← isForwardOpen_def, isForwardOpen_iff]
    intro w hw
    by_cases hwK : w ∈ K
    · have hnot : ¬ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, p (x (φ m) - w) ≤ s + ε := fun h ↦ hw ⟨hwK, h⟩
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      refine ⟨ε / 2, half_pos hε, fun u hu huL ↦ ?_⟩
      have huw : p (u - w) < ε / 2 := mem_forwardOpenBall.mp hu
      obtain ⟨N, hN⟩ := huL.2 (ε / 2) (half_pos hε)
      obtain ⟨m, hmN, hmgt⟩ := hfreq N
      have htri : p (x (φ m) - w) ≤ p (x (φ m) - u) + p (u - w) := by
        rw [show x (φ m) - w = (x (φ m) - u) + (u - w) by abel]
        exact p.map_add_le _ _
      linarith [hN m hmN]
    · have hKopen : IsForwardOpen p.quasiMetric Kᶜ := by
        rw [isForwardOpen_def]
        exact (isForwardClosed_iff.mp hKcl).isOpen_compl
      obtain ⟨r, hr, hball⟩ := isForwardOpen_iff.mp hKopen w hwK
      exact ⟨r, hr, fun u hu huL ↦ hball hu huL.1⟩
  · rintro w₁ ⟨hw₁K, hw₁⟩ w₂ ⟨hw₂K, hw₂⟩ a b ha hb hab
    refine ⟨hKconv hw₁K hw₂K ha hb hab, fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hw₁ ε hε
    obtain ⟨N₂, hN₂⟩ := hw₂ ε hε
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have hdecomp : x (φ m) - (a • w₁ + b • w₂) =
        a • (x (φ m) - w₁) + b • (x (φ m) - w₂) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hdecomp]
    calc p (a • (x (φ m) - w₁) + b • (x (φ m) - w₂))
        ≤ p (a • (x (φ m) - w₁)) + p (b • (x (φ m) - w₂)) := p.map_add_le _ _
      _ = a * p (x (φ m) - w₁) + b * p (x (φ m) - w₂) := by
          rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
      _ ≤ a * (s + ε) + b * (s + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left (hN₁ m ((le_max_left _ _).trans hm)) ha)
            (mul_le_mul_of_nonneg_left (hN₂ m ((le_max_right _ _).trans hm)) hb)
      _ = s + ε := by rw [← add_mul, hab, one_mul]
  · rw [isTInvariant_iff]
    rintro _ ⟨w, ⟨hwK, hw⟩, rfl⟩
    refine ⟨isTInvariant_iff_mapsTo.mp hKT hwK, fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hw (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp happrox.2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    have hm1 : N₁ ≤ m := (le_max_left N₁ N₂).trans hm
    have hm2 : N₂ ≤ φ m := ((le_max_right N₁ N₂).trans hm).trans (hφ.id_le m)
    have hdiff : p (x (φ m) - T (x (φ m))) < ε / 2 := by
      have h := hN₂ (φ m) hm2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg _)] at h
      exact h
    have hne : p (T (x (φ m)) - T w) ≤ p (x (φ m) - w) :=
      isForwardNonexpansiveOn_iff.mp hTne w hwK (x (φ m)) (happrox.1 (φ m))
    have htri : p (x (φ m) - T w) ≤ p (x (φ m) - T (x (φ m))) + p (T (x (φ m)) - T w) := by
      rw [show x (φ m) - T w = (x (φ m) - T (x (φ m))) + (T (x (φ m)) - T w) by abel]
      exact p.map_add_le _ _
    linarith [hN₁ m hm1]

private theorem gk_subseq_const_limit (p : Metric.AsymmetricNorm X) {K : Set X} {T : X → X}
    {x : ℕ → X} (hKbdd : IsAsymmetricBounded p K) (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hmin : IsMinimalTInvariant p T K) (happrox : IsFixedPointForwardApproxSeq p K T x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : X} (hy : y ∈ K) {s' : ℝ}
    (hlim : Tendsto (fun m ↦ p (x (φ m) - y)) atTop (𝓝 s')) :
    ∀ z ∈ K, Tendsto (fun m ↦ p (x (φ m) - z)) atTop (𝓝 s') := by
  obtain ⟨_, _, _, _, hKmin⟩ := isMinimalTInvariant_iff.mp hmin
  intro z hz
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hψδ⟩ := exists_strictMono_of_forall_exists hfreq
  have hIcc : ∀ j, p (x (φ (ψ j)) - z) ∈ Set.Icc 0 (asymmetricDiam p K) := fun j ↦
    ⟨p.nonneg _, le_asymmetricDiam hKbdd hz (happrox.1 (φ (ψ j)))⟩
  obtain ⟨t, _, θ, hθ, htlim⟩ := isCompact_Icc.tendsto_subseq hIcc
  have hts' : t ≠ s' := by
    intro hEq
    subst hEq
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htlim δ hδ
    exact not_lt_of_ge (hψδ (θ N)) (hN N le_rfl)
  let σ : ℕ → ℕ := φ ∘ ψ ∘ θ
  have hσ : StrictMono σ := hφ.comp (hψ.comp hθ)
  have hylim : Tendsto (fun k ↦ p (x (σ k) - y)) atTop (𝓝 s') :=
    hlim.comp (hψ.comp hθ).tendsto_atTop
  have hzlim : Tendsto (fun k ↦ p (x (σ k) - z)) atTop (𝓝 t) := htlim
  let L : Set X := {w ∈ K | ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, p (x (σ k) - w) ≤ min t s' + ε}
  obtain ⟨hLcl, hLconv, hLT⟩ := gk_levelSet_props p hTne hmin happrox hσ (min t s')
  have hmem_of_le : ∀ {w : X} {r : ℝ}, w ∈ K →
      Tendsto (fun k ↦ p (x (σ k) - w)) atTop (𝓝 r) → r ≤ min t s' → w ∈ L := by
    intro w r hwK hwr hle
    refine ⟨hwK, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwr ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hnotmem_of_gt : ∀ {w : X} {r : ℝ},
      Tendsto (fun k ↦ p (x (σ k) - w)) atTop (𝓝 r) → min t s' < r → w ∉ L := by
    intro w r hwr hlt hwL
    let ε := (r - min t s') / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    have hε2 : 2 * ε = r - min t s' := by dsimp [ε]; ring
    obtain ⟨N₁, hN₁⟩ := hwL.2 ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hwr ε hε
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  rcases lt_or_gt_of_ne hts' with hlt | hgt
  · have hzL : z ∈ L := hmem_of_le hz hzlim (min_eq_left hlt.le).symm.le
    have hLK : L = K := hKmin L (fun _ h ↦ h.1) ⟨z, hzL⟩ hLcl hLconv hLT
    exact hnotmem_of_gt hylim (by rw [min_eq_left hlt.le]; exact hlt) (hLK.symm ▸ hy)
  · have hyL : y ∈ L := hmem_of_le hy hylim (min_eq_right hgt.le).symm.le
    have hLK : L = K := hKmin L (fun _ h ↦ h.1) ⟨y, hyL⟩ hLcl hLconv hLT
    exact hnotmem_of_gt hzlim (by rw [min_eq_right hgt.le]; exact hgt) (hLK.symm ▸ hz)

private theorem gk_subseq_limit_eq_diam (p : Metric.AsymmetricNorm X) {K : Set X} {T : X → X}
    {x : ℕ → X} (hKwc : IsWeaklyForwardCompact p K) (hKbdd : IsAsymmetricBounded p K)
    (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    (hmin : IsMinimalTInvariant p T K) (happrox : IsFixedPointForwardApproxSeq p K T x)
    {φ : ℕ → ℕ} {s' : ℝ} (hall : ∀ z ∈ K, Tendsto (fun m ↦ p (x (φ m) - z)) atTop (𝓝 s')) :
    s' = asymmetricDiam p K := by
  obtain ⟨hKne, hKcl, hKconv, hKT, hKmin⟩ := isMinimalTInvariant_iff.mp hmin
  obtain ⟨Cfb, hCfb, hneg⟩ := (forwardImpBackwardConvergence_iff_exists_neg_le_mul p).mp hfb
  let F : Set X := {u ∈ K | ∀ z ∈ K, p (u - z) ≤ s'}
  have hFne : F.Nonempty := by
    let tail : ℕ → Set X := fun k ↦ {v : X | ∃ m ≥ k, v = x (φ m)}
    let C : ℕ → Set X := fun k ↦ forwardClosure p.quasiMetric (convexHull ℝ (tail k))
    have hCsub : ∀ k, C k ⊆ K := fun k ↦ by
      have htk : tail k ⊆ K := by rintro _ ⟨m, _, rfl⟩; exact happrox.1 (φ m)
      let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      dsimp only [C]
      rw [forwardClosure_def]
      exact closure_minimal (convexHull_min htk hKconv) (isForwardClosed_iff.mp hKcl)
    have hCcl : ∀ k, IsForwardClosed p.quasiMetric (C k) := fun k ↦ by
      rw [isForwardClosed_iff]
      dsimp only [C]
      rw [forwardClosure_def]
      let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      exact isClosed_closure
    have hCconv : ∀ k, Convex ℝ (C k) := fun k ↦
      Convex.forwardClosure p (convex_convexHull ℝ (tail k))
    have hCanti : ∀ k, C (k + 1) ⊆ C k := fun k ↦ by
      let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      dsimp only [C]
      rw [forwardClosure_def, forwardClosure_def]
      refine closure_mono (convexHull_mono ?_)
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨m, Nat.le_of_succ_le hm, rfl⟩
    have hCne : ∀ k, (C k).Nonempty := fun k ↦ by
      let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      exact ⟨x (φ k), by
        dsimp only [C]
        rw [forwardClosure_def]
        exact subset_closure (subset_convexHull ℝ (tail k) ⟨k, le_rfl, rfl⟩)⟩
    have hCinter : (⋂ k : ℕ, C k).Nonempty := by
      let _ : TopologicalSpace X := weakForwardTopology p
      exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hCanti hCne
        (isWeaklyForwardCompact_iff.mp
          (hKwc.subset_isWeaklyForwardCompact_of_isForwardClosed_of_convex
            (hCsub 0) (hCcl 0) (hCconv 0)))
        (fun k ↦ isWeaklyForwardClosed_iff.mp ((hCcl k).isWeaklyForwardClosed_of_convex (hCconv k)))
    obtain ⟨w₀, hw₀⟩ := hCinter
    have hw₀C : ∀ k, w₀ ∈ C k := Set.mem_iInter.mp hw₀
    refine ⟨w₀, hCsub 0 (hw₀C 0), fun z hz ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hall z hz) (ε / 2) (half_pos hε)
    obtain ⟨u, hu, huw₀⟩ := (mem_forwardClosure_iff.mp (hw₀C k))
      (ε / (2 * Cfb)) (div_pos hε (by linarith))
    have hwu : p (w₀ - u) < ε / 2 := by
      rw [show w₀ - u = -(u - w₀) by abel]
      have h1 : p (u - w₀) < ε / (2 * Cfb) := huw₀
      calc p (-(u - w₀)) ≤ Cfb * p (u - w₀) := hneg (u - w₀)
        _ < Cfb * (ε / (2 * Cfb)) := mul_lt_mul_of_pos_left h1 hCfb
        _ = ε / 2 := by field_simp [hCfb.ne']
    have hSz_conv : Convex ℝ {v : X | p (v - z) ≤ s' + ε / 2} := by
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      change p ((a • v₁ + b • v₂) - z) ≤ s' + ε / 2
      have hdec : (a • v₁ + b • v₂) - z = a • (v₁ - z) + b • (v₂ - z) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [hdec]
      calc p (a • (v₁ - z) + b • (v₂ - z))
          ≤ p (a • (v₁ - z)) + p (b • (v₂ - z)) := p.map_add_le _ _
        _ = a * p (v₁ - z) + b * p (v₂ - z) := by
            rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
        _ ≤ a * (s' + ε / 2) + b * (s' + ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
        _ = s' + ε / 2 := by rw [← add_mul, hab, one_mul]
    have htail_sub : tail k ⊆ {v : X | p (v - z) ≤ s' + ε / 2} := by
      rintro _ ⟨m, hm, rfl⟩
      have h1 := hk m hm
      rw [Real.dist_eq, abs_lt] at h1
      change p (x (φ m) - z) ≤ s' + ε / 2
      linarith
    have huz : p (u - z) ≤ s' + ε / 2 := convexHull_min htail_sub hSz_conv hu
    have htri : p (w₀ - z) ≤ p (w₀ - u) + p (u - z) := by
      rw [show w₀ - z = (w₀ - u) + (u - z) by abel]
      exact p.map_add_le _ _
    linarith
  have hFcl : IsForwardClosed p.quasiMetric F := by
    rw [isForwardClosed_iff]
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    rw [← isOpen_compl_iff, ← isForwardOpen_def, isForwardOpen_iff]
    intro u hu
    by_cases huK : u ∈ K
    · have hnot : ¬ ∀ z ∈ K, p (u - z) ≤ s' := fun h ↦ hu ⟨huK, h⟩
      push Not at hnot
      obtain ⟨z, hzK, hlt⟩ := hnot
      refine ⟨(p (u - z) - s') / Cfb, div_pos (sub_pos.mpr hlt) hCfb, fun w hw hwF ↦ ?_⟩
      have hwu : p (w - u) < (p (u - z) - s') / Cfb := mem_forwardOpenBall.mp hw
      have huw : p (u - w) < p (u - z) - s' := by
        rw [show u - w = -(w - u) by abel]
        calc p (-(w - u)) ≤ Cfb * p (w - u) := hneg (w - u)
          _ < Cfb * ((p (u - z) - s') / Cfb) := mul_lt_mul_of_pos_left hwu hCfb
          _ = p (u - z) - s' := mul_div_cancel₀ _ hCfb.ne'
      have htri : p (u - z) ≤ p (u - w) + p (w - z) := by
        rw [show u - z = (u - w) + (w - z) by abel]
        exact p.map_add_le _ _
      linarith [hwF.2 z hzK]
    · have hKopen : IsForwardOpen p.quasiMetric Kᶜ := by
        rw [isForwardOpen_def]
        exact (isForwardClosed_iff.mp hKcl).isOpen_compl
      obtain ⟨r, hr, hball⟩ := isForwardOpen_iff.mp hKopen u huK
      exact ⟨r, hr, fun w hw hwF ↦ hball hw hwF.1⟩
  have hFconv : Convex ℝ F := by
    rintro u₁ ⟨hu₁K, hu₁⟩ u₂ ⟨hu₂K, hu₂⟩ a b ha hb hab
    refine ⟨hKconv hu₁K hu₂K ha hb hab, fun z hz ↦ ?_⟩
    have hdec : (a • u₁ + b • u₂) - z = a • (u₁ - z) + b • (u₂ - z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hdec]
    calc p (a • (u₁ - z) + b • (u₂ - z))
        ≤ p (a • (u₁ - z)) + p (b • (u₂ - z)) := p.map_add_le _ _
      _ = a * p (u₁ - z) + b * p (u₂ - z) := by
          rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
      _ ≤ a * s' + b * s' :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁ z hz) ha)
            (mul_le_mul_of_nonneg_left (hu₂ z hz) hb)
      _ = s' := by rw [← add_mul, hab, one_mul]
  have hFT : IsTInvariant T F := by
    rw [isTInvariant_iff]
    rintro _ ⟨v₁, ⟨hv₁K, hv₁⟩, rfl⟩
    refine ⟨isTInvariant_iff_mapsTo.mp hKT hv₁K, fun v hv ↦
      le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    have hv_cl : v ∈ forwardClosure p.quasiMetric (convexHull ℝ (T '' K)) :=
      hmin.eq_forwardClosure_convexHull_image ▸ hv
    obtain ⟨v₀, hv₀, hv₀v⟩ := mem_forwardClosure_iff.mp hv_cl ε hε
    have hSv₁_conv : Convex ℝ {w : X | p (T v₁ - w) ≤ s'} := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change p (T v₁ - (a • w₁ + b • w₂)) ≤ s'
      have hdec : T v₁ - (a • w₁ + b • w₂) = a • (T v₁ - w₁) + b • (T v₁ - w₂) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      rw [hdec]
      calc p (a • (T v₁ - w₁) + b • (T v₁ - w₂))
          ≤ p (a • (T v₁ - w₁)) + p (b • (T v₁ - w₂)) := p.map_add_le _ _
        _ = a * p (T v₁ - w₁) + b * p (T v₁ - w₂) := by
            rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
        _ ≤ a * s' + b * s' :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = s' := by rw [← add_mul, hab, one_mul]
    have hTK_sub : T '' K ⊆ {w : X | p (T v₁ - w) ≤ s'} := by
      rintro _ ⟨y, hy, rfl⟩
      exact (isForwardNonexpansiveOn_iff.mp hTne y hy v₁ hv₁K).trans (hv₁ y hy)
    have hTv₁v₀ : p (T v₁ - v₀) ≤ s' := convexHull_min hTK_sub hSv₁_conv hv₀
    have htri : p (T v₁ - v) ≤ p (T v₁ - v₀) + p (v₀ - v) := by
      rw [show T v₁ - v = (T v₁ - v₀) + (v₀ - v) by abel]
      exact p.map_add_le _ _
    have hv₀v' : p (v₀ - v) < ε := hv₀v
    linarith
  have hFK : F = K := hKmin F (fun _ h ↦ h.1) hFne hFcl hFconv hFT
  obtain ⟨y₀, hy₀⟩ := hKne
  refine le_antisymm ?_ ?_
  · exact le_of_tendsto (hall y₀ hy₀)
      (Eventually.of_forall fun m ↦ le_asymmetricDiam hKbdd hy₀ (happrox.1 (φ m)))
  · exact asymmetricDiam_le_of_forall ⟨y₀, hy₀⟩ fun u hu v hv ↦ (hFK.symm ▸ hv).2 u hu

/-- **Lemma 5.8** (`\label{GK}`, `main.tex:668–735`, Goebel-Karlovitz type lemma): if $K$ is a
weakly $f$-compact, $f$-bounded, minimal $T$-invariant subset for an $f$-non-expansive map $T$ in
an asymmetric normed space where $f$-convergence implies $b$-convergence, and $\{x_n\}$ is a
fixed-point $f$-approximating sequence for $T$ in $K$, then $\|x_n - y| \to \mathrm{Diam}(K)$ for
all $y \in K$. (Note: $f$-completeness is only needed via Lemma 5.7 to produce $\{x_n\}$.) -/
theorem tendsto_asymmetricDiam_of_isMinimalTInvariant (p : Metric.AsymmetricNorm X) {K : Set X}
    {T : X → X} {x : ℕ → X} (hKwc : IsWeaklyForwardCompact p K) (hKbd : IsForwardBounded p K)
    (hTne : IsForwardNonexpansiveOn p.quasiMetric K T)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) (hmin : IsMinimalTInvariant p T K)
    (happrox : IsFixedPointForwardApproxSeq p K T x) :
    ∀ y ∈ K, Tendsto (fun n ↦ p (x n - y)) atTop (𝓝 (asymmetricDiam p K)) := by
  have hKbdd : IsAsymmetricBounded p K := hKbd.isAsymmetricBounded_of_forwardImpBackward hfb
  intro y hy
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ, hφε⟩ := exists_strictMono_of_forall_exists hfreq
  have hIcc : ∀ m, p (x (φ m) - y) ∈ Set.Icc 0 (asymmetricDiam p K) := fun m ↦
    ⟨p.nonneg _, le_asymmetricDiam hKbdd hy (happrox.1 (φ m))⟩
  obtain ⟨s', _, ψ, hψ, hslim⟩ := isCompact_Icc.tendsto_subseq hIcc
  have hall := gk_subseq_const_limit p hKbdd hTne hmin happrox (hφ.comp hψ) hy hslim
  have heq : s' = asymmetricDiam p K :=
    gk_subseq_limit_eq_diam p hKwc hKbdd hTne hfb hmin happrox hall
  rw [heq] at hslim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hslim ε hε
  exact not_lt_of_ge (hφε (ψ N)) (hN N le_rfl)

/-! ### Theorem 5.9: Kirk-type theorem -/

/-- **Theorem 5.9** (`\label{Kirk}`, `main.tex:737–752`, Kirk-type theorem): let $(X, p)$ be an
$f$-Banach space in which $f$-convergence implies $b$-convergence, and let $K \subseteq X$ be
nonempty, convex, $f$-bounded, weakly $f$-compact, and have forward normal structure. Then every
$f$-non-expansive mapping $T : K \to K$ has a fixed point in $K$. (Note: $f$-closedness of $K$
follows automatically from weak $f$-compactness and `ForwardImpBackwardConvergence`.) -/
theorem exists_fixedPoint_kirk_type (p : Metric.AsymmetricNorm X) (hban : IsForwardBanach p)
    {K : Set X} (hKne : K.Nonempty) (hKconv : Convex ℝ K) (hKbd : IsForwardBounded p K)
    (hKwc : IsWeaklyForwardCompact p K) {T : X → X} (hTK : IsTInvariant T K)
    (hTne : IsForwardNonexpansiveOn p.quasiMetric K T) (hns : HasForwardNormalStructure p K)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) : ∃ x ∈ K, T x = x := by
  obtain ⟨D, hDK, hDmin⟩ :=
    exists_minimalTInvariant_of_forwardImpBackward p hfb hKne hKconv hKwc hTK
  obtain ⟨hDne, hDcl, hDconv, hDT, _⟩ := isMinimalTInvariant_iff.mp hDmin
  have hDbd : IsForwardBounded p D := hKbd.subset hDK
  have hDbdd : IsAsymmetricBounded p D := hDbd.isAsymmetricBounded_of_forwardImpBackward hfb
  have hDwc : IsWeaklyForwardCompact p D :=
    hKwc.subset_isWeaklyForwardCompact_of_isForwardClosed_of_convex hDK hDcl hDconv
  have hDTne : IsForwardNonexpansiveOn p.quasiMetric D T := isForwardNonexpansiveOn_iff.mpr
    fun u hu v hv ↦ isForwardNonexpansiveOn_iff.mp hTne u (hDK hu) v (hDK hv)
  obtain ⟨x, happrox⟩ := exists_fixedPointForwardApproxSeq p hban hDne hDconv hDcl
    hDbd hDT hDTne hfb
  have hgk := tendsto_asymmetricDiam_of_isMinimalTInvariant p hDwc hDbd hDTne hfb hDmin happrox
  have hDsub : D.Subsingleton := by
    rw [← asymmetricDiam_eq_zero_iff_subsingleton hDbdd]
    rcases eq_or_lt_of_le (asymmetricDiam_nonneg p D) with h0 | hpos
    · exact h0.symm
    · obtain ⟨x₀, hx₀, hrad⟩ := (hasForwardNormalStructure_iff.mp hns).2 D hDK hDconv hDbdd hpos
      have hle : asymmetricDiam p D ≤ forwardRadius p x₀ D :=
        le_of_tendsto (hgk x₀ hx₀)
          (Eventually.of_forall fun n ↦ le_forwardRadius hDbdd hx₀ (happrox.1 n))
      linarith
  obtain ⟨u, huD⟩ := hDne
  exact ⟨u, hDK huD, hDsub (isTInvariant_iff_mapsTo.mp hDT huD) huD⟩

end Papers.arxiv_2305_08856

end
