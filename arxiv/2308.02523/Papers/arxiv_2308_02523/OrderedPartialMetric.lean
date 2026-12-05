module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed points of four generalized contractive mappings in ordered partial metric
   spaces", arXiv:2308.02523 (v1), https://arxiv.org/abs/2308.02523. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricLike.SymmMetric
public import PaperLib.Topology.FixedPoint.WeakContraction
public import PaperLib.Topology.FixedPoint.JungckContraction
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Tactic

/-!
# Ordered Partial Metric Preliminaries and Literature Fixed-Point Theorems

This module formalizes Section 1 of Talat Nazir and Sergei Silvestrov, *Unique common fixed points
of four generalized contractive mappings in ordered partial metric spaces* (`arXiv:2308.02523v1`),
under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Matthews' interval partial metric**: re-export of Matthews' closed-interval partial metric
   (`intervalPartialMetric_isPartialMetric`).
2. **Dominated and dominating self-maps**: `IsDominated`, `IsDominating`, their definitional and
   evaluation APIs, concrete examples on `[0, ∞)` and `[0, 1]`, and the compiled-source erratum
   witness showing that $x \mapsto k x$ does not map $[0, 1]$ into $[0, 1]$ for $k > 1$.
3. **Dorić control functions**: `IsDoricPsi`, `IsDoricPhi`, their APIs, and reusable contraction
   convergence lemmas (`doric_zero_of_le_sub`, `doric_le_of_le_sub_max`,
   `doric_eq_zero_of_limsup`, `doric_tendsto_zero_of_antitone`).
4. **Section 1 literature fixed-point theorems** proved directly under standard Lean axioms:
   Zhang–Song (`zhangSong_commonFixedPt`), Aydi (`aydi_orderedPartialMetric_fixedPt`), and
   Abbas–Nazir (`abbasNazir_orderedPartialMetric_fixedPt`).

## Main declarations

- `Papers.arxiv_2308_02523.intervalPartialMetric_isPartialMetric`
- `Papers.arxiv_2308_02523.IsDominated`, `Papers.arxiv_2308_02523.IsDominating`
- `Papers.arxiv_2308_02523.example1_7_maps_dominated_dominating_Ici`,
  `Papers.arxiv_2308_02523.example1_7_clamped_unitInterval`,
  `Papers.arxiv_2308_02523.example1_7_not_mapsTo_unitInterval`
- `Papers.arxiv_2308_02523.IsDoricPsi`, `Papers.arxiv_2308_02523.IsDoricPhi`,
  `Papers.arxiv_2308_02523.doric_zero_of_le_sub`,
  `Papers.arxiv_2308_02523.doric_le_of_le_sub_max`,
  `Papers.arxiv_2308_02523.doric_eq_zero_of_limsup`,
  `Papers.arxiv_2308_02523.doric_tendsto_zero_of_antitone`
- `Papers.arxiv_2308_02523.zhangSong_commonFixedPt`,
  `Papers.arxiv_2308_02523.aydi_orderedPartialMetric_fixedPt`,
  `Papers.arxiv_2308_02523.abbasNazir_orderedPartialMetric_fixedPt`

## Source correspondence

- Example 1.2 (`NaSeExam1.2.`): `intervalPartialMetric_isPartialMetric`.
- Definition 1.6 (`NaSeDefinition1.6.`): `IsDominated`, `IsDominating`.
- Example 1.7 (`NaSeExam1.7.`): `example1_7_maps_dominated_dominating_Ici`,
  `example1_7_clamped_unitInterval`, `example1_7_not_mapsTo_unitInterval`.
- Theorem 1.8 (`NaSeTheorem1.8.`): `zhangSong_commonFixedPt`.
- Theorem 1.9 (`NaSeTheorem1.9.`): `aydi_orderedPartialMetric_fixedPt`.
- Definition 1.10 (`NaSedefinition1.10.`): `IsDoricPsi`, `IsDoricPhi`.
- Theorem 1.11 (`NaSeTheorem1.11`): `abbasNazir_orderedPartialMetric_fixedPt`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_2308_02523

/-! ### Matthews' Interval Partial Metric -/

/-- Matthews' closed-interval partial metric $p([a, b], [c, d]) = \max\{b, d\} - \min\{a, c\}$
on nonempty closed real intervals is a partial metric. -/
theorem intervalPartialMetric_isPartialMetric :
    Metric.IsPartialMetric Metric.closedIntervalPartialDist :=
  Metric.isPartialMetric_closedIntervalPartialDist

/-! ### Dominated and Dominating Self-Maps -/

section DominatedDominating

variable {X : Type*} [LE X]

/-- A self-mapping $f : X \to X$ on a preordered or partially ordered set is *dominated* if
$f(x) \le x$ for every $x \in X$. -/
def IsDominated (f : X → X) : Prop :=
  ∀ x, f x ≤ x

/-- Definitional unfolding of `IsDominated`. -/
lemma isDominated_def (f : X → X) : IsDominated f = ∀ x, f x ≤ x := by rfl

/-- Unfolding characterization of `IsDominated`. -/
@[simp, grind =]
lemma isDominated_iff {f : X → X} : IsDominated f ↔ ∀ x, f x ≤ x := by exact Iff.rfl

/-- Pointwise evaluation of a dominated mapping. -/
lemma IsDominated.apply {f : X → X} (hf : IsDominated f) (x : X) : f x ≤ x :=
  hf x

/-- A self-mapping $g : X \to X$ on a preordered or partially ordered set is *dominating* if
$x \le g(x)$ for every $x \in X$. -/
def IsDominating (g : X → X) : Prop :=
  ∀ x, x ≤ g x

/-- Definitional unfolding of `IsDominating`. -/
lemma isDominating_def (g : X → X) : IsDominating g = ∀ x, x ≤ g x := by rfl

/-- Unfolding characterization of `IsDominating`. -/
@[simp, grind =]
lemma isDominating_iff {g : X → X} : IsDominating g ↔ ∀ x, x ≤ g x := by exact Iff.rfl

/-- Pointwise evaluation of a dominating mapping. -/
lemma IsDominating.apply {g : X → X} (hg : IsDominating g) (x : X) : x ≤ g x :=
  hg x

end DominatedDominating

section ScalingExamples

/-- On $[0, \infty)$ with the usual order, for every $k \ge 1$, the map $x \mapsto x / k$ is
dominated and the map $x \mapsto k x$ is dominating. -/
theorem example1_7_maps_dominated_dominating_Ici {k : ℝ} (hk : 1 ≤ k) :
    IsDominated (fun x : Ici (0 : ℝ) ↦
        (⟨x.1 / k, div_nonneg x.2 (by linarith)⟩ : Ici (0 : ℝ))) ∧
      IsDominating (fun x : Ici (0 : ℝ) ↦
        (⟨k * x.1, mul_nonneg (by linarith) x.2⟩ : Ici (0 : ℝ))) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change x.1 / k ≤ x.1
    exact div_le_self x.2 hk
  · change x.1 ≤ k * x.1
    exact le_mul_of_one_le_left x.2 hk

/-- On $[0, 1]$ with the usual order, for every $k \ge 1$, the map $x \mapsto x / k$ is dominated
and the clamped scaling map $x \mapsto \min(k x, 1)$ is dominating. -/
theorem example1_7_clamped_unitInterval {k : ℝ} (hk : 1 ≤ k) :
    IsDominated (fun x : Icc (0 : ℝ) 1 ↦
        (⟨x.1 / k, ⟨div_nonneg x.2.1 (by linarith),
          (div_le_self x.2.1 hk).trans x.2.2⟩⟩ : Icc (0 : ℝ) 1)) ∧
      IsDominating (fun x : Icc (0 : ℝ) 1 ↦
        (⟨min (k * x.1) 1, ⟨le_min (mul_nonneg (by linarith) x.2.1) zero_le_one,
          min_le_right _ _⟩⟩ : Icc (0 : ℝ) 1)) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change x.1 / k ≤ x.1
    exact div_le_self x.2.1 hk
  · change x.1 ≤ min (k * x.1) 1
    exact le_min (le_mul_of_one_le_left x.2.1 hk) x.2.2

/-- Erratum witness: for every $k > 1$, the unclamped scaling map $x \mapsto k x$ does not map
$[0, 1]$ into $[0, 1]$, since $k \cdot 1 = k > 1$. -/
theorem example1_7_not_mapsTo_unitInterval {k : ℝ} (hk : 1 < k) :
    ¬ MapsTo (fun x : ℝ ↦ k * x) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro hmap
  have hmem := hmap (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
  have hle : k * 1 ≤ 1 := hmem.2
  linarith

end ScalingExamples

/-! ### Dorić Control Functions -/

section DoricControlFunctions

/-- A Dorić upper control function $\psi : \mathbb{R} \to \mathbb{R}$ maps $[0, \infty)$ into
$[0, \infty)$, is continuous and nondecreasing on $[0, \infty)$, and vanishes on $[0, \infty)$
if and only if its argument is $0$. -/
def IsDoricPsi (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
    ∀ t ≥ 0, ψ t = 0 ↔ t = 0

/-- Definitional unfolding of `IsDoricPsi`. -/
lemma isDoricPsi_def (ψ : ℝ → ℝ) :
    IsDoricPsi ψ =
      (MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ∀ t ≥ 0, ψ t = 0 ↔ t = 0) := by rfl

/-- Unfolding characterization of `IsDoricPsi`. -/
@[simp, grind =]
lemma isDoricPsi_iff {ψ : ℝ → ℝ} :
    IsDoricPsi ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ ContinuousOn ψ (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        ∀ t ≥ 0, ψ t = 0 ↔ t = 0 := by exact Iff.rfl

/-- A Dorić lower control function $\varphi : \mathbb{R} \to \mathbb{R}$ maps $[0, \infty)$ into
$[0, \infty)$, is lower semicontinuous on $[0, \infty)$, and vanishes on $[0, \infty)$ if and
only if its argument is $0$. -/
def IsDoricPhi (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn φ (Ici 0) ∧
    ∀ t ≥ 0, φ t = 0 ↔ t = 0

/-- Definitional unfolding of `IsDoricPhi`. -/
lemma isDoricPhi_def (φ : ℝ → ℝ) :
    IsDoricPhi φ =
      (MapsTo φ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn φ (Ici 0) ∧
        ∀ t ≥ 0, φ t = 0 ↔ t = 0) := by rfl

/-- Unfolding characterization of `IsDoricPhi`. -/
@[simp, grind =]
lemma isDoricPhi_iff {φ : ℝ → ℝ} :
    IsDoricPhi φ ↔
      MapsTo φ (Ici 0) (Ici 0) ∧ LowerSemicontinuousOn φ (Ici 0) ∧
        ∀ t ≥ 0, φ t = 0 ↔ t = 0 := by exact Iff.rfl

namespace IsDoricPsi

variable {ψ : ℝ → ℝ}

/-- Every Dorić upper control function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma mapsTo (hψ : IsDoricPsi ψ) : MapsTo ψ (Ici 0) (Ici 0) := hψ.1

/-- Every Dorić upper control function is continuous on $[0, \infty)$. -/
lemma continuousOn (hψ : IsDoricPsi ψ) : ContinuousOn ψ (Ici 0) := hψ.2.1

/-- Every Dorić upper control function is nondecreasing on $[0, \infty)$. -/
lemma monotoneOn (hψ : IsDoricPsi ψ) : MonotoneOn ψ (Ici 0) := hψ.2.2.1

/-- On $[0, \infty)$, a Dorić upper control function vanishes if and only if its argument
is $0$. -/
lemma map_eq_zero_iff (hψ : IsDoricPsi ψ) {t : ℝ} (ht : 0 ≤ t) : ψ t = 0 ↔ t = 0 :=
  hψ.2.2.2 t ht

/-- Every Dorić upper control function vanishes at $0$. -/
lemma map_zero (hψ : IsDoricPsi ψ) : ψ 0 = 0 :=
  (hψ.map_eq_zero_iff le_rfl).mpr rfl

/-- Every Dorić upper control function is nonnegative on $[0, \infty)$. -/
lemma map_nonneg (hψ : IsDoricPsi ψ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ψ t :=
  hψ.mapsTo ht

/-- Every Dorić upper control function is strictly positive on $(0, \infty)$. -/
lemma map_pos (hψ : IsDoricPsi ψ) {t : ℝ} (ht : 0 < t) : 0 < ψ t :=
  lt_of_le_of_ne (hψ.map_nonneg ht.le) fun h ↦ ht.ne' ((hψ.map_eq_zero_iff ht.le).mp h.symm)

end IsDoricPsi

namespace IsDoricPhi

variable {φ : ℝ → ℝ}

/-- Every Dorić lower control function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma mapsTo (hφ : IsDoricPhi φ) : MapsTo φ (Ici 0) (Ici 0) := hφ.1

/-- Every Dorić lower control function is lower semicontinuous on $[0, \infty)$. -/
lemma lowerSemicontinuousOn (hφ : IsDoricPhi φ) : LowerSemicontinuousOn φ (Ici 0) := hφ.2.1

/-- On $[0, \infty)$, a Dorić lower control function vanishes if and only if its argument
is $0$. -/
lemma map_eq_zero_iff (hφ : IsDoricPhi φ) {t : ℝ} (ht : 0 ≤ t) : φ t = 0 ↔ t = 0 :=
  hφ.2.2 t ht

/-- Every Dorić lower control function vanishes at $0$. -/
lemma map_zero (hφ : IsDoricPhi φ) : φ 0 = 0 :=
  (hφ.map_eq_zero_iff le_rfl).mpr rfl

/-- Every Dorić lower control function is nonnegative on $[0, \infty)$. -/
lemma map_nonneg (hφ : IsDoricPhi φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t :=
  hφ.mapsTo ht

/-- Every Dorić lower control function is strictly positive on $(0, \infty)$. -/
lemma map_pos (hφ : IsDoricPhi φ) {t : ℝ} (ht : 0 < t) : 0 < φ t :=
  lt_of_le_of_ne (hφ.map_nonneg ht.le) fun h ↦ ht.ne' ((hφ.map_eq_zero_iff ht.le).mp h.symm)

end IsDoricPhi

/-- The identity function on $\mathbb{R}$ is a Dorić upper control function. -/
theorem isDoricPsi_id : IsDoricPsi id :=
  ⟨fun _ ht ↦ ht, continuousOn_id, monotoneOn_id, fun _ _ ↦ Iff.rfl⟩

/-- Every weak-contraction control function (`IsWeakContractionFun`) is a Dorić lower control
function. -/
theorem isDoricPhi_of_isWeakContractionFun {φ : ℝ → ℝ} (hφ : IsWeakContractionFun φ) :
    IsDoricPhi φ :=
  ⟨hφ.mapsTo, hφ.continuousOn.lowerSemicontinuousOn, fun _ ht ↦ hφ.map_eq_zero_iff ht⟩

/-- If $t \ge 0$ satisfies $\psi(t) \le \psi(t) - \varphi(t)$ for a Dorić lower control function
$\varphi$, then $t = 0$. -/
theorem doric_zero_of_le_sub {ψ φ : ℝ → ℝ} (hφ : IsDoricPhi φ) {t : ℝ} (ht : 0 ≤ t)
    (hle : ψ t ≤ ψ t - φ t) : t = 0 :=
  (hφ.map_eq_zero_iff ht).mp (le_antisymm (by linarith) (hφ.map_nonneg ht))

/-- If $a, b \ge 0$ satisfy $\psi(b) \le \psi(\max(a, b)) - \varphi(\max(a, b))$ for a Dorić
lower control function $\varphi$, then $b \le a$. -/
theorem doric_le_of_le_sub_max {ψ φ : ℝ → ℝ} (hφ : IsDoricPhi φ) {a b : ℝ} (ha : 0 ≤ a)
    (hle : ψ b ≤ ψ (max a b) - φ (max a b)) : b ≤ a := by
  by_contra hnot
  have hab : a < b := lt_of_not_ge hnot
  rw [max_eq_right hab.le] at hle
  have hb0 : b = 0 := doric_zero_of_le_sub hφ (ha.trans hab.le) hle
  linarith

/-- Limit-vanishing principle for a Dorić pair $(\psi, \varphi)$: if nonnegative sequences
$(a_n)$ and $(b_n)$ both converge to $L$ and eventually satisfy
$\psi(a_n) \le \psi(b_n) - \varphi(b_n)$, then $L = 0$. -/
theorem doric_eq_zero_of_limsup {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {a b : ℕ → ℝ} {L : ℝ} (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 L))
    (hineq : ∀ᶠ n in atTop, ψ (a n) ≤ ψ (b n) - φ (b n)) : L = 0 := by
  have hL_nn : 0 ≤ L := ge_of_tendsto' ha ha_nn
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
  have hφL_pos : 0 < φ L := hφ.map_pos hL_pos
  have ha_within : Tendsto a atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha (Eventually.of_forall ha_nn)
  have hb_within : Tendsto b atTop (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb (Eventually.of_forall hb_nn)
  have hψa : Tendsto (fun n ↦ ψ (a n)) atTop (𝓝 (ψ L)) :=
    (hψ.continuousOn L hL_nn).tendsto.comp ha_within
  have hψb : Tendsto (fun n ↦ ψ (b n)) atTop (𝓝 (ψ L)) :=
    (hψ.continuousOn L hL_nn).tendsto.comp hb_within
  have hdiff : Tendsto (fun n ↦ ψ (b n) - ψ (a n)) atTop (𝓝 0) := by
    simpa only [sub_self] using hψb.sub hψa
  have hlt_half : ∀ᶠ n in atTop, ψ (b n) - ψ (a n) < φ L / 2 :=
    hdiff.eventually (Iio_mem_nhds (half_pos hφL_pos))
  have hgt_half : ∀ᶠ n in atTop, φ L / 2 < φ (b n) :=
    hb_within.eventually (hφ.lowerSemicontinuousOn L hL_nn (φ L / 2) (half_lt_self hφL_pos))
  rcases (hineq.and (hlt_half.and hgt_half)).exists with ⟨n, h1, h2, h3⟩
  linarith

/-- Monotone-sequence convergence for a Dorić pair $(\psi, \varphi)$: if a nonnegative
nonincreasing sequence $(a_n)$ satisfies $\psi(a_{n+1}) \le \psi(a_n) - \varphi(a_n)$ for all
$n$, then $a_n \to 0$. -/
theorem doric_tendsto_zero_of_antitone {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a)
    (hineq : ∀ n, ψ (a (n + 1)) ≤ ψ (a n) - φ (a n)) :
    Tendsto a atTop (𝓝 0) := by
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ha_nn n⟩
  let L : ℝ := ⨅ n, a n
  have hL : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti hbdd
  have hL_succ : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hL0 : L = 0 :=
    doric_eq_zero_of_limsup hψ hφ (fun n ↦ ha_nn (n + 1)) ha_nn hL_succ hL
      (Eventually.of_forall hineq)
  exact hL0 ▸ hL

end DoricControlFunctions

/-! ### Private Metric-Like Subsequence Extraction -/

section SubsequenceExtraction

/-- Perturbing one argument of a metric-like distance by a vanishing step preserves limits. -/
private lemma tendsto_metricLike_of_tendsto_right {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hbc : Tendsto (fun k ↦ p (b k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hab.sub hbc)
    (by simpa using hab.add hbc) (fun k ↦ ?_) (fun k ↦ hp.triangle (a k) (c k) (b k))
  have htri := hp.triangle (a k) (b k) (c k)
  rw [hp.symm (c k) (b k)] at htri
  linarith

/-- Perturbing the first argument of a metric-like distance by a vanishing step preserves
limits. -/
private lemma tendsto_metricLike_of_tendsto_left {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ p (a k) (b k)) atTop (𝓝 L))
    (hac : Tendsto (fun k ↦ p (a k) (c k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ p (c k) (b k)) atTop (𝓝 L) := by
  have hab' : Tendsto (fun k ↦ p (b k) (a k)) atTop (𝓝 L) := by
    simpa only [hp.symm] using hab
  have hcb := tendsto_metricLike_of_tendsto_right hp hab' hac
  simpa only [hp.symm] using hcb

/-- Ordered subsequence extraction for metric-like sequences whose consecutive steps and
self-distances vanish, yet $p(x_m, x_n) \not\to 0$: produces $\varepsilon > 0$ and index
sequences $k \le n_k < m_k$ such that $p(x_{m_k}, x_{n_k}) \ge \varepsilon$ and
$p(x_{m_k}, x_{n_k}), p(x_{m_k+1}, x_{n_k+1}), p(x_{m_k}, x_{n_k+1}), p(x_{n_k}, x_{m_k+1})$
all converge to $\varepsilon$. -/
private lemma exists_ordered_subseq_of_not_tendsto_zero {X : Type*} {p : X → X → ℝ}
    (hp : Metric.IsMetricLike p) {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ p (x n) (x (n + 1))) atTop (𝓝 0))
    (hdiag : Tendsto (fun n ↦ p (x n) (x n)) atTop (𝓝 0))
    (hnot : ¬ Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      (∀ k, k ≤ n k ∧ n k < m k) ∧
      (∀ k, ε ≤ p (x (m k)) (x (n k))) ∧
      Tendsto (fun k ↦ p (x (m k)) (x (n k))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (m k)) (x (n k + 1))) atTop (𝓝 ε) ∧
      Tendsto (fun k ↦ p (x (n k)) (x (m k + 1))) atTop (𝓝 ε) := by
  classical
  have hε_ex : ∃ ε > 0, ∀ N : ℕ, ∃ a ≥ N, ∃ b ≥ N, ε ≤ p (x a) (x b) := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases hall ε hε with ⟨N, hN⟩
    refine Filter.mem_prod_iff.mpr ⟨Ici N, Ici_mem_atTop N, Ici N, Ici_mem_atTop N,
      fun q hq ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hp.nonneg _ _)]
    exact hN q.1 hq.1 q.2 hq.2
  rcases hε_ex with ⟨ε, hε, hfail⟩
  rcases eventually_atTop.mp (hdiag.eventually (Iio_mem_nhds hε)) with ⟨N₀, hN₀⟩
  have hpair : ∀ k : ℕ, ∃ n ≥ max k N₀, ∃ m > n, ε ≤ p (x m) (x n) := by
    intro k
    rcases hfail (max k N₀) with ⟨a, ha, b, hb, hab⟩
    have hne : a ≠ b := by
      intro h
      subst h
      exact lt_irrefl _ ((hN₀ a ((le_max_right k N₀).trans ha)).trans_le hab)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, ha, b, hlt, by rwa [hp.symm]⟩
    · exact ⟨b, hb, a, hgt, hab⟩
  choose n hn_ge hn_ex using hpair
  let m : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hm_spec : ∀ k, n k < m k ∧ ε ≤ p (x (m k)) (x (n k)) := fun k ↦ Nat.find_spec (hn_ex k)
  have hprev_lt : ∀ k, p (x (m k - 1)) (x (n k)) < ε := by
    intro k
    have hlt : n k < m k := (hm_spec k).1
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with heq | hgt
    · rw [← heq]
      exact hN₀ (n k) ((le_max_right k N₀).trans (hn_ge k))
    · have hmin := Nat.find_min (hn_ex k) (Nat.sub_lt (Nat.zero_lt_of_lt hlt) Nat.zero_lt_one)
      push Not at hmin
      exact hmin hgt
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_left k N₀).trans (hn_ge k)) tendsto_id
  have hm_prev_top : Tendsto (fun k ↦ m k - 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_sub_one_of_lt (hm_spec k).1) hn_top
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_of_lt (hm_spec k).1) hn_top
  have hstep_mprev : Tendsto (fun k ↦ p (x (m k - 1)) (x (m k))) atTop (𝓝 0) := by
    have h := hstep.comp hm_prev_top
    refine h.congr fun k ↦ ?_
    have hsub : m k - 1 + 1 = m k := Nat.sub_add_cancel (Nat.one_le_of_lt (hm_spec k).1)
    simp only [Function.comp_apply, hsub]
  have hstep_m : Tendsto (fun k ↦ p (x (m k)) (x (m k + 1))) atTop (𝓝 0) := hstep.comp hm_top
  have hstep_n : Tendsto (fun k ↦ p (x (n k)) (x (n k + 1))) atTop (𝓝 0) := hstep.comp hn_top
  have hmn : Tendsto (fun k ↦ p (x (m k)) (x (n k))) atTop (𝓝 ε) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hstep_mprev.add (tendsto_const_nhds (x := ε)))
      (fun k ↦ (hm_spec k).2) (fun k ↦ ?_)
    have htri := hp.triangle (x (m k)) (x (n k)) (x (m k - 1))
    rw [hp.symm (x (m k)) (x (m k - 1))] at htri
    linarith [hprev_lt k]
  have hm_nsucc : Tendsto (fun k ↦ p (x (m k)) (x (n k + 1))) atTop (𝓝 ε) :=
    tendsto_metricLike_of_tendsto_right hp hmn hstep_n
  have hmsucc_nsucc : Tendsto (fun k ↦ p (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) :=
    tendsto_metricLike_of_tendsto_left hp hm_nsucc hstep_m
  have hn_msucc : Tendsto (fun k ↦ p (x (n k)) (x (m k + 1))) atTop (𝓝 ε) := by
    have hmn' : Tendsto (fun k ↦ p (x (n k)) (x (m k))) atTop (𝓝 ε) := by
      simpa only [hp.symm] using hmn
    exact tendsto_metricLike_of_tendsto_right hp hmn' hstep_m
  exact ⟨ε, hε, m, n, fun k ↦ ⟨(le_max_left k N₀).trans (hn_ge k), (hm_spec k).1⟩,
    fun k ↦ (hm_spec k).2, hmn, hmsucc_nsucc, hm_nsucc, hn_msucc⟩

end SubsequenceExtraction

/-! ### Section 1 Literature Fixed-Point Theorems -/

section LiteratureTheorems

/-- **Zhang–Song Common Fixed-Point Theorem**: on a nonempty complete metric space, two
self-mappings $f, g : X \to X$ satisfying the generalized $\varphi$-weak contraction
$d(fx, gy) \le M(x, y) - \varphi(M(x, y))$ for a Dorić lower control function $\varphi$ admit a
unique common fixed point. -/
theorem zhangSong_commonFixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f g : X → X} {φ : ℝ → ℝ} (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y,
      let M := max (dist x y)
        (max (dist (f x) x) (max (dist (g y) y) ((dist x (g y) + dist (f x) y) / 2)))
      dist (f x) (g y) ≤ M - φ M) :
    ∃! u : X, f u = u ∧ g u = u := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := Nat.rec x₀ (fun n prev ↦ if Even n then f prev else g prev)
  have hx_even : ∀ k, x (2 * k + 1) = f (x (2 * k)) := fun k ↦ by
    change (if Even (2 * k) then f (x (2 * k)) else g (x (2 * k))) = f (x (2 * k))
    simp
  have hx_odd : ∀ k, x (2 * k + 2) = g (x (2 * k + 1)) := fun k ↦ by
    change (if Even (2 * k + 1) then f (x (2 * k + 1)) else g (x (2 * k + 1))) =
      g (x (2 * k + 1))
    simp
  let a : ℕ → ℝ := fun n ↦ dist (x n) (x (n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun _ ↦ dist_nonneg
  have ha_max : ∀ n, a (n + 1) ≤ max (a n) (a (n + 1)) - φ (max (a n) (a (n + 1))) := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k + k = 2 * k := by omega
      rw [hk]
      have hM : max (dist (x (2 * k)) (x (2 * k + 1)))
          (max (dist (f (x (2 * k))) (x (2 * k)))
            (max (dist (g (x (2 * k + 1))) (x (2 * k + 1)))
              ((dist (x (2 * k)) (g (x (2 * k + 1))) + dist (f (x (2 * k))) (x (2 * k + 1))) /
                2))) = max (a (2 * k)) (a (2 * k + 1)) := by
        rw [← hx_even k, ← hx_odd k, dist_self, add_zero, dist_comm (x (2 * k + 1)) (x (2 * k)),
          dist_comm (x (2 * k + 2)) (x (2 * k + 1))]
        have havg : dist (x (2 * k)) (x (2 * k + 2)) / 2 ≤ max (a (2 * k)) (a (2 * k + 1)) := by
          have htri := dist_triangle (x (2 * k)) (x (2 * k + 1)) (x (2 * k + 2))
          have h1 : a (2 * k) ≤ max (a (2 * k)) (a (2 * k + 1)) := le_max_left _ _
          have h2 : a (2 * k + 1) ≤ max (a (2 * k)) (a (2 * k + 1)) := le_max_right _ _
          dsimp only [a] at h1 h2
          linarith
        have hle : max (a (2 * k + 1)) (dist (x (2 * k)) (x (2 * k + 2)) / 2) ≤
            max (a (2 * k)) (a (2 * k + 1)) := max_le (le_max_right _ _) havg
        apply le_antisymm
        · exact max_le (le_max_left _ _) (max_le (le_max_left _ _) hle)
        · exact max_le (le_max_left _ _)
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hstep := hcontr (x (2 * k)) (x (2 * k + 1))
      dsimp only at hstep
      rw [hM, ← hx_even k, ← hx_odd k] at hstep
      exact hstep
    · have hM : max (dist (x (2 * k + 2)) (x (2 * k + 1)))
          (max (dist (f (x (2 * k + 2))) (x (2 * k + 2)))
            (max (dist (g (x (2 * k + 1))) (x (2 * k + 1)))
              ((dist (x (2 * k + 2)) (g (x (2 * k + 1))) +
                dist (f (x (2 * k + 2))) (x (2 * k + 1))) / 2))) =
            max (a (2 * k + 1)) (a (2 * k + 2)) := by
        have hx23 : f (x (2 * k + 2)) = x (2 * k + 3) := by
          simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using (hx_even (k + 1)).symm
        rw [hx23, ← hx_odd k, dist_self, zero_add, dist_comm (x (2 * k + 2)) (x (2 * k + 1)),
          dist_comm (x (2 * k + 3)) (x (2 * k + 2))]
        have havg : dist (x (2 * k + 3)) (x (2 * k + 1)) / 2 ≤
            max (a (2 * k + 1)) (a (2 * k + 2)) := by
          have htri := dist_triangle (x (2 * k + 3)) (x (2 * k + 2)) (x (2 * k + 1))
          rw [dist_comm (x (2 * k + 3)) (x (2 * k + 2)),
            dist_comm (x (2 * k + 2)) (x (2 * k + 1))] at htri
          have h1 : a (2 * k + 1) ≤ max (a (2 * k + 1)) (a (2 * k + 2)) := le_max_left _ _
          have h2 : a (2 * k + 2) ≤ max (a (2 * k + 1)) (a (2 * k + 2)) := le_max_right _ _
          dsimp only [a] at h1 h2
          linarith
        have hle : max (a (2 * k + 1)) (dist (x (2 * k + 3)) (x (2 * k + 1)) / 2) ≤
            max (a (2 * k + 1)) (a (2 * k + 2)) := max_le (le_max_left _ _) havg
        apply le_antisymm
        · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) hle)
        · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      have hstep := hcontr (x (2 * k + 2)) (x (2 * k + 1))
      dsimp only at hstep
      have hx23 : f (x (2 * k + 2)) = x (2 * k + 3) := by
        simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using (hx_even (k + 1)).symm
      rw [hM, hx23, ← hx_odd k, dist_comm (x (2 * k + 3)) (x (2 * k + 2))] at hstep
      exact hstep
  have ha_le : ∀ n, a (n + 1) ≤ a n := fun n ↦
    doric_le_of_le_sub_max (ψ := id) hφ (ha_nn n) (ha_max n)
  have ha_sub : ∀ n, id (a (n + 1)) ≤ id (a n) - φ (a n) := fun n ↦ by
    have h := ha_max n
    rwa [max_eq_left (ha_le n)] at h
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    doric_tendsto_zero_of_antitone isDoricPsi_id hφ ha_nn (antitone_nat_of_succ_le ha_le) ha_sub
  let y : ℕ → X := fun k ↦ x (2 * k)
  have h2k_top : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show id k ≤ 2 * k by dsimp; omega) tendsto_id
  have h2k1_top : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ show id k ≤ 2 * k + 1 by dsimp; omega) tendsto_id
  have hy_step : Tendsto (fun k ↦ dist (y k) (y (k + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ a (2 * k)) atTop (𝓝 0) := ha_zero.comp h2k_top
    have h2 : Tendsto (fun k ↦ a (2 * k + 1)) atTop (𝓝 0) := ha_zero.comp h2k1_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    simpa only [y, a, mul_add, mul_one] using dist_triangle (x (2 * k)) (x (2 * k + 1))
      (x (2 * k + 2))
  have hy_cauchy : CauchySeq y := by
    by_contra hnot
    have hnot_zero : ¬ Tendsto (fun q : ℕ × ℕ ↦ dist (y q.1) (y q.2)) (atTop ×ˢ atTop) (𝓝 0) :=
      fun h ↦ hnot (Metric.isMetricLikeCauchy_dist_iff.mp ⟨0, h⟩)
    obtain ⟨ε, hε, m, n, hord, _, hmn, _, _, _⟩ :=
      exists_ordered_subseq_of_not_tendsto_zero Metric.isMetricLike_dist hy_step
        (by simp) hnot_zero
    have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord k).1.trans (hord k).2.le) tendsto_id
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord k).1) tendsto_id
    have ha_2m : Tendsto (fun k ↦ a (2 * m k)) atTop (𝓝 0) :=
      ha_zero.comp (h2k_top.comp hm_top)
    have ha_2n : Tendsto (fun k ↦ a (2 * n k)) atTop (𝓝 0) :=
      ha_zero.comp (h2k_top.comp hn_top)
    have ha_2n1 : Tendsto (fun k ↦ a (2 * n k + 1)) atTop (𝓝 0) :=
      ha_zero.comp (h2k1_top.comp hn_top)
    have hd_2m_2n1 : Tendsto (fun k ↦ dist (x (2 * m k)) (x (2 * n k + 1))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right Metric.isMetricLike_dist hmn ha_2n
    have hd_2m1_2n1 :
        Tendsto (fun k ↦ dist (x (2 * m k + 1)) (x (2 * n k + 1))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_left Metric.isMetricLike_dist hd_2m_2n1 ha_2m
    have hd_2m1_2n2 :
        Tendsto (fun k ↦ dist (x (2 * m k + 1)) (x (2 * n k + 2))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right Metric.isMetricLike_dist hd_2m1_2n1 ha_2n1
    have hd_2m_2n2 :
        Tendsto (fun k ↦ dist (x (2 * m k)) (x (2 * n k + 2))) atTop (𝓝 ε) :=
      tendsto_metricLike_of_tendsto_right Metric.isMetricLike_dist hd_2m_2n1 ha_2n1
    let Mseq : ℕ → ℝ := fun k ↦
      max (dist (x (2 * m k)) (x (2 * n k + 1)))
        (max (dist (f (x (2 * m k))) (x (2 * m k)))
          (max (dist (g (x (2 * n k + 1))) (x (2 * n k + 1)))
            ((dist (x (2 * m k)) (g (x (2 * n k + 1))) +
              dist (f (x (2 * m k))) (x (2 * n k + 1))) / 2)))
    have hM_tend : Tendsto Mseq atTop (𝓝 ε) := by
      have h1 : Tendsto (fun k ↦ dist (f (x (2 * m k))) (x (2 * m k))) atTop (𝓝 0) := by
        simpa only [← hx_even, dist_comm] using ha_2m
      have h2 : Tendsto (fun k ↦ dist (g (x (2 * n k + 1))) (x (2 * n k + 1))) atTop (𝓝 0) := by
        simpa only [← hx_odd, dist_comm] using ha_2n1
      have h3 : Tendsto (fun k ↦
          (dist (x (2 * m k)) (g (x (2 * n k + 1))) +
            dist (f (x (2 * m k))) (x (2 * n k + 1))) / 2) atTop (𝓝 ε) := by
        have hsum : Tendsto (fun k ↦
            (dist (x (2 * m k)) (x (2 * n k + 2)) +
              dist (x (2 * m k + 1)) (x (2 * n k + 1))) / 2) atTop (𝓝 ((ε + ε) / 2)) :=
          (hd_2m_2n2.add hd_2m1_2n1).div_const 2
        have havg : (ε + ε) / 2 = ε := by ring
        simpa only [← hx_even, ← hx_odd, havg] using hsum
      have hmax := hd_2m_2n1.max (h1.max (h2.max h3))
      have hval : max ε (max 0 (max 0 ε)) = ε := by
        rw [max_eq_right hε.le, max_eq_right hε.le, max_self]
      simpa only [Mseq, hval] using hmax
    have hε0 : ε = 0 := doric_eq_zero_of_limsup isDoricPsi_id hφ
      (fun _ ↦ dist_nonneg) (fun _ ↦ le_trans dist_nonneg (le_max_left _ _))
      hd_2m1_2n2 hM_tend (Eventually.of_forall fun k ↦ by
        dsimp only [id_eq]
        rw [hx_even (m k), hx_odd (n k)]
        exact hcontr (x (2 * m k)) (x (2 * n k + 1)))
    exact hε.ne' hε0
  obtain ⟨u, hu_even⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hu_odd : Tendsto (fun k ↦ x (2 * k + 1)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ha_2k : Tendsto (fun k ↦ a (2 * k)) atTop (𝓝 0) := ha_zero.comp h2k_top
    have hdist_even : Tendsto (fun k ↦ dist (x (2 * k)) u) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hu_even
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha_2k.add hdist_even) (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    have htri := dist_triangle (x (2 * k + 1)) (x (2 * k)) u
    rw [dist_comm (x (2 * k + 1)) (x (2 * k))] at htri
    exact htri
  have hgu : g u = u := by
    let Mseq : ℕ → ℝ := fun k ↦
      max (dist (x (2 * k)) u)
        (max (dist (f (x (2 * k))) (x (2 * k)))
          (max (dist (g u) u) ((dist (x (2 * k)) (g u) + dist (f (x (2 * k))) u) / 2)))
    have h1 : Tendsto (fun k ↦ dist (x (2 * k)) u) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hu_even
    have h2 : Tendsto (fun k ↦ dist (f (x (2 * k))) (x (2 * k))) atTop (𝓝 0) := by
      have ha_2k : Tendsto (fun k ↦ a (2 * k)) atTop (𝓝 0) := ha_zero.comp h2k_top
      simpa only [← hx_even, dist_comm] using ha_2k
    have h3 : Tendsto (fun k ↦ dist (x (2 * k)) (g u)) atTop (𝓝 (dist u (g u))) :=
      hu_even.dist (tendsto_const_nhds (x := g u))
    have h4 : Tendsto (fun k ↦ dist (f (x (2 * k))) u) atTop (𝓝 0) := by
      simpa only [← hx_even] using tendsto_iff_dist_tendsto_zero.mp hu_odd
    have h5 : Tendsto (fun k ↦ (dist (x (2 * k)) (g u) + dist (f (x (2 * k))) u) / 2)
        atTop (𝓝 (dist (g u) u / 2)) := by
      simpa only [add_zero, dist_comm u (g u)] using (h3.add h4).div_const 2
    have hM_tend : Tendsto Mseq atTop (𝓝 (dist (g u) u)) := by
      have hmax := h1.max (h2.max ((tendsto_const_nhds (x := dist (g u) u)).max h5))
      have hd_nn : 0 ≤ dist (g u) u := dist_nonneg
      have hval1 : max (dist (g u) u) (dist (g u) u / 2) = dist (g u) u :=
        max_eq_left (by linarith)
      have hval : max 0 (max 0 (max (dist (g u) u) (dist (g u) u / 2))) = dist (g u) u := by
        rw [hval1, max_eq_right hd_nn, max_eq_right hd_nn]
      simpa only [Mseq, hval] using hmax
    have hlhs : Tendsto (fun k ↦ dist (x (2 * k + 1)) (g u)) atTop (𝓝 (dist (g u) u)) := by
      simpa only [dist_comm u (g u)] using hu_odd.dist (tendsto_const_nhds (x := g u))
    have hd0 : dist (g u) u = 0 := doric_eq_zero_of_limsup isDoricPsi_id hφ
      (fun _ ↦ dist_nonneg) (fun _ ↦ le_trans dist_nonneg (le_max_left _ _))
      hlhs hM_tend (Eventually.of_forall fun k ↦ by
        dsimp only [id_eq]
        rw [hx_even k]
        exact hcontr (x (2 * k)) u)
    exact dist_eq_zero.mp hd0
  have hfu : f u = u := by
    have h := hcontr u u
    dsimp only at h
    rw [hgu, dist_self] at h
    have hM : max 0 (max (dist (f u) u) (max 0 ((0 + dist (f u) u) / 2))) = dist (f u) u := by
      have hd_nn : 0 ≤ dist (f u) u := dist_nonneg
      have h1 : max (0 : ℝ) ((0 + dist (f u) u) / 2) = dist (f u) u / 2 := by
        rw [zero_add]
        exact max_eq_right (by linarith)
      have h2 : max (dist (f u) u) (dist (f u) u / 2) = dist (f u) u :=
        max_eq_left (by linarith)
      rw [h1, h2, max_eq_right hd_nn]
    rw [hM] at h
    exact dist_eq_zero.mp (doric_zero_of_le_sub (ψ := id) hφ dist_nonneg h)
  refine ⟨u, ⟨hfu, hgu⟩, fun v ⟨hfv, hgv⟩ ↦ ?_⟩
  have h := hcontr v u
  dsimp only at h
  rw [hfv, hgu, dist_self, dist_self] at h
  have hM : max (dist v u) (max 0 (max 0 ((dist v u + dist v u) / 2))) = dist v u := by
    have hd_nn : 0 ≤ dist v u := dist_nonneg
    have havg : (dist v u + dist v u) / 2 = dist v u := by ring
    rw [havg, max_eq_right hd_nn, max_eq_right hd_nn, max_self]
  rw [hM] at h
  exact dist_eq_zero.mp (doric_zero_of_le_sub (ψ := id) hφ dist_nonneg h)

/-- **Aydi's Ordered Partial Metric Fixed-Point Theorem**: on a complete ordered partial metric
space $(X, \le, p)$, a nondecreasing self-mapping $f$ satisfying
$p(fx, fy) \le p(x, y) - \varphi(p(x, y))$ for $y \le x$ with $\varphi$ in `IsWeakContractionFun`,
admitting $x_0 \le f(x_0)$, and either continuous in `Metric.partialMetricTopology p` or
satisfying the nondecreasing limit-upper-bound property in `Metric.partialMetricTopology p`, has
a fixed point $u$ with $p(u, u) = 0$. -/
theorem aydi_orderedPartialMetric_fixedPt {X : Type*} [PartialOrder X] {p : X → X → ℝ}
    (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f : X → X} (hf : Monotone f) {φ : ℝ → ℝ} (hφ : IsWeakContractionFun φ)
    (hcontr : ∀ x y, y ≤ x → p (f x) (f y) ≤ p x y - φ (p x y))
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg : @Continuous X X (Metric.partialMetricTopology p) (Metric.partialMetricTopology p) f ∨
      ∀ (a : ℕ → X) (z : X), Monotone a →
        Tendsto a atTop (@nhds X (Metric.partialMetricTopology p) z) → ∀ n, a n ≤ z) :
    ∃ u : X, f u = u ∧ p u u = 0 := by
  obtain ⟨x₀, hx₀_le⟩ := hx₀
  let x : ℕ → X := fun n ↦ f^[n] x₀
  have hx_succ : ∀ n, x (n + 1) = f (x n) := fun n ↦ Function.iterate_succ_apply' f n x₀
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero => exact hx₀_le
    | succ k ih => simpa only [hx_succ] using hf ih
  have hstep : Tendsto (fun n ↦ p (x n) (x (n + 1))) atTop (𝓝 0) := by
    refine (hφ.antitone_and_tendsto_zero_of_le_sub (fun _ ↦ hp.nonneg _ _) fun n ↦ ?_).2
    have h := hcontr (x (n + 1)) (x n) (hx_mono (Nat.le_succ n))
    rw [← hx_succ (n + 1), ← hx_succ n, hp.symm (x (n + 2)) (x (n + 1)),
      hp.symm (x (n + 1)) (x n)] at h
    exact h
  have hdiag : Tendsto (fun n ↦ p (x n) (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstep
      (fun n ↦ hp.nonneg _ _) (fun n ↦ hp.self_le _ _)
  have hprod_zero : Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hord, _, hmn, hmsucc_nsucc, _, _⟩ :=
      exists_ordered_subseq_of_not_tendsto_zero hp.isMetricLike hstep hdiag hnot
    have hε0 : ε = 0 := doric_eq_zero_of_limsup isDoricPsi_id
      (isDoricPhi_of_isWeakContractionFun hφ)
      (fun _ ↦ hp.nonneg _ _) (fun _ ↦ hp.nonneg _ _) hmsucc_nsucc hmn
      (Eventually.of_forall fun k ↦ by
        have h := hcontr (x (m k)) (x (n k)) (hx_mono (hord k).2.le)
        rwa [← hx_succ (m k), ← hx_succ (n k)] at h)
    exact hε.ne' hε0
  obtain ⟨u, hu_tend, hu_prod⟩ := hcomp x ⟨0, hprod_zero⟩
  have huu : p u u = 0 := tendsto_nhds_unique hu_prod hprod_zero
  have hu_p : Tendsto (fun n ↦ p (x n) u) atTop (𝓝 0) := huu ▸ hu_tend
  have hu_top : Tendsto x atTop (@nhds X (Metric.partialMetricTopology p) u) :=
    hp.tendsto_partialMetricTopology_iff.mpr hu_tend
  have hfu : f u = u := by
    rcases hreg with hcont | hlim
    · have hfuu : p (f u) (f u) = 0 := by
        have h := hcontr u u le_rfl
        rw [huu, hφ.map_zero, sub_zero] at h
        exact le_antisymm h (hp.nonneg _ _)
      have hfx : Tendsto (fun n ↦ p (x (n + 1)) (f u)) atTop (𝓝 0) := by
        let _ : TopologicalSpace X := Metric.partialMetricTopology p
        have ht : Tendsto (f ∘ x) atTop (@nhds X (Metric.partialMetricTopology p) (f u)) :=
          (hcont.tendsto u).comp hu_top
        have hml := hp.tendsto_partialMetricTopology_iff.mp ht
        rw [Metric.metricLikeConvergesTo_iff, hfuu] at hml
        exact hml.congr fun n ↦ by simp only [Function.comp_apply, hx_succ]
      have hu_succ : Tendsto (fun n ↦ p u (x (n + 1))) atTop (𝓝 0) := by
        have h := (tendsto_add_atTop_iff_nat 1).mpr hu_p
        simpa only [hp.symm] using h
      have hpuf : p u (f u) = 0 := by
        have hle : p u (f u) ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hu_succ.add hfx) fun n ↦
            hp.isMetricLike.triangle u (f u) (x (n + 1))
        exact le_antisymm hle (hp.nonneg _ _)
      exact (hp.eq_of_eq_zero hpuf).symm
    · have hle_u : ∀ n, x n ≤ u := hlim x u hx_mono hu_top
      have hfu_bound : ∀ n, p (f u) (x (n + 1)) ≤ p u (x n) := fun n ↦ by
        have h := hcontr u (x n) (hle_u n)
        rw [← hx_succ n] at h
        exact h.trans (sub_le_self _ (hφ.map_nonneg (hp.nonneg _ _)))
      have hu_succ : Tendsto (fun n ↦ p u (x (n + 1))) atTop (𝓝 0) := by
        have h := (tendsto_add_atTop_iff_nat 1).mpr hu_p
        simpa only [hp.symm] using h
      have hu_symm : Tendsto (fun n ↦ p u (x n)) atTop (𝓝 0) := by
        simpa only [hp.symm] using hu_p
      have hpuf : p u (f u) = 0 := by
        have hle : p u (f u) ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hu_succ.add hu_symm)
            fun n ↦ by
              have htri := hp.isMetricLike.triangle u (f u) (x (n + 1))
              rw [hp.symm (x (n + 1)) (f u)] at htri
              linarith [hfu_bound n]
        exact le_antisymm hle (hp.nonneg _ _)
      exact (hp.eq_of_eq_zero hpuf).symm
  exact ⟨u, hfu, huu⟩

/-- **Abbas–Nazir Ordered Partial Metric Fixed-Point Theorem**: on a complete ordered partial
metric space $(X, \le, p)$, a nondecreasing self-mapping $f$ satisfying
$\psi(p(fx, fy)) \le \psi(M(x, y)) - \varphi(M(x, y))$ for $y \le x$ with Dorić control functions
$(\psi, \varphi)$, admitting $x_0 \le f(x_0)$, and either continuous on $(X, p^S)$ or satisfying
the nondecreasing $p^S$-limit upper-bound property, has a fixed point. Moreover, the set of fixed
points of $f$ is well ordered (every two fixed points are comparable) if and only if $f$ has a
unique fixed point. -/
theorem abbasNazir_orderedPartialMetric_fixedPt {X : Type*} [PartialOrder X] {p : X → X → ℝ}
    (hp : Metric.IsPartialMetric p) (hcomp : Metric.IsMetricLikeComplete p)
    {f : X → X} (hf : Monotone f) {ψ φ : ℝ → ℝ} (hψ : IsDoricPsi ψ) (hφ : IsDoricPhi φ)
    (hcontr : ∀ x y, y ≤ x →
      let M := max (p x y)
        (max (p (f x) x) (max (p (f y) y) ((p x (f y) + p y (f x)) / 2)))
      ψ (p (f x) (f y)) ≤ ψ M - φ M)
    (hx₀ : ∃ x₀ : X, x₀ ≤ f x₀)
    (hreg :
      @Continuous X X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace
          hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace f ∨
        ∀ (a : ℕ → X) (z : X), Monotone a →
          @Tendsto ℕ X a atTop
            (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace z) →
          ∀ n, a n ≤ z) :
    (∃ u : X, f u = u) ∧
      ((∀ u v : X, f u = u → f v = v → u ≤ v ∨ v ≤ u) ↔ ∃! u : X, f u = u) := by
  obtain ⟨x₀, hx₀_le⟩ := hx₀
  let x : ℕ → X := fun n ↦ f^[n] x₀
  have hx_succ : ∀ n, x (n + 1) = f (x n) := fun n ↦ Function.iterate_succ_apply' f n x₀
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
    induction n with
    | zero => exact hx₀_le
    | succ k ih => simpa only [hx_succ] using hf ih
  let a : ℕ → ℝ := fun n ↦ p (x n) (x (n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun _ ↦ hp.nonneg _ _
  have ha_max : ∀ n, ψ (a (n + 1)) ≤ ψ (max (a n) (a (n + 1))) - φ (max (a n) (a (n + 1))) := by
    intro n
    have hM : max (p (x (n + 1)) (x n))
        (max (p (f (x (n + 1))) (x (n + 1)))
          (max (p (f (x n)) (x n))
            ((p (x (n + 1)) (f (x n)) + p (x n) (f (x (n + 1)))) / 2))) =
          max (a n) (a (n + 1)) := by
      rw [← hx_succ (n + 1), ← hx_succ n, hp.symm (x (n + 1)) (x n),
        hp.symm (x (n + 2)) (x (n + 1))]
      have havg : (p (x (n + 1)) (x (n + 1)) + p (x n) (x (n + 2))) / 2 ≤
          max (a n) (a (n + 1)) := by
        have htri := hp.triangle (x n) (x (n + 1)) (x (n + 2))
        have h1 : a n ≤ max (a n) (a (n + 1)) := le_max_left _ _
        have h2 : a (n + 1) ≤ max (a n) (a (n + 1)) := le_max_right _ _
        dsimp only [a] at h1 h2
        linarith
      have hle : max (a n) ((p (x (n + 1)) (x (n + 1)) + p (x n) (x (n + 2))) / 2) ≤
          max (a n) (a (n + 1)) := max_le (le_max_left _ _) havg
      apply le_antisymm
      · exact max_le (le_max_left _ _) (max_le (le_max_right _ _) hle)
      · exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    have h := hcontr (x (n + 1)) (x n) (hx_mono (Nat.le_succ n))
    dsimp only at h
    rw [hM, ← hx_succ (n + 1), ← hx_succ n, hp.symm (x (n + 2)) (x (n + 1))] at h
    exact h
  have ha_le : ∀ n, a (n + 1) ≤ a n := fun n ↦ doric_le_of_le_sub_max hφ (ha_nn n) (ha_max n)
  have ha_sub : ∀ n, ψ (a (n + 1)) ≤ ψ (a n) - φ (a n) := fun n ↦ by
    have h := ha_max n
    rwa [max_eq_left (ha_le n)] at h
  have hstep : Tendsto a atTop (𝓝 0) :=
    doric_tendsto_zero_of_antitone hψ hφ ha_nn (antitone_nat_of_succ_le ha_le) ha_sub
  have hdiag : Tendsto (fun n ↦ p (x n) (x n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstep
      (fun n ↦ hp.nonneg _ _) (fun n ↦ hp.self_le _ _)
  have hprod_zero : Tendsto (fun q : ℕ × ℕ ↦ p (x q.1) (x q.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, m, n, hord, _, hmn, hmsucc_nsucc, hm_nsucc, hn_msucc⟩ :=
      exists_ordered_subseq_of_not_tendsto_zero hp.isMetricLike hstep hdiag hnot
    have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord k).1.trans (hord k).2.le) tendsto_id
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hord k).1) tendsto_id
    let Mseq : ℕ → ℝ := fun k ↦
      max (p (x (m k)) (x (n k)))
        (max (p (f (x (m k))) (x (m k)))
          (max (p (f (x (n k))) (x (n k)))
            ((p (x (m k)) (f (x (n k))) + p (x (n k)) (f (x (m k)))) / 2)))
    have hM_tend : Tendsto Mseq atTop (𝓝 ε) := by
      have h1 : Tendsto (fun k ↦ p (f (x (m k))) (x (m k))) atTop (𝓝 0) :=
        (hstep.comp hm_top).congr fun k ↦ by
          simp only [Function.comp_apply, a, hx_succ, hp.symm (x (m k)) (f (x (m k)))]
      have h2 : Tendsto (fun k ↦ p (f (x (n k))) (x (n k))) atTop (𝓝 0) :=
        (hstep.comp hn_top).congr fun k ↦ by
          simp only [Function.comp_apply, a, hx_succ, hp.symm (x (n k)) (f (x (n k)))]
      have h3 : Tendsto (fun k ↦
          (p (x (m k)) (f (x (n k))) + p (x (n k)) (f (x (m k)))) / 2) atTop (𝓝 ε) := by
        have havg : (ε + ε) / 2 = ε := by ring
        simpa only [← hx_succ, havg] using (hm_nsucc.add hn_msucc).div_const 2
      have hmax := hmn.max (h1.max (h2.max h3))
      have hval : max ε (max 0 (max 0 ε)) = ε := by
        rw [max_eq_right hε.le, max_eq_right hε.le, max_self]
      simpa only [Mseq, hval] using hmax
    have hε0 : ε = 0 := doric_eq_zero_of_limsup hψ hφ
      (fun _ ↦ hp.nonneg _ _) (fun _ ↦ le_trans (hp.nonneg _ _) (le_max_left _ _))
      hmsucc_nsucc hM_tend (Eventually.of_forall fun k ↦ by
        rw [hx_succ (m k), hx_succ (n k)]
        exact hcontr (x (m k)) (x (n k)) (hx_mono (hord k).2.le))
    exact hε.ne' hε0
  obtain ⟨u, hu_tend, hu_prod⟩ := hcomp x ⟨0, hprod_zero⟩
  have huu : p u u = 0 := tendsto_nhds_unique hu_prod hprod_zero
  have hu_symm :
      @Tendsto ℕ X x atTop
        (@nhds X hp.partialSymmMetricSpace.toUniformSpace.toTopologicalSpace u) :=
    hp.tendsto_partialSymm_iff.mpr ⟨hu_prod, hu_tend⟩
  have hfu : f u = u := by
    let _ : MetricSpace X := hp.partialSymmMetricSpace
    rcases hreg with hcont | hlim
    · have hfx : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f u)) := (hcont.tendsto u).comp hu_symm
      have hsucc : Tendsto (fun n ↦ f (x n)) atTop (𝓝 u) := by
        simpa only [← hx_succ] using (tendsto_add_atTop_iff_nat 1).mpr hu_symm
      exact tendsto_nhds_unique hfx hsucc
    · have hle_u : ∀ n, x n ≤ u := hlim x u hx_mono hu_symm
      have hu_succ : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 u) :=
        (tendsto_add_atTop_iff_nat 1).mpr hu_symm
      let Mseq : ℕ → ℝ := fun n ↦
        max (p u (x n))
          (max (p (f u) u)
            (max (p (f (x n)) (x n)) ((p u (f (x n)) + p (x n) (f u)) / 2)))
      have h1 : Tendsto (fun n ↦ p u (x n)) atTop (𝓝 0) := by
        simpa only [huu] using
          hp.tendsto_apply_of_tendsto_partialSymm (tendsto_const_nhds (x := u)) hu_symm
      have h2 : Tendsto (fun n ↦ p (f (x n)) (x n)) atTop (𝓝 0) :=
        hstep.congr fun n ↦ by
          simp only [a, hx_succ, hp.symm (x n) (f (x n))]
      have h3 : Tendsto (fun n ↦ p u (f (x n))) atTop (𝓝 0) := by
        have h := hp.tendsto_apply_of_tendsto_partialSymm (tendsto_const_nhds (x := u)) hu_succ
        simpa only [← hx_succ, huu] using h
      have h4 : Tendsto (fun n ↦ p (x n) (f u)) atTop (𝓝 (p (f u) u)) := by
        have h := hp.tendsto_apply_of_tendsto_partialSymm hu_symm (tendsto_const_nhds (x := f u))
        simpa only [hp.symm u (f u)] using h
      have h5 : Tendsto (fun n ↦ (p u (f (x n)) + p (x n) (f u)) / 2)
          atTop (𝓝 (p (f u) u / 2)) := by
        simpa only [zero_add] using (h3.add h4).div_const 2
      have hM_tend : Tendsto Mseq atTop (𝓝 (p (f u) u)) := by
        have hmax := h1.max ((tendsto_const_nhds (x := p (f u) u)).max (h2.max h5))
        have hp_nn : 0 ≤ p (f u) u := hp.nonneg _ _
        have hval1 : max (0 : ℝ) (p (f u) u / 2) = p (f u) u / 2 := max_eq_right (by linarith)
        have hval2 : max (p (f u) u) (p (f u) u / 2) = p (f u) u := max_eq_left (by linarith)
        have hval : max 0 (max (p (f u) u) (max 0 (p (f u) u / 2))) = p (f u) u := by
          rw [hval1, hval2, max_eq_right hp_nn]
        simpa only [Mseq, hval] using hmax
      have hlhs : Tendsto (fun n ↦ p (f u) (x (n + 1))) atTop (𝓝 (p (f u) u)) :=
        hp.tendsto_apply_of_tendsto_partialSymm (tendsto_const_nhds (x := f u)) hu_succ
      have hp0 : p (f u) u = 0 := doric_eq_zero_of_limsup hψ hφ
        (fun _ ↦ hp.nonneg _ _) (fun _ ↦ le_trans (hp.nonneg _ _) (le_max_left _ _))
        hlhs hM_tend (Eventually.of_forall fun n ↦ by
          rw [hx_succ n]
          exact hcontr u (x n) (hle_u n))
      exact hp.eq_of_eq_zero hp0
  refine ⟨⟨u, hfu⟩, ⟨fun hwo ↦ ⟨u, hfu, fun v hfv ↦ ?_⟩, fun ⟨w, _, huniq⟩ v₁ v₂ hv₁ hv₂ ↦ ?_⟩⟩
  · have hcomp_uv : ∀ a b : X, f a = a → f b = b → b ≤ a → a = b := by
      intro a b hfa hfb hba
      have h := hcontr a b hba
      dsimp only at h
      rw [hfa, hfb] at h
      have hM : max (p a b) (max (p a a) (max (p b b) ((p a b + p b a) / 2))) = p a b := by
        have havg : (p a b + p b a) / 2 = p a b := by rw [hp.symm b a]; ring
        rw [havg, max_eq_right (hp.self_le_right a b), max_eq_right (hp.self_le a b), max_self]
      rw [hM] at h
      exact hp.eq_of_eq_zero (doric_zero_of_le_sub hφ (hp.nonneg a b) h)
    rcases hwo v u hfv hfu with hvu | huv
    · exact (hcomp_uv u v hfu hfv hvu).symm
    · exact hcomp_uv v u hfv hfu huv
  · rw [huniq v₁ hv₁, huniq v₂ hv₂]
    exact Or.inl le_rfl

end LiteratureTheorems

end Papers.arxiv_2308_02523
