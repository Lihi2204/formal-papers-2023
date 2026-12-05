module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2312_01982.MetricFields
public import Papers.arxiv_2312_01982.ReebSpace
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.UniformSpace.Compact

/-!
# $(L, \varepsilon)$-Connectivity and Gromov–Hausdorff Stability of Filtration Decorations

This module formalizes $(L, \varepsilon)$-connectivity, its geodesic/Lipschitz sufficient
condition, the induced correspondence `reebCorrespondence` on Reeb spaces, the master
Reeb-radius correspondence distortion bound, and Gromov–Hausdorff stability of filtration-decorated
Reeb spaces (Theorem 15 and Corollary 16) from Curry, Mio, Needham, Okutan, and Russold,
*Stability and Approximations for Decorated Reeb Spaces* (`arXiv:2312.01982`), in Lean with
standard axioms.

## Main declarations

- `HasLEConnectivity`, `hasLEConnectivity_of_isGeodesicSpace`, `hasLEConnectivity_of_lipschitzWith`:
  $(L, \varepsilon)$-connectivity $\rho_f(x, y) \le L \, d_X(x, y) + 2\varepsilon$ and geodesic /
  Lipschitz criteria.
- `reebCorrespondence`, `isMetricCorrespondence_reebCorrespondence`: induced correspondence on
  $R_f \times R_g$.
- `reebRadius_le_add_of_isFieldCorrespondence`, `abs_reebRadius_sub_le_of_isFieldCorrespondence`,
  `isFieldCorrespondence_reebRadius_of_mem`, `abs_dist_reebCorrespondence_sub_le`:
  Reeb-radius and Reeb-metric distortion bounds along $(r, s)$-correspondences.
- `isTripleCorrespondence_filtrationDecoration`, `hatGHDist_filtrationDecoration_le`:
  Theorem 15 and Corollary 16 on $\hat{d}_{\mathrm{GH}}$-stability of filtration decorations.

## Source correspondence

In `socg_submission.tex` (`arXiv:2312.01982`):
- Section 3.2, Definition 13 & Example 14 (lines 399–410): `HasLEConnectivity`,
  `hasLEConnectivity_of_isGeodesicSpace`, `hasLEConnectivity_of_lipschitzWith`,
  `hasLEConnectivity_zero_of_lipschitzWith`.
- Section 3.2, Theorem 15 (, lines 412–439):
  `reebCorrespondence`, `reebRadius_le_add_of_isFieldCorrespondence`,
  `abs_reebRadius_sub_le_of_isFieldCorrespondence`, `isFieldCorrespondence_reebRadius_of_mem`,
  `abs_dist_reebCorrespondence_sub_le`, `isTripleCorrespondence_filtrationDecoration`.
- Section 3.2, Corollary 16 (, lines 441–444):
  `hatEGHDist_filtrationDecoration_ne_top`, `hatGHDist_filtrationDecoration_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set Topology
open scoped NNReal ENNReal

universe u u₁ u₂ v

namespace Papers.arxiv_2312_01982

attribute [local instance] MetricField.instMetricSpace
/-! ### $(L, \varepsilon)$-Connectivity and Stability of Filtration-Decorated Reeb Spaces -/

section LEConnectivityAndFiltrationStability

/-- A continuous map $f : C(X, M)$ on a pseudometric space $X$ has $(L, \varepsilon)$-connectivity
($(X, f) \in \mathcal{MF}_M^{L, \varepsilon}$) when $L, \varepsilon \ge 0$ and
$\rho_f(x, y) \le L \, d_X(x, y) + 2\varepsilon$ for all $x, y \in X$. -/
def HasLEConnectivity {X : Type u} [PseudoMetricSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (L ε : ℝ) : Prop :=
  0 ≤ L ∧ 0 ≤ ε ∧ ∀ x y : X, reebRadius f x y ≤ L * dist x y + 2 * ε

theorem hasLEConnectivity_def {X : Type u} [PseudoMetricSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (L ε : ℝ) :
    HasLEConnectivity f L ε =
      (0 ≤ L ∧ 0 ≤ ε ∧ ∀ x y : X, reebRadius f x y ≤ L * dist x y + 2 * ε) := rfl

@[grind =] theorem hasLEConnectivity_iff {X : Type u} [PseudoMetricSpace X] {M : Type v}
    [PseudoMetricSpace M] {f : C(X, M)} {L ε : ℝ} :
    HasLEConnectivity f L ε ↔
      0 ≤ L ∧ 0 ≤ ε ∧ ∀ x y : X, reebRadius f x y ≤ L * dist x y + 2 * ε := Iff.rfl

/-- Monotonicity of `HasLEConnectivity` in both parameters $L$ and $\varepsilon$. -/
theorem HasLEConnectivity.mono {X : Type u} [PseudoMetricSpace X] {M : Type v}
    [PseudoMetricSpace M] {f : C(X, M)} {L₁ L₂ ε₁ ε₂ : ℝ}
    (h : HasLEConnectivity f L₁ ε₁) (hL : L₁ ≤ L₂) (hε : ε₁ ≤ ε₂) :
    HasLEConnectivity f L₂ ε₂ :=
  ⟨h.1.trans hL, h.2.1.trans hε, fun x y ↦ (h.2.2 x y).trans (by
    have := mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := y)); linarith)⟩

/-- On a geodesic space $X$, if $f : C(X, M)$ is uniformly within $\varepsilon \ge 0$ of a map
$g : X \to M$ satisfying $d_M(g(x), g(y)) \le L \, d_X(x, y)$ ($L \ge 0$), then $f$ has
$(L, \varepsilon)$-connectivity. -/
theorem hasLEConnectivity_of_isGeodesicSpace {X : Type u} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {M : Type v} [PseudoMetricSpace M] {f : C(X, M)} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (g : X → M)
    (hg : ∀ x y : X, dist (g x) (g y) ≤ L * dist x y) (hfg : ∀ x : X, dist (f x) (g x) ≤ ε) :
    HasLEConnectivity f L ε := by
  refine ⟨hL, hε, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let p : Path x y :=
    { toFun := (Icc (0 : ℝ) 1).domRestrict γ, continuous_toFun := hγ.continuousOn.domRestrict,
      source' := hγ.source, target' := hγ.target }
  refine (reebRadius_le_pathReebCost f p).trans ((pathReebCost_le_iff f p).mpr fun t ↦ ?_)
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
  have htri := dist_triangle4 (f x) (g x) (g (γ t)) (f (γ t))
  have hg_seg : dist (g x) (g (γ t)) ≤ L * dist x y := by
    calc
      dist (g x) (g (γ t)) ≤ L * dist x (γ t) := hg x (γ t)
      _ = L * ((t : ℝ) * dist x y) := by rw [hγ.dist_source_apply ht]
      _ ≤ L * (1 * dist x y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 dist_nonneg) hL
      _ = L * dist x y := by rw [one_mul]
  have hfg_t : dist (g (γ t)) (f (γ t)) ≤ ε := dist_comm (g (γ t)) (f (γ t)) ▸ hfg (γ t)
  change dist (f x) (f (γ t)) ≤ L * dist x y + 2 * ε
  linarith [hfg x]

/-- `LipschitzWith` specialization of `hasLEConnectivity_of_isGeodesicSpace`. -/
theorem hasLEConnectivity_of_lipschitzWith {X : Type u} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {M : Type v} [PseudoMetricSpace M] {f : C(X, M)}
    {K : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) {g : X → M} (hg : LipschitzWith K g)
    (hfg : ∀ x : X, dist (f x) (g x) ≤ ε) : HasLEConnectivity f (K : ℝ) ε :=
  hasLEConnectivity_of_isGeodesicSpace (NNReal.coe_nonneg K) hε g (fun x y ↦ hg.dist_le_mul x y) hfg

/-- On a geodesic space $X$, every $K$-Lipschitz continuous map $f : C(X, M)$ has
$(K, 0)$-connectivity. -/
theorem hasLEConnectivity_zero_of_lipschitzWith {X : Type u} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {M : Type v} [PseudoMetricSpace M] {f : C(X, M)} {K : ℝ≥0}
    (hf : LipschitzWith K f) : HasLEConnectivity f (K : ℝ) 0 :=
  hasLEConnectivity_of_lipschitzWith le_rfl hf (fun _ ↦ by simp)

/-- The correspondence on Reeb spaces $R_f \times R_g$ induced by $R \subseteq X \times Y$,
consisting of pairs $([x], [y])$ with $(x, y) \in R$. -/
def reebCorrespondence {X : Type u₁} {Y : Type u₂} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (f : C(X, M)) (g : C(Y, M)) (R : Set (X × Y)) : Set (ReebSpace f × ReebSpace g) :=
  {q | ∃ p ∈ R, reebQuotientMap f p.1 = q.1 ∧ reebQuotientMap g p.2 = q.2}

theorem reebCorrespondence_def {X : Type u₁} {Y : Type u₂} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (f : C(X, M)) (g : C(Y, M)) (R : Set (X × Y)) :
    reebCorrespondence f g R =
      {q | ∃ p ∈ R, reebQuotientMap f p.1 = q.1 ∧ reebQuotientMap g p.2 = q.2} := rfl

@[simp, grind =] theorem mem_reebCorrespondence_iff {X : Type u₁} {Y : Type u₂} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    {f : C(X, M)} {g : C(Y, M)} {R : Set (X × Y)} {q : ReebSpace f × ReebSpace g} :
    q ∈ reebCorrespondence f g R ↔
      ∃ p ∈ R, reebQuotientMap f p.1 = q.1 ∧ reebQuotientMap g p.2 = q.2 := Iff.rfl

theorem mem_reebCorrespondence_of_mem {X : Type u₁} {Y : Type u₂} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (f : C(X, M)) (g : C(Y, M)) {R : Set (X × Y)} {p : X × Y} (hp : p ∈ R) :
    (reebQuotientMap f p.1, reebQuotientMap g p.2) ∈ reebCorrespondence f g R := ⟨p, hp, rfl, rfl⟩

/-- If $R \subseteq X \times Y$ is a metric correspondence, so is `reebCorrespondence f g R`. -/
theorem isMetricCorrespondence_reebCorrespondence {X : Type u₁} {Y : Type u₂} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    (f : C(X, M)) (g : C(Y, M)) {R : Set (X × Y)} (hR : GromovHausdorff.IsMetricCorrespondence R) :
    GromovHausdorff.IsMetricCorrespondence (reebCorrespondence f g R) := by
  rcases GromovHausdorff.isMetricCorrespondence_iff.mp hR with ⟨hRL, hRR⟩
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := reebQuotientMap_surjective f q₁; obtain ⟨y, hxy⟩ := hRL x
    exact ⟨reebQuotientMap g y, (x, y), hxy, rfl, rfl⟩
  · obtain ⟨y, rfl⟩ := reebQuotientMap_surjective g q₂; obtain ⟨x, hxy⟩ := hRR y
    exact ⟨reebQuotientMap f x, (x, y), hxy, rfl, rfl⟩

private noncomputable def concatPathChain {X : Type u₁} [TopologicalSpace X]
    (xSeq : ℕ → X) (α : ∀ k : ℕ, Path (xSeq k) (xSeq (k + 1))) :
    ∀ m : ℕ, Path (xSeq 0) (xSeq m)
  | 0 => Path.refl (xSeq 0)
  | m + 1 => (concatPathChain xSeq α m).trans (α m)

private theorem pathReebCost_concatPathChain_le {X : Type u₁} [TopologicalSpace X]
    {M : Type v} [PseudoMetricSpace M] (f : C(X, M))
    (xSeq : ℕ → X) (α : ∀ k : ℕ, Path (xSeq k) (xSeq (k + 1))) {C : ℝ} (hC : 0 ≤ C) :
    ∀ (m : ℕ), (∀ k < m, ∀ u : unitInterval, dist (f (xSeq 0)) (f (α k u)) ≤ C) →
      pathReebCost f (concatPathChain xSeq α m) ≤ C
  | 0, _ => (pathReebCost_refl f (xSeq 0)).trans_le hC
  | m + 1, hbound => by
      rw [concatPathChain, pathReebCost_le_iff]
      intro w
      have hw : ((concatPathChain xSeq α m).trans (α m)) w ∈
          range (concatPathChain xSeq α m) ∪ range (α m) := by
        rw [← Path.trans_range]; exact mem_range_self w
      rcases hw with ⟨u, hu⟩ | ⟨u, hu⟩
      · rw [← hu]
        exact (dist_le_pathReebCost f (concatPathChain xSeq α m) u).trans
          (pathReebCost_concatPathChain_le f xSeq α hC m
            fun k hk v ↦ hbound k (Nat.lt_succ_of_lt hk) v)
      · rw [← hu]; exact hbound m (Nat.lt_succ_self m) u

section ReebRadiusCorrespondenceBounds

variable {X : Type u₁} {Y : Type u₂} {M : Type v}
  [PseudoMetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
  [PseudoMetricSpace Y] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [PseudoMetricSpace M]

/-- One-sided Reeb-radius correspondence bound: if $f$ has $(L, \varepsilon)$-connectivity and $R$
is an $(r, s)$-correspondence between $f$ and $g$, then for all $p, q \in R$,
$\rho_f(p_1, q_1) \le \rho_g(p_2, q_2) + 2Lr + 2s + 2\varepsilon$. -/
theorem reebRadius_le_add_of_isFieldCorrespondence
    {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ} {R : Set (X × Y)}
    (hf : HasLEConnectivity f L ε) (hR : IsFieldCorrespondence r s f g R)
    {p q : X × Y} (hp : p ∈ R) (hq : q ∈ R) :
    reebRadius f p.1 q.1 ≤ reebRadius g p.2 q.2 + (2 * L * r + 2 * s + 2 * ε) := by
  have hL := hf.1; have hε := hf.2.1; have hr := hR.1; have hs := hR.2.1
  have hRR := (GromovHausdorff.isMetricCorrespondence_iff.mp hR.2.2.1).2
  rw [← sub_le_iff_le_add, le_reebRadius_iff]
  intro γ; rw [sub_le_iff_le_add]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  let δ : ℝ := η / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  have hLδ : L * δ < η / 2 :=
    (mul_lt_mul_of_pos_right (lt_add_one L) hδ).trans_eq (by dsimp [δ]; field_simp)
  obtain ⟨θ, hθ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hθ
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_step : 1 / (n : ℝ) < θ := by push_cast [n]; exact hm
  let tSeq : ℕ → unitInterval := fun k ↦
    ⟨min ((k : ℝ) / (n : ℝ)) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have ht0 : tSeq 0 = 0 := Subtype.ext (by simp [tSeq])
  have htn : tSeq n = 1 := Subtype.ext (by dsimp [tSeq]; rw [div_self hn_pos.ne', min_self])
  let xSeq : ℕ → X := fun k ↦
    if k = 0 then p.1 else if k < n then (hRR (γ (tSeq k))).choose else q.1
  have hx0 : xSeq 0 = p.1 := by simp [xSeq]
  have hxn : xSeq n = q.1 := by simp [xSeq]
  have hmemR : ∀ k ≤ n, (xSeq k, γ (tSeq k)) ∈ R := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simpa [xSeq, ht0] using hp
    · by_cases hkn : k < n
      · simp only [xSeq, hk0, hkn, ↓reduceIte]; exact (hRR (γ (tSeq k))).choose_spec
      · have hkeq : k = n := le_antisymm hk (not_lt.mp hkn)
        subst hkeq; simpa [hxn, htn] using hq
  have hexists_seg : ∀ k : ℕ, ∃ α : Path (xSeq k) (xSeq (k + 1)),
      k < n → pathReebCost f α ≤ L * (2 * r + δ) + 2 * ε + η / 2 := fun k ↦ by
    by_cases hkn : k < n
    · have ht_dist : dist (tSeq k) (tSeq (k + 1)) < θ := by
        have hk_div : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn.le)
        have hk1_div : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
        change |min ((k : ℝ) / (n : ℝ)) 1 - min (((k + 1 : ℕ) : ℝ) / (n : ℝ)) 1| < θ
        rw [min_eq_left hk_div, min_eq_left hk1_div]
        have hdiff : (k : ℝ) / (n : ℝ) - ((k + 1 : ℕ) : ℝ) / (n : ℝ) = -(1 / (n : ℝ)) := by
          push_cast; ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity)]; exact hn_step
      have hγ_dist : dist (γ (tSeq k)) (γ (tSeq (k + 1))) ≤ δ := (huc ht_dist).le
      have hx_dist : dist (xSeq k) (xSeq (k + 1)) ≤ 2 * r + δ := by
        have hd := (le_abs_self _).trans (hR.2.2.2.1 _ (hmemR k hkn.le) _ (hmemR (k + 1) hkn))
        linarith
      have hrad : reebRadius f (xSeq k) (xSeq (k + 1)) < L * (2 * r + δ) + 2 * ε + η / 2 := by
        have hle := hf.2.2 (xSeq k) (xSeq (k + 1))
        have hmul := mul_le_mul_of_nonneg_left hx_dist hL
        linarith
      obtain ⟨α, hα⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt hrad
      exact ⟨α, fun _ ↦ hα.le⟩
    · have : PathConnectedSpace X := .of_locallyPathConnectedSpace
      obtain ⟨α⟩ := PathConnectedSpace.joined (xSeq k) (xSeq (k + 1))
      exact ⟨α, fun hk ↦ (hkn hk).elim⟩
  let α : ∀ k : ℕ, Path (xSeq k) (xSeq (k + 1)) := fun k ↦ (hexists_seg k).choose
  have hα : ∀ k < n, pathReebCost f (α k) ≤ L * (2 * r + δ) + 2 * ε + η / 2 :=
    fun k hk ↦ (hexists_seg k).choose_spec hk
  let C : ℝ := pathReebCost g γ + (2 * L * r + 2 * s + 2 * ε) + (η / 2 + L * δ)
  have hC_nn : 0 ≤ C := by have := pathReebCost_nonneg g γ; dsimp [C]; positivity
  have hseg_bound : ∀ k < n, ∀ u : unitInterval, dist (f (xSeq 0)) (f (α k u)) ≤ C := by
    intro k hk u
    have h1 : dist (f p.1) (f (xSeq k)) ≤ pathReebCost g γ + 2 * s := by
      have hfp := hR.dist_map_le hp; have hfk := hR.dist_map_le (hmemR k hk.le)
      have hg_cost := dist_le_pathReebCost g γ (tSeq k)
      have htri := dist_triangle4 (f p.1) (g p.2) (g (γ (tSeq k))) (f (xSeq k))
      rw [dist_comm (g (γ (tSeq k))) (f (xSeq k))] at htri; linarith
    have h2 := (dist_le_pathReebCost f (α k) u).trans (hα k hk)
    rw [hx0]
    calc
      dist (f p.1) (f (α k u)) ≤ dist (f p.1) (f (xSeq k)) + dist (f (xSeq k)) (f (α k u)) :=
        dist_triangle _ _ _
      _ ≤ (pathReebCost g γ + 2 * s) + (L * (2 * r + δ) + 2 * ε + η / 2) := add_le_add h1 h2
      _ = C := by dsimp [C]; ring
  let β0 : Path (xSeq 0) (xSeq n) := concatPathChain xSeq α n
  have hβ0 : pathReebCost f β0 ≤ C :=
    pathReebCost_concatPathChain_le f xSeq α hC_nn n hseg_bound
  let β : Path p.1 q.1 :=
    { toFun := β0.toFun, continuous_toFun := β0.continuous_toFun,
      source' := hx0 ▸ β0.source', target' := hxn ▸ β0.target' }
  have hβ : pathReebCost f β ≤ C := (pathReebCost_le_iff f β).mpr fun u ↦ by
    change dist (f p.1) (f (β0 u)) ≤ C; rw [← hx0]
    exact (dist_le_pathReebCost f β0 u).trans hβ0
  calc
    reebRadius f p.1 q.1 ≤ pathReebCost f β := reebRadius_le_pathReebCost f β
    _ ≤ C := hβ
    _ < pathReebCost g γ + (2 * L * r + 2 * s + 2 * ε) + η := by dsimp [C]; linarith

/-- Master Reeb-radius correspondence distortion bound: if $f$ and $g$ both have
$(L, \varepsilon)$-connectivity and $R$ is an $(r, s)$-correspondence between $f$ and $g$, then
$|\rho_f(p_1, q_1) - \rho_g(p_2, q_2)| \le 2Lr + 2s + 2\varepsilon$ for all $p, q \in R$. -/
theorem abs_reebRadius_sub_le_of_isFieldCorrespondence
    {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ} {R : Set (X × Y)}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    (hR : IsFieldCorrespondence r s f g R) {p q : X × Y} (hp : p ∈ R) (hq : q ∈ R) :
    |reebRadius f p.1 q.1 - reebRadius g p.2 q.2| ≤ 2 * L * r + 2 * s + 2 * ε := by
  have h1 := reebRadius_le_add_of_isFieldCorrespondence hf hR hp hq
  have h2 := reebRadius_le_add_of_isFieldCorrespondence hg hR.swap (p := p.swap) (q := q.swap) hp hq
  dsimp only [Prod.fst_swap, Prod.snd_swap] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any $(x, y) \in R$, an $(r, s)$-correspondence $R$ between $(L, \varepsilon)$-connected
fields $f$ and $g$ is an $(r, 2Lr + 2s + 2\varepsilon)$-correspondence between
$\rho_f(x, \cdot)$ and $\rho_g(y, \cdot)$. -/
theorem isFieldCorrespondence_reebRadius_of_mem
    {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ} {R : Set (X × Y)}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    (hR : IsFieldCorrespondence r s f g R) {x : X} {y : Y} (hxy : (x, y) ∈ R) :
    IsFieldCorrespondence r (2 * L * r + 2 * s + 2 * ε) (reebRadius f x) (reebRadius g y) R := by
  have := hf.1; have := hf.2.1; have := hR.1; have := hR.2.1
  rw [isFieldCorrespondence_iff_dist]
  refine ⟨hR.1, by positivity, hR.2.2.1, hR.2.2.2.1, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]; exact abs_reebRadius_sub_le_of_isFieldCorrespondence hf hg hR hxy hq

end ReebRadiusCorrespondenceBounds

private theorem abs_max_sub_max_le {a₁ a₂ b₁ b₂ Δ : ℝ}
    (ha : |a₁ - b₁| ≤ Δ) (hb : |a₂ - b₂| ≤ Δ) : |max a₁ a₂ - max b₁ b₂| ≤ Δ := by
  rcases abs_le.mp ha with ⟨ha₁, ha₂⟩; rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  rcases le_total a₁ a₂ with h₁ | h₁ <;> rcases le_total b₁ b₂ with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂]; exact abs_le.mpr ⟨hb₁, hb₂⟩
  · rw [max_eq_right h₁, max_eq_left h₂]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left h₁, max_eq_right h₂]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left h₁, max_eq_left h₂]; exact abs_le.mpr ⟨ha₁, ha₂⟩

section CompactReebStability

variable {X : Type u₁} {Y : Type u₂} {M : Type v}
  [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
  [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [MetricSpace M]

/-- Reeb-space metric distortion bound on `reebCorrespondence f g R`. -/
theorem abs_dist_reebCorrespondence_sub_le {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ}
    {R : Set (X × Y)} (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    (hR : IsFieldCorrespondence r s f g R) {q₁ q₂ : ReebSpace f × ReebSpace g}
    (hq₁ : q₁ ∈ reebCorrespondence f g R) (hq₂ : q₂ ∈ reebCorrespondence f g R) :
    |dist q₁.1 q₂.1 - dist q₁.2 q₂.2| ≤ 2 * (2 * L * r + 2 * s + 2 * ε) := by
  rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
  rcases hq₁ with ⟨p₁, hp₁, rfl, rfl⟩; rcases hq₂ with ⟨p₂, hp₂, rfl, rfl⟩
  simp only [dist_reebQuotientMap]
  have hm := abs_max_sub_max_le
    (abs_reebRadius_sub_le_of_isFieldCorrespondence hf hg hR hp₁ hp₂)
    (abs_reebRadius_sub_le_of_isFieldCorrespondence hf hg hR hp₂ hp₁)
  rw [← mul_sub, abs_mul, abs_two]; linarith

/-- Correspondence-level Gromov–Hausdorff stability of filtration-decorated Reeb spaces: an
$(r, s)$-correspondence $R$ between $(L, \varepsilon)$-connected fields induces a
$(2Lr + 2s + 2\varepsilon, r, 2Lr + 2s + 2\varepsilon)$-correspondence `reebCorrespondence f g R`
between `(ReebSpace f, filtrationDecoration f)` and `(ReebSpace g, filtrationDecoration g)`. -/
theorem isTripleCorrespondence_filtrationDecoration {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ}
    {R : Set (X × Y)} (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    (hR : IsFieldCorrespondence r s f g R) :
    IsTripleCorrespondence (2 * L * r + 2 * s + 2 * ε) r (2 * L * r + 2 * s + 2 * ε)
      (filtrationDecoration f) (filtrationDecoration g) (reebCorrespondence f g R) := by
  have := hf.1; have := hf.2.1; have := hR.1; have := hR.2.1
  have hΔ : 0 ≤ 2 * L * r + 2 * s + 2 * ε := by positivity
  refine ⟨hΔ, hR.1, hΔ, isMetricCorrespondence_reebCorrespondence f g hR.2.2.1,
    fun q₁ hq₁ q₂ hq₂ ↦ abs_dist_reebCorrespondence_sub_le hf hg hR hq₁ hq₂, ?_⟩
  rintro ⟨_, _⟩ ⟨p, hp, rfl, rfl⟩
  exact ⟨R, isFieldCorrespondence_reebRadius_of_mem hf hg hR hp⟩

/-- Finiteness of `hatEGHDist` between filtration decorations of $(L, \varepsilon)$-connected
fields on compact connected locally path-connected metric spaces. -/
theorem hatEGHDist_filtrationDecoration_ne_top {f : C(X, M)} {g : C(Y, M)} {L ε : ℝ}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε) :
    hatEGHDist (filtrationDecoration f) (filtrationDecoration g) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos
    (fieldEGHDist_ne_top f.continuous g.continuous) zero_lt_one
  exact hatEGHDist_ne_top_of_isTripleCorrespondence
    (isTripleCorrespondence_filtrationDecoration hf hg hR)

/-- Gromov–Hausdorff stability of filtration-decorated Reeb spaces:
$\hat{d}_{\mathrm{GH}}((R_f, D_f), (R_g, D_g)) \le 2(L + 1) d_{\mathrm{GH}}((X, f), (Y, g)) +
2\varepsilon$. -/
theorem hatGHDist_filtrationDecoration_le {f : C(X, M)} {g : C(Y, M)} {L ε : ℝ}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε) :
    hatGHDist (filtrationDecoration f) (filtrationDecoration g) ≤
      2 * (L + 1) * fieldGHDist f g + 2 * ε := by
  have hL := hf.1; have hε := hf.2.1
  have hfin := fieldEGHDist_ne_top f.continuous g.continuous
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let δ : ℝ := η / (2 * (L + 1))
  obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos hfin (by positivity : 0 < δ)
  have hS := isTripleCorrespondence_filtrationDecoration hf hg hR
  set r := fieldGHDist f g + δ
  have hr : 0 ≤ r := hR.1; have hLr_nn : 0 ≤ 2 * L * r := by positivity
  have hle := hatGHDist_le_of_isTripleCorrespondence (hS.mono le_rfl (by linarith) le_rfl)
  have hcalc : 2 * L * r + 2 * r + 2 * ε = 2 * (L + 1) * fieldGHDist f g + 2 * ε + η := by
    have : (2 * (L + 1) : ℝ) ≠ 0 := by positivity
    dsimp [r, δ]; field_simp; ring
  linarith

end CompactReebStability

end LEConnectivityAndFiltrationStability

end Papers.arxiv_2312_01982
