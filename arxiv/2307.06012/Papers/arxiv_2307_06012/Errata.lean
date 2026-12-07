module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Yu. M. Smirnov's
   General Equivariant Shape Theory", arXiv:2307.06012 (v4), https://arxiv.org/abs/2307.06012,
   DOI: https://doi.org/10.1016/j.topol.2013.04.015. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06012.SmirnovShape
public import PaperLib.Topology.FixedPoint.EquivariantRetract.Extension
import Papers.arxiv_2307_06012.EquivariantRetractExtension
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Source Discrepancies, Counterexamples, and Repaired Statements for `arXiv:2307.06012v4`

This module formalizes concrete, genuine-carrier counterexamples and the sharp repaired statements
for the compiled-source discrepancies in P. S. Gevorgyan, *Yu. M. Smirnov's General Equivariant
Shape Theory* (`arXiv:2307.06012v4`), documented in `README.md#formalization-notes`:

1. **Item 1 (Eq. (3), Lemma 2, Theorem 3) — Non-fixed basepoint in $M(X)$**:
   for $G = \mathbb{Z}/2\mathbb{Z}$ acting freely by swap on $X = \mathrm{Bool}$ and basepoint
   $x_0 = \mathrm{false}$, the formula
   $\tilde{\pi}(g, \sum_i \lambda_i (x_i - x_0)) = \sum_i \lambda_i (g x_i - x_0)$ fails the
   group-action law $\tilde{\pi}(\sigma, \tilde{\pi}(\sigma, m)) = m$ (`tildePi_not_mul_smul_bool`),
   and the difference map $i(x) = x - x_0$ is not $G$-equivariant under the canonical pushforward
   action on $M(X)$ (`diracSub_not_equivariant_bool`). Repaired statements hold when $x_0 \in X^G$
   (`tildePi_and_diracSub_repaired_of_fixed`) and unconditionally after adjoining a $G$-fixed
   basepoint $X \hookrightarrow M(X^+)$ (`arensEells_repaired_pointed`).
2. **Item 2 (Eq. (4), Lemma 3) — Unbounded linear extension for non-Lipschitz maps**:
   for $G = 1$, $X = Y = [0, 1] \subseteq \mathbb{R}$, $x_0 = y_0 = 0$, and the continuous
   equivariant square-root map $f(x) = \sqrt{x}$, the linear extension $\bar{f} : M(X) \to M(Y)$
   given by Eq. (4) is discontinuous (`not_continuous_mapLinear_sqrtIcc`). Repaired
   continuity holds for $K$-Lipschitz equivariant maps (`continuous_mapLinear_of_lipschitz`),
   which suffices for all pseudometric transition maps $p_{\mu\mu'}$ ($K = 1$).
3. **Item 3 (Section 4, lines 369–395) — Open neighborhoods in $M(X_\mu)$ vs. $C(G, M(X_\mu^+))$**:
   over the compact profinite Cantor group $G = \prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
   acting on $X = G^+$ (which already possesses a $G$-fixed basepoint $\theta = \mathrm{base}$),
   every measure $m \in M(G^+)$ stabilized by a cylinder subgroup
   $H_n = \{g \in G \mid \forall k < n,\, g_k = 1\}$ vanishes identically
   (`eq_zero_of_cantorCylinder_fixed`), hence **no** open $G$-invariant neighborhood
   $U \subseteq M(G^+)$ containing the embedded copy $i(G^+) = \{\delta_p - \delta_\theta\}$ is a
   $G$-ANR (`not_isEquivariantANR_open_subset_arensEells_cantor`). Passing to the right-shift
   normed $G$-AE envelope $C(G, M(X_\mu^+))$ makes every open $G$-invariant stage $U$ a $G$-ANR
   (`isEquivariantANR_smirnovStage`).
4. **Item 4 (Proof-step note on Theorem 5, lines 427–433) — Enlarging $\mu$ in Morita's
   condition $3^\circ$**:
   for $G = \mathbb{Z}/2\mathbb{Z}$ acting freely on $X = G$ with $\mu = 0$ and the $G$-ANR
   $Q = S^1$ under complex conjugation, constant maps $+1, -1 : X_\lambda \to S^1$ satisfy
   $h_0 \circ p_\lambda \simeq_G h_1 \circ p_\lambda$ on $X = G$
   (`equivariantHomotopic_const_pm_one_zmod2_circleConj`), whereas $h_0|_{X_\mu}$ and
   $h_1|_{X_\mu}$ are not $G$-equivariantly homotopic and no refinement keeping $\mu' = 0$
   equalizes them (`not_equalized_same_zero_pseudometric_circleConj`). Enlarging $\mu$ to
   $\mu \sqcup \mu_F$ proves Theorem 5 unconditionally as stated
   (`isAssociatedInverseSystem_smirnov`).

## Main declarations

* `Papers.arxiv_2307_06012.SmirnovErrata.tildePi_not_mul_smul_bool`,
  `Papers.arxiv_2307_06012.SmirnovErrata.diracSub_not_equivariant_bool`,
  `Papers.arxiv_2307_06012.SmirnovErrata.tildePi_and_diracSub_repaired_of_fixed`,
  `Papers.arxiv_2307_06012.SmirnovErrata.arensEells_repaired_pointed`: Item 1 counterexamples
  and repairs.
* `Papers.arxiv_2307_06012.SmirnovErrata.not_continuous_mapLinear_sqrtIcc`,
  `Papers.arxiv_2307_06012.SmirnovErrata.continuous_mapLinear_of_lipschitz`:
  Item 2 counterexample and repair.
* `Papers.arxiv_2307_06012.SmirnovErrata.eq_zero_of_cantorCylinder_fixed`,
  `Papers.arxiv_2307_06012.SmirnovErrata.not_isEquivariantANR_open_subset_arensEells_cantor`:
  Item 3 counterexample over the compact Cantor group.
* `Papers.arxiv_2307_06012.SmirnovErrata.isEquivariantANR_circleConj`,
  `Papers.arxiv_2307_06012.SmirnovErrata.equivariantHomotopic_const_pm_one_zmod2_circleConj`,
  `Papers.arxiv_2307_06012.SmirnovErrata.not_equalized_same_zero_pseudometric_circleConj`:
  Item 4 proof-step counterexample for lines 427–433 of Theorem 5.

## Source correspondence

* Source file: `main.tex` (`arXiv:2307.06012v4`):
  * Eq. (3), Lemma 2, Theorem 3, Theorem 4 (lines 265–295).
  * Eq. (4), Lemma 3 (lines 297–316).
  * Section 4 normed inverse system & Theorem 5 (lines 369–435).
-/

public section

open Filter Metric MulAction OptimalTransport PaperLib PaperLib.OptimalTransport Real Set
  TopologicalSpace Topology
open PaperLib.MulAction (RightShiftSpace)
open PaperLib.TopologicalSpace (FixedBasepoint)
open scoped NNReal

noncomputable section

namespace Papers.arxiv_2307_06012.SmirnovErrata

/-! ### 1. Item 1: Basepoint Formula Eq. (3), Lemma 2, and Theorem 3 -/

section Item1

open scoped PaperLib.TopologicalSpace.ZMod2Witness

/-- Non-identity element $\sigma$ of the compact 2-element group `Multiplicative (ZMod 2)`. -/
abbrev zmod2Gen : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (1 : ZMod 2)

/-- **Counterexample to Lemma 2 (Eq. (3)) without a $G$-fixed basepoint**:
for the compact group $G = \mathbb{Z}/2\mathbb{Z}$ acting continuously by swap on the metric
$G$-space $X = \mathrm{Bool}$ with basepoint $x_0 = \mathrm{false}$, applying
$\tilde{\pi}(\sigma, \cdot)$ twice to $\delta_{\mathrm{true}} - \delta_{\mathrm{false}}$ yields $0$
rather than $\tilde{\pi}(\sigma \cdot \sigma, \delta_{\mathrm{true}} - \delta_{\mathrm{false}})$. -/
theorem tildePi_not_mul_smul_bool :
    ∃ (g₁ g₂ : Multiplicative (ZMod 2)) (m : ZeroMassSignedMeasure Bool),
      ZeroMassSignedMeasure.tildePi false (g₁ * g₂) m ≠
        ZeroMassSignedMeasure.tildePi false g₁ (ZeroMassSignedMeasure.tildePi false g₂ m) := by
  refine ⟨zmod2Gen, zmod2Gen, ZeroMassSignedMeasure.diracSub false true, ?_⟩
  have hsq : zmod2Gen * zmod2Gen = 1 := by decide
  have hne : true ≠ false := Bool.noConfusion
  have hact : zmod2Gen • true = false := by decide
  rw [hsq, ZeroMassSignedMeasure.tildePi_one,
    ZeroMassSignedMeasure.tildePi_diracSub_of_ne false zmod2Gen hne, hact,
    ZeroMassSignedMeasure.diracSub_self, ZeroMassSignedMeasure.tildePi_zero]
  intro h0
  have heval := congrArg (fun μ : ZeroMassSignedMeasure Bool ↦ μ.toFun true) h0
  rw [ZeroMassSignedMeasure.diracSub_toFun] at heval
  simp at heval

/-- **Counterexample to Theorem 3 (Eq. (2)) without a $G$-fixed basepoint**:
under the pushforward linear isometric $G$-action on $M(\mathrm{Bool})$, the difference embedding
$i(x) = \delta_x - \delta_{\mathrm{false}}$ is not $G$-equivariant. -/
theorem diracSub_not_equivariant_bool :
    ∃ (g : Multiplicative (ZMod 2)) (x : Bool),
      ZeroMassSignedMeasure.diracSub false (g • x) ≠
        g • ZeroMassSignedMeasure.diracSub false x := by
  refine ⟨zmod2Gen, false, ?_⟩
  have hact : zmod2Gen • false = true := by decide
  rw [ZeroMassSignedMeasure.diracSub_self, smul_zero, hact]
  intro h0
  have heval := congrArg (fun μ : ZeroMassSignedMeasure Bool ↦ μ.toFun true) h0
  rw [ZeroMassSignedMeasure.diracSub_toFun] at heval
  simp at heval

/-- **Repaired Lemma 2 & Theorem 3 for $G$-fixed basepoints**: whenever $x_0 \in X^G$,
`ZeroMassSignedMeasure.tildePi x₀` agrees with the linear isometric and jointly continuous
pushforward group action on $M(X)$, and $i(x) = \delta_x - \delta_{x_0}$ is a closed isometric
$G$-equivariant embedding. -/
theorem tildePi_and_diracSub_repaired_of_fixed {G X : Type*} [Group G] [TopologicalSpace G]
    [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
    {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    IsIsometricSMul G (ZeroMassSignedMeasure X) ∧
      ContinuousSMul G (ZeroMassSignedMeasure X) ∧
      (∀ (g : G) (m : ZeroMassSignedMeasure X), ZeroMassSignedMeasure.tildePi x₀ g m = g • m) ∧
      Isometry (ZeroMassSignedMeasure.diracSubEquivariantMap x₀ hx₀) ∧
      IsClosedEmbedding (ZeroMassSignedMeasure.diracSubEquivariantMap x₀ hx₀) :=
  ⟨inferInstance, inferInstance, ZeroMassSignedMeasure.tildePi_eq_smul_of_fixed hx₀,
    ZeroMassSignedMeasure.isometry_diracSub x₀,
    ZeroMassSignedMeasure.isClosedEmbedding_diracSub x₀⟩

/-- **Repaired Theorem 4 for arbitrary metrizable $G$-spaces**: every nonempty
invariantly metric $G$-space (for compact $G$) embeds as a closed isometric $G$-subspace into the
pointed Arens–Eells normed $G$-space $M(X^+)$ (with continuous isometric $G$-action) at the
adjoined $G$-fixed basepoint `base`. -/
theorem arensEells_repaired_pointed {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X] (x₁ : X) :
    let _ : MetricSpace (FixedBasepoint X) := FixedBasepoint.orbitMetricSpace G x₁
    ∃ e : EquivariantMap G X (ZeroMassSignedMeasure (FixedBasepoint X)),
      IsIsometricSMul G (ZeroMassSignedMeasure (FixedBasepoint X)) ∧
      ContinuousSMul G (ZeroMassSignedMeasure (FixedBasepoint X)) ∧
      Isometry e ∧ IsClosedEmbedding e := by
  let _ : MetricSpace (FixedBasepoint X) := FixedBasepoint.orbitMetricSpace G x₁
  have _ : IsIsometricSMul G (FixedBasepoint X) :=
    FixedBasepoint.isIsometricSMul_orbitMetricSpace x₁
  have _ : ContinuousSMul G (FixedBasepoint X) :=
    FixedBasepoint.continuousSMul_orbitMetricSpace x₁
  have hOfIso : Isometry (FixedBasepoint.of : X → FixedBasepoint X) :=
    FixedBasepoint.isometry_of_orbitMetricSpace x₁
  have hOfCl : IsClosed (Set.range (FixedBasepoint.of : X → FixedBasepoint X)) :=
    FixedBasepoint.isClosed_range_of_orbitMetricSpace x₁
  let eFun : X → ZeroMassSignedMeasure (FixedBasepoint X) :=
    fun x ↦ ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of x)
  have heIso : Isometry eFun :=
    (ZeroMassSignedMeasure.isometry_diracSub FixedBasepoint.base).comp hOfIso
  have heCl : IsClosedEmbedding eFun :=
    (ZeroMassSignedMeasure.isClosedEmbedding_diracSub FixedBasepoint.base).comp
      ⟨hOfIso.isEmbedding, hOfCl⟩
  let e : EquivariantMap G X (ZeroMassSignedMeasure (FixedBasepoint X)) :=
    { toContinuousMap := ⟨eFun, heIso.continuous⟩
      map_smul' := fun g x ↦ by
        change ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of (g • x)) =
          g • ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of x)
        rw [ZeroMassSignedMeasure.smul_diracSub, FixedBasepoint.smul_base,
          FixedBasepoint.smul_of] }
  exact ⟨e, ZeroMassSignedMeasure.instIsIsometricSMul,
    ZeroMassSignedMeasure.instContinuousSMul, heIso, heCl⟩

end Item1

/-! ### 2. Item 2: Continuity of Linear Extension Eq. (4) and Lemma 3 -/

section Item2

/-- Unit interval $[0, 1]$ equipped with the trivial `Unit` action. -/
abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

private instance instMulActionUnitIcc : MulAction Unit UnitIcc where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance instContinuousSMulUnitIcc : ContinuousSMul Unit UnitIcc :=
  ⟨continuous_snd⟩

/-- Continuous `Unit`-equivariant square-root map $f(x) = \sqrt{x}$ on $[0, 1]$, fixing $0$. -/
@[expose] def sqrtIccEquivariantMap : EquivariantMap Unit UnitIcc UnitIcc where
  toContinuousMap :=
    ⟨fun x ↦ ⟨Real.sqrt x.1, Real.sqrt_nonneg x.1, Real.sqrt_le_one.mpr x.2.2⟩,
      (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _⟩
  map_smul' _ _ := rfl

@[simp]
theorem sqrtIccEquivariantMap_coe (x : UnitIcc) :
    (sqrtIccEquivariantMap x : ℝ) = Real.sqrt x.1 := rfl

private lemma norm_diracSub_eq_dist {X : Type*} [MetricSpace X] (x₀ x : X) :
    ‖ZeroMassSignedMeasure.diracSub x₀ x‖ = dist x x₀ := by
  have h := ZeroMassSignedMeasure.norm_diracSub_sub x₀ x x₀
  rwa [ZeroMassSignedMeasure.diracSub_self, sub_zero] at h

/-- **Counterexample to Eq. (4) and Lemma 3**: on the compact metric
$G$-spaces $X = Y = [0, 1]$ (with $G = 1$, $x_0 = y_0 = 0$), the map $f(x) = \sqrt{x}$ is
continuous, $G$-equivariant, and fixes $0$, yet its unique linear extension
$\bar{f} : M([0, 1]) \to M([0, 1])$ given by Eq. (4) is **not** continuous. -/
theorem not_continuous_mapLinear_sqrtIcc :
    sqrtIccEquivariantMap ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ ∧
    (∀ x : UnitIcc,
      ZeroMassSignedMeasure.mapLinear sqrtIccEquivariantMap
        (ZeroMassSignedMeasure.diracSub ⟨0, left_mem_Icc.mpr zero_le_one⟩ x) =
      ZeroMassSignedMeasure.diracSub ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (sqrtIccEquivariantMap x)) ∧
    ¬ Continuous (ZeroMassSignedMeasure.mapLinear sqrtIccEquivariantMap) := by
  let z0 : UnitIcc := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hz0 : sqrtIccEquivariantMap z0 = z0 := Subtype.ext Real.sqrt_zero
  refine ⟨hz0, fun x ↦ ?_, fun hcont ↦ ?_⟩
  · change (ZeroMassSignedMeasure.diracSub z0 x).map sqrtIccEquivariantMap =
      ZeroMassSignedMeasure.diracSub z0 (sqrtIccEquivariantMap x)
    rw [ZeroMassSignedMeasure.map_diracSub, hz0]
  · let x_seq : ℕ → UnitIcc := fun n ↦
      ⟨1 / ((n : ℝ) + 1) ^ 2, by positivity,
        div_le_one_of_le₀ (by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith) (by positivity)⟩
    let m_seq : ℕ → ZeroMassSignedMeasure UnitIcc := fun n ↦
      ((n : ℝ) + 1) • ZeroMassSignedMeasure.diracSub z0 (x_seq n)
    have hnorm_m : ∀ n : ℕ, ‖m_seq n‖ = 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      dsimp only [m_seq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_diracSub_eq_dist,
        Subtype.dist_eq, Real.dist_eq]
      change ((n : ℝ) + 1) * |1 / ((n : ℝ) + 1) ^ 2 - 0| = 1 / ((n : ℝ) + 1)
      rw [sub_zero, abs_of_pos (by positivity)]
      field_simp
    have hnorm_fm : ∀ n : ℕ,
        ‖ZeroMassSignedMeasure.mapLinear sqrtIccEquivariantMap (m_seq n)‖ = 1 := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      dsimp only [m_seq]
      rw [LinearMap.map_smul, ZeroMassSignedMeasure.mapLinear_apply,
        ZeroMassSignedMeasure.map_diracSub, hz0, norm_smul, Real.norm_eq_abs,
        abs_of_pos hpos, norm_diracSub_eq_dist, Subtype.dist_eq, Real.dist_eq,
        sqrtIccEquivariantMap_coe]
      change ((n : ℝ) + 1) * |Real.sqrt (1 / ((n : ℝ) + 1) ^ 2) - 0| = 1
      rw [sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hpos.le,
        abs_of_pos (by positivity)]
      field_simp
    have htend_m : Tendsto m_seq atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hnorm_m]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have htend_fm : Tendsto (fun n ↦
        ZeroMassSignedMeasure.mapLinear sqrtIccEquivariantMap (m_seq n)) atTop (𝓝 0) := by
      have h := (hcont.tendsto 0).comp htend_m
      rwa [LinearMap.map_zero] at h
    have htend_norm : Tendsto (fun n ↦
        ‖ZeroMassSignedMeasure.mapLinear sqrtIccEquivariantMap (m_seq n)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp htend_fm
    have htend_const : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      htend_norm.congr hnorm_fm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend_const)

/-- **Repaired Lemma 3 for Lipschitz equivariant maps**: every $K$-Lipschitz
$G$-equivariant map $f : X \to Y$ between invariantly metric $G$-spaces induces a continuous linear
$G$-equivariant map `ZeroMassSignedMeasure.mapCLM hf : M(X) →L[ℝ] M(Y)` of operator norm $\le K$. -/
theorem continuous_mapLinear_of_lipschitz {G X Y : Type*} [Monoid G] [MetricSpace X]
    [MetricSpace Y] [MulAction G X] [MulAction G Y] {f : EquivariantMap G X Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    Continuous (ZeroMassSignedMeasure.mapLinear f) ∧
      (∀ (g : G) (m : ZeroMassSignedMeasure X),
        ZeroMassSignedMeasure.mapCLM hf (g • m) = g • ZeroMassSignedMeasure.mapCLM hf m) ∧
      (∀ (x₀ x : X),
        ZeroMassSignedMeasure.mapCLM hf (ZeroMassSignedMeasure.diracSub x₀ x) =
          ZeroMassSignedMeasure.diracSub (f x₀) (f x)) := by
  refine ⟨ZeroMassSignedMeasure.continuous_map_of_lipschitzWith hf, fun g m ↦ ?_,
    fun x₀ x ↦ ZeroMassSignedMeasure.map_diracSub f x₀ x⟩
  change (m.map (g • ·)).map f = (m.map f).map (g • ·)
  rw [← ZeroMassSignedMeasure.map_comp, ← ZeroMassSignedMeasure.map_comp]
  congr 1
  ext x
  exact f.map_smul g x

end Item2

/-! ### 3. Item 3: Open Neighborhoods in $M(X_\mu^+)$ Over the Compact Cantor Group -/

section Item3

/-- The compact profinite Cantor group $\prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$. -/
abbrev CantorGroup : Type := ℕ → Multiplicative (ZMod 2)

/-- Open normal cylinder subgroup $H_n = \{g \in G \mid \forall k < n,\, g_k = 1\}$ of
`CantorGroup`. -/
@[expose]
def cantorCylinder (n : ℕ) : Subgroup CantorGroup where
  carrier := {g : CantorGroup | ∀ k < n, g k = 1}
  one_mem' _ _ := rfl
  mul_mem' {g₁ g₂} h₁ h₂ k hk := by
    change g₁ k * g₂ k = 1
    rw [h₁ k hk, h₂ k hk, one_mul]
  inv_mem' {g} hg k hk := by
    change (g k)⁻¹ = 1
    rw [hg k hk, inv_one]

theorem mem_cantorCylinder {n : ℕ} {g : CantorGroup} :
    g ∈ cantorCylinder n ↔ ∀ k < n, g k = 1 :=
  Iff.rfl

/-- Coordinate element $e_m \in H_n$ ($m \ge n$) flipping only coordinate $m$. -/
@[expose]
def cantorBasisElem (m : ℕ) : CantorGroup :=
  fun k ↦ if k = m then Multiplicative.ofAdd (1 : ZMod 2) else 1

@[simp]
theorem cantorBasisElem_apply (m k : ℕ) :
    cantorBasisElem m k = if k = m then Multiplicative.ofAdd (1 : ZMod 2) else 1 := rfl

theorem cantorBasisElem_mem_cylinder {n m : ℕ} (hnm : n ≤ m) :
    cantorBasisElem m ∈ cantorCylinder n := by
  intro k hk
  have hkm : k ≠ m := Nat.ne_of_lt (lt_of_lt_of_le hk hnm)
  simp [cantorBasisElem, hkm]

/-- Distinct coordinate flips translate any $x \in \mathrm{CantorGroup}$ to distinct elements. -/
theorem cantorBasisElem_mul_injective (x : CantorGroup) :
    Function.Injective (fun m : ℕ ↦ cantorBasisElem m * x) := by
  intro m₁ m₂ heq
  by_contra hne
  have hm := congrArg (fun g : CantorGroup ↦ g m₁) heq
  change cantorBasisElem m₁ m₁ * x m₁ = cantorBasisElem m₂ m₁ * x m₁ at hm
  have h1 : cantorBasisElem m₁ m₁ = Multiplicative.ofAdd (1 : ZMod 2) := by
    simp [cantorBasisElem]
  have h2 : cantorBasisElem m₂ m₁ = 1 := by
    simp [cantorBasisElem, hne]
  rw [h1, h2] at hm
  have hc := mul_right_cancel hm
  exact absurd hc (by decide)

/-- **Infinite-orbit vanishing for finitely supported zero-mass measures**: if $m \in M(G^+)$ over
$G = \mathrm{CantorGroup}$ (acting on $G$ by left multiplication and fixing `base`) is stabilized
by a cylinder subgroup `cantorCylinder n`, then $m = 0$. -/
theorem eq_zero_of_cantorCylinder_fixed (n : ℕ)
    (m : ZeroMassSignedMeasure (FixedBasepoint CantorGroup))
    (hm : ∀ h ∈ cantorCylinder n, (h : CantorGroup) • m = m) : m = 0 := by
  classical
  have hof_zero : ∀ x : CantorGroup, m.toFun (.of x) = 0 := by
    intro x
    by_contra hne
    have hmem : ∀ j : ℕ,
        FixedBasepoint.of (cantorBasisElem (n + j) * x) ∈ m.toFun.support := by
      intro j
      let h := cantorBasisElem (n + j)
      have hh : h ∈ cantorCylinder n := cantorBasisElem_mem_cylinder (Nat.le_add_right n j)
      have hact : h • m = m := hm h hh
      have heval := congrArg
        (fun μ : ZeroMassSignedMeasure (FixedBasepoint CantorGroup) ↦ μ.toFun (.of (h * x))) hact
      change (m.toFun.mapDomain (h • ·)) (.of (h * x)) = m.toFun (.of (h * x)) at heval
      have hinj : Function.Injective (h • · :
          FixedBasepoint CantorGroup → FixedBasepoint CantorGroup) :=
        (MulAction.bijective h).injective
      have hsmul : h • (FixedBasepoint.of x : FixedBasepoint CantorGroup) = .of (h * x) := rfl
      have hmap : m.toFun.mapDomain (h • ·) (h • FixedBasepoint.of x) =
          m.toFun (FixedBasepoint.of x) :=
        Finsupp.mapDomain_apply_of_injective hinj m.toFun (FixedBasepoint.of x)
      rw [← hsmul, hmap] at heval
      exact Finsupp.mem_support_iff.mpr (heval ▸ hne)
    let ι : ℕ → ↥m.toFun.support := fun j ↦ ⟨.of (cantorBasisElem (n + j) * x), hmem j⟩
    have hι_inj : Function.Injective ι := by
      intro j₁ j₂ hij
      have hof_eq := congrArg Subtype.val hij
      injection hof_eq with hmul_eq
      have hadd := cantorBasisElem_mul_injective x hmul_eq
      omega
    exact not_finite_iff_infinite.mpr (Infinite.of_injective ι hι_inj) inferInstance
  ext p
  cases p with
  | of x => exact hof_zero x
  | base =>
    have hsum := m.sum_eq_zero
    rw [Finsupp.sum] at hsum
    by_cases hmem : FixedBasepoint.base ∈ m.toFun.support
    · rw [← Finset.add_sum_erase _ _ hmem] at hsum
      have herase : ∑ q ∈ m.toFun.support.erase .base, m.toFun q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          cases q with
          | base => exact absurd (Finset.mem_erase.mp hq).1 (· rfl)
          | of x => exact hof_zero x
      rw [herase, add_zero] at hsum
      exact hsum
    · exact Finsupp.notMem_support_iff.mp hmem

/-- Metrizable ambient `CantorGroup`-space $\mathbb{R} \times \mathbb{R}^{\mathbb{N}}$ on which
`CantorGroup` acts continuously by coordinatewise signs on the second factor. -/
structure CantorTestSpace : Type where
  /-- Height coordinate $t \in \mathbb{R}$. -/
  height : ℝ
  /-- Coordinate sequence in $\mathbb{R}^{\mathbb{N}}$. -/
  coords : ℕ → ℝ

@[ext]
theorem CantorTestSpace.ext {p q : CantorTestSpace} (h₁ : p.height = q.height)
    (h₂ : ∀ k, p.coords k = q.coords k) : p = q := by
  cases p; cases q; congr; exact funext h₂

/-- Product equivalence between `CantorTestSpace` and `ℝ × (ℕ → ℝ)`. -/
@[expose]
def cantorTestEquiv : CantorTestSpace ≃ ℝ × (ℕ → ℝ) where
  toFun p := (p.height, p.coords)
  invFun q := ⟨q.1, q.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

@[simp]
theorem cantorTestEquiv_apply (p : CantorTestSpace) :
    cantorTestEquiv p = (p.height, p.coords) := rfl

@[simp]
theorem cantorTestEquiv_symm_apply (q : ℝ × (ℕ → ℝ)) :
    cantorTestEquiv.symm q = ⟨q.1, q.2⟩ := rfl

instance instTopologicalSpaceCantorTest : TopologicalSpace CantorTestSpace :=
  TopologicalSpace.induced cantorTestEquiv inferInstance

/-- Homeomorphism identifying `CantorTestSpace` with `ℝ × (ℕ → ℝ)`. -/
@[expose]
def cantorTestHomeomorph : CantorTestSpace ≃ₜ ℝ × (ℕ → ℝ) where
  toEquiv := cantorTestEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem cantorTestHomeomorph_apply (p : CantorTestSpace) :
    cantorTestHomeomorph p = (p.height, p.coords) := rfl

@[simp]
theorem cantorTestHomeomorph_symm_apply (q : ℝ × (ℕ → ℝ)) :
    cantorTestHomeomorph.symm q = ⟨q.1, q.2⟩ := rfl

instance instMetrizableSpaceCantorTest : MetrizableSpace CantorTestSpace :=
  cantorTestHomeomorph.isEmbedding.metrizableSpace

instance instT2SpaceCantorTest : T2Space CantorTestSpace :=
  cantorTestHomeomorph.isEmbedding.t2Space

instance instMulActionCantorTest : MulAction CantorGroup CantorTestSpace where
  smul g p := ⟨p.height, fun k ↦ zmod2Sign (g k) * p.coords k⟩
  one_smul p := by
    ext
    · rfl
    · next k =>
      change zmod2Sign 1 * p.coords k = p.coords k
      rw [zmod2Sign_one, one_mul]
  mul_smul g₁ g₂ p := by
    ext
    · rfl
    · next k =>
      change zmod2Sign (g₁ k * g₂ k) * p.coords k =
        zmod2Sign (g₁ k) * (zmod2Sign (g₂ k) * p.coords k)
      rw [zmod2Sign_mul, mul_assoc]

instance instContinuousSMulCantorTest : ContinuousSMul CantorGroup CantorTestSpace where
  continuous_smul := by
    have hcomp : Continuous (fun q : CantorGroup × CantorTestSpace ↦
        (q.2.height, fun k ↦ zmod2Sign (q.1 k) * q.2.coords k)) := by
      have hc1 : Continuous (fun q : CantorGroup × CantorTestSpace ↦ q.2.height) :=
        continuous_fst.comp (cantorTestHomeomorph.continuous.comp continuous_snd)
      refine hc1.prodMk (continuous_pi fun k ↦ ?_)
      have hgk : Continuous (fun q : CantorGroup × CantorTestSpace ↦ zmod2Sign (q.1 k)) :=
        (continuous_of_discreteTopology (f := (zmod2Sign : Multiplicative (ZMod 2) → ℝ))).comp
          ((continuous_apply k).comp continuous_fst)
      have hvk : Continuous (fun q : CantorGroup × CantorTestSpace ↦ q.2.coords k) :=
        (continuous_apply k).comp
          (continuous_snd.comp (cantorTestHomeomorph.continuous.comp continuous_snd))
      exact hgk.mul hvk
    exact cantorTestHomeomorph.symm.continuous.comp hcomp

/-- Closed equivariant embedding of `CantorGroup` into `CantorTestSpace` at height $0$. -/
@[expose]
def cantorTestEmbed : EquivariantMap CantorGroup CantorGroup CantorTestSpace where
  toContinuousMap :=
    ⟨fun x ↦ ⟨0, fun k ↦ zmod2Sign (x k)⟩,
      cantorTestHomeomorph.symm.continuous.comp <| continuous_const.prodMk <|
        continuous_pi fun k ↦
          (continuous_of_discreteTopology (f := (zmod2Sign : Multiplicative (ZMod 2) → ℝ))).comp
            (continuous_apply k)⟩
  map_smul' g x := by
    ext
    · rfl
    · next k =>
      change zmod2Sign (g k * x k) = zmod2Sign (g k) * zmod2Sign (x k)
      exact zmod2Sign_mul _ _

@[simp]
theorem cantorTestEmbed_apply (x : CantorGroup) :
    cantorTestEmbed x = ⟨0, fun k ↦ zmod2Sign (x k)⟩ := rfl

private lemma isClosedEmbedding_cantorTestEmbed : IsClosedEmbedding cantorTestEmbed := by
  refine cantorTestEmbed.continuous.isClosedEmbedding fun x y hxy ↦ funext fun k ↦ ?_
  have hk : zmod2Sign (x k) = zmod2Sign (y k) :=
    congrArg (fun p : CantorTestSpace ↦ p.coords k) hxy
  rcases eq_or_ne (x k) 1 with hxk | hxk <;> rcases eq_or_ne (y k) 1 with hyk | hyk
  · exact hxk.trans hyk.symm
  · rw [hxk, eq_ofAdd_one_of_ne_one hyk, zmod2Sign_one, zmod2Sign_gen] at hk
    norm_num at hk
  · rw [eq_ofAdd_one_of_ne_one hxk, hyk, zmod2Sign_gen, zmod2Sign_one] at hk
    norm_num at hk
  · exact (eq_ofAdd_one_of_ne_one hxk).trans (eq_ofAdd_one_of_ne_one hyk).symm

/-- **Counterexample to Section 4 (lines 369–395) in $M(X_\mu)$**: for any compatible
`CantorGroup`-invariant metric `mFB` on $X = \mathrm{CantorGroup}^+$ (which already has a
`CantorGroup`-fixed point `base`, so Item 1 does not arise), **no** open `CantorGroup`-invariant
neighborhood $U \subseteq M(X)$ containing the embedded copy
$\{\delta_{\mathrm{of}(x)} - \delta_{\mathrm{base}} \mid x \in G\}$ is a `CantorGroup`-ANR space. -/
theorem not_isEquivariantANR_open_subset_arensEells_cantor
    (mFB : MetricSpace (FixedBasepoint CantorGroup))
    (_hIso : @IsIsometricSMul CantorGroup (FixedBasepoint CantorGroup) mFB.toPseudoEMetricSpace _)
    (_hCont : @ContinuousSMul CantorGroup (FixedBasepoint CantorGroup) _ _
      mFB.toUniformSpace.toTopologicalSpace)
    (hof_cont : @Continuous CantorGroup (FixedBasepoint CantorGroup) _
      mFB.toUniformSpace.toTopologicalSpace FixedBasepoint.of)
    (U : SubMulAction CantorGroup (ZeroMassSignedMeasure (FixedBasepoint CantorGroup)))
    (hrange : ∀ x : CantorGroup,
      ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of x) ∈
        (U : Set (ZeroMassSignedMeasure (FixedBasepoint CantorGroup)))) :
    let ng : NormedAddCommGroup (ZeroMassSignedMeasure (FixedBasepoint CantorGroup)) :=
      @ZeroMassSignedMeasure.instNormedAddCommGroup (FixedBasepoint CantorGroup) mFB
    ¬ @IsEquivariantANR CantorGroup U _ _
      (@instTopologicalSpaceSubtype _ _ ng.toUniformSpace.toTopologicalSpace) _ := by
  let _ : MetricSpace (FixedBasepoint CantorGroup) := mFB
  intro ng hANR
  let A : SubMulAction CantorGroup CantorTestSpace :=
    { carrier := Set.range cantorTestEmbed
      smul_mem' := fun g _ hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        exact ⟨g * x, cantorTestEmbed.map_smul g x⟩ }
  have hA_cl : IsClosed (A : Set CantorTestSpace) :=
    isClosedEmbedding_cantorTestEmbed.isClosed_range
  let eh : EquivariantHomeomorph CantorGroup CantorGroup A :=
    { toHomeomorph := isClosedEmbedding_cantorTestEmbed.isEmbedding.toHomeomorph
      map_smul' := fun g x ↦ Subtype.ext (cantorTestEmbed.map_smul g x) }
  let jU : EquivariantMap CantorGroup CantorGroup U :=
    { toContinuousMap :=
        ⟨fun x ↦ ⟨ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of x),
            hrange x⟩,
          ((ZeroMassSignedMeasure.isometry_diracSub FixedBasepoint.base).continuous.comp
            hof_cont).subtype_mk _⟩
      map_smul' := fun g x ↦ Subtype.ext (by
        change ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of (g • x)) =
          g • ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of x)
        rw [ZeroMassSignedMeasure.smul_diracSub, FixedBasepoint.smul_base,
          FixedBasepoint.smul_of]) }
  obtain ⟨W, hW_open, hAW, F, hF⟩ :=
    TopologicalSpace.IsEquivariantANR.exists_extension hANR hA_cl (jU.comp eh.symm.toEquivariantMap)
  let p_seq : ℕ → CantorTestSpace := fun N ↦
    ⟨1 / ((N : ℝ) + 1), fun k ↦ if k < N then 1 else 0⟩
  have hp_tend : Tendsto p_seq atTop (𝓝 (cantorTestEmbed 1)) := by
    have h_pair : Tendsto (fun N ↦ cantorTestHomeomorph (p_seq N)) atTop
        (𝓝 (cantorTestHomeomorph (cantorTestEmbed 1))) := by
      refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr fun k ↦ ?_)
      · change Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0)
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · change Tendsto (fun N : ℕ ↦ if k < N then (1 : ℝ) else 0) atTop (𝓝 (zmod2Sign 1))
        rw [zmod2Sign_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop k] with N hN
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hN h).symm
    have h_back := (cantorTestHomeomorph.symm.continuous.tendsto _).comp h_pair
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h_back
  have hp_fixed : ∀ (N : ℕ), ∀ h ∈ cantorCylinder N, (h : CantorGroup) • p_seq N = p_seq N := by
    intro N h hh
    ext
    · rfl
    · next k =>
      change zmod2Sign (h k) * (if k < N then 1 else 0) = if k < N then 1 else 0
      by_cases hk : k < N
      · rw [hh k hk, zmod2Sign_one, one_mul]
      · simp [hk]
  let a₁ : A := ⟨cantorTestEmbed 1, ⟨1, rfl⟩⟩
  have hFa₁ : (F ⟨a₁.1, hAW a₁.2⟩).1 =
      ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of 1) := by
    rw [hF a₁]
    have hs : eh.symm a₁ = 1 := eh.symm_apply_apply 1
    change (jU (eh.symm a₁)).1 = _
    rw [hs]
    rfl
  have hne0 : (F ⟨a₁.1, hAW a₁.2⟩).1 ≠ 0 := by
    rw [hFa₁]
    intro h0
    have hev := congrArg
      (fun μ : ZeroMassSignedMeasure (FixedBasepoint CantorGroup) ↦
        μ.toFun (FixedBasepoint.of 1)) h0
    rw [ZeroMassSignedMeasure.diracSub_toFun] at hev
    simp at hev
  let w₁ : W := ⟨a₁.1, hAW a₁.2⟩
  have hnorm_pos : 0 < ‖(F w₁).1‖ := norm_pos_iff.mpr hne0
  let V_open : Set CantorTestSpace :=
    Subtype.val '' ((fun w : W ↦ ‖(F w).1‖) ⁻¹' Set.Ioi 0)
  have hV_open : IsOpen V_open :=
    hW_open.isOpenMap_subtype_val _
      (isOpen_Ioi.preimage (continuous_norm.comp (continuous_subtype_val.comp F.continuous)))
  have hw₁_V : cantorTestEmbed 1 ∈ V_open := ⟨w₁, hnorm_pos, rfl⟩
  obtain ⟨N, hN_V⟩ := (hp_tend.eventually (hV_open.mem_nhds hw₁_V)).exists
  obtain ⟨wN, hwN_pos, hwN_eq⟩ := hN_V
  have hwN_fixed : ∀ h ∈ cantorCylinder N, (h : CantorGroup) • (F wN).1 = (F wN).1 := by
    intro h hh
    have hsmul_wN : h • wN = wN := Subtype.ext (by
      change h • wN.1 = wN.1
      rw [hwN_eq]
      exact hp_fixed N h hh)
    have hF_smul := congrArg Subtype.val (F.map_smul h wN)
    change (F (h • wN)).1 = h • (F wN).1 at hF_smul
    rw [hsmul_wN] at hF_smul
    exact hF_smul.symm
  have hFwN_zero : (F wN).1 = 0 := eq_zero_of_cantorCylinder_fixed N (F wN).1 hwN_fixed
  have hpos' : 0 < ‖(F wN).1‖ := hwN_pos
  rw [hFwN_zero, norm_zero] at hpos'
  exact lt_irrefl 0 hpos'

end Item3

/-! ### 4. Item 4: Proof-Step Note on Theorem 5 (Lines 427–433, Enlarging $\mu$) -/

section Item4

/-- The unit circle `Circle` equipped with the conjugation action $\sigma \cdot z = z^{-1}$ of
`Multiplicative (ZMod 2)`. -/
structure ConjCircle where
  /-- Underlying point on `Circle`. -/
  val : Circle

instance instTopologicalSpaceConjCircle : TopologicalSpace ConjCircle :=
  TopologicalSpace.induced ConjCircle.val inferInstance

/-- Homeomorphism identifying `ConjCircle` with `Circle`. -/
@[expose]
def conjCircleHomeomorph : ConjCircle ≃ₜ Circle where
  toFun := ConjCircle.val
  invFun := ConjCircle.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem conjCircleHomeomorph_apply (z : ConjCircle) :
    conjCircleHomeomorph z = z.val := rfl

@[simp]
theorem conjCircleHomeomorph_symm_apply (z : Circle) :
    conjCircleHomeomorph.symm z = ⟨z⟩ := rfl

instance instMetrizableSpaceConjCircle : MetrizableSpace ConjCircle :=
  conjCircleHomeomorph.isEmbedding.metrizableSpace

instance instMulActionZMod2ConjCircle : MulAction (Multiplicative (ZMod 2)) ConjCircle where
  smul g z := if g = 1 then z else ⟨z.val⁻¹⟩
  one_smul _ := rfl
  mul_smul g₁ g₂ z := by
    rcases eq_or_ne g₁ 1 with rfl | hg₁ <;> rcases eq_or_ne g₂ 1 with rfl | hg₂
    · rfl
    · change (if 1 * g₂ = 1 then z else ⟨z.val⁻¹⟩) =
        if (1 : Multiplicative (ZMod 2)) = 1 then (if g₂ = 1 then z else ⟨z.val⁻¹⟩) else _
      rw [one_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · change (if g₁ * 1 = 1 then z else ⟨z.val⁻¹⟩) =
        if g₁ = 1 then (if (1 : Multiplicative (ZMod 2)) = 1 then z else ⟨z.val⁻¹⟩)
        else ⟨(if (1 : Multiplicative (ZMod 2)) = 1 then z else ⟨z.val⁻¹⟩).val⁻¹⟩
      rw [mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · obtain rfl := eq_ofAdd_one_of_ne_one hg₁
      obtain rfl := eq_ofAdd_one_of_ne_one hg₂
      have h12 : zmod2Gen * zmod2Gen = 1 := by decide
      have hne : zmod2Gen ≠ 1 := by decide
      change (if zmod2Gen * zmod2Gen = 1 then z else ⟨z.val⁻¹⟩) =
        if zmod2Gen = 1 then (if zmod2Gen = 1 then z else ⟨z.val⁻¹⟩)
        else ⟨(if zmod2Gen = 1 then z else ⟨z.val⁻¹⟩).val⁻¹⟩
      rw [h12, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      cases z; simp

@[simp]
theorem zmod2_smul_conjCircle (g : Multiplicative (ZMod 2)) (z : ConjCircle) :
    g • z = (if g = 1 then z else ⟨z.val⁻¹⟩) := rfl

instance instContinuousSMulZMod2ConjCircle :
    ContinuousSMul (Multiplicative (ZMod 2)) ConjCircle where
  continuous_smul := continuous_prod_of_discrete_left.mpr fun g ↦ by
    rcases eq_or_ne g 1 with rfl | hg
    · exact continuous_id
    · have hc : Continuous (fun z : ConjCircle ↦ (⟨z.val⁻¹⟩ : ConjCircle)) :=
        conjCircleHomeomorph.symm.continuous.comp
          (continuous_inv.comp conjCircleHomeomorph.continuous)
      exact hc.congr fun z ↦ by
        rw [zmod2_smul_conjCircle, ite_eq_right_iff.mpr fun h ↦ absurd h hg]

/-- Conjugation on `ConjCircle` corresponds to reflection $(x, y) \mapsto (x, -y)$ on
$\mathbb{R}^2 \setminus \{0\}$, exhibiting `ConjCircle` as an equivariant retract of an open
invariant subset of a normed linear $G$-AR space, hence a `Multiplicative (ZMod 2)`-ANR. -/
theorem isEquivariantANR_circleConj :
    IsEquivariantANR (Multiplicative (ZMod 2)) ConjCircle := by
  let G := Multiplicative (ZMod 2)
  let actR2 : MulAction G (ℝ × ℝ) :=
    { smul := fun g p ↦ (p.1, zmod2Sign g * p.2)
      one_smul := fun p ↦ Prod.ext rfl (by
        change zmod2Sign 1 * p.2 = p.2; rw [zmod2Sign_one, one_mul])
      mul_smul := fun g₁ g₂ p ↦ Prod.ext rfl (by
        change zmod2Sign (g₁ * g₂) * p.2 = zmod2Sign g₁ * (zmod2Sign g₂ * p.2)
        rw [zmod2Sign_mul, mul_assoc]) }
  let _ : MulAction G (ℝ × ℝ) := actR2
  have hcontR2 : ContinuousSMul G (ℝ × ℝ) :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦
      continuous_fst.prodMk ((continuous_const (y := zmod2Sign g)).mul continuous_snd)⟩
  have hAE_R2 : IsEquivariantAE G (ℝ × ℝ) := by
    refine ⟨hcontR2, fun Z _ _ _ _ A hA f ↦ ?_⟩
    obtain ⟨F₁, hF₁, -⟩ := dugundji_extension_space hA (ContinuousMap.fst.comp f.toContinuousMap)
    obtain ⟨F₂, hF₂, -⟩ := dugundji_extension_space hA (ContinuousMap.snd.comp f.toContinuousMap)
    let σ : G := zmod2Gen
    have hσ_sq : σ * σ = 1 := by decide
    let E₁ : Z → ℝ := fun z ↦ (F₁ z + F₁ (σ • z)) / 2
    let E₂ : Z → ℝ := fun z ↦ (F₂ z - F₂ (σ • z)) / 2
    have hE_cont : Continuous (fun z : Z ↦ (E₁ z, E₂ z)) :=
      (((F₁.continuous.add (F₁.continuous.comp (continuous_const_smul σ))).div_const 2)).prodMk
        (((F₂.continuous.sub (F₂.continuous.comp (continuous_const_smul σ))).div_const 2))
    have hE_smul : ∀ (g : G) (z : Z), (E₁ (g • z), E₂ (g • z)) = g • (E₁ z, E₂ z) := by
      intro g z
      rcases eq_or_ne g 1 with rfl | hg
      · change (E₁ (1 • z), E₂ (1 • z)) = (E₁ z, zmod2Sign 1 * E₂ z)
        rw [one_smul, zmod2Sign_one, one_mul]
      · obtain rfl : g = σ := eq_ofAdd_one_of_ne_one hg
        change (E₁ (σ • z), E₂ (σ • z)) = (E₁ z, zmod2Sign σ * E₂ z)
        rw [zmod2Sign_gen]
        ext <;> dsimp only [E₁, E₂] <;> rw [← mul_smul, hσ_sq, one_smul] <;> ring
    refine ⟨⟨⟨fun z ↦ (E₁ z, E₂ z), hE_cont⟩, hE_smul⟩, fun a ↦ ?_⟩
    have hf1_a : F₁ a.1 = (f a).1 := congrArg (fun φ : C(A, ℝ) ↦ φ a) hF₁
    have hf1_sa : F₁ (σ • a.1) = (f (σ • a)).1 := congrArg (fun φ : C(A, ℝ) ↦ φ (σ • a)) hF₁
    have hf2_a : F₂ a.1 = (f a).2 := congrArg (fun φ : C(A, ℝ) ↦ φ a) hF₂
    have hf2_sa : F₂ (σ • a.1) = (f (σ • a)).2 := congrArg (fun φ : C(A, ℝ) ↦ φ (σ • a)) hF₂
    have hfs1 : (f (σ • a)).1 = (f a).1 := by
      rw [f.map_smul]; rfl
    have hfs2 : (f (σ • a)).2 = -(f a).2 := by
      have h := congrArg Prod.snd (f.map_smul σ a)
      change (f (σ • a)).2 = zmod2Sign σ * (f a).2 at h
      rw [h, zmod2Sign_gen, neg_one_mul]
    ext
    · change (F₁ a.1 + F₁ (σ • a.1)) / 2 = (f a).1
      rw [hf1_a, hf1_sa, hfs1]; ring
    · change (F₂ a.1 - F₂ (σ • a.1)) / 2 = (f a).2
      rw [hf2_a, hf2_sa, hfs2]; ring
  have hAR_R2 : IsEquivariantAR G (ℝ × ℝ) :=
    isEquivariantAR_of_metrizableSpace_of_ae hAE_R2
  let Punc : SubMulAction G (ℝ × ℝ) :=
    { carrier := {(0 : ℝ × ℝ)}ᶜ
      smul_mem' := fun g p hp h0 ↦ by
        apply hp
        have hinv : g⁻¹ • (g • p) = (0 : ℝ × ℝ) := by
          rw [h0]
          change ((0 : ℝ), zmod2Sign g⁻¹ * (0 : ℝ)) = (0, 0)
          simp
        simpa using hinv }
  have hANR_Punc : IsEquivariantANR G Punc :=
    IsOpen.isEquivariantANR_subMulAction isClosed_singleton.isOpen_compl
      (IsEquivariantAR.isEquivariantANR hAR_R2)
  let i_fun : ConjCircle → Punc := fun z ↦
    ⟨(z.val.1.re, z.val.1.im), by
      intro h0
      have hre : z.val.1.re = 0 := congrArg Prod.fst h0
      have him : z.val.1.im = 0 := congrArg Prod.snd h0
      have hz0 : z.val.1 = 0 := Complex.ext hre him
      have hn : ‖z.val.1‖ = 1 := Circle.norm_coe z.val
      rw [hz0, norm_zero] at hn
      norm_num at hn⟩
  have hi_cont : Continuous i_fun :=
    ((Complex.continuous_re.comp
        (continuous_subtype_val.comp conjCircleHomeomorph.continuous)).prodMk
      (Complex.continuous_im.comp
        (continuous_subtype_val.comp conjCircleHomeomorph.continuous))).subtype_mk _
  have hi_smul : ∀ (g : G) (z : ConjCircle), i_fun (g • z) = g • i_fun z := by
    intro g z
    rcases eq_or_ne g 1 with rfl | hg
    · rw [one_smul, one_smul]
    · obtain rfl : g = zmod2Gen := eq_ofAdd_one_of_ne_one hg
      have hne : zmod2Gen ≠ 1 := by decide
      apply Subtype.ext
      have hgz : zmod2Gen • z = ⟨z.val⁻¹⟩ := by
        rw [zmod2_smul_conjCircle, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [hgz]
      change ((z.val⁻¹ : Circle).1.re, (z.val⁻¹ : Circle).1.im) =
        (z.val.1.re, zmod2Sign zmod2Gen * z.val.1.im)
      rw [Circle.coe_inv_eq_conj, zmod2Sign_gen]
      ext <;> simp
  let r_cpx : Punc → ℂ := fun p ↦ ⟨p.1.1, p.1.2⟩ / ↑‖(⟨p.1.1, p.1.2⟩ : ℂ)‖
  have hcpx_ne : ∀ p : Punc, (⟨p.1.1, p.1.2⟩ : ℂ) ≠ 0 := fun p hc ↦
    p.2 (Prod.ext (congrArg Complex.re hc) (congrArg Complex.im hc))
  have hr_norm : ∀ p : Punc, ‖r_cpx p‖ = 1 := fun p ↦ by
    dsimp only [r_cpx]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hcpx_ne p))]
  let r_fun : Punc → ConjCircle := fun p ↦ ⟨⟨r_cpx p, mem_sphere_zero_iff_norm.mpr (hr_norm p)⟩⟩
  have hcpx_cont : Continuous (fun p : Punc ↦ (⟨p.1.1, p.1.2⟩ : ℂ)) := by
    have h_eq : (fun p : Punc ↦ (⟨p.1.1, p.1.2⟩ : ℂ)) =
        fun p ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I := by
      ext p; apply Complex.ext <;> simp
    rw [h_eq]
    exact (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val)).mul
        continuous_const)
  have hr_cont : Continuous r_fun := by
    refine conjCircleHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hcpx_cont.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp hcpx_cont))
      fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hcpx_ne p))
  have hr_smul : ∀ (g : G) (p : Punc), r_fun (g • p) = g • r_fun p := by
    intro g p
    rcases eq_or_ne g 1 with rfl | hg
    · rw [one_smul, one_smul]
    · obtain rfl : g = zmod2Gen := eq_ofAdd_one_of_ne_one hg
      have hne : zmod2Gen ≠ 1 := by decide
      have hr_rhs : zmod2Gen • r_fun p = ⟨(r_fun p).val⁻¹⟩ := by
        rw [zmod2_smul_conjCircle, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [hr_rhs]
      apply congrArg ConjCircle.mk
      apply Subtype.ext
      rw [Circle.coe_inv_eq_conj]
      change (⟨p.1.1, zmod2Sign zmod2Gen * p.1.2⟩ : ℂ) /
        ↑‖(⟨p.1.1, zmod2Sign zmod2Gen * p.1.2⟩ : ℂ)‖ = starRingEnd ℂ (r_cpx p)
      rw [zmod2Sign_gen, neg_one_mul]
      have hconj : (⟨p.1.1, -p.1.2⟩ : ℂ) = starRingEnd ℂ (⟨p.1.1, p.1.2⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [hconj, Complex.norm_conj]
      dsimp only [r_cpx]
      rw [map_div₀, Complex.conj_ofReal]
  have hret : IsEquivariantRetract G ConjCircle Punc := by
    refine ⟨⟨⟨i_fun, hi_cont⟩, hi_smul⟩, ⟨⟨r_fun, hr_cont⟩, hr_smul⟩, EquivariantMap.ext fun z ↦ ?_⟩
    change r_fun (i_fun z) = z
    cases z with | mk zv =>
    apply congrArg ConjCircle.mk
    apply Subtype.ext
    change (⟨zv.1.re, zv.1.im⟩ : ℂ) / ↑‖(⟨zv.1.re, zv.1.im⟩ : ℂ)‖ = zv.1
    have hzv : (⟨zv.1.re, zv.1.im⟩ : ℂ) = zv.1 := Complex.eta zv.1
    rw [hzv, Circle.norm_coe zv, Complex.ofReal_one, div_one]
  exact TopologicalSpace.IsEquivariantANR.of_equivariantRetract hANR_Punc hret

theorem conjCircle_one_fixed (g : Multiplicative (ZMod 2)) :
    g • (⟨1⟩ : ConjCircle) = ⟨1⟩ := by
  rw [zmod2_smul_conjCircle]
  split_ifs <;> simp

theorem conjCircle_neg_one_fixed (g : Multiplicative (ZMod 2)) :
    g • (⟨-1⟩ : ConjCircle) = ⟨-1⟩ := by
  rw [zmod2_smul_conjCircle]
  split_ifs <;> simp

/-- Constant maps $+1, -1 : G \to \mathrm{ConjCircle}$ on $G = \mathbb{Z}/2\mathbb{Z}$ (with free
left translation) are $G$-equivariantly homotopic via $F(t, 1) = e^{i \pi t}$,
$F(t, \sigma) = e^{-i \pi t}$. -/
theorem equivariantHomotopic_const_pm_one_zmod2_circleConj :
    let G := Multiplicative (ZMod 2)
    EquivariantHomotopic
      (EquivariantMap.constOfFixed G G (⟨1⟩ : ConjCircle) conjCircle_one_fixed)
      (EquivariantMap.constOfFixed G G (⟨-1⟩ : ConjCircle) conjCircle_neg_one_fixed) := by
  intro G
  let H_fun : unitInterval × G → ConjCircle := fun p ↦
    ⟨Circle.exp (zmod2Sign p.2 * (Real.pi * p.1.1))⟩
  have hH_cont : Continuous H_fun :=
    conjCircleHomeomorph.symm.continuous.comp <| Circle.exp.continuous.comp <|
      ((continuous_of_discreteTopology (f := fun g : G ↦ (zmod2Sign g : ℝ))).comp
        continuous_snd).mul
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  refine ⟨{
    toFun := H_fun
    continuous_toFun := hH_cont
    map_zero_left := fun g ↦ by
      change (⟨Circle.exp (zmod2Sign g * (Real.pi * 0))⟩ : ConjCircle) = ⟨1⟩
      simp
    map_one_left := fun g ↦ by
      change (⟨Circle.exp (zmod2Sign g * (Real.pi * 1))⟩ : ConjCircle) = ⟨-1⟩
      rcases eq_or_ne g 1 with rfl | hg
      · rw [zmod2Sign_one, one_mul, mul_one]
        congr 1; apply Subtype.ext
        simp [Circle.coe_exp]
      · obtain rfl := eq_ofAdd_one_of_ne_one hg
        rw [zmod2Sign_gen]
        congr 1; apply Subtype.ext
        have hexp : (-1 : ℝ) * (Real.pi * 1) = -Real.pi := by ring
        rw [hexp, Circle.coe_exp]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    prop' := fun t h g ↦ by
      rcases eq_or_ne h 1 with rfl | hh
      · simp
      · obtain rfl : h = zmod2Gen := eq_ofAdd_one_of_ne_one hh
        have hne : zmod2Gen ≠ 1 := by decide
        rw [zmod2_smul_conjCircle, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
        change (⟨Circle.exp (zmod2Sign (zmod2Gen * g) * (Real.pi * t.1))⟩ : ConjCircle) =
          ⟨(Circle.exp (zmod2Sign g * (Real.pi * t.1)))⁻¹⟩
        rw [zmod2Sign_mul, zmod2Sign_gen]
        congr 1
        have hneg : (-1 * zmod2Sign g) * (Real.pi * t.1) = -(zmod2Sign g * (Real.pi * t.1)) := by
          ring
        rw [hneg, Circle.exp_neg]
  }⟩

/-- **Proof-step counterexample for lines 427–433 of Theorem 5**: for
$G = \mathbb{Z}/2\mathbb{Z}$ acting freely on $X = G$ at $\lambda = (0, \top) \in \Lambda(G, G)$
and the $G$-ANR $Q = \mathrm{ConjCircle}$, the constant maps $h_0 \equiv +1$ and $h_1 \equiv -1$
from $X_\lambda$ to $Q$ satisfy $h_0 \circ p_\lambda \simeq_G h_1 \circ p_\lambda$, yet **no**
open $G$-invariant neighborhood $V$ at the **same** pseudometric $\mu = 0$ can satisfy
$h_0|_V \simeq_G h_1|_V$ (because $j_0([1]_0) \in V^G$, while $Q^G = \{\pm 1\}$ is discrete). -/
theorem not_equalized_same_zero_pseudometric_circleConj :
    let G := Multiplicative (ZMod 2)
    let _ : ∀ μ : ContinuousInvariantPseudometric G G,
        MetricSpace (FixedBasepoint μ.MetricQuotient) :=
      ContinuousInvariantPseudometric.fixedBasepointMetric
    let k₀ : SmirnovIndex G G := SmirnovIndex.base
    let h₀ : EquivariantMap G k₀.U ConjCircle :=
      EquivariantMap.constOfFixed G k₀.U (⟨1⟩ : ConjCircle) conjCircle_one_fixed
    let h₁ : EquivariantMap G k₀.U ConjCircle :=
      EquivariantMap.constOfFixed G k₀.U (⟨-1⟩ : ConjCircle) conjCircle_neg_one_fixed
    EquivariantHomotopic (h₀.comp (smirnovProjMap k₀)) (h₁.comp (smirnovProjMap k₀)) ∧
      ∀ (V : SubMulAction G k₀.μ.Envelope) (hV : IsOpen (V : Set k₀.μ.Envelope))
        (hrV : Set.range k₀.μ.embedEquivariantMap ⊆ (V : Set k₀.μ.Envelope)),
        let k' : SmirnovIndex G G := ⟨k₀.μ, V, hV, hrV⟩
        let hle : k₀ ≤ k' := ⟨le_rfl, fun _ ↦ Set.mem_univ _⟩
        ¬ EquivariantHomotopic (h₀.comp (smirnovStageMap hle))
            (h₁.comp (smirnovStageMap hle)) := by
  intro G _ k₀ h₀ h₁
  refine ⟨?_, ?_⟩
  · have hc0 : h₀.comp (smirnovProjMap k₀) =
        EquivariantMap.constOfFixed G G (⟨1⟩ : ConjCircle) conjCircle_one_fixed :=
      EquivariantMap.ext fun _ ↦ rfl
    have hc1 : h₁.comp (smirnovProjMap k₀) =
        EquivariantMap.constOfFixed G G (⟨-1⟩ : ConjCircle) conjCircle_neg_one_fixed :=
      EquivariantMap.ext fun _ ↦ rfl
    rw [hc0, hc1]
    exact equivariantHomotopic_const_pm_one_zmod2_circleConj
  · intro V hV hrV k' hle hHom
    obtain ⟨H⟩ := hHom
    have hquot_fix : zmod2Gen • k₀.μ.quotMk (1 : G) = k₀.μ.quotMk (1 : G) := by
      rw [ContinuousInvariantPseudometric.MetricQuotient.smul_quotMk,
        ContinuousInvariantPseudometric.quotMk_eq_quotMk]
      exact ContinuousInvariantPseudometric.bot_apply _ _
    let v₀ : V := ⟨k₀.μ.embedEquivariantMap (k₀.μ.quotMk 1), hrV ⟨k₀.μ.quotMk 1, rfl⟩⟩
    have hv₀_fix : zmod2Gen • v₀ = v₀ := Subtype.ext (by
      change zmod2Gen • k₀.μ.embedEquivariantMap (k₀.μ.quotMk 1) =
        k₀.μ.embedEquivariantMap (k₀.μ.quotMk 1)
      rw [← k₀.μ.embedEquivariantMap.map_smul, hquot_fix])
    have him_zero : ∀ t : unitInterval, (H (t, v₀)).val.1.im = 0 := fun t ↦ by
      have hfix := H.map_smul t zmod2Gen v₀
      rw [hv₀_fix] at hfix
      have hne : zmod2Gen ≠ 1 := by decide
      rw [zmod2_smul_conjCircle, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne] at hfix
      have hval : (H (t, v₀)).val = (H (t, v₀)).val⁻¹ := congrArg ConjCircle.val hfix
      have hcpx := congrArg (fun z : Circle ↦ z.1.im) hval
      rw [Circle.coe_inv_eq_conj, Complex.conj_im] at hcpx
      linarith
    let pathR : ℝ → ℝ := fun t ↦ (H (Set.projIcc 0 1 zero_le_one t, v₀)).val.1.re
    have hpathR_cont : Continuous pathR :=
      Complex.continuous_re.comp <| continuous_subtype_val.comp <|
        conjCircleHomeomorph.continuous.comp <| H.continuous.comp <|
          continuous_projIcc.prodMk continuous_const
    have h0 : pathR 0 = 1 := by
      have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 :=
        Set.projIcc_of_le_left zero_le_one le_rfl
      change (H (Set.projIcc 0 1 zero_le_one 0, v₀)).val.1.re = 1
      rw [hp0, H.apply_zero v₀]
      exact Complex.one_re
    have h1 : pathR 1 = -1 := by
      have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
        Set.projIcc_of_right_le zero_le_one le_rfl
      change (H (Set.projIcc 0 1 zero_le_one 1, v₀)).val.1.re = -1
      rw [hp1, H.apply_one v₀]
      have hev : (h₁.comp (smirnovStageMap hle)) v₀ = ⟨-1⟩ := rfl
      rw [hev]
      simp
    have hmem0 : (0 : ℝ) ∈ Set.Icc (pathR 1) (pathR 0) := by
      rw [h1, h0]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨t, -, ht0⟩ := intermediate_value_Icc' zero_le_one hpathR_cont.continuousOn hmem0
    let u := Set.projIcc (0 : ℝ) 1 zero_le_one t
    have hre0 : (H (u, v₀)).val.1.re = 0 := ht0
    have him0 : (H (u, v₀)).val.1.im = 0 := him_zero u
    have hcpx0 : (H (u, v₀)).val.1 = 0 := Complex.ext hre0 him0
    have hn1 : ‖(H (u, v₀)).val.1‖ = 1 := Circle.norm_coe (H (u, v₀)).val
    rw [hcpx0, norm_zero] at hn1
    norm_num at hn1

end Item4

end Papers.arxiv_2307_06012.SmirnovErrata
