module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions at Infinity for Sets, Set-Valued Mappings, and Extended-Real Functions

Core definitions and basic structural properties from Sections 2–5 of Kim, Pham, Tung, and
Tuyen (`arXiv:2311.18370`):
- Local closedness at a point and at `(∞, yBar)` (`IsLocallyClosedAt`, `IsLocallyClosedAtInf`).
- Fréchet and limiting normal cones on product spaces (`prodFrechetNormalCone`,
  `prodLimitingNormalCone`), normal cones at infinity (`normalConeAtInf`, `normalConeSetAtInf`),
  and closed-cone properties.
- Jelonek sets (`jelonekSet`, `jelonekSumSet`, `jelonekCompSet`, `funJelonekSet`) and
  coderivatives at infinity (`coderivativeAtInf`), positive homogeneity, and closedness.
- Epigraphical and indicator set-valued mappings (`epiMap`, `indicatorMap`) and limiting /
  singular subdifferentials at infinity (`limitingSubdiffAtInf`, `singularSubdiffAtInf`).
- Well-posedness predicates at infinity (`IsLinearlyOpenAtInf`, `IsMetricallyRegularAtInf`,
  `IsLipschitzLikeAtInf`, `IsInverseLipschitzLikeAtInf`), distance functionals (`setDistFun`,
  `setDistEReal`), positive polar cones (`posPolarCone`), and weak efficient values
  (`IsWeakEfficientValue`).

## Main declarations

- `Papers.arxiv_2311_18370.Eucl`, `Papers.arxiv_2311_18370.IsLocallyClosedAt`,
  `Papers.arxiv_2311_18370.IsLocallyClosedAtInf`.
- `Papers.arxiv_2311_18370.prodFrechetNormalCone`,
  `Papers.arxiv_2311_18370.prodLimitingNormalCone`,
  `Papers.arxiv_2311_18370.normalConeAtInf`,
  `Papers.arxiv_2311_18370.normalConeSetAtInf`.
- `Papers.arxiv_2311_18370.jelonekSet`, `Papers.arxiv_2311_18370.coderivativeAtInf`,
  `Papers.arxiv_2311_18370.limitingSubdiffAtInf`,
  `Papers.arxiv_2311_18370.singularSubdiffAtInf`.
- `Papers.arxiv_2311_18370.setDistFun`, `Papers.arxiv_2311_18370.setDistEReal`,
  `Papers.arxiv_2311_18370.IsLinearlyOpenAtInf`,
  `Papers.arxiv_2311_18370.IsMetricallyRegularAtInf`,
  `Papers.arxiv_2311_18370.IsLipschitzLikeAtInf`,
  `Papers.arxiv_2311_18370.IsInverseLipschitzLikeAtInf`,
  `Papers.arxiv_2311_18370.IsWeakEfficientValue`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 2 (`\label{Section2}`, lines 153–263): `Eucl`, `IsLocallyClosedAt`.
- Section 3.1 (`lines 318–335`): `IsLocallyClosedAtInf`, `normalConeAtInf`,
  `isClosed_normalConeAtInf`, `smul_mem_normalConeAtInf`.
- Section 3.2 (`lines 424–437`, `494–501`, `526–534`, `602–608`): `jelonekSet`,
  `coderivativeAtInf`, `isClosed_coderivativeAtInf`, `smul_mem_coderivativeAtInf`,
  `indicatorMap`, `setValuedAdd`, `setValuedComp`, `jelonekSumSet`, `jelonekCompSet`.
- Section 3.3 (`lines 685–695`, `742–749`): `funJelonekSet`, `limitingSubdiffAtInf`,
  `singularSubdiffAtInf`, `epiMap`.
- Section 4 (`lines 795–810`, `915–928`): `setDistFun`, `setDistEReal`, `IsLinearlyOpenAtInf`,
  `IsMetricallyRegularAtInf`, `IsInverseLipschitzLikeAtInf`, `IsLipschitzLikeAtInf`.
- Section 5 (`lines 1150–1188`): `IsPointedClosedConvexCone`, `posPolarCone`,
  `IsWeakEfficientValue`, `normalConeSetAtInf`.

## Formalization Notes

In `main.tex:319–321`, the definition of local closedness at `(∞, yBar)` omits `Ω ∩` inside the
closed set condition (`{(x, y) | R ≤ ‖x‖ ∧ y ∈ V}`); `IsLocallyClosedAtInf` repairs this to
`IsClosed (Ω ∩ ({x | R ≤ ‖x‖} ×ˢ V))` (see `README.md#formalization-notes` Item 1). For other source
discrepancies
and compiling counterexamples, see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-- Canonical `n`-dimensional Euclidean space `ℝⁿ` with standard inner product and norm. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

section BasicSets

/-- A set `Ω : Set H` is locally closed at `x : H` if `Ω ∩ V` is closed for some
neighborhood `V ∈ 𝓝 x`. -/
def IsLocallyClosedAt {H : Type*} [TopologicalSpace H] (Ω : Set H) (x : H) : Prop :=
  ∃ V ∈ 𝓝 x, IsClosed (Ω ∩ V)

theorem isLocallyClosedAt_def {H : Type*} [TopologicalSpace H] (Ω : Set H) (x : H) :
    IsLocallyClosedAt Ω x = ∃ V ∈ 𝓝 x, IsClosed (Ω ∩ V) := by rfl

@[simp]
theorem isLocallyClosedAt_iff {H : Type*} [TopologicalSpace H] {Ω : Set H} {x : H} :
    IsLocallyClosedAt Ω x ↔ ∃ V ∈ 𝓝 x, IsClosed (Ω ∩ V) := Iff.rfl

/-- Every closed set is locally closed at every point. -/
theorem IsClosed.isLocallyClosedAt {H : Type*} [TopologicalSpace H] {Ω : Set H}
    (hΩ : IsClosed Ω) (x : H) : IsLocallyClosedAt Ω x :=
  ⟨univ, univ_mem, by simpa using hΩ⟩

/-- A set `Ω : Set H` is locally closed if it is locally closed at every point `x ∈ Ω`. -/
def IsLocallyClosed {H : Type*} [TopologicalSpace H] (Ω : Set H) : Prop :=
  ∀ x ∈ Ω, IsLocallyClosedAt Ω x

theorem isLocallyClosed_def {H : Type*} [TopologicalSpace H] (Ω : Set H) :
    IsLocallyClosed Ω = ∀ x ∈ Ω, IsLocallyClosedAt Ω x := by rfl

@[simp]
theorem isLocallyClosed_iff {H : Type*} [TopologicalSpace H] {Ω : Set H} :
    IsLocallyClosed Ω ↔ ∀ x ∈ Ω, IsLocallyClosedAt Ω x := Iff.rfl

/-- Indicator function `δ_Ω : H → EReal` taking value `0` on `Ω` and `⊤` off `Ω`. -/
noncomputable def indicatorEReal {H : Type*} (Ω : Set H) : H → EReal :=
  VariationalAnalysis.charIndicator Ω

theorem indicatorEReal_def {H : Type*} (Ω : Set H) :
    indicatorEReal Ω = VariationalAnalysis.charIndicator Ω := by rfl

@[simp]
theorem indicatorEReal_of_mem {H : Type*} {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    indicatorEReal Ω x = 0 :=
  VariationalAnalysis.charIndicator_of_mem hx

@[simp]
theorem indicatorEReal_of_notMem {H : Type*} {Ω : Set H} {x : H} (hx : x ∉ Ω) :
    indicatorEReal Ω x = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hx

end BasicSets

section ProductInner

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The continuous linear functional on `H₁ × H₂` induced by `(u, v) : H₁ × H₂` via
`(x, y) ↦ ⟪u, x⟫_ℝ + ⟪v, y⟫_ℝ`. -/
noncomputable def prodInnerCLM (u : H₁) (v : H₂) : (H₁ × H₂) →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H₁ H₂) +
    (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ H₁ H₂)

theorem prodInnerCLM_def (u : H₁) (v : H₂) :
    prodInnerCLM u v =
      (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H₁ H₂) +
        (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ H₁ H₂) := by rfl

@[simp]
theorem prodInnerCLM_apply (u : H₁) (v : H₂) (p : H₁ × H₂) :
    prodInnerCLM u v p = ⟪u, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ := by rfl

/-- Primal Fréchet (regular) normal cone `N̂_Ω(x, y)` to `Ω ⊆ H₁ × H₂` at `(x, y)`. -/
def prodFrechetNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) : Set (H₁ × H₂) :=
  {q | prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.frechetNormalCone Ω p}

theorem prodFrechetNormalCone_def (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    prodFrechetNormalCone Ω p =
      {q | prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.frechetNormalCone Ω p} := by rfl

@[simp]
theorem mem_prodFrechetNormalCone_iff {Ω : Set (H₁ × H₂)} {p q : H₁ × H₂} :
    q ∈ prodFrechetNormalCone Ω p ↔
      prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.frechetNormalCone Ω p := Iff.rfl

/-- Primal limiting (Mordukhovich) normal cone `N_Ω(x, y)` to `Ω ⊆ H₁ × H₂` at `(x, y)`. -/
def prodLimitingNormalCone (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) : Set (H₁ × H₂) :=
  {q | prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.limitingNormalCone Ω p}

theorem prodLimitingNormalCone_def (Ω : Set (H₁ × H₂)) (p : H₁ × H₂) :
    prodLimitingNormalCone Ω p =
      {q | prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.limitingNormalCone Ω p} := by rfl

@[simp]
theorem mem_prodLimitingNormalCone_iff {Ω : Set (H₁ × H₂)} {p q : H₁ × H₂} :
    q ∈ prodLimitingNormalCone Ω p ↔
      prodInnerCLM q.1 q.2 ∈ VariationalAnalysis.limitingNormalCone Ω p := Iff.rfl

end ProductInner

section LocalClosednessAtInf

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [TopologicalSpace H₂]

/-- `Ω ⊆ H₁ × H₂` is locally closed at `(∞, yBar)` if there exist `R > 0` and a neighborhood
`V ∈ 𝓝 yBar` such that `Ω ∩ ({x | R ≤ ‖x‖} ×ˢ V)` is closed. -/
def IsLocallyClosedAtInf (Ω : Set (H₁ × H₂)) (yBar : H₂) : Prop :=
  ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ V ∈ 𝓝 yBar ∧ IsClosed (Ω ∩ ({x | R ≤ ‖x‖} ×ˢ V))

theorem isLocallyClosedAtInf_def (Ω : Set (H₁ × H₂)) (yBar : H₂) :
    IsLocallyClosedAtInf Ω yBar =
      ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ V ∈ 𝓝 yBar ∧ IsClosed (Ω ∩ ({x | R ≤ ‖x‖} ×ˢ V)) := by rfl

@[simp]
theorem isLocallyClosedAtInf_iff {Ω : Set (H₁ × H₂)} {yBar : H₂} :
    IsLocallyClosedAtInf Ω yBar ↔
      ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ V ∈ 𝓝 yBar ∧ IsClosed (Ω ∩ ({x | R ≤ ‖x‖} ×ˢ V)) := Iff.rfl

/-- Every closed subset of `H₁ × H₂` is locally closed at `(∞, yBar)` for every `yBar`. -/
theorem IsClosed.isLocallyClosedAtInf {Ω : Set (H₁ × H₂)} (hΩ : IsClosed Ω) (yBar : H₂) :
    IsLocallyClosedAtInf Ω yBar := by
  refine ⟨1, univ, zero_lt_one, univ_mem, hΩ.inter (IsClosed.prod ?_ isClosed_univ)⟩
  exact isClosed_le continuous_const continuous_norm

end LocalClosednessAtInf

section NormalConeAtInf

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Normal cone `N_Ω(∞, yBar)` to `Ω ⊆ H₁ × H₂` at `(∞, yBar)` (Definition 3.1). -/
def normalConeAtInf (Ω : Set (H₁ × H₂)) (yBar : H₂) : Set (H₁ × H₂) :=
  {q | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (vk : ℕ → H₂),
    (∀ k, (uk k, vk k) ∈ prodFrechetNormalCone Ω (xk k, yk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
      Tendsto uk atTop (𝓝 q.1) ∧ Tendsto vk atTop (𝓝 q.2)}

theorem normalConeAtInf_def (Ω : Set (H₁ × H₂)) (yBar : H₂) :
    normalConeAtInf Ω yBar =
      {q | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (vk : ℕ → H₂),
        (∀ k, (uk k, vk k) ∈ prodFrechetNormalCone Ω (xk k, yk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto uk atTop (𝓝 q.1) ∧ Tendsto vk atTop (𝓝 q.2)} := by rfl

@[simp]
theorem mem_normalConeAtInf_iff {Ω : Set (H₁ × H₂)} {yBar : H₂} {u : H₁} {v : H₂} :
    (u, v) ∈ normalConeAtInf Ω yBar ↔
      ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (vk : ℕ → H₂),
        (∀ k, (uk k, vk k) ∈ prodFrechetNormalCone Ω (xk k, yk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto uk atTop (𝓝 u) ∧ Tendsto vk atTop (𝓝 v) := Iff.rfl

/-- `normalConeAtInf Ω yBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_normalConeAtInf {Ω : Set (H₁ × H₂)} {yBar : H₂} {t : ℝ} {q : H₁ × H₂}
    (ht : 0 ≤ t) (hq : q ∈ normalConeAtInf Ω yBar) :
    t • q ∈ normalConeAtInf Ω yBar := by
  rcases hq with ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
  refine ⟨xk, yk, fun k ↦ t • uk k, fun k ↦ t • vk k, fun k ↦ ?_, hx, hy,
    hu.const_smul t, hv.const_smul t⟩
  rw [mem_prodFrechetNormalCone_iff]
  have hclm : prodInnerCLM (t • uk k) (t • vk k) = t • prodInnerCLM (uk k) (vk k) :=
    ContinuousLinearMap.ext fun p ↦ by simp [inner_smul_left, mul_add]
  rw [hclm]
  exact VariationalAnalysis.smul_mem_frechetNormalCone ht (hmem k)

private lemma tendsto_of_dist_lt_inv_nat {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < 1 / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl)) ?_)
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h1.add (tendsto_iff_dist_tendsto_zero.1 hbc)

/-- `normalConeAtInf Ω yBar` is closed in `H₁ × H₂`. -/
theorem isClosed_normalConeAtInf (Ω : Set (H₁ × H₂)) (yBar : H₂) :
    IsClosed (normalConeAtInf Ω yBar) := by
  refine isSeqClosed_iff_isClosed.1 fun qn q hmem hlim ↦ ?_
  have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
  choose xk yk uk vk hmem' hx hy hu hv using fun k : ℕ ↦ show ∃ x y u v,
      (u, v) ∈ prodFrechetNormalCone Ω (x, y) ∧ (k : ℝ) ≤ ‖x‖ ∧
        dist y yBar < 1 / ((k : ℝ) + 1) ∧ dist u (qn k).1 < 1 / ((k : ℝ) + 1) ∧
        dist v (qn k).2 < 1 / ((k : ℝ) + 1) by
    rcases hmem k with ⟨x', y', u', v', h1, hx', hy', hu', hv'⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hx'.eventually (eventually_ge_atTop (k : ℝ))).and
        ((hy'.eventually (Metric.ball_mem_nhds yBar (hinv k))).and
          ((hu'.eventually (Metric.ball_mem_nhds (qn k).1 (hinv k))).and
            (hv'.eventually (Metric.ball_mem_nhds (qn k).2 (hinv k))))))
    have hNN := hN N le_rfl
    exact ⟨x' N, y' N, u' N, v' N, h1 N, hNN.1, hNN.2.1, hNN.2.2.1, hNN.2.2.2⟩
  exact ⟨xk, yk, uk, vk, hmem',
    tendsto_atTop_mono hx tendsto_natCast_atTop_atTop,
    tendsto_of_dist_lt_inv_nat hy tendsto_const_nhds,
    tendsto_of_dist_lt_inv_nat hu ((continuous_fst.tendsto q).comp hlim),
    tendsto_of_dist_lt_inv_nat hv ((continuous_snd.tendsto q).comp hlim)⟩

/-- Normal cone at infinity `N_Ω(∞)` to a subset `Ω ⊆ H₁` (`main.tex` line 1183). -/
def normalConeSetAtInf (Ω : Set H₁) : Set H₁ :=
  {u | ∃ (xk uk : ℕ → H₁),
    (∀ k, uk k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (xk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto uk atTop (𝓝 u)}

theorem normalConeSetAtInf_def (Ω : Set H₁) :
    normalConeSetAtInf Ω =
      {u | ∃ (xk uk : ℕ → H₁),
        (∀ k, uk k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (xk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto uk atTop (𝓝 u)} := by rfl

@[simp]
theorem mem_normalConeSetAtInf_iff {Ω : Set H₁} {u : H₁} :
    u ∈ normalConeSetAtInf Ω ↔
      ∃ (xk uk : ℕ → H₁),
        (∀ k, uk k ∈ VariationalAnalysis.innerFrechetNormalCone Ω (xk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto uk atTop (𝓝 u) := Iff.rfl

/-- `normalConeSetAtInf Ω` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_normalConeSetAtInf {Ω : Set H₁} {t : ℝ} {u : H₁}
    (ht : 0 ≤ t) (hu : u ∈ normalConeSetAtInf Ω) :
    t • u ∈ normalConeSetAtInf Ω := by
  rcases hu with ⟨xk, uk, hmem, hx, hlim⟩
  exact ⟨xk, fun k ↦ t • uk k,
    fun k ↦ VariationalAnalysis.smul_mem_innerFrechetNormalCone ht (hmem k),
    hx, hlim.const_smul t⟩

/-- `normalConeSetAtInf univ = {0}` when `Nontrivial H₁`. -/
theorem normalConeSetAtInf_univ [Nontrivial H₁] :
    normalConeSetAtInf (univ : Set H₁) = {0} := by
  ext u
  simp only [mem_normalConeSetAtInf_iff, mem_singleton_iff]
  constructor
  · rintro ⟨xk, uk, hmem, _, hlim⟩
    have hzero : uk = fun _ ↦ 0 := funext fun k ↦ by
      have hk := hmem k
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.frechetNormalCone_univ, mem_singleton_iff] at hk
      exact ext_inner_right ℝ fun v ↦ by
        have := DFunLike.congr_fun hk v; simpa using this
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rintro rfl
    obtain ⟨e, he⟩ := exists_ne (0 : H₁)
    refine ⟨fun k : ℕ ↦ ((k : ℝ) / ‖e‖) • e, fun _ ↦ 0, fun k ↦ ?_, ?_, tendsto_const_nhds⟩
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff, map_zero]
      exact VariationalAnalysis.zero_mem_frechetNormalCone_iff.2 (mem_univ _)
    · have hnorm : ∀ k : ℕ, ‖((k : ℝ) / ‖e‖) • e‖ = (k : ℝ) := fun k ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 he)]
      simpa only [hnorm] using tendsto_natCast_atTop_atTop

end NormalConeAtInf

section JelonekAndSetOps

/-- The Jelonek set `J(F)` of `F : H₁ → Set H₂` (`main.tex` line 424). -/
def jelonekSet {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [TopologicalSpace H₂]
    (F : H₁ → Set H₂) : Set H₂ :=
  {y | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂),
    (∀ k, yk k ∈ F (xk k)) ∧ Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 y)}

theorem jelonekSet_def {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [TopologicalSpace H₂]
    (F : H₁ → Set H₂) :
    jelonekSet F = {y | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂),
      (∀ k, yk k ∈ F (xk k)) ∧ Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto yk atTop (𝓝 y)} := by rfl

@[simp]
theorem mem_jelonekSet_iff {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [TopologicalSpace H₂]
    {F : H₁ → Set H₂} {y : H₂} :
    y ∈ jelonekSet F ↔ ∃ (xk : ℕ → H₁) (yk : ℕ → H₂),
      (∀ k, yk k ∈ F (xk k)) ∧ Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 y) :=
  Iff.rfl

/-- Pointwise sum `(F₁ + F₂)(x) = {y₁ + y₂ | y₁ ∈ F₁(x), y₂ ∈ F₂(x)}` of set-valued mappings. -/
def setValuedAdd {H₁ H₂ : Type*} [Add H₂] (F₁ F₂ : H₁ → Set H₂) : H₁ → Set H₂ :=
  fun x ↦ {y | ∃ y₁ ∈ F₁ x, ∃ y₂ ∈ F₂ x, y = y₁ + y₂}

theorem setValuedAdd_def {H₁ H₂ : Type*} [Add H₂] (F₁ F₂ : H₁ → Set H₂) :
    setValuedAdd F₁ F₂ = fun x ↦ {y | ∃ y₁ ∈ F₁ x, ∃ y₂ ∈ F₂ x, y = y₁ + y₂} := by rfl

@[simp]
theorem mem_setValuedAdd_iff {H₁ H₂ : Type*} [Add H₂] {F₁ F₂ : H₁ → Set H₂} {x : H₁} {y : H₂} :
    y ∈ setValuedAdd F₁ F₂ x ↔ ∃ y₁ ∈ F₁ x, ∃ y₂ ∈ F₂ x, y = y₁ + y₂ := Iff.rfl

/-- Decomposition set `J⁺(F₁ + F₂, y)` (`main.tex` line 531). -/
def jelonekSumSet {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [Add H₂] [TopologicalSpace H₂]
    (F₁ F₂ : H₁ → Set H₂) (y : H₂) : Set (H₂ × H₂) :=
  {p | p.1 + p.2 = y ∧ ∃ (xk : ℕ → H₁) (y1k y2k : ℕ → H₂),
    (∀ k, y1k k ∈ F₁ (xk k)) ∧ (∀ k, y2k k ∈ F₂ (xk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto y1k atTop (𝓝 p.1) ∧ Tendsto y2k atTop (𝓝 p.2)}

@[simp]
theorem mem_jelonekSumSet_iff {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁]
    [Add H₂] [TopologicalSpace H₂] {F₁ F₂ : H₁ → Set H₂} {y y₁ y₂ : H₂} :
    (y₁, y₂) ∈ jelonekSumSet F₁ F₂ y ↔
      y₁ + y₂ = y ∧ ∃ (xk : ℕ → H₁) (y1k y2k : ℕ → H₂),
        (∀ k, y1k k ∈ F₁ (xk k)) ∧ (∀ k, y2k k ∈ F₂ (xk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
          Tendsto y1k atTop (𝓝 y₁) ∧ Tendsto y2k atTop (𝓝 y₂) := Iff.rfl

/-- Composition `(F₂ ∘ F₁)(x) = {y | (F₁(x) ∩ F₂⁻¹(y)).Nonempty}` (`main.tex` line 603). -/
def setValuedComp {H₁ H₂ H₃ : Type*} (F₂ : H₂ → Set H₃) (F₁ : H₁ → Set H₂) : H₁ → Set H₃ :=
  fun x ↦ {y | ∃ z ∈ F₁ x, y ∈ F₂ z}

theorem setValuedComp_def {H₁ H₂ H₃ : Type*} (F₂ : H₂ → Set H₃) (F₁ : H₁ → Set H₂) :
    setValuedComp F₂ F₁ = fun x ↦ {y | ∃ z ∈ F₁ x, y ∈ F₂ z} := by rfl

@[simp]
theorem mem_setValuedComp_iff {H₁ H₂ H₃ : Type*} {F₂ : H₂ → Set H₃} {F₁ : H₁ → Set H₂}
    {x : H₁} {y : H₃} :
    y ∈ setValuedComp F₂ F₁ x ↔ ∃ z ∈ F₁ x, y ∈ F₂ z := Iff.rfl

/-- Intermediate Jelonek set `J°(F₂ ∘ F₁, y)` (`main.tex` line 607). -/
def jelonekCompSet {H₁ H₂ H₃ : Type*} [SeminormedAddCommGroup H₁]
    [TopologicalSpace H₂] [TopologicalSpace H₃]
    (F₂ : H₂ → Set H₃) (F₁ : H₁ → Set H₂) (y : H₃) : Set H₂ :=
  {z | ∃ (xk : ℕ → H₁) (zk : ℕ → H₂) (yk : ℕ → H₃),
    (∀ k, zk k ∈ F₁ (xk k)) ∧ (∀ k, yk k ∈ F₂ (zk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto zk atTop (𝓝 z) ∧ Tendsto yk atTop (𝓝 y)}

@[simp]
theorem mem_jelonekCompSet_iff {H₁ H₂ H₃ : Type*} [SeminormedAddCommGroup H₁]
    [TopologicalSpace H₂] [TopologicalSpace H₃]
    {F₂ : H₂ → Set H₃} {F₁ : H₁ → Set H₂} {y : H₃} {z : H₂} :
    z ∈ jelonekCompSet F₂ F₁ y ↔
      ∃ (xk : ℕ → H₁) (zk : ℕ → H₂) (yk : ℕ → H₃),
        (∀ k, zk k ∈ F₁ (xk k)) ∧ (∀ k, yk k ∈ F₂ (zk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
          Tendsto zk atTop (𝓝 z) ∧ Tendsto yk atTop (𝓝 y) := Iff.rfl

/-- Indicator set-valued mapping `Δ_Ω : H₁ → Set H₂` (`main.tex` line 496). -/
def indicatorMap {H₁ H₂ : Type*} [Zero H₂] (Ω : Set H₁) : H₁ → Set H₂ :=
  fun x ↦ {y | x ∈ Ω ∧ y = 0}

theorem indicatorMap_def {H₁ H₂ : Type*} [Zero H₂] (Ω : Set H₁) :
    (indicatorMap Ω : H₁ → Set H₂) = fun x ↦ {y | x ∈ Ω ∧ y = 0} := by rfl

@[simp]
theorem mem_indicatorMap_iff {H₁ H₂ : Type*} [Zero H₂] {Ω : Set H₁} {x : H₁} {y : H₂} :
    y ∈ (indicatorMap Ω x : Set H₂) ↔ x ∈ Ω ∧ y = 0 := Iff.rfl

@[simp]
theorem indicatorMap_of_mem {H₁ H₂ : Type*} [Zero H₂] {Ω : Set H₁} {x : H₁} (hx : x ∈ Ω) :
    (indicatorMap Ω x : Set H₂) = {0} := by
  ext y; simp [hx]

@[simp]
theorem indicatorMap_of_notMem {H₁ H₂ : Type*} [Zero H₂] {Ω : Set H₁} {x : H₁} (hx : x ∉ Ω) :
    (indicatorMap Ω x : Set H₂) = ∅ := by
  ext y; simp [hx]

theorem mem_graph_indicatorMap_iff {H₁ H₂ : Type*} [Zero H₂] {Ω : Set H₁} {x : H₁} {y : H₂} :
    (x, y) ∈ SetValuedMap.graph (indicatorMap Ω) ↔ x ∈ Ω ∧ y = 0 := Iff.rfl

end JelonekAndSetOps

section CoderivativesAtInf

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Coderivative `D*F(∞, yBar)(v)` of `F : H₁ → Set H₂` at `(∞, yBar)` (Definition 3.5). -/
def coderivativeAtInf (F : H₁ → Set H₂) (yBar : H₂) (v : H₂) : Set H₁ :=
  {u | (u, -v) ∈ normalConeAtInf (SetValuedMap.graph F) yBar}

theorem coderivativeAtInf_def (F : H₁ → Set H₂) (yBar : H₂) (v : H₂) :
    coderivativeAtInf F yBar v =
      {u | (u, -v) ∈ normalConeAtInf (SetValuedMap.graph F) yBar} := by rfl

@[simp]
theorem mem_coderivativeAtInf_iff {F : H₁ → Set H₂} {yBar v : H₂} {u : H₁} :
    u ∈ coderivativeAtInf F yBar v ↔
      (u, -v) ∈ normalConeAtInf (SetValuedMap.graph F) yBar := Iff.rfl

/-- Positive homogeneity of `coderivativeAtInf F yBar`. -/
theorem smul_mem_coderivativeAtInf {F : H₁ → Set H₂} {yBar v : H₂} {u : H₁} {t : ℝ}
    (ht : 0 ≤ t) (hu : u ∈ coderivativeAtInf F yBar v) :
    t • u ∈ coderivativeAtInf F yBar (t • v) := by
  rw [mem_coderivativeAtInf_iff, ← smul_neg]
  exact smul_mem_normalConeAtInf ht hu

/-- Closedness of `coderivativeAtInf F yBar v`. -/
theorem isClosed_coderivativeAtInf (F : H₁ → Set H₂) (yBar : H₂) (v : H₂) :
    IsClosed (coderivativeAtInf F yBar v) :=
  (isClosed_normalConeAtInf _ _).preimage (continuous_id.prodMk continuous_const)

/-- Kernel of `coderivativeAtInf F yBar`: `{v | 0 ∈ D*F(∞, yBar)(v)}`. -/
def kerCoderivativeAtInf (F : H₁ → Set H₂) (yBar : H₂) : Set H₂ :=
  {v | (0 : H₁) ∈ coderivativeAtInf F yBar v}

theorem kerCoderivativeAtInf_def (F : H₁ → Set H₂) (yBar : H₂) :
    kerCoderivativeAtInf F yBar = {v | (0 : H₁) ∈ coderivativeAtInf F yBar v} := by rfl

@[simp]
theorem mem_kerCoderivativeAtInf_iff {F : H₁ → Set H₂} {yBar v : H₂} :
    v ∈ kerCoderivativeAtInf F yBar ↔ (0 : H₁) ∈ coderivativeAtInf F yBar v := Iff.rfl

end CoderivativesAtInf

section SubdifferentialsAtInf

/-- Jelonek set `J(f)` of an extended-real function `f : H → EReal`. -/
def funJelonekSet {H : Type*} [SeminormedAddCommGroup H] (f : H → EReal) : Set ℝ :=
  {y | ∃ (xk : ℕ → H),
    (∀ k, f (xk k) ≠ ⊥ ∧ f (xk k) ≠ ⊤) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 y)}

theorem funJelonekSet_def {H : Type*} [SeminormedAddCommGroup H] (f : H → EReal) :
    funJelonekSet f = {y | ∃ (xk : ℕ → H),
      (∀ k, f (xk k) ≠ ⊥ ∧ f (xk k) ≠ ⊤) ∧
        Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 y)} := by rfl

@[simp]
theorem mem_funJelonekSet_iff {H : Type*} [SeminormedAddCommGroup H] {f : H → EReal} {y : ℝ} :
    y ∈ funJelonekSet f ↔ ∃ (xk : ℕ → H),
      (∀ k, f (xk k) ≠ ⊥ ∧ f (xk k) ≠ ⊤) ∧
        Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 y) := Iff.rfl

/-- Epigraphical set-valued mapping `E_f(x) = {r : ℝ | f x ≤ r}` (`main.tex` line 744). -/
def epiMap {H : Type*} (f : H → EReal) : H → Set ℝ :=
  fun x ↦ {r : ℝ | f x ≤ (r : EReal)}

theorem epiMap_def {H : Type*} (f : H → EReal) :
    epiMap f = fun x ↦ {r : ℝ | f x ≤ (r : EReal)} := by rfl

@[simp]
theorem mem_epiMap_iff {H : Type*} {f : H → EReal} {x : H} {r : ℝ} :
    r ∈ epiMap f x ↔ f x ≤ (r : EReal) := Iff.rfl

@[simp]
theorem graph_epiMap_eq_epigraph {H : Type*} (f : H → EReal) :
    SetValuedMap.graph (epiMap f) = VariationalAnalysis.epigraph f := by rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Limiting subdifferential `∂f(∞, yBar)` at `(∞, yBar)` (Definition 3.10(i)). -/
def limitingSubdiffAtInf (f : H → EReal) (yBar : ℝ) : Set H :=
  {u | (u, (-1 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar}

theorem limitingSubdiffAtInf_def (f : H → EReal) (yBar : ℝ) :
    limitingSubdiffAtInf f yBar =
      {u | (u, (-1 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar} := by rfl

@[simp]
theorem mem_limitingSubdiffAtInf_iff {f : H → EReal} {yBar : ℝ} {u : H} :
    u ∈ limitingSubdiffAtInf f yBar ↔
      (u, (-1 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar := Iff.rfl

/-- Singular subdifferential `∂^∞ f(∞, yBar)` at `(∞, yBar)` (Definition 3.10(ii)). -/
def singularSubdiffAtInf (f : H → EReal) (yBar : ℝ) : Set H :=
  {u | (u, (0 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar}

theorem singularSubdiffAtInf_def (f : H → EReal) (yBar : ℝ) :
    singularSubdiffAtInf f yBar =
      {u | (u, (0 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar} := by rfl

@[simp]
theorem mem_singularSubdiffAtInf_iff {f : H → EReal} {yBar : ℝ} {u : H} :
    u ∈ singularSubdiffAtInf f yBar ↔
      (u, (0 : ℝ)) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar := Iff.rfl

end SubdifferentialsAtInf

section SetDistFun

/-- Distance function `d_F(x, y) = infDist y (F x)` associated with `F : H₁ → Set H₂`. -/
noncomputable def setDistFun {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) : ℝ :=
  Metric.infDist p.2 (F p.1)

theorem setDistFun_def {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) :
    setDistFun F p = Metric.infDist p.2 (F p.1) := by rfl

@[simp]
theorem setDistFun_apply {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (x : H₁) (y : H₂) :
    setDistFun F (x, y) = Metric.infDist y (F x) := by rfl

/-- Extended-real distance function `d_F : H₁ × H₂ → EReal` (`main.tex` line 917), equal to
`(Metric.infDist y (F x) : EReal)` when `(F x).Nonempty` and `⊤` when `F x = ∅`. -/
noncomputable def setDistEReal {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) : EReal := by
  classical
  exact if (F p.1).Nonempty then (setDistFun F p : EReal) else ⊤

theorem setDistEReal_def {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) :
    setDistEReal F p = by
      classical exact if (F p.1).Nonempty then (setDistFun F p : EReal) else ⊤ := by rfl

@[simp]
theorem setDistEReal_of_nonempty {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    {F : H₁ → Set H₂} {x : H₁} (hx : (F x).Nonempty) (y : H₂) :
    setDistEReal F (x, y) = (setDistFun F (x, y) : EReal) := by
  classical
  simp [setDistEReal, hx]

@[simp]
theorem setDistEReal_of_empty {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    {F : H₁ → Set H₂} {x : H₁} (hx : F x = ∅) (y : H₂) :
    setDistEReal F (x, y) = ⊤ := by
  classical
  simp [setDistEReal, hx]

theorem setDistEReal_ne_bot {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) : setDistEReal F p ≠ ⊥ := by
  classical
  by_cases h : (F p.1).Nonempty <;> simp [setDistEReal, h]

theorem setDistEReal_nonneg {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    (F : H₁ → Set H₂) (p : H₁ × H₂) : (0 : EReal) ≤ setDistEReal F p := by
  classical
  by_cases h : (F p.1).Nonempty
  · simp [setDistEReal, h, setDistFun, Metric.infDist_nonneg]
  · simp [setDistEReal, h]

theorem setDistEReal_eq_zero_of_mem {H₁ H₂ : Type*} [PseudoMetricSpace H₂]
    {F : H₁ → Set H₂} {x : H₁} {y : H₂} (hxy : y ∈ F x) :
    setDistEReal F (x, y) = 0 := by
  rw [setDistEReal_of_nonempty ⟨y, hxy⟩, setDistFun_apply, Metric.infDist_zero_of_mem hxy]
  rfl

end SetDistFun

section WellPosednessAtInf

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [SeminormedAddCommGroup H₂]

/-- Linear openness of `F : H₁ → Set H₂` around `(∞, yBar)` (Theorem 4.1(ii)). -/
def IsLinearlyOpenAtInf (F : H₁ → Set H₂) (yBar : H₂) : Prop :=
  ∃ (R μ ε : ℝ) (V : Set H₂), 0 < R ∧ 0 < μ ∧ 0 < ε ∧ V ∈ 𝓝 yBar ∧
    ∀ x : H₁, R < ‖x‖ → ∀ r ∈ Ioo (0 : ℝ) ε,
      ((F x + closedBall (0 : H₂) (μ * r)) ∩ V) ⊆ SetValuedMap.image F (closedBall x r)

theorem isLinearlyOpenAtInf_iff {F : H₁ → Set H₂} {yBar : H₂} :
    IsLinearlyOpenAtInf F yBar ↔
      ∃ (R μ ε : ℝ) (V : Set H₂), 0 < R ∧ 0 < μ ∧ 0 < ε ∧ V ∈ 𝓝 yBar ∧
        ∀ x : H₁, R < ‖x‖ → ∀ r ∈ Ioo (0 : ℝ) ε,
          ((F x + closedBall (0 : H₂) (μ * r)) ∩ V) ⊆ SetValuedMap.image F (closedBall x r) :=
  Iff.rfl

/-- Metric regularity of `F : H₁ → Set H₂` around `(∞, yBar)` (Theorem 4.1(iii)), guarded
against empty values (`F x` nonempty when `dist(y, F x) < γ`, and `(F⁻¹ y).Nonempty`). -/
def IsMetricallyRegularAtInf (F : H₁ → Set H₂) (yBar : H₂) : Prop :=
  ∃ (R ℓ γ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ 0 < γ ∧ V ∈ 𝓝 yBar ∧
    ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, (F x).Nonempty → Metric.infDist y (F x) < γ →
      (SetValuedMap.inv F y).Nonempty ∧
        Metric.infDist x (SetValuedMap.inv F y) ≤ ℓ * Metric.infDist y (F x)

theorem isMetricallyRegularAtInf_iff {F : H₁ → Set H₂} {yBar : H₂} :
    IsMetricallyRegularAtInf F yBar ↔
      ∃ (R ℓ γ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ 0 < γ ∧ V ∈ 𝓝 yBar ∧
        ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, (F x).Nonempty → Metric.infDist y (F x) < γ →
          (SetValuedMap.inv F y).Nonempty ∧
            Metric.infDist x (SetValuedMap.inv F y) ≤ ℓ * Metric.infDist y (F x) := Iff.rfl

/-- Inverse Lipschitz-like property of `F : H₁ → Set H₂` around `(yBar, ∞)`
(Theorem 4.1(iv)). -/
def IsInverseLipschitzLikeAtInf (F : H₁ → Set H₂) (yBar : H₂) : Prop :=
  ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
    ∀ y' ∈ V, ∀ y ∈ V,
      (SetValuedMap.inv F y' ∩ {x | R < ‖x‖}) ⊆
        SetValuedMap.inv F y + closedBall (0 : H₁) (ℓ * ‖y' - y‖)

theorem isInverseLipschitzLikeAtInf_iff {F : H₁ → Set H₂} {yBar : H₂} :
    IsInverseLipschitzLikeAtInf F yBar ↔
      ∃ (R ℓ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
        ∀ y' ∈ V, ∀ y ∈ V,
          (SetValuedMap.inv F y' ∩ {x | R < ‖x‖}) ⊆
            SetValuedMap.inv F y + closedBall (0 : H₁) (ℓ * ‖y' - y‖) := Iff.rfl

/-- Lipschitz-like (Aubin) property of `F : H₁ → Set H₂` around `(∞, yBar)` with modulus `ℓ`
(Proposition 4.3(i)). -/
def IsLipschitzLikeAtInfWith (F : H₁ → Set H₂) (yBar : H₂) (ℓ : ℝ) : Prop :=
  ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
    ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
      ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
        (F x ∩ V) ⊆ F x' + closedBall (0 : H₂) (ℓ * ‖x - x'‖)

theorem isLipschitzLikeAtInfWith_iff {F : H₁ → Set H₂} {yBar : H₂} {ℓ : ℝ} :
    IsLipschitzLikeAtInfWith F yBar ℓ ↔
      ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ 0 < ℓ ∧ V ∈ 𝓝 yBar ∧
        ∀ x ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
          ∀ x' ∈ SetValuedMap.image (SetValuedMap.inv F) V ∩ {x | R < ‖x‖},
            (F x ∩ V) ⊆ F x' + closedBall (0 : H₂) (ℓ * ‖x - x'‖) := Iff.rfl

/-- `F` is Lipschitz-like around `(∞, yBar)` if it is so for some `ℓ > 0`. -/
def IsLipschitzLikeAtInf (F : H₁ → Set H₂) (yBar : H₂) : Prop :=
  ∃ ℓ : ℝ, IsLipschitzLikeAtInfWith F yBar ℓ

theorem isLipschitzLikeAtInf_iff {F : H₁ → Set H₂} {yBar : H₂} :
    IsLipschitzLikeAtInf F yBar ↔ ∃ ℓ : ℝ, IsLipschitzLikeAtInfWith F yBar ℓ := Iff.rfl

end WellPosednessAtInf

section OptimizationAtInf

/-- Positive polar cone `K⁺ = {c* | ∀ y ∈ K, 0 ≤ ⟪c*, y⟫_ℝ}` (`main.tex` line 1156). -/
def posPolarCone {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : Set H₂) : Set H₂ :=
  {cStar | ∀ y ∈ K, 0 ≤ ⟪cStar, y⟫_ℝ}

theorem posPolarCone_def {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : Set H₂) :
    posPolarCone K = {cStar | ∀ y ∈ K, 0 ≤ ⟪cStar, y⟫_ℝ} := by rfl

@[simp]
theorem mem_posPolarCone_iff {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : Set H₂} {cStar : H₂} :
    cStar ∈ posPolarCone K ↔ ∀ y ∈ K, 0 ≤ ⟪cStar, y⟫_ℝ := Iff.rfl

/-- `posPolarCone K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_posPolarCone {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : Set H₂} {cStar : H₂} {t : ℝ} (ht : 0 ≤ t) (hc : cStar ∈ posPolarCone K) :
    t • cStar ∈ posPolarCone K := fun y hy ↦ by
  rw [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonneg ht (hc y hy)

/-- `posPolarCone K` is closed in `H₂`. -/
theorem isClosed_posPolarCone {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : Set H₂) : IsClosed (posPolarCone K) := by
  rw [show posPolarCone K = ⋂ y ∈ K, {cStar : H₂ | 0 ≤ ⟪cStar, y⟫_ℝ} from
    Set.ext fun cStar ↦ by simp [posPolarCone]]
  exact isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- `posPolarCone K` is convex in `H₂`. -/
theorem convex_posPolarCone {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : Set H₂) : Convex ℝ (posPolarCone K) := fun c₁ hc₁ c₂ hc₂ a b ha hb _ y hy ↦ by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
  exact add_nonneg (mul_nonneg ha (hc₁ y hy)) (mul_nonneg hb (hc₂ y hy))

/-- Proper pointed closed convex cone with nonempty interior (`main.tex` line 1150). -/
def IsPointedClosedConvexCone {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    (K : Set H₂) : Prop :=
  K ≠ univ ∧ IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    (∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t • y ∈ K) ∧
    (∀ y ∈ K, -y ∈ K → y = 0)

theorem isPointedClosedConvexCone_iff {H₂ : Type*} [AddCommGroup H₂] [Module ℝ H₂]
    [TopologicalSpace H₂] {K : Set H₂} :
    IsPointedClosedConvexCone K ↔
      K ≠ univ ∧ IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
        (∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t • y ∈ K) ∧
        (∀ y ∈ K, -y ∈ K → y = 0) := Iff.rfl

/-- Weak efficient value `yBar ∈ cl F(Ω)` for `min_K F(x)` s.t. `x ∈ Ω` (Definition 5.1). -/
def IsWeakEfficientValue {H₁ H₂ : Type*} [TopologicalSpace H₂] [Sub H₂]
    (F : H₁ → Set H₂) (Ω : Set H₁) (K : Set H₂) (yBar : H₂) : Prop :=
  yBar ∈ closure (SetValuedMap.image F Ω) ∧
    Disjoint ((fun y ↦ yBar - y) '' interior K) (SetValuedMap.image F Ω)

theorem isWeakEfficientValue_iff {H₁ H₂ : Type*} [TopologicalSpace H₂] [Sub H₂]
    {F : H₁ → Set H₂} {Ω : Set H₁} {K : Set H₂} {yBar : H₂} :
    IsWeakEfficientValue F Ω K yBar ↔
      yBar ∈ closure (SetValuedMap.image F Ω) ∧
        Disjoint ((fun y ↦ yBar - y) '' interior K) (SetValuedMap.image F Ω) := Iff.rfl

end OptimizationAtInf

end Papers.arxiv_2311_18370
