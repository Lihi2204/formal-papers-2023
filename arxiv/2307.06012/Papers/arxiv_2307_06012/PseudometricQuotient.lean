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

public import PaperLib.Topology.FixedPoint.EquivariantRetract.ArensEells
public import PaperLib.Topology.FixedPoint.EquivariantRetract.RightShift
import Papers.arxiv_2307_06012.EquivariantRetractDefs

/-!
# Invariant Continuous Pseudometrics, Metric Quotients, and Right-Shift Envelopes

This module formalizes Section 4 (lines 320–376) of P. S. Gevorgyan,
*Yu. M. Smirnov's General Equivariant Shape Theory* (`arXiv:2307.06012v4`):

1. **Continuous $G$-invariant pseudometrics** (`ContinuousInvariantPseudometric`):
   the partially ordered lattice `P(X)` of all continuous $G$-invariant pseudometrics on a
   topological $G$-space `X`, equipped with its zero pseudometric, supremum `⊔`, and pullback
   `comap` along equivariant maps into metric $G$-spaces.
2. **Pseudometric quotient $G$-spaces** (`ContinuousInvariantPseudometric.MetricQuotient`):
   the quotient $X_\mu = X / {\sim_\mu}$ by zero-distance equivalence $\mu(x, x') = 0$, equipped
   with its invariant quotient metric $\rho([x]_\mu, [x']_\mu) = \mu(x, x')$, continuous
   $G$-action, and continuous equivariant quotient map $p_\mu : X \to X_\mu$ (Proposition 1),
   together with natural $1$-Lipschitz equivariant projections $p_{\mu\mu'} : X_{\mu'} \to X_\mu$
   satisfying $p_{\mu\mu'} \circ p_{\mu'} = p_\mu$ and
   $p_{\mu\mu'} \circ p_{\mu'\mu''} = p_{\mu\mu''}$ (Proposition 2).
3. **Coherent normed right-shift envelopes** (`ContinuousInvariantPseudometric.Envelope`):
   repaired normed $G$-space envelopes $E_\mu(X) = C(G, M(X_\mu^+))$ built with a single coherent
   anchor choice across all $\mu \in P(X)$, closed isometric equivariant embeddings
   $j_\mu : X_\mu \hookrightarrow E_\mu(X)$, and functorial $1$-Lipschitz linear equivariant
   transition maps $\bar{p}_{\mu\mu'} : E_{\mu'}(X) \to E_\mu(X)$ extending $p_{\mu\mu'}$.

## Main declarations

* `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric`: bundled continuous $G$-invariant
  pseudometrics on a topological $G$-space `X`, with `PartialOrder`, `OrderBot`, and
  `SemilatticeSup` instances.
* `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric.MetricQuotient`: the invariantly
  metric $G$-space $X_\mu$ with quotient map `quotientMap` (Proposition 1) and transition maps
  `transitionMap` (Proposition 2).
* `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric.comap`,
  `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric.descendMap`: pullback pseudometric
  $\mu(x, x') = d(f(x), f(x'))$ and isometric equivariant factorization $X_\mu \to Q$.
* `Papers.arxiv_2307_06012.ContinuousInvariantPseudometric.Envelope`: normed $G$-AE space
  $C(G, M(X_\mu^+))$ with closed isometric equivariant embedding `embedEquivariantMap` and
  functorial transition maps `envelopeTransition`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2307.06012v4`):
  * Section 4, Proposition 1 (lines 335–338): `ContinuousInvariantPseudometric.MetricQuotient`,
    `MetricQuotient.instMetricSpace`, `MetricQuotient.instIsIsometricSMul`,
    `MetricQuotient.instContinuousSMul`, `quotientMap`, `MetricQuotient.metrizableSpace`.
  * Section 4, Proposition 2 (lines 344–366): `transitionMap`, `lipschitzWith_transitionFun`,
    `transitionMap_comp_quotientMap`, `transitionMap_id`, `transitionMap_comp`.
  * Section 4, normed inverse system construction (lines 368–376): `Envelope`,
    `embedEquivariantMap`, `isClosedEmbedding_embedEquivariantMap`, `envelopeTransition`,
    `envelopeTransition_id`, `envelopeTransition_comp`, `envelopeTransition_comp_embed`.

## Formalization Notes

In Section 4 (lines 369–376), extending $p_{\mu\mu'} : X_{\mu'} \to X_\mu$ to a functorial
inverse system of normed $G$-spaces requires (1) a coherent $G$-fixed basepoint across $\mu$ (see
`README.md#formalization-notes`, Item 1), (2) the $1$-Lipschitz bound of Proposition 2 to guarantee
continuity of
the induced linear map (Item 2), and (3) passing to the right-shift mapping space
$C(G, M(X_\mu^+))$ so open invariant neighborhoods are genuine $G$-ANR spaces for arbitrary
compact groups $G$ (Item 3).
-/

public section

open Filter Metric MulAction OptimalTransport PaperLib PaperLib.MulAction
  PaperLib.OptimalTransport PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped NNReal

noncomputable section

universe u v w

namespace Papers.arxiv_2307_06012

/-! ### 1. Family $P(X)$ of Continuous $G$-Invariant Pseudometrics -/

/-- A continuous $G$-invariant pseudometric $\mu : X \times X \to \mathbb{R}$ on a topological
$G$-space `X`. -/
structure ContinuousInvariantPseudometric (G : Type v) (X : Type u) [TopologicalSpace X]
    [SMul G X] where
  /-- Distance evaluation $\mu(x, y)$. -/
  toFun : X → X → ℝ
  /-- Vanishing on the diagonal $\mu(x, x) = 0$. -/
  self_eq_zero : ∀ x : X, toFun x x = 0
  /-- Symmetry $\mu(x, y) = \mu(y, x)$. -/
  symm : ∀ x y : X, toFun x y = toFun y x
  /-- Triangle inequality $\mu(x, z) \le \mu(x, y) + \mu(y, z)$. -/
  triangle : ∀ x y z : X, toFun x z ≤ toFun x y + toFun y z
  /-- $G$-invariance $\mu(g \cdot x, g \cdot y) = \mu(x, y)$. -/
  smul_eq : ∀ (g : G) (x y : X), toFun (g • x) (g • y) = toFun x y
  /-- Joint continuity of $(x, y) \mapsto \mu(x, y)$ on $X \times X$. -/
  continuous_uncurry : Continuous fun p : X × X ↦ toFun p.1 p.2

namespace ContinuousInvariantPseudometric

section Lattice

variable {G : Type v} {X : Type u} [TopologicalSpace X] [SMul G X]

instance instFunLike : FunLike (ContinuousInvariantPseudometric G X) X (X → ℝ) where
  coe := toFun
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

@[simp]
theorem toFun_eq_coe (μ : ContinuousInvariantPseudometric G X) : μ.toFun = (μ : X → X → ℝ) := rfl

@[ext]
theorem ext {μ₁ μ₂ : ContinuousInvariantPseudometric G X} (h : ∀ x y : X, μ₁ x y = μ₂ x y) :
    μ₁ = μ₂ :=
  DFunLike.ext μ₁ μ₂ fun x ↦ funext (h x)

@[simp, grind =]
theorem apply_self (μ : ContinuousInvariantPseudometric G X) (x : X) : μ x x = 0 :=
  μ.self_eq_zero x

theorem apply_comm (μ : ContinuousInvariantPseudometric G X) (x y : X) : μ x y = μ y x :=
  μ.symm x y

theorem apply_triangle (μ : ContinuousInvariantPseudometric G X) (x y z : X) :
    μ x z ≤ μ x y + μ y z :=
  μ.triangle x y z

@[simp, grind =]
theorem apply_smul (μ : ContinuousInvariantPseudometric G X) (g : G) (x y : X) :
    μ (g • x) (g • y) = μ x y :=
  μ.smul_eq g x y

/-- Every continuous invariant pseudometric takes nonnegative values. -/
theorem apply_nonneg (μ : ContinuousInvariantPseudometric G X) (x y : X) : 0 ≤ μ x y := by
  have h : 0 ≤ μ x y + μ y x := (μ.apply_self x).symm.trans_le (μ.apply_triangle x y x)
  rw [μ.apply_comm y x] at h
  linarith

/-- Pointwise order $\mu \le \mu'$ iff $\mu(x, y) \le \mu'(x, y)$ for all $x, y \in X$. -/
instance instPartialOrder : PartialOrder (ContinuousInvariantPseudometric G X) where
  le μ₁ μ₂ := ∀ x y : X, μ₁ x y ≤ μ₂ x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := (h₁₂ x y).trans (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

@[grind =]
theorem le_iff {μ₁ μ₂ : ContinuousInvariantPseudometric G X} :
    μ₁ ≤ μ₂ ↔ ∀ x y : X, μ₁ x y ≤ μ₂ x y := Iff.rfl

/-- The identically zero continuous invariant pseudometric on `X`. -/
@[expose] def zero : ContinuousInvariantPseudometric G X where
  toFun _ _ := 0
  self_eq_zero _ := rfl
  symm _ _ := rfl
  triangle _ _ _ := by simp
  smul_eq _ _ _ := rfl
  continuous_uncurry := continuous_const

@[simp, grind =]
theorem zero_apply (x y : X) : (zero : ContinuousInvariantPseudometric G X) x y = 0 := rfl

instance instOrderBot : OrderBot (ContinuousInvariantPseudometric G X) where
  bot := zero
  bot_le μ x y := μ.apply_nonneg x y

@[simp, grind =]
theorem bot_apply (x y : X) : (⊥ : ContinuousInvariantPseudometric G X) x y = 0 := rfl

instance instInhabited : Inhabited (ContinuousInvariantPseudometric G X) := ⟨⊥⟩

/-- Pointwise maximum $\mu_1 \sqcup \mu_2$ of two continuous invariant pseudometrics. -/
instance instMax : Max (ContinuousInvariantPseudometric G X) where
  max μ₁ μ₂ :=
    { toFun := fun x y ↦ max (μ₁ x y) (μ₂ x y)
      self_eq_zero := fun x ↦ by simp
      symm := fun x y ↦ by simp [μ₁.apply_comm x y, μ₂.apply_comm x y]
      triangle := fun x y z ↦ max_le
        ((μ₁.apply_triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((μ₂.apply_triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      smul_eq := fun g x y ↦ by simp
      continuous_uncurry := μ₁.continuous_uncurry.max μ₂.continuous_uncurry }

@[simp, grind =]
theorem sup_apply (μ₁ μ₂ : ContinuousInvariantPseudometric G X) (x y : X) :
    (μ₁ ⊔ μ₂ : ContinuousInvariantPseudometric G X) x y = max (μ₁ x y) (μ₂ x y) := rfl

instance instSemilatticeSup : SemilatticeSup (ContinuousInvariantPseudometric G X) where
  sup := max
  le_sup_left _ _ _ _ := le_max_left _ _
  le_sup_right _ _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ x y := max_le (h₁ x y) (h₂ x y)

instance instIsDirectedOrder : IsDirectedOrder (ContinuousInvariantPseudometric G X) where
  directed μ₁ μ₂ := ⟨μ₁ ⊔ μ₂, le_sup_left, le_sup_right⟩

/-- Pullback continuous $G$-invariant pseudometric $\mu(x, y) = d(f(x), f(y))$ induced by a
continuous equivariant map $f : X \to Q$ into an invariantly metric $G$-space `Q`. -/
@[expose] def comap {Q : Type w} [MetricSpace Q] [SMul G Q] [IsIsometricSMul G Q]
    (f : EquivariantMap G X Q) : ContinuousInvariantPseudometric G X where
  toFun x y := dist (f x) (f y)
  self_eq_zero x := dist_self (f x)
  symm x y := dist_comm (f x) (f y)
  triangle x y z := dist_triangle (f x) (f y) (f z)
  smul_eq g x y := by rw [f.map_smul, f.map_smul, dist_smul]
  continuous_uncurry :=
    (f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd)

@[simp, grind =]
theorem comap_apply {Q : Type w} [MetricSpace Q] [SMul G Q] [IsIsometricSMul G Q]
    (f : EquivariantMap G X Q) (x y : X) : comap f x y = dist (f x) (f y) := rfl

end Lattice

/-! ### 2. Pseudometric Quotients $X_\mu$ and Natural Projections (Propositions 1 and 2) -/

section QuotientBasic

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]

/-- Zero-distance equivalence relation $x \sim_\mu y \iff \mu(x, y) = 0$ on `X`. -/
@[expose] def kerSetoid (μ : ContinuousInvariantPseudometric G X) : Setoid X where
  r x y := μ x y = 0
  iseqv :=
    { refl := μ.apply_self
      symm := fun {x y} h ↦ (μ.apply_comm y x).trans h
      trans := fun {x y z} h₁ h₂ ↦ le_antisymm
        ((μ.apply_triangle x y z).trans_eq (by rw [h₁, h₂, add_zero])) (μ.apply_nonneg x z) }

theorem kerSetoid_rel (μ : ContinuousInvariantPseudometric G X) (x y : X) :
    μ.kerSetoid x y ↔ μ x y = 0 := Iff.rfl

/-- The metric quotient space $X_\mu = X / {\sim_\mu}$ associated with an invariant continuous
pseudometric $\mu \in P(X)$, wrapped as a distinct type so its metric topology never collides
with `instTopologicalSpaceQuotient`. -/
structure MetricQuotient (μ : ContinuousInvariantPseudometric G X) : Type u where
  /-- Underlying equivalence class in `Quotient μ.kerSetoid`. -/
  val : _root_.Quotient μ.kerSetoid

/-- Canonical equivalence class $[x]_\mu \in X_\mu$. -/
@[expose] def quotMk (μ : ContinuousInvariantPseudometric G X) (x : X) : μ.MetricQuotient :=
  ⟨_root_.Quotient.mk μ.kerSetoid x⟩

namespace MetricQuotient

@[ext]
theorem ext {μ : ContinuousInvariantPseudometric G X} {q₁ q₂ : μ.MetricQuotient}
    (h : q₁.val = q₂.val) : q₁ = q₂ := by
  cases q₁; cases q₂; congr

/-- Induced metric $\rho([x]_\mu, [y]_\mu) = \mu(x, y)$ on $X_\mu$. -/
instance instMetricSpace (μ : ContinuousInvariantPseudometric G X) :
    MetricSpace μ.MetricQuotient where
  dist q₁ q₂ := _root_.Quotient.lift₂ μ (fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have hx' : μ x₁ x₂ = 0 := hx
    have hy' : μ y₁ y₂ = 0 := hy
    have h1 : μ x₁ y₁ ≤ μ x₁ x₂ + (μ x₂ y₂ + μ y₂ y₁) :=
      (μ.apply_triangle x₁ x₂ y₁).trans (add_le_add le_rfl (μ.apply_triangle x₂ y₂ y₁))
    have h2 : μ x₂ y₂ ≤ μ x₂ x₁ + (μ x₁ y₁ + μ y₁ y₂) :=
      (μ.apply_triangle x₂ x₁ y₂).trans (add_le_add le_rfl (μ.apply_triangle x₁ y₁ y₂))
    have hy_symm : μ y₂ y₁ = 0 := (μ.apply_comm y₂ y₁).trans hy'
    have hx_symm : μ x₂ x₁ = 0 := (μ.apply_comm x₂ x₁).trans hx'
    linarith) q₁.val q₂.val
  dist_self q := by
    rcases q with ⟨v⟩
    exact _root_.Quotient.inductionOn v μ.apply_self
  dist_comm q₁ q₂ := by
    rcases q₁ with ⟨v₁⟩; rcases q₂ with ⟨v₂⟩
    exact _root_.Quotient.inductionOn₂ v₁ v₂ μ.apply_comm
  dist_triangle q₁ q₂ q₃ := by
    rcases q₁ with ⟨v₁⟩; rcases q₂ with ⟨v₂⟩; rcases q₃ with ⟨v₃⟩
    exact _root_.Quotient.inductionOn v₁ fun x ↦
      _root_.Quotient.inductionOn₂ v₂ v₃ (μ.apply_triangle x)
  eq_of_dist_eq_zero {q₁ q₂} := by
    rcases q₁ with ⟨v₁⟩; rcases q₂ with ⟨v₂⟩
    exact _root_.Quotient.inductionOn₂ v₁ v₂ fun _ _ h0 ↦ ext (_root_.Quotient.sound h0)

@[simp, grind =]
theorem dist_quotMk (μ : ContinuousInvariantPseudometric G X) (x y : X) :
    dist (μ.quotMk x) (μ.quotMk y) = μ x y := rfl

/-- Left $G$-action $g \cdot [x]_\mu = [g \cdot x]_\mu$ on $X_\mu$. -/
instance instMulAction (μ : ContinuousInvariantPseudometric G X) :
    MulAction G μ.MetricQuotient where
  smul g q := ⟨_root_.Quotient.map' (g • ·) (fun x y h ↦ by
    have hxy : μ x y = 0 := h
    exact (μ.apply_smul g x y).trans hxy) q.val⟩
  one_smul q := by
    rcases q with ⟨v⟩
    exact _root_.Quotient.inductionOn v fun x ↦ congrArg μ.quotMk (one_smul G x)
  mul_smul g₁ g₂ q := by
    rcases q with ⟨v⟩
    exact _root_.Quotient.inductionOn v fun x ↦ congrArg μ.quotMk (mul_smul g₁ g₂ x)

@[simp, grind =]
theorem smul_quotMk (μ : ContinuousInvariantPseudometric G X) (g : G) (x : X) :
    g • μ.quotMk x = μ.quotMk (g • x) := rfl

/-- The metric on $X_\mu$ is $G$-invariant. -/
instance instIsIsometricSMul (μ : ContinuousInvariantPseudometric G X) :
    IsIsometricSMul G μ.MetricQuotient where
  isometry_smul g := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    rcases q₁ with ⟨v₁⟩; rcases q₂ with ⟨v₂⟩
    exact _root_.Quotient.inductionOn₂ v₁ v₂ (μ.apply_smul g)

/-- Joint continuity of the $G$-action on $X_\mu$ under its metric topology. -/
instance instContinuousSMul [TopologicalSpace G] [ContinuousSMul G X]
    (μ : ContinuousInvariantPseudometric G X) :
    ContinuousSMul G μ.MetricQuotient where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, ⟨v₀⟩⟩
    refine _root_.Quotient.inductionOn v₀ fun x₀ ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_orb : Continuous (fun g : G ↦ μ (g • x₀) (g₀ • x₀)) :=
      μ.continuous_uncurry.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    have ht : Tendsto (fun g : G ↦ μ (g • x₀) (g₀ • x₀)) (𝓝 g₀) (𝓝 0) := by
      simpa using (hcont_orb.continuousAt (x := g₀)).tendsto
    obtain ⟨U, hU_mem, hU_open, hg₀U⟩ := eventually_nhds_iff.mp (ht (gt_mem_nhds (half_pos hε)))
    rw [Filter.Eventually, nhds_prod_eq]
    refine Filter.mem_prod_iff.mpr
      ⟨U, hU_open.mem_nhds hg₀U, Metric.ball (μ.quotMk x₀) (ε / 2),
        Metric.ball_mem_nhds _ (half_pos hε), ?_⟩
    rintro ⟨g, q⟩ ⟨hgU, hq_ball⟩
    have hd1 : dist (g • q) (g • μ.quotMk x₀) = dist q (μ.quotMk x₀) :=
      dist_smul g q (μ.quotMk x₀)
    have hd2 : dist (g • μ.quotMk x₀) (g₀ • μ.quotMk x₀) < ε / 2 := hU_mem g hgU
    have hd3 : dist q (μ.quotMk x₀) < ε / 2 := Metric.mem_ball.mp hq_ball
    exact (dist_triangle (g • q) (g • μ.quotMk x₀) (g₀ • μ.quotMk x₀)).trans_lt (by linarith)

/-- **Proposition 1 (metrizability part)**: the metric topology on $X_\mu$ is invariantly
metrizable. -/
theorem metrizableSpace (μ : ContinuousInvariantPseudometric G X) :
    MetrizableSpace μ.MetricQuotient :=
  inferInstance

end MetricQuotient

@[simp, grind =]
theorem quotMk_eq_quotMk {μ : ContinuousInvariantPseudometric G X} {x y : X} :
    μ.quotMk x = μ.quotMk y ↔ μ x y = 0 := by
  rw [← dist_eq_zero, MetricQuotient.dist_quotMk]

theorem quotMk_surjective (μ : ContinuousInvariantPseudometric G X) :
    Function.Surjective μ.quotMk := fun ⟨v⟩ ↦
  _root_.Quotient.inductionOn v fun x ↦ ⟨x, rfl⟩

/-- Continuity of the canonical projection $p_\mu : X \to X_\mu$ into the metric topology of
$X_\mu$. -/
theorem continuous_quotMk (μ : ContinuousInvariantPseudometric G X) : Continuous μ.quotMk := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont : Continuous (fun x : X ↦ μ x x₀) :=
    μ.continuous_uncurry.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun x : X ↦ μ x x₀) (𝓝 x₀) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := x₀)).tendsto
  exact ht (gt_mem_nhds hε)

/-- **Proposition 1 (quotient map part)**: the quotient map $p_\mu : X \to X_\mu$ is a continuous
$G$-equivariant map into the invariantly metric $G$-space $X_\mu$. -/
@[expose] def quotientMap (μ : ContinuousInvariantPseudometric G X) :
    EquivariantMap G X μ.MetricQuotient where
  toContinuousMap := ⟨μ.quotMk, μ.continuous_quotMk⟩
  map_smul' g x := (MetricQuotient.smul_quotMk μ g x).symm

@[simp, grind =]
theorem quotientMap_apply (μ : ContinuousInvariantPseudometric G X) (x : X) :
    μ.quotientMap x = μ.quotMk x := rfl

/-- **Proposition 2 (projection construction)**: for $\mu \le \mu'$, the natural projection
$p_{\mu\mu'} : X_{\mu'} \to X_\mu$ sending $[x]_{\mu'}$ to $[x]_\mu$. -/
@[expose] def transitionFun {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ')
    (q : μ'.MetricQuotient) : μ.MetricQuotient :=
  ⟨_root_.Quotient.map' id (fun x y hxy ↦
    have h0 : μ' x y = 0 := hxy
    le_antisymm ((h x y).trans_eq h0) (μ.apply_nonneg x y)) q.val⟩

@[simp, grind =]
theorem transitionFun_quotMk {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') (x : X) :
    transitionFun h (μ'.quotMk x) = μ.quotMk x := rfl

/-- **Proposition 2 (non-expansiveness)**: $p_{\mu\mu'} : X_{\mu'} \to X_\mu$ does not increase
distances ($1$-Lipschitz). -/
theorem lipschitzWith_transitionFun {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    LipschitzWith 1 (transitionFun h) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  obtain ⟨x₁, rfl⟩ := μ'.quotMk_surjective q₁
  obtain ⟨x₂, rfl⟩ := μ'.quotMk_surjective q₂
  exact h x₁ x₂

theorem dist_transitionFun_le {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ')
    (q₁ q₂ : μ'.MetricQuotient) :
    dist (transitionFun h q₁) (transitionFun h q₂) ≤ dist q₁ q₂ := by
  simpa using (lipschitzWith_transitionFun h).dist_le_mul q₁ q₂

theorem transitionFun_smul {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ')
    (g : G) (q : μ'.MetricQuotient) :
    transitionFun h (g • q) = g • transitionFun h q := by
  obtain ⟨x, rfl⟩ := μ'.quotMk_surjective q
  rfl

/-- **Proposition 2**: bundled continuous $G$-equivariant projection
$p_{\mu\mu'} : X_{\mu'} \to X_\mu$ for $\mu \le \mu'$. -/
@[expose] def transitionMap {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    EquivariantMap G μ'.MetricQuotient μ.MetricQuotient where
  toContinuousMap := ⟨transitionFun h, (lipschitzWith_transitionFun h).continuous⟩
  map_smul' := transitionFun_smul h

@[simp, grind =]
theorem transitionMap_quotMk {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') (x : X) :
    transitionMap h (μ'.quotMk x) = μ.quotMk x := rfl

theorem coe_transitionMap {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    (transitionMap h : μ'.MetricQuotient → μ.MetricQuotient) = transitionFun h := rfl

/-- **Proposition 2(i)**: $p_{\mu\mu'} \circ p_{\mu'} = p_\mu$ for $\mu \le \mu'$. -/
@[simp, grind =]
theorem transitionMap_comp_quotientMap {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    (transitionMap h).comp μ'.quotientMap = μ.quotientMap := by
  ext x; rfl

@[simp, grind =]
theorem transitionMap_id (μ : ContinuousInvariantPseudometric G X) :
    transitionMap (le_refl μ) = EquivariantMap.id G μ.MetricQuotient := by
  ext q
  obtain ⟨x, rfl⟩ := μ.quotMk_surjective q
  rfl

/-- **Proposition 2(ii)**: $p_{\mu\mu'} \circ p_{\mu'\mu''} = p_{\mu\mu''}$ for
$\mu \le \mu' \le \mu''$. -/
@[simp, grind =]
theorem transitionMap_comp {μ μ' μ'' : ContinuousInvariantPseudometric G X}
    (h₁ : μ ≤ μ') (h₂ : μ' ≤ μ'') :
    (transitionMap h₁).comp (transitionMap h₂) = transitionMap (h₁.trans h₂) := by
  ext q
  obtain ⟨x, rfl⟩ := μ''.quotMk_surjective q
  rfl

/-- Factorization of a continuous equivariant map $f : X \to Q$ into an invariantly metric
$G$-space `Q` through the pullback quotient $X_{\mathrm{comap}(f)}$ as an isometric equivariant
embedding. -/
@[expose] def descendMap {Q : Type w} [MetricSpace Q] [MulAction G Q] [IsIsometricSMul G Q]
    (f : EquivariantMap G X Q) : EquivariantMap G (comap f).MetricQuotient Q where
  toContinuousMap :=
    ⟨fun q ↦ _root_.Quotient.lift f (fun _ _ h ↦ dist_eq_zero.mp h) q.val,
      (Isometry.of_dist_eq fun q₁ q₂ ↦ by
        obtain ⟨x₁, rfl⟩ := (comap f).quotMk_surjective q₁
        obtain ⟨x₂, rfl⟩ := (comap f).quotMk_surjective q₂
        rfl).continuous⟩
  map_smul' g q := by
    obtain ⟨x, rfl⟩ := (comap f).quotMk_surjective q
    exact f.map_smul g x

@[simp, grind =]
theorem descendMap_quotMk {Q : Type w} [MetricSpace Q] [MulAction G Q] [IsIsometricSMul G Q]
    (f : EquivariantMap G X Q) (x : X) :
    descendMap f ((comap f).quotMk x) = f x := rfl

@[simp, grind =]
theorem descendMap_comp_quotientMap {Q : Type w} [MetricSpace Q] [MulAction G Q]
    [IsIsometricSMul G Q] (f : EquivariantMap G X Q) :
    (descendMap f).comp (comap f).quotientMap = f := by
  ext x; rfl

theorem isometry_descendMap {Q : Type w} [MetricSpace Q] [MulAction G Q] [IsIsometricSMul G Q]
    (f : EquivariantMap G X Q) : Isometry (descendMap f) :=
  Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := (comap f).quotMk_surjective q₁
    obtain ⟨x₂, rfl⟩ := (comap f).quotMk_surjective q₂
    rfl

end QuotientBasic

/-! ### 3. Coherent Normed Right-Shift Envelopes $E_\mu(X) = C(G, M(X_\mu^+))$ -/

section EnvelopeBase

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G X] in
theorem isEmpty_metricQuotient (μ : ContinuousInvariantPseudometric G X)
    (hX : ¬ Nonempty X) : IsEmpty μ.MetricQuotient :=
  ⟨fun q ↦ let ⟨x, _⟩ := μ.quotMk_surjective q; hX ⟨x⟩⟩

/-- Coherent `MetricSpace` on `FixedBasepoint μ.MetricQuotient`, anchored at a single global point
of `X` when `X` is nonempty (so `p_{\mu\mu'}` maps the $\mu'$-anchor to the $\mu$-anchor) and using
`FixedBasepoint.emptyMetricSpace` when `X` is empty. -/
@[instance_reducible]
def fixedBasepointMetric (μ : ContinuousInvariantPseudometric G X) :
    MetricSpace (FixedBasepoint μ.MetricQuotient) := by
  classical
  exact if hX : Nonempty X then
    FixedBasepoint.orbitMetricSpace G (μ.quotMk (Classical.choice hX))
  else
    have : IsEmpty μ.MetricQuotient := isEmpty_metricQuotient μ hX
    FixedBasepoint.emptyMetricSpace

attribute [local instance] fixedBasepointMetric

private lemma fixedBasepointMetric_of_nonempty (μ : ContinuousInvariantPseudometric G X)
    (hX : Nonempty X) :
    fixedBasepointMetric μ =
      FixedBasepoint.orbitMetricSpace G (μ.quotMk (Classical.choice hX)) := by
  dsimp [fixedBasepointMetric]
  exact dite_eq_left hX

private lemma fixedBasepointMetric_of_not_nonempty (μ : ContinuousInvariantPseudometric G X)
    (hX : ¬ Nonempty X) :
    fixedBasepointMetric μ =
      @FixedBasepoint.emptyMetricSpace μ.MetricQuotient _ (isEmpty_metricQuotient μ hX) := by
  dsimp [fixedBasepointMetric]
  exact dite_eq_right hX

theorem isIsometricSMul_fixedBasepoint (μ : ContinuousInvariantPseudometric G X) :
    IsIsometricSMul G (FixedBasepoint μ.MetricQuotient) := by
  rcases isEmpty_or_nonempty X with hX_emp | hX
  · have hnot : ¬ Nonempty X := not_nonempty_iff.mpr hX_emp
    have : IsEmpty μ.MetricQuotient := isEmpty_metricQuotient μ hnot
    change @IsIsometricSMul G (FixedBasepoint μ.MetricQuotient)
      (fixedBasepointMetric μ).toPseudoEMetricSpace _
    rw [fixedBasepointMetric_of_not_nonempty μ hnot]
    exact FixedBasepoint.isIsometricSMul_emptyMetricSpace G
  · change @IsIsometricSMul G (FixedBasepoint μ.MetricQuotient)
      (fixedBasepointMetric μ).toPseudoEMetricSpace _
    rw [fixedBasepointMetric_of_nonempty μ hX]
    exact FixedBasepoint.isIsometricSMul_orbitMetricSpace (μ.quotMk (Classical.choice hX))

theorem continuousSMul_fixedBasepoint (μ : ContinuousInvariantPseudometric G X) :
    ContinuousSMul G (FixedBasepoint μ.MetricQuotient) := by
  rcases isEmpty_or_nonempty X with hX_emp | hX
  · have hnot : ¬ Nonempty X := not_nonempty_iff.mpr hX_emp
    have : IsEmpty μ.MetricQuotient := isEmpty_metricQuotient μ hnot
    rw [fixedBasepointMetric_of_not_nonempty μ hnot]
    exact FixedBasepoint.continuousSMul_emptyMetricSpace G
  · rw [fixedBasepointMetric_of_nonempty μ hX]
    exact FixedBasepoint.continuousSMul_orbitMetricSpace (μ.quotMk (Classical.choice hX))

theorem isometry_of_fixedBasepoint (μ : ContinuousInvariantPseudometric G X) :
    Isometry (FixedBasepoint.of : μ.MetricQuotient → FixedBasepoint μ.MetricQuotient) := by
  rcases isEmpty_or_nonempty X with hX_emp | hX
  · refine Isometry.of_dist_eq fun q ↦ ?_
    obtain ⟨x, rfl⟩ := μ.quotMk_surjective q
    exact isEmptyElim x
  · change @Isometry μ.MetricQuotient (FixedBasepoint μ.MetricQuotient) inferInstance
      (fixedBasepointMetric μ).toPseudoEMetricSpace FixedBasepoint.of
    rw [fixedBasepointMetric_of_nonempty μ hX]
    exact FixedBasepoint.isometry_of_orbitMetricSpace (μ.quotMk (Classical.choice hX))

theorem isClosed_range_of_fixedBasepoint (μ : ContinuousInvariantPseudometric G X) :
    IsClosed (Set.range (FixedBasepoint.of :
      μ.MetricQuotient → FixedBasepoint μ.MetricQuotient)) := by
  rcases isEmpty_or_nonempty X with hX_emp | hX
  · have hnot : ¬ Nonempty X := not_nonempty_iff.mpr hX_emp
    have : IsEmpty μ.MetricQuotient := isEmpty_metricQuotient μ hnot
    have hrange : Set.range (FixedBasepoint.of :
        μ.MetricQuotient → FixedBasepoint μ.MetricQuotient) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨q, _⟩ ↦ isEmptyElim q
    rw [hrange]
    exact isClosed_empty
  · rw [fixedBasepointMetric_of_nonempty μ hX]
    exact FixedBasepoint.isClosed_range_of_orbitMetricSpace (μ.quotMk (Classical.choice hX))

theorem lipschitzWith_fixedBasepoint_transition {μ μ' : ContinuousInvariantPseudometric G X}
    (h : μ ≤ μ') :
    LipschitzWith 1 (FixedBasepoint.map (transitionMap h)) := by
  rcases isEmpty_or_nonempty X with hX_emp | hX
  · have hnot : ¬ Nonempty X := not_nonempty_iff.mpr hX_emp
    have : IsEmpty μ.MetricQuotient := isEmpty_metricQuotient μ hnot
    have : IsEmpty μ'.MetricQuotient := isEmpty_metricQuotient μ' hnot
    change @LipschitzWith (FixedBasepoint μ'.MetricQuotient) (FixedBasepoint μ.MetricQuotient)
      (fixedBasepointMetric μ').toPseudoEMetricSpace
      (fixedBasepointMetric μ).toPseudoEMetricSpace 1 (FixedBasepoint.map (transitionMap h))
    rw [fixedBasepointMetric_of_not_nonempty μ' hnot,
      fixedBasepointMetric_of_not_nonempty μ hnot]
    exact FixedBasepoint.lipschitzWith_map_emptyMetricSpace (transitionMap h)
  · change @LipschitzWith (FixedBasepoint μ'.MetricQuotient) (FixedBasepoint μ.MetricQuotient)
      (fixedBasepointMetric μ').toPseudoEMetricSpace
      (fixedBasepointMetric μ).toPseudoEMetricSpace 1 (FixedBasepoint.map (transitionMap h))
    rw [fixedBasepointMetric_of_nonempty μ' hX, fixedBasepointMetric_of_nonempty μ hX]
    have hanc : μ.quotMk (Classical.choice hX) =
        transitionMap h (μ'.quotMk (Classical.choice hX)) := rfl
    rw [hanc]
    exact FixedBasepoint.lipschitzWith_map_orbitMetricSpace
      (G := G) (lipschitzWith_transitionFun h) (transitionMap h).map_smul
      (μ'.quotMk (Classical.choice hX))

end EnvelopeBase

section Envelope

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

attribute [local instance] fixedBasepointMetric

/-- Repaired normed $G$-AE envelope $E_\mu(X) = C(G, M(X_\mu^+))$ of the pseudometric quotient
$X_\mu$. -/
abbrev Envelope (μ : ContinuousInvariantPseudometric G X) : Type (max u v) :=
  RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint μ.MetricQuotient))

/-- Closed isometric $G$-equivariant embedding $j_\mu : X_\mu \hookrightarrow E_\mu(X)$. -/
@[expose] def embedEquivariantMap (μ : ContinuousInvariantPseudometric G X) :
    EquivariantMap G μ.MetricQuotient μ.Envelope where
  toContinuousMap :=
    ⟨RightShiftSpace.embed (G := G) μ.fixedBasepointMetric
        (μ.isometry_of_fixedBasepoint).continuous,
      (RightShiftSpace.isometry_embed (G := G) μ.fixedBasepointMetric
        μ.isometry_of_fixedBasepoint).continuous⟩
  map_smul' :=
    RightShiftSpace.embed_smul (G := G) μ.fixedBasepointMetric
      (μ.isometry_of_fixedBasepoint).continuous

@[simp, grind =]
theorem embedEquivariantMap_apply (μ : ContinuousInvariantPseudometric G X)
    (q : μ.MetricQuotient) (g : G) :
    μ.embedEquivariantMap q g =
      ZeroMassSignedMeasure.diracSub FixedBasepoint.base (FixedBasepoint.of (g • q)) := rfl

theorem isometry_embedEquivariantMap (μ : ContinuousInvariantPseudometric G X) :
    Isometry μ.embedEquivariantMap :=
  RightShiftSpace.isometry_embed (G := G) μ.fixedBasepointMetric μ.isometry_of_fixedBasepoint

theorem isClosedEmbedding_embedEquivariantMap (μ : ContinuousInvariantPseudometric G X) :
    IsClosedEmbedding μ.embedEquivariantMap :=
  RightShiftSpace.isClosedEmbedding_embed (G := G) μ.fixedBasepointMetric
    μ.isometry_of_fixedBasepoint μ.isClosed_range_of_fixedBasepoint

/-- Continuous linear $1$-Lipschitz $G$-equivariant transition map
$\bar{p}_{\mu\mu'} : E_{\mu'}(X) \to E_\mu(X)$ extending $p_{\mu\mu'}$ for $\mu \le \mu'$. -/
@[expose] def envelopeTransitionCLM {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    μ'.Envelope →L[ℝ] μ.Envelope :=
  RightShiftSpace.mapCLM (ZeroMassSignedMeasure.mapCLM (lipschitzWith_fixedBasepoint_transition h))

/-- Bundled equivariant transition map $\bar{p}_{\mu\mu'} : E_{\mu'}(X) \to E_\mu(X)$. -/
@[expose] def envelopeTransition {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    EquivariantMap G μ'.Envelope μ.Envelope where
  toContinuousMap := ⟨envelopeTransitionCLM h, (envelopeTransitionCLM h).continuous⟩
  map_smul' h_g φ := RightShiftSpace.mapCLM_smul _ h_g φ

@[simp, grind =]
theorem envelopeTransition_apply {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ')
    (φ : μ'.Envelope) (g : G) :
    envelopeTransition h φ g =
      (φ g).map (FixedBasepoint.map (transitionMap h)) := rfl

@[simp, grind =]
theorem envelopeTransition_id (μ : ContinuousInvariantPseudometric G X) :
    envelopeTransition (le_refl μ) = EquivariantMap.id G μ.Envelope := by
  refine EquivariantMap.ext fun φ ↦ RightShiftSpace.ext fun g ↦ ?_
  change (φ g).map (FixedBasepoint.map (transitionMap (le_refl μ))) = φ g
  rw [transitionMap_id]
  have hid : (EquivariantMap.id G μ.MetricQuotient : μ.MetricQuotient → μ.MetricQuotient) = id :=
    rfl
  rw [hid, FixedBasepoint.map_id, ZeroMassSignedMeasure.map_id]

/-- Functoriality $\bar{p}_{\mu\mu'} \circ \bar{p}_{\mu'\mu''} = \bar{p}_{\mu\mu''}$ for
$\mu \le \mu' \le \mu''$. -/
@[simp, grind =]
theorem envelopeTransition_comp {μ μ' μ'' : ContinuousInvariantPseudometric G X}
    (h₁ : μ ≤ μ') (h₂ : μ' ≤ μ'') :
    (envelopeTransition h₁).comp (envelopeTransition h₂) =
      envelopeTransition (h₁.trans h₂) := by
  refine EquivariantMap.ext fun φ ↦ RightShiftSpace.ext fun g ↦ ?_
  change ((φ g).map (FixedBasepoint.map (transitionMap h₂))).map
    (FixedBasepoint.map (transitionMap h₁)) =
    (φ g).map (FixedBasepoint.map (transitionMap (h₁.trans h₂)))
  rw [← ZeroMassSignedMeasure.map_comp, ← FixedBasepoint.map_comp]
  have hcomp : ((transitionMap h₁ : μ'.MetricQuotient → μ.MetricQuotient) ∘
      (transitionMap h₂ : μ''.MetricQuotient → μ'.MetricQuotient)) =
      transitionMap (h₁.trans h₂) := by
    ext q
    obtain ⟨x, rfl⟩ := μ''.quotMk_surjective q
    rfl
  rw [hcomp]

/-- Extension compatibility $\bar{p}_{\mu\mu'} \circ j_{\mu'} = j_\mu \circ p_{\mu\mu'}$. -/
@[simp, grind =]
theorem envelopeTransition_comp_embed {μ μ' : ContinuousInvariantPseudometric G X} (h : μ ≤ μ') :
    (envelopeTransition h).comp μ'.embedEquivariantMap =
      μ.embedEquivariantMap.comp (transitionMap h) :=
  EquivariantMap.ext fun q ↦ RightShiftSpace.mapCLM_embed (G := G)
    μ'.fixedBasepointMetric μ.fixedBasepointMetric
    (μ'.isometry_of_fixedBasepoint).continuous (μ.isometry_of_fixedBasepoint).continuous
    (transitionMap h).map_smul (lipschitzWith_fixedBasepoint_transition h) q

end Envelope

end ContinuousInvariantPseudometric

end Papers.arxiv_2307_06012
