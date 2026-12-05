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

public import Papers.arxiv_2305_08856.WeakTopologyAndMazur
import Mathlib.Order.Zorn

/-!
# Section 4: Normal Structure and Minimal $T$-Invariant Sets in Asymmetric Normed Spaces

This module formalizes Section 4 (`\label{Sec4}`, `main.tex:428–492`) of L. Benítez-Babilonia,
R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive mappings on asymmetric
spaces* (`arXiv:2305.08856v1`) on top of `Metric.AsymmetricNorm` and `WeakTopologyAndMazur`:

- Asymmetric diameter `asymmetricDiam`, boundedness `IsAsymmetricBounded`, $f$- and $b$-boundedness
  `IsForwardBounded` / `IsBackwardBounded`, and their equivalences (`main.tex:432–441`).
- Forward and backward radii `forwardRadius` / `backwardRadius`, diametral points and sets, and
  **Definition 4.1** (`\label{sn}`, `main.tex:443–462`): forward normal structure
  `HasForwardNormalStructure`.
- $T$-invariance `IsTInvariant` and **Definition 4.2** (`\label{def31}`, `main.tex:464–468`):
  minimal $T$-invariant sets `IsMinimalTInvariant`.
- **Proposition 4.3** (`\label{minimal}`, `main.tex:471–480`): Counterexample refuting the literal
  statement (`not_proposition_minimal_in_general`, `not_forall_proposition_minimal`) together with
  the sharp repair under $f$-convergence $\Rightarrow$ $b$-convergence
  (`exists_minimalTInvariant_of_forwardImpBackward`).
- **Lemma 4.4** (`\label{mch}`, `main.tex:482–491`): `K = cl^f(conv(T(K)))` for minimal
  $T$-invariant sets (`IsMinimalTInvariant.eq_forwardClosure_convexHull_image`).
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-! ### Diameter, boundedness, $f$-boundedness, and $b$-boundedness -/

/-- The asymmetric diameter $\mathrm{Diam}(K) = \sup\{\|v - u| : u, v \in K\}$
(`\label{diametro}`, `main.tex:432–435`). -/
def asymmetricDiam (p : Metric.AsymmetricNorm X) (K : Set X) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ K, ∃ v ∈ K, r = p (v - u)}

theorem asymmetricDiam_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    asymmetricDiam p K = sSup {r : ℝ | ∃ u ∈ K, ∃ v ∈ K, r = p (v - u)} := by rfl

/-- A subset $K \subseteq X$ is *bounded* (`main.tex:437`) if $\{\|v - u| : u, v \in K\}$ is
bounded above (i.e. $\mathrm{Diam}(K) < \infty$). -/
def IsAsymmetricBounded (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  BddAbove {r : ℝ | ∃ u ∈ K, ∃ v ∈ K, r = p (v - u)}

theorem isAsymmetricBounded_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    IsAsymmetricBounded p K = BddAbove {r : ℝ | ∃ u ∈ K, ∃ v ∈ K, r = p (v - u)} := by rfl

theorem isAsymmetricBounded_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    IsAsymmetricBounded p K ↔ ∃ M : ℝ, ∀ u ∈ K, ∀ v ∈ K, p (v - u) ≤ M := by
  rw [isAsymmetricBounded_def, BddAbove]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun u hu v hv ↦ hM ⟨u, hu, v, hv, rfl⟩⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨u, hu, v, hv, rfl⟩; exact hM u hu v hv⟩

theorem IsAsymmetricBounded.subset {p : Metric.AsymmetricNorm X} {D K : Set X}
    (hK : IsAsymmetricBounded p K) (hDK : D ⊆ K) : IsAsymmetricBounded p D := by
  obtain ⟨M, hM⟩ := isAsymmetricBounded_iff.mp hK
  exact isAsymmetricBounded_iff.mpr ⟨M, fun u hu v hv ↦ hM u (hDK hu) v (hDK hv)⟩

theorem asymmetricDiam_nonneg (p : Metric.AsymmetricNorm X) (K : Set X) :
    0 ≤ asymmetricDiam p K :=
  Real.sSup_nonneg fun _ ⟨u, _, v, _, hr⟩ ↦ hr ▸ p.nonneg (v - u)

theorem le_asymmetricDiam {p : Metric.AsymmetricNorm X} {K : Set X}
    (hK : IsAsymmetricBounded p K) {u v : X} (hu : u ∈ K) (hv : v ∈ K) :
    p (v - u) ≤ asymmetricDiam p K :=
  le_csSup hK ⟨u, hu, v, hv, rfl⟩

theorem asymmetricDiam_le_of_forall {p : Metric.AsymmetricNorm X} {K : Set X}
    (hKne : K.Nonempty) {M : ℝ} (hM : ∀ u ∈ K, ∀ v ∈ K, p (v - u) ≤ M) :
    asymmetricDiam p K ≤ M := by
  obtain ⟨x, hx⟩ := hKne
  refine csSup_le ⟨p (x - x), x, hx, x, hx, rfl⟩ ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact hM u hu v hv

/-- A bounded subset $K \subseteq X$ has $\mathrm{Diam}(K) = 0$ if and only if $K$ is a
subsingleton. -/
theorem asymmetricDiam_eq_zero_iff_subsingleton {p : Metric.AsymmetricNorm X} {K : Set X}
    (hK : IsAsymmetricBounded p K) : asymmetricDiam p K = 0 ↔ K.Subsingleton := by
  constructor
  · intro h0 u hu v hv
    have h1 : p (v - u) = 0 :=
      le_antisymm ((le_asymmetricDiam hK hu hv).trans h0.le) (p.nonneg _)
    have h2 : p (-(v - u)) = 0 := by
      rw [neg_sub]
      exact le_antisymm ((le_asymmetricDiam hK hv hu).trans h0.le) (p.nonneg _)
    exact (sub_eq_zero.mp (p.eq_zero_of_eq_zero h1 h2)).symm
  · intro hsub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [asymmetricDiam]
    · refine le_antisymm (asymmetricDiam_le_of_forall hKne fun u hu v hv ↦ ?_)
        (asymmetricDiam_nonneg p K)
      rw [hsub hu hv, sub_self, p.map_zero]

/-- A subset $K \subseteq X$ is *$f$-bounded* (`main.tex:437`) if it is contained in an open
$f$-ball $B^f(x, r)$. -/
def IsForwardBounded (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ forwardOpenBall p.quasiMetric x r

theorem isForwardBounded_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    IsForwardBounded p K =
      ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ forwardOpenBall p.quasiMetric x r := by rfl

@[simp] theorem isForwardBounded_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    IsForwardBounded p K ↔
      ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ forwardOpenBall p.quasiMetric x r := by exact Iff.rfl

theorem IsForwardBounded.subset {p : Metric.AsymmetricNorm X} {D K : Set X}
    (hK : IsForwardBounded p K) (hDK : D ⊆ K) : IsForwardBounded p D := by
  obtain ⟨x, r, hr, hsub⟩ := hK
  exact ⟨x, r, hr, hDK.trans hsub⟩

/-- A subset $K \subseteq X$ is *$b$-bounded* (`main.tex:437`) if it is contained in an open
$b$-ball $B^b(x, r)$. -/
def IsBackwardBounded (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ backwardOpenBall p.quasiMetric x r

theorem isBackwardBounded_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    IsBackwardBounded p K =
      ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ backwardOpenBall p.quasiMetric x r := by rfl

@[simp] theorem isBackwardBounded_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    IsBackwardBounded p K ↔
      ∃ x : X, ∃ r : ℝ, 0 < r ∧ K ⊆ backwardOpenBall p.quasiMetric x r := by exact Iff.rfl

/-- Every bounded nonempty subset $K \subseteq X$ is both $f$-bounded and $b$-bounded
(`main.tex:437–441`), using radius $r_0 = \mathrm{Diam}(K) + 1$. -/
theorem IsAsymmetricBounded.isForwardBounded_and_isBackwardBounded
    {p : Metric.AsymmetricNorm X} {K : Set X} (hKne : K.Nonempty)
    (hK : IsAsymmetricBounded p K) : IsForwardBounded p K ∧ IsBackwardBounded p K := by
  obtain ⟨x, hx⟩ := hKne
  let r₀ : ℝ := asymmetricDiam p K + 1
  have hr₀ : 0 < r₀ := by linarith [asymmetricDiam_nonneg p K]
  refine ⟨⟨x, r₀, hr₀, fun u hu ↦ ?_⟩, ⟨x, r₀, hr₀, fun u hu ↦ ?_⟩⟩
  · rw [mem_forwardOpenBall, Metric.AsymmetricNorm.quasiMetric_apply]
    linarith [le_asymmetricDiam hK hx hu]
  · rw [mem_backwardOpenBall, Metric.AsymmetricNorm.quasiMetric_apply]
    linarith [le_asymmetricDiam hK hu hx]

/-- Conversely, every subset $K \subseteq X$ that is both $f$-bounded and $b$-bounded is bounded
(`main.tex:441`). -/
theorem isAsymmetricBounded_of_isForwardBounded_and_isBackwardBounded
    {p : Metric.AsymmetricNorm X} {K : Set X} (hf : IsForwardBounded p K)
    (hb : IsBackwardBounded p K) : IsAsymmetricBounded p K := by
  obtain ⟨x₁, r₁, _, hfsub⟩ := hf
  obtain ⟨x₂, r₂, _, hbsub⟩ := hb
  refine isAsymmetricBounded_iff.mpr ⟨r₁ + p (x₁ - x₂) + r₂, fun u hu v hv ↦ ?_⟩
  have h1 : p (v - x₁) < r₁ := mem_forwardOpenBall.mp (hfsub hv)
  have h2 : p (x₂ - u) < r₂ := mem_backwardOpenBall.mp (hbsub hu)
  have hdecomp : v - u = (v - x₁) + ((x₁ - x₂) + (x₂ - u)) := by abel
  rw [hdecomp]
  have htri1 := p.map_add_le (v - x₁) ((x₁ - x₂) + (x₂ - u))
  have htri2 := p.map_add_le (x₁ - x₂) (x₂ - u)
  linarith

/-- Under $f$-convergence $\Rightarrow$ $b$-convergence, every $f$-bounded subset is bounded. -/
theorem IsForwardBounded.isAsymmetricBounded_of_forwardImpBackward
    {p : Metric.AsymmetricNorm X} (hfb : ForwardImpBackwardConvergence p.quasiMetric)
    {K : Set X} (hf : IsForwardBounded p K) : IsAsymmetricBounded p K := by
  obtain ⟨C, hC, hneg⟩ := (forwardImpBackwardConvergence_iff_exists_neg_le_mul p).mp hfb
  obtain ⟨x, r, hr, hsub⟩ := hf
  have hb : IsBackwardBounded p K := by
    refine ⟨x, C * r, mul_pos hC hr, fun u hu ↦ ?_⟩
    rw [mem_backwardOpenBall, Metric.AsymmetricNorm.quasiMetric_apply,
      show x - u = -(u - x) by abel]
    have h1 : p (u - x) < r := mem_forwardOpenBall.mp (hsub hu)
    exact (hneg (u - x)).trans_lt (mul_lt_mul_of_pos_left h1 hC)
  exact isAsymmetricBounded_of_isForwardBounded_and_isBackwardBounded ⟨x, r, hr, hsub⟩ hb

/-! ### Forward/backward radius, diametral points, and forward normal structure -/

/-- The forward radius $r_u^f(K) = \sup\{\|v - u| : v \in K\}$ (`\label{radios}`,
`main.tex:445`). -/
def forwardRadius (p : Metric.AsymmetricNorm X) (u : X) (K : Set X) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ K, r = p (v - u)}

theorem forwardRadius_def (p : Metric.AsymmetricNorm X) (u : X) (K : Set X) :
    forwardRadius p u K = sSup {r : ℝ | ∃ v ∈ K, r = p (v - u)} := by rfl

/-- The backward radius $r_u^b(K) = \sup\{\|u - v| : v \in K\}$ (`\label{radios}`,
`main.tex:446`). -/
def backwardRadius (p : Metric.AsymmetricNorm X) (u : X) (K : Set X) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ K, r = p (u - v)}

theorem backwardRadius_def (p : Metric.AsymmetricNorm X) (u : X) (K : Set X) :
    backwardRadius p u K = sSup {r : ℝ | ∃ v ∈ K, r = p (u - v)} := by rfl

theorem forwardRadius_nonneg (p : Metric.AsymmetricNorm X) (u : X) (K : Set X) :
    0 ≤ forwardRadius p u K :=
  Real.sSup_nonneg fun _ ⟨v, _, hr⟩ ↦ hr ▸ p.nonneg (v - u)

theorem le_forwardRadius {p : Metric.AsymmetricNorm X} {K : Set X}
    (hK : IsAsymmetricBounded p K) {u v : X} (hu : u ∈ K) (hv : v ∈ K) :
    p (v - u) ≤ forwardRadius p u K := by
  obtain ⟨M, hM⟩ := isAsymmetricBounded_iff.mp hK
  refine le_csSup ⟨M, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hM u hu w hw

theorem forwardRadius_le_of_forall {p : Metric.AsymmetricNorm X} {K : Set X}
    (hKne : K.Nonempty) {u : X} {M : ℝ} (hM : ∀ v ∈ K, p (v - u) ≤ M) :
    forwardRadius p u K ≤ M := by
  obtain ⟨w, hw⟩ := hKne
  refine csSup_le ⟨p (w - u), w, hw, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hM v hv

theorem forwardRadius_le_asymmetricDiam {p : Metric.AsymmetricNorm X} {K : Set X}
    (hKne : K.Nonempty) (hK : IsAsymmetricBounded p K) {u : X} (hu : u ∈ K) :
    forwardRadius p u K ≤ asymmetricDiam p K :=
  forwardRadius_le_of_forall hKne fun _ hv ↦ le_asymmetricDiam hK hu hv

/-- A point $u \in K$ is *forward diametral* if $r_u^f(K) = \mathrm{Diam}(K)$
(`main.tex:448–451`). -/
def IsForwardDiametralPoint (p : Metric.AsymmetricNorm X) (K : Set X) (u : X) : Prop :=
  u ∈ K ∧ forwardRadius p u K = asymmetricDiam p K

theorem isForwardDiametralPoint_def (p : Metric.AsymmetricNorm X) (K : Set X) (u : X) :
    IsForwardDiametralPoint p K u = (u ∈ K ∧ forwardRadius p u K = asymmetricDiam p K) := by rfl

@[simp] theorem isForwardDiametralPoint_iff {p : Metric.AsymmetricNorm X} {K : Set X} {u : X} :
    IsForwardDiametralPoint p K u ↔ u ∈ K ∧ forwardRadius p u K = asymmetricDiam p K := by
  exact Iff.rfl

/-- A point $u \in K$ is *forward non-diametral* if $r_u^f(K) < \mathrm{Diam}(K)$
(`main.tex:452`). -/
def IsForwardNonDiametralPoint (p : Metric.AsymmetricNorm X) (K : Set X) (u : X) : Prop :=
  u ∈ K ∧ forwardRadius p u K < asymmetricDiam p K

theorem isForwardNonDiametralPoint_def (p : Metric.AsymmetricNorm X) (K : Set X) (u : X) :
    IsForwardNonDiametralPoint p K u =
      (u ∈ K ∧ forwardRadius p u K < asymmetricDiam p K) := by rfl

@[simp] theorem isForwardNonDiametralPoint_iff {p : Metric.AsymmetricNorm X} {K : Set X} {u : X} :
    IsForwardNonDiametralPoint p K u ↔ u ∈ K ∧ forwardRadius p u K < asymmetricDiam p K := by
  exact Iff.rfl

/-- A subset $D \subseteq X$ is *forward diametral* if every point $u \in D$ is forward diametral
in $D$ (`main.tex:454`). -/
def IsForwardDiametralSet (p : Metric.AsymmetricNorm X) (D : Set X) : Prop :=
  ∀ u ∈ D, IsForwardDiametralPoint p D u

theorem isForwardDiametralSet_def (p : Metric.AsymmetricNorm X) (D : Set X) :
    IsForwardDiametralSet p D = ∀ u ∈ D, IsForwardDiametralPoint p D u := by rfl

@[simp] theorem isForwardDiametralSet_iff {p : Metric.AsymmetricNorm X} {D : Set X} :
    IsForwardDiametralSet p D ↔ ∀ u ∈ D, IsForwardDiametralPoint p D u := by exact Iff.rfl

/-- **Definition 4.1** (`\label{sn}`, `main.tex:456–461`): A convex subset $K \subseteq X$ has
*forward normal structure* if every convex bounded subset $H \subseteq K$ with
$\mathrm{Diam}(H) > 0$ contains a forward non-diametral point $u \in H$ (i.e.
$r_u^f(H) < \mathrm{Diam}(H)$). -/
def HasForwardNormalStructure (p : Metric.AsymmetricNorm X) (K : Set X) : Prop :=
  Convex ℝ K ∧ ∀ H ⊆ K, Convex ℝ H → IsAsymmetricBounded p H → 0 < asymmetricDiam p H →
    ∃ u ∈ H, forwardRadius p u H < asymmetricDiam p H

theorem hasForwardNormalStructure_def (p : Metric.AsymmetricNorm X) (K : Set X) :
    HasForwardNormalStructure p K =
      (Convex ℝ K ∧ ∀ H ⊆ K, Convex ℝ H → IsAsymmetricBounded p H → 0 < asymmetricDiam p H →
        ∃ u ∈ H, forwardRadius p u H < asymmetricDiam p H) := by rfl

@[simp] theorem hasForwardNormalStructure_iff {p : Metric.AsymmetricNorm X} {K : Set X} :
    HasForwardNormalStructure p K ↔
      Convex ℝ K ∧ ∀ H ⊆ K, Convex ℝ H → IsAsymmetricBounded p H → 0 < asymmetricDiam p H →
        ∃ u ∈ H, forwardRadius p u H < asymmetricDiam p H := by exact Iff.rfl

/-- Remark following Definition 4.1 (`main.tex:462`): if $K$ has forward normal structure, then
every convex bounded forward diametral subset $D \subseteq K$ is a subsingleton. -/
theorem HasForwardNormalStructure.subsingleton_of_isForwardDiametralSet
    {p : Metric.AsymmetricNorm X} {K D : Set X} (hns : HasForwardNormalStructure p K)
    (hDK : D ⊆ K) (hDconv : Convex ℝ D) (hDb : IsAsymmetricBounded p D)
    (hDdiam : IsForwardDiametralSet p D) : D.Subsingleton := by
  rw [← asymmetricDiam_eq_zero_iff_subsingleton hDb]
  rcases eq_or_lt_of_le (asymmetricDiam_nonneg p D) with h0 | hpos
  · exact h0.symm
  · obtain ⟨u, hu, hlt⟩ := hns.2 D hDK hDconv hDb hpos
    exact ((hDdiam u hu).2 ▸ hlt).false.elim

/-! ### $T$-invariance and minimal $T$-invariant sets -/

/-- A subset $D \subseteq X$ is *$T$-invariant* if $T(D) \subseteq D$ (`main.tex:464`). -/
def IsTInvariant (T : X → X) (D : Set X) : Prop :=
  T '' D ⊆ D

omit [AddCommGroup X] [Module ℝ X] in
theorem isTInvariant_def (T : X → X) (D : Set X) :
    IsTInvariant T D = (T '' D ⊆ D) := by rfl

omit [AddCommGroup X] [Module ℝ X] in
@[simp] theorem isTInvariant_iff {T : X → X} {D : Set X} :
    IsTInvariant T D ↔ T '' D ⊆ D := by exact Iff.rfl

omit [AddCommGroup X] [Module ℝ X] in
theorem isTInvariant_iff_mapsTo {T : X → X} {D : Set X} :
    IsTInvariant T D ↔ Set.MapsTo T D D :=
  Set.image_subset_iff

/-- **Definition 4.2** (`\label{def31}`, `main.tex:466–468`): A nonempty, $f$-closed, convex,
$T$-invariant subset $K \subseteq X$ is *minimal $T$-invariant* if it has no proper nonempty,
$f$-closed, convex, $T$-invariant subset. -/
def IsMinimalTInvariant (p : Metric.AsymmetricNorm X) (T : X → X) (K : Set X) : Prop :=
  K.Nonempty ∧ IsForwardClosed p.quasiMetric K ∧ Convex ℝ K ∧ IsTInvariant T K ∧
    ∀ D ⊆ K, D.Nonempty → IsForwardClosed p.quasiMetric D → Convex ℝ D → IsTInvariant T D → D = K

theorem isMinimalTInvariant_def (p : Metric.AsymmetricNorm X) (T : X → X) (K : Set X) :
    IsMinimalTInvariant p T K =
      (K.Nonempty ∧ IsForwardClosed p.quasiMetric K ∧ Convex ℝ K ∧ IsTInvariant T K ∧
        ∀ D ⊆ K, D.Nonempty → IsForwardClosed p.quasiMetric D → Convex ℝ D →
          IsTInvariant T D → D = K) := by rfl

@[simp] theorem isMinimalTInvariant_iff {p : Metric.AsymmetricNorm X} {T : X → X} {K : Set X} :
    IsMinimalTInvariant p T K ↔
      K.Nonempty ∧ IsForwardClosed p.quasiMetric K ∧ Convex ℝ K ∧ IsTInvariant T K ∧
        ∀ D ⊆ K, D.Nonempty → IsForwardClosed p.quasiMetric D → Convex ℝ D →
          IsTInvariant T D → D = K := by exact Iff.rfl

/-! ### Proposition 4.3: Disproof of literal statement & sharp repair -/

/-- The asymmetric normed space $(\mathbb{R}, \|\cdot|_u)$ is $f$-Banach. -/
theorem isForwardBanach_upperAsymmetricNorm : IsForwardBanach Metric.upperAsymmetricNorm := by
  rw [isForwardBanach_iff, isForwardComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := isForwardCauchy_iff.mp hu 1 zero_lt_one
  refine ⟨u N + 1, forwardConvergesTo_iff_forall_pos.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : max (u n - u N) 0 < 1 := hN N n le_rfl hn
  have hun : u n - u N < 1 := (le_max_left _ _).trans_lt hlt
  change max (u n - (u N + 1)) 0 < ε
  rw [max_eq_right (by linarith)]
  exact hε

private theorem isWeaklyForwardOpen_upperAsymmetricNorm_downward {U : Set ℝ}
    (hU : @IsOpen ℝ (weakForwardTopology Metric.upperAsymmetricNorm) U) :
    ∀ x ∈ U, ∀ y ≤ x, y ∈ U := by
  induction hU with
  | basic U hU =>
    rcases mem_weakForwardBasis.mp hU with ⟨S, x₀, ε, hS, _, rfl⟩
    intro x hx y hyx
    rw [mem_weakForwardNbhd] at hx ⊢
    intro φ hφ
    have hφ1 : 0 ≤ φ 1 := isAsymmetricDual_upperAsymmetricNorm_iff.mp (hS φ hφ)
    have hlin : ∀ t : ℝ, φ t = t * φ 1 := fun t ↦ by
      simpa [smul_eq_mul] using map_smul φ t (1 : ℝ)
    have hle : φ (y - x₀) ≤ φ (x - x₀) := by
      rw [hlin (y - x₀), hlin (x - x₀)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hyx x₀) hφ1
    exact lt_of_le_of_lt hle (hx φ hφ)
  | univ => intro _ _ _ _; trivial
  | inter s t _ _ ihs iht => intro x hx y hyx; exact ⟨ihs x hx.1 y hyx, iht x hx.2 y hyx⟩
  | sUnion S _ ih =>
    rintro x ⟨U, hUS, hxU⟩ y hyx
    exact ⟨U, hUS, ih U hUS x hxU y hyx⟩

/-- Every ray $(-\infty, a]$ is weakly $f$-compact in $(\mathbb{R}, \|\cdot|_u)$. -/
theorem isWeaklyForwardCompact_Iic_upperAsymmetricNorm (a : ℝ) :
    IsWeaklyForwardCompact Metric.upperAsymmetricNorm (Set.Iic a) := by
  let _ : TopologicalSpace ℝ := weakForwardTopology Metric.upperAsymmetricNorm
  rw [isWeaklyForwardCompact_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_Iic.mpr le_rfl))
  refine ⟨{i₀}, fun y hy ↦ ?_⟩
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  exact isWeaklyForwardOpen_upperAsymmetricNorm_downward (hU i₀) a hi₀ y hy

/-- In $(\mathbb{R}, \|\cdot|_u)$, no ray $(-\infty, a]$ contains a nonempty $f$-closed subset. -/
theorem not_exists_nonempty_isForwardClosed_subset_Iic_upperAsymmetricNorm (a : ℝ) :
    ¬ ∃ D ⊆ Set.Iic a, D.Nonempty ∧
        IsForwardClosed Metric.upperAsymmetricNorm.quasiMetric D := by
  rintro ⟨D, hDa, ⟨x, hxD⟩, hDcl⟩
  have hxa : x ≤ a := hDa hxD
  have hconv : ForwardConvergesTo Metric.upperAsymmetricNorm.quasiMetric (fun _ ↦ x) (a + 1) := by
    rw [forwardConvergesTo_iff]
    have heq : (fun _ : ℕ ↦ Metric.upperAsymmetricNorm.quasiMetric (a + 1) x) = fun _ ↦ 0 := by
      ext _
      change max (x - (a + 1)) 0 = 0
      exact max_eq_right (by linarith)
    rw [heq]
    exact tendsto_const_nhds
  have hmem : a + 1 ∈ D := hDcl.mem_of_forwardConvergesTo (fun _ ↦ hxD) hconv
  have hle : a + 1 ≤ a := hDa hmem
  linarith

/-- Counterexample refuting the literal statement of **Proposition 4.3** (`\label{minimal}`,
`main.tex:471–480`): on the $f$-Banach space $(\mathbb{R}, \|\cdot|_u)$, $K = (-\infty, 0]$ is
nonempty, convex, weakly $f$-compact, and invariant under $Tx = x - 1$, yet $K$ contains no
minimal $T$-invariant subset, and the decreasing chain $D_n = (-\infty, -n]$ of nonempty convex
weakly $f$-compact $T$-invariant subsets of $K$ has empty intersection. -/
theorem not_proposition_minimal_in_general :
    IsForwardBanach Metric.upperAsymmetricNorm ∧
    (Set.Iic (0 : ℝ)).Nonempty ∧
    Convex ℝ (Set.Iic (0 : ℝ)) ∧
    IsWeaklyForwardCompact Metric.upperAsymmetricNorm (Set.Iic (0 : ℝ)) ∧
    IsTInvariant (fun x : ℝ ↦ x - 1) (Set.Iic (0 : ℝ)) ∧
    (¬ ∃ D ⊆ Set.Iic (0 : ℝ),
        IsMinimalTInvariant Metric.upperAsymmetricNorm (fun x : ℝ ↦ x - 1) D) ∧
    (∀ n : ℕ, Set.Iic (-(n : ℝ)) ⊆ Set.Iic (0 : ℝ) ∧
      (Set.Iic (-(n : ℝ))).Nonempty ∧
      Convex ℝ (Set.Iic (-(n : ℝ))) ∧
      IsWeaklyForwardCompact Metric.upperAsymmetricNorm (Set.Iic (-(n : ℝ))) ∧
      IsTInvariant (fun x : ℝ ↦ x - 1) (Set.Iic (-(n : ℝ)))) ∧
    (∀ n m : ℕ, n ≤ m → Set.Iic (-(m : ℝ)) ⊆ Set.Iic (-(n : ℝ))) ∧
    (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
  refine ⟨isForwardBanach_upperAsymmetricNorm, ⟨0, le_rfl⟩, convex_Iic 0,
    isWeaklyForwardCompact_Iic_upperAsymmetricNorm 0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change x - 1 ≤ 0
    linarith [Set.mem_Iic.mp hx]
  · rintro ⟨D, hDK, hDmin⟩
    exact not_exists_nonempty_isForwardClosed_subset_Iic_upperAsymmetricNorm 0
      ⟨D, hDK, hDmin.1, hDmin.2.1⟩
  · intro n
    refine ⟨fun x hx ↦ Set.mem_Iic.mpr (by
        linarith [Set.mem_Iic.mp hx, Nat.cast_nonneg (α := ℝ) n]),
      ⟨-(n : ℝ), le_rfl⟩, convex_Iic (-(n : ℝ)),
      isWeaklyForwardCompact_Iic_upperAsymmetricNorm (-(n : ℝ)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change x - 1 ≤ -(n : ℝ)
    linarith [Set.mem_Iic.mp hx]
  · intro n m hnm x hx
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    change x ≤ -(n : ℝ)
    linarith [Set.mem_Iic.mp hx]
  · ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩

/-- Universal negation of the literal statement of **Proposition 4.3** (`\label{minimal}`,
`main.tex:471–480`). -/
theorem not_forall_proposition_minimal :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] (p : Metric.AsymmetricNorm X)
      (K : Set X) (T : X → X), IsForwardBanach p → K.Nonempty → Convex ℝ K →
        IsWeaklyForwardCompact p K → IsTInvariant T K →
          ∃ D ⊆ K, IsMinimalTInvariant p T D) := by
  intro h
  obtain ⟨hban, hne, hconv, hwc, hinv, hnot, _, _, _⟩ := not_proposition_minimal_in_general
  exact hnot (h ℝ Metric.upperAsymmetricNorm (Set.Iic 0) (fun x ↦ x - 1) hban hne hconv hwc hinv)

/-- **Sharp Repair of Proposition 4.3** (`\label{minimal}`, `main.tex:471–480`): if
$f$-convergence implies $b$-convergence in $(X, p)$ and $K \subseteq X$ is nonempty, convex,
weakly $f$-compact, and $T$-invariant, then there exists a minimal $T$-invariant subset
$D \subseteq K$. (Under these hypotheses, $f$-completeness is not required.) -/
theorem exists_minimalTInvariant_of_forwardImpBackward (p : Metric.AsymmetricNorm X)
    (hfb : ForwardImpBackwardConvergence p.quasiMetric) {K : Set X} (hKne : K.Nonempty)
    (hKconv : Convex ℝ K) (hKwc : IsWeaklyForwardCompact p K) {T : X → X}
    (hTK : IsTInvariant T K) : ∃ D ⊆ K, IsMinimalTInvariant p T D := by
  let P : Set (Set X) := {D | D ⊆ K ∧ D.Nonempty ∧ IsForwardClosed p.quasiMetric D ∧
    Convex ℝ D ∧ IsTInvariant T D}
  have hKmem : K ∈ P := ⟨Subset.rfl, hKne, hKwc.isForwardClosed_of_forwardImpBackward hfb,
    hKconv, hTK⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ P, ∀ s ∈ c, lb ⊆ s := by
    intro c hc_sub hc hcne
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun s hs ↦ sInter_subset_of_mem hs⟩
    · obtain ⟨D₀, hD₀⟩ := hcne
      exact (sInter_subset_of_mem hD₀).trans (hc_sub hD₀).1
    · let _ : TopologicalSpace X := weakForwardTopology p
      have _ : Nonempty c := hcne.to_subtype
      have hdir : DirectedOn (· ⊇ ·) c := fun A hA B hB ↦ by
        rcases hc.total hA hB with hAB | hBA
        · exact ⟨A, hA, Subset.rfl, hAB⟩
        · exact ⟨B, hB, hBA, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun D hD ↦ (hc_sub hD).2.1)
        (fun D hD ↦ isWeaklyForwardCompact_iff.mp
          (hKwc.subset_isWeaklyForwardCompact_of_isForwardClosed_of_convex
            (hc_sub hD).1 (hc_sub hD).2.2.1 (hc_sub hD).2.2.2.1))
        (fun D hD ↦ isWeaklyForwardClosed_iff.mp
          ((hc_sub hD).2.2.1.isWeaklyForwardClosed_of_convex (hc_sub hD).2.2.2.1))
    · rw [isForwardClosed_iff]
      let _ : TopologicalSpace X := forwardTopology p.quasiMetric
      exact isClosed_sInter fun D hD ↦ isForwardClosed_iff.mp (hc_sub hD).2.2.1
    · exact convex_sInter fun D hD ↦ (hc_sub hD).2.2.2.1
    · rintro _ ⟨x, hx, rfl⟩ D hD
      exact (hc_sub hD).2.2.2.2 ⟨x, hx D hD, rfl⟩
  obtain ⟨D, hDK, hDmin⟩ := zorn_superset_nonempty P hchain K hKmem
  have hDP : D ∈ P := hDmin.1
  refine ⟨D, hDK, hDP.2.1, hDP.2.2.1, hDP.2.2.2.1, hDP.2.2.2.2,
    fun E hED hEne hEcl hEconv hET ↦ ?_⟩
  have hEP : E ∈ P := ⟨hED.trans hDK, hEne, hEcl, hEconv, hET⟩
  exact Subset.antisymm hED (hDmin.2 hEP hED)

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (`\label{mch}`, `main.tex:482–491`): If $K$ is a minimal $T$-invariant subset of
an asymmetric normed space $(X, p)$, then $K = \mathrm{cl}^f(\mathrm{conv}(T(K)))$. -/
theorem IsMinimalTInvariant.eq_forwardClosure_convexHull_image {p : Metric.AsymmetricNorm X}
    {T : X → X} {K : Set X} (hK : IsMinimalTInvariant p T K) :
    K = forwardClosure p.quasiMetric (convexHull ℝ (T '' K)) := by
  set D : Set X := forwardClosure p.quasiMetric (convexHull ℝ (T '' K)) with hD_def
  have hconv_sub : convexHull ℝ (T '' K) ⊆ K := convexHull_min hK.2.2.2.1 hK.2.2.1
  have hDK : D ⊆ K := by
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    rw [hD_def, forwardClosure_def]
    exact closure_minimal hconv_sub (isForwardClosed_iff.mp hK.2.1)
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hK.1
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    rw [hD_def, forwardClosure_def]
    exact ⟨T x, subset_closure (subset_convexHull ℝ (T '' K) ⟨x, hx, rfl⟩)⟩
  have hDcl : IsForwardClosed p.quasiMetric D := by
    rw [isForwardClosed_iff, hD_def, forwardClosure_def]
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    exact isClosed_closure
  have hDconv : Convex ℝ D := Convex.forwardClosure p (convex_convexHull ℝ (T '' K))
  have hDT : IsTInvariant T D := by
    rw [isTInvariant_iff]
    refine (Set.image_mono hDK).trans ?_
    let _ : TopologicalSpace X := forwardTopology p.quasiMetric
    rw [hD_def, forwardClosure_def]
    exact (subset_convexHull ℝ (T '' K)).trans subset_closure
  exact (hK.2.2.2.2 D hDK hDne hDcl hDconv hDT).symm

end Papers.arxiv_2305_08856

end
