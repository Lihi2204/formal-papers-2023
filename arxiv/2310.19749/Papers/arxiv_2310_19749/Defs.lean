module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Simultaneous perturbed minimization of a convergent sequence of functions",
   arXiv:2310.19749, https://arxiv.org/abs/2310.19749, DOI:
   https://doi.org/10.1080/02331934.2024.2386112. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.TychonoffWellPosedness

/-!
# Core Definitions for Simultaneous Perturbed Minimization

Metric infimal envelopes `closedBallInf`, approximate minimization sets `epsMinimaSet`, and the
pointwise and uniform-envelope convergence conditions `ConvergesCond1` and `ConvergesCond2`,
together with extended-real sublevel inclusion lemmas for sums.

## Main declarations

- `Papers.arxiv_2310_19749.closedBallInf`: closed-ball infimal envelope
  $f_\varepsilon(x) = \inf \{f(y) : d(y, x) \le \varepsilon\}$.
- `Papers.arxiv_2310_19749.epsMinimaSet`: $\varepsilon$-minima set
  $\Omega_f(\varepsilon) = \{x \in X : f(x) \le \inf_X f + \varepsilon\}$.
- `Papers.arxiv_2310_19749.ConvergesCond1`: pointwise convergence $\lim_{n\to\infty} f_n(x) =
  f_\infty(x)$.
- `Papers.arxiv_2310_19749.ConvergesCond2`: lower envelope convergence
  $\forall \varepsilon > 0,\, \exists N,\, \forall n \ge N,\,
  f_n \ge (f_\infty)_\varepsilon - \varepsilon$.
- `Papers.arxiv_2310_19749.epsMinimaSet_add_subset`: sublevel inclusion for sums when the
  $\delta$-minima sets intersect.

## Source correspondence

- `main.tex`: Section 1 (`\eqref{eq:cond-1}`, `\eqref{eq:cond-2}`,
  definition of $f_\varepsilon$), Section 2 (`\Omega_f(\varepsilon)`),
  Section 3 (`\eqref{eq:new-lema4}`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_19749

open VariationalAnalysis

section ERealHelpers

private lemma ereal_coe_add_coe (a b : ℝ) : ((a + b : ℝ) : EReal) = (a : EReal) + (b : EReal) :=
  EReal.coe_add a b

private lemma ereal_sub_coe_le_iff {a b : EReal} (c : ℝ) :
    a - (c : EReal) ≤ b ↔ a ≤ b + (c : EReal) := by
  induction a with
  | bot => simp
  | coe r =>
    induction b with
    | bot => simp [← EReal.coe_sub]
    | coe s =>
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | top => simp
  | top => simp

private lemma ereal_le_add_coe_of_nonneg {a : EReal} {ε : ℝ} (hε : 0 ≤ ε) :
    a ≤ a + (ε : EReal) := by
  induction a with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  | top => simp

end ERealHelpers

section ClosedBallInf

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-ball infimal envelope $f_\varepsilon(x) := \inf\{f(y) : d(y, x) \le \varepsilon\}$ for
`f : X → EReal` and radius `ε : ℝ`. -/
noncomputable def closedBallInf (f : X → EReal) (ε : ℝ) (x : X) : EReal :=
  ⨅ y : Metric.closedBall x ε, f y.1

/-- Definitional unfolding of `closedBallInf`. -/
theorem closedBallInf_def (f : X → EReal) (ε : ℝ) (x : X) :
    closedBallInf f ε x = ⨅ y : Metric.closedBall x ε, f y.1 :=
  rfl

/-- Any point in `Metric.closedBall x ε` bounds `closedBallInf f ε x` from above. -/
theorem closedBallInf_le_of_dist_le {f : X → EReal} {ε : ℝ} {x y : X} (hy : dist y x ≤ ε) :
    closedBallInf f ε x ≤ f y := by
  rw [closedBallInf_def]
  exact iInf_le (fun z : Metric.closedBall x ε ↦ f z.1) ⟨y, Metric.mem_closedBall.mpr hy⟩

/-- When `0 ≤ ε`, `closedBallInf f ε x ≤ f x`. -/
theorem closedBallInf_le_self {f : X → EReal} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    closedBallInf f ε x ≤ f x :=
  closedBallInf_le_of_dist_le (by simpa [dist_self] using hε)

/-- The global infimum bounds `closedBallInf f ε x` from below. -/
theorem iInf_le_closedBallInf (f : X → EReal) (ε : ℝ) (x : X) :
    ⨅ y, f y ≤ closedBallInf f ε x := by
  rw [closedBallInf_def]
  exact le_iInf fun y ↦ iInf_le f y.1

/-- `closedBallInf f · x` is antitone in the radius `ε`. -/
theorem closedBallInf_antitone_radius {f : X → EReal} {δ ε : ℝ} (hδε : δ ≤ ε) (x : X) :
    closedBallInf f ε x ≤ closedBallInf f δ x := by
  rw [closedBallInf_def, closedBallInf_def]
  refine le_iInf fun y ↦ ?_
  have hy : y.1 ∈ Metric.closedBall x ε := Metric.closedBall_subset_closedBall hδε y.2
  exact iInf_le (fun z : Metric.closedBall x ε ↦ f z.1) ⟨y.1, hy⟩

/-- If `f` is real-bounded below, then so is `closedBallInf f ε`. -/
theorem isRealBoundedBelow_closedBallInf {f : X → EReal} (hf : IsRealBoundedBelow f) (ε : ℝ) :
    IsRealBoundedBelow (closedBallInf f ε) := by
  obtain ⟨m, hm⟩ := hf
  exact ⟨m, fun x ↦ (le_iInf hm).trans (iInf_le_closedBallInf f ε x)⟩

/-- If `f` is finitely proper and `0 ≤ ε`, then `closedBallInf f ε` is finitely proper
and real-bounded below whenever `f` is real-bounded below. -/
theorem isFiniteProper_closedBallInf {f : X → EReal} (hf_prop : IsFiniteProper f)
    (hf_bdd : IsRealBoundedBelow f) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFiniteProper (closedBallInf f ε) := by
  obtain ⟨x₀, hx₀⟩ := hf_prop
  refine ⟨x₀, (isRealBoundedBelow_closedBallInf hf_bdd ε).ne_bot x₀, ?_⟩
  exact ne_top_of_le_ne_top hx₀.2 (closedBallInf_le_self hε x₀)

/-- If `closedBallInf f ε x < a`, there is `y` with `dist y x ≤ ε` and `f y < a`. -/
theorem exists_dist_le_and_lt_of_closedBallInf_lt {f : X → EReal} {ε : ℝ} {x : X} {a : EReal}
    (hlt : closedBallInf f ε x < a) :
    ∃ y : X, dist y x ≤ ε ∧ f y < a := by
  rw [closedBallInf_def, iInf_lt_iff] at hlt
  obtain ⟨y, hy⟩ := hlt
  exact ⟨y.1, Metric.mem_closedBall.mp y.2, hy⟩

/-- Upper shift of `closedBallInf` when adding a real function `g : X → ℝ` whose variation on
`Metric.closedBall x δ` is bounded by `η`. -/
theorem closedBallInf_add_real_le {f : X → EReal} {g : X → ℝ} {δ η : ℝ} {x : X}
    (hg : ∀ y : X, dist y x ≤ δ → g y ≤ g x + η) :
    closedBallInf (fun y ↦ f y + (g y : EReal)) δ x ≤
      closedBallInf f δ x + (g x : EReal) + (η : EReal) := by
  rw [closedBallInf_def, closedBallInf_def]
  have hrhs : (⨅ y : Metric.closedBall x δ, f y.1) + (g x : EReal) + (η : EReal) =
      (⨅ y : Metric.closedBall x δ, f y.1) + ((g x + η : ℝ) : EReal) := by
    rw [add_assoc, ereal_coe_add_coe]
  rw [hrhs]
  rw [← ereal_sub_coe_le_iff]
  refine le_iInf fun y ↦ (ereal_sub_coe_le_iff (g x + η)).mpr ?_
  have hle : f y.1 + (g y.1 : EReal) ≤ f y.1 + ((g x + η : ℝ) : EReal) :=
    add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (hg y.1 (Metric.mem_closedBall.mp y.2)))
  exact (iInf_le (fun z : Metric.closedBall x δ ↦ f z.1 + (g z.1 : EReal)) y).trans hle

end ClosedBallInf

section EpsMinimaSet

variable {X : Type*}

/-- The set of $\varepsilon$-minima $\Omega_f(\varepsilon) := \{x \in X : f(x) \le \inf_X f +
\varepsilon\}$ of a functional `f : X → EReal`. -/
def epsMinimaSet (f : X → EReal) (ε : ℝ) : Set X :=
  {x : X | f x ≤ (⨅ y, f y) + (ε : EReal)}

/-- Definitional unfolding of `epsMinimaSet`. -/
theorem epsMinimaSet_def (f : X → EReal) (ε : ℝ) :
    epsMinimaSet f ε = {x : X | f x ≤ (⨅ y, f y) + (ε : EReal)} :=
  rfl

/-- Membership characterization for `epsMinimaSet`. -/
@[simp, grind =]
theorem mem_epsMinimaSet {f : X → EReal} {ε : ℝ} {x : X} :
    x ∈ epsMinimaSet f ε ↔ f x ≤ (⨅ y, f y) + (ε : EReal) :=
  Iff.rfl

/-- Monotonicity of `epsMinimaSet f ε` in `ε`. -/
theorem epsMinimaSet_mono {f : X → EReal} {μ ε : ℝ} (hμε : μ ≤ ε) :
    epsMinimaSet f μ ⊆ epsMinimaSet f ε := by
  intro x hx
  rw [mem_epsMinimaSet] at hx ⊢
  exact hx.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hμε))

/-- Every global minimizer belongs to `epsMinimaSet f ε` whenever `0 ≤ ε`. -/
theorem mem_epsMinimaSet_of_isMinOn {f : X → EReal} {x₀ : X} {ε : ℝ}
    (hmin : IsMinOn f univ x₀) (hε : 0 ≤ ε) : x₀ ∈ epsMinimaSet f ε := by
  rw [mem_epsMinimaSet]
  have hle : f x₀ ≤ ⨅ y, f y := le_iInf fun y ↦ hmin (mem_univ y)
  exact hle.trans (ereal_le_add_coe_of_nonneg hε)

/-- When `f` is finitely proper and real-bounded below and `0 < ε`, `epsMinimaSet f ε` is
nonempty. -/
theorem epsMinimaSet_nonempty {f : X → EReal} (hf_prop : IsFiniteProper f)
    (hf_bdd : IsRealBoundedBelow f) {ε : ℝ} (hε : 0 < ε) :
    (epsMinimaSet f ε).Nonempty := by
  let m : ℝ := (⨅ y, f y).toReal
  have hm : (m : EReal) = ⨅ y, f y := coe_toReal_iInf hf_prop hf_bdd
  have hlt : ⨅ y, f y < (⨅ y, f y) + (ε : EReal) := by
    rw [← hm, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
  exact ⟨x, hx.le⟩

/-- When `f` is lower semicontinuous, every sublevel `epsMinimaSet f ε` is closed. -/
theorem isClosed_epsMinimaSet [TopologicalSpace X] {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (ε : ℝ) : IsClosed (epsMinimaSet f ε) :=
  hf_lsc.isClosed_preimage ((⨅ y, f y) + (ε : EReal))

/-- If a real-valued function `g : X → ℝ` has total oscillation bounded by `ε` on `X`, then
`epsMinimaSet (fun x ↦ (g x : EReal)) ε = univ`. -/
theorem epsMinimaSet_real_eq_univ_of_sub_le {g : X → ℝ} {ε : ℝ}
    (hosc : ∀ x y : X, g x - g y ≤ ε) :
    epsMinimaSet (fun x ↦ (g x : EReal)) ε = univ := by
  ext x
  simp only [mem_epsMinimaSet, mem_univ, iff_true]
  rw [← ereal_sub_coe_le_iff]
  refine le_iInf fun y ↦ ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith [hosc x y]

/-- If `f, g : X → EReal` are real-bounded below and their $\delta$-minima sets intersect for
`0 < δ`, then any $\delta$-minimizer of `f + g` belongs to both $3\delta$-minima sets (under
properness of `f` and `g`, which ensures finite global infima). -/
theorem epsMinimaSet_add_subset {f g : X → EReal} (hf_prop : IsFiniteProper f)
    (hf_bdd : IsRealBoundedBelow f) (hg_prop : IsFiniteProper g) (hg_bdd : IsRealBoundedBelow g)
    {δ : ℝ} (hδ : 0 < δ) (hne : (epsMinimaSet f δ ∩ epsMinimaSet g δ).Nonempty) :
    epsMinimaSet (fun x ↦ f x + g x) δ ⊆ epsMinimaSet f (3 * δ) ∩ epsMinimaSet g (3 * δ) := by
  have hδ0 : 0 ≤ δ := hδ.le
  obtain ⟨z, hzf, hzg⟩ := hne
  rw [mem_epsMinimaSet] at hzf hzg
  let mf : ℝ := (⨅ y, f y).toReal
  let mg : ℝ := (⨅ y, g y).toReal
  have hmf : (mf : EReal) = ⨅ y, f y := coe_toReal_iInf hf_prop hf_bdd
  have hmg : (mg : EReal) = ⨅ y, g y := coe_toReal_iInf hg_prop hg_bdd
  have hfz_top : f z ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff, ← hmf, ← EReal.coe_add] at hzf
    exact EReal.coe_ne_top _ hzf
  have hgz_top : g z ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff, ← hmg, ← EReal.coe_add] at hzg
    exact EReal.coe_ne_top _ hzg
  have hz_fg : f z + g z ≤ (mf : EReal) + (mg : EReal) + ((2 * δ : ℝ) : EReal) := by
    have h1 : f z + g z ≤ ((mf + δ : ℝ) : EReal) + ((mg + δ : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_add, hmf, hmg]
      exact add_le_add hzf hzg
    refine h1.trans_eq ?_
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  have hinf_fg : ⨅ y, (f y + g y) ≤ (mf : EReal) + (mg : EReal) + ((2 * δ : ℝ) : EReal) :=
    (iInf_le (fun y ↦ f y + g y) z).trans hz_fg
  intro x hx
  rw [mem_epsMinimaSet] at hx
  have hx_bound : f x + g x ≤ (mf : EReal) + (mg : EReal) + ((3 * δ : ℝ) : EReal) := by
    have h1 : f x + g x ≤ ((mf + mg + 2 * δ : ℝ) : EReal) + (δ : EReal) := by
      refine hx.trans (add_le_add ?_ le_rfl)
      refine hinf_fg.trans_eq ?_
      rw [← EReal.coe_add, ← EReal.coe_add]
    refine h1.trans_eq ?_
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  have hfx_top : f x ≠ ⊤ := by
    intro htop
    have hgx_bot : g x ≠ ⊥ := hg_bdd.ne_bot x
    rw [htop, EReal.top_add_of_ne_bot hgx_bot, top_le_iff, ← EReal.coe_add, ← EReal.coe_add]
      at hx_bound
    exact EReal.coe_ne_top _ hx_bound
  have hgx_top : g x ≠ ⊤ := by
    intro htop
    have hfx_bot : f x ≠ ⊥ := hf_bdd.ne_bot x
    rw [htop, EReal.add_top_of_ne_bot hfx_bot, top_le_iff, ← EReal.coe_add, ← EReal.coe_add]
      at hx_bound
    exact EReal.coe_ne_top _ hx_bound
  have hx_real : (f x).toReal + (g x).toReal ≤ mf + mg + 3 * δ := by
    have hfx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hfx_top (hf_bdd.ne_bot x)
    have hgx_coe : ((g x).toReal : EReal) = g x := EReal.coe_toReal hgx_top (hg_bdd.ne_bot x)
    rw [← hfx_coe, ← hgx_coe, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hx_bound
    exact hx_bound
  have hmf_le : mf ≤ (f x).toReal := by
    rw [← EReal.coe_le_coe_iff, hmf, EReal.coe_toReal hfx_top (hf_bdd.ne_bot x)]
    exact iInf_le f x
  have hmg_le : mg ≤ (g x).toReal := by
    rw [← EReal.coe_le_coe_iff, hmg, EReal.coe_toReal hgx_top (hg_bdd.ne_bot x)]
    exact iInf_le g x
  refine ⟨?_, ?_⟩
  · rw [mem_epsMinimaSet, ← hmf, ← EReal.coe_toReal hfx_top (hf_bdd.ne_bot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hδ0]
  · rw [mem_epsMinimaSet, ← hmg, ← EReal.coe_toReal hgx_top (hg_bdd.ne_bot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hδ0]

/-- Specialization of `epsMinimaSet_add_subset` where the second summand is a bounded-below real
function `g : X → ℝ` (automatically proper whenever `X` is nonempty). -/
theorem epsMinimaSet_add_real_subset {f : X → EReal} {g : X → ℝ}
    (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    (hg_bdd : IsRealBoundedBelow fun x ↦ (g x : EReal)) {δ : ℝ} (hδ : 0 < δ)
    (hne : (epsMinimaSet f δ ∩ epsMinimaSet (fun x ↦ (g x : EReal)) δ).Nonempty) :
    epsMinimaSet (fun x ↦ f x + (g x : EReal)) δ ⊆
      epsMinimaSet f (3 * δ) ∩ epsMinimaSet (fun x ↦ (g x : EReal)) (3 * δ) := by
  have hg_prop : IsFiniteProper (fun x ↦ (g x : EReal)) :=
    ⟨hne.some, EReal.coe_ne_bot (g hne.some), EReal.coe_ne_top (g hne.some)⟩
  exact epsMinimaSet_add_subset hf_prop hf_bdd hg_prop hg_bdd hδ hne

end EpsMinimaSet

section ConvergenceConditions

variable {X : Type*}

/-- Pointwise convergence condition $\lim_{n\to\infty} f_n(x) = f_\infty(x)$ for all $x \in X$. -/
def ConvergesCond1 (f : ℕ → X → EReal) (fInf : X → EReal) : Prop :=
  ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (fInf x))

/-- Definitional unfolding of `ConvergesCond1`. -/
theorem convergesCond1_def (f : ℕ → X → EReal) (fInf : X → EReal) :
    ConvergesCond1 f fInf = ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (fInf x)) :=
  rfl

/-- Equivalence characterization for `ConvergesCond1`. -/
@[simp, grind =]
theorem convergesCond1_iff {f : ℕ → X → EReal} {fInf : X → EReal} :
    ConvergesCond1 f fInf ↔ ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (fInf x)) :=
  Iff.rfl

/-- Adding a fixed real function `g : X → ℝ` preserves `ConvergesCond1`. -/
theorem ConvergesCond1.add_real {f : ℕ → X → EReal} {fInf : X → EReal}
    (h1 : ConvergesCond1 f fInf) (g : X → ℝ) :
    ConvergesCond1 (fun n x ↦ f n x + (g x : EReal)) (fun x ↦ fInf x + (g x : EReal)) := by
  intro x
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (fInf x, (g x : EReal)) :=
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot (g x))) (.inr (EReal.coe_ne_top (g x)))
  exact hcont.tendsto.comp ((h1 x).prodMk_nhds tendsto_const_nhds)

/-- Uniform lower-envelope convergence condition
$\forall \varepsilon > 0,\, \exists N \in \mathbb{N},\, \forall n \ge N,\, \forall x \in X,\,
(f_\infty)_\varepsilon(x) - \varepsilon \le f_n(x)$. -/
def ConvergesCond2 [PseudoMetricSpace X] (f : ℕ → X → EReal) (fInf : X → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, closedBallInf fInf ε x - (ε : EReal) ≤ f n x

/-- Definitional unfolding of `ConvergesCond2`. -/
theorem convergesCond2_def [PseudoMetricSpace X] (f : ℕ → X → EReal) (fInf : X → EReal) :
    ConvergesCond2 f fInf =
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, closedBallInf fInf ε x - (ε : EReal) ≤ f n x :=
  rfl

/-- Equivalence characterization for `ConvergesCond2`. -/
@[simp, grind =]
theorem convergesCond2_iff [PseudoMetricSpace X] {f : ℕ → X → EReal} {fInf : X → EReal} :
    ConvergesCond2 f fInf ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, closedBallInf fInf ε x - (ε : EReal) ≤ f n x :=
  Iff.rfl

end ConvergenceConditions

end Papers.arxiv_2310_19749
