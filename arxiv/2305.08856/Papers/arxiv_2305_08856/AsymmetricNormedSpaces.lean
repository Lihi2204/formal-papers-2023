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

public import Papers.arxiv_2305_08856.AsymmetricSpaces
public import Mathlib.Analysis.Convex.Basic

/-!
# Section 3 (Part 1): Asymmetric Normed Spaces, $f$-Banach Spaces, and Lipschitz Mapping Classes

This module formalizes the first part of Section 3 (`\label{Sec3}`, `main.tex:288–357`) of
L. Benítez-Babilonia, R. Felipe, and L. Rubio, *Some results of fixed point of non-expansive
mappings on asymmetric spaces* (`arXiv:2305.08856v1`) on top of the canonical shared carrier
`Metric.AsymmetricNorm` from `PaperLib.Topology.QuasiMetric.Basic`.

## Main definitions and results

- `IsAsymmetricNorm` (`\label{NA}`, `main.tex:292–301`): Asymmetric norm axioms AN1–AN4 on a real
  vector space and bridge to `Metric.AsymmetricNorm`.
- `examplePlanarAsymmetricNorm`, `exampleUpperAsymmetricNorm` (`\label{NAE!}`,
  `main.tex:302–312`): Example 3.2 ($\|(x, y)| = \max\{0, y - x, y + x\}$ on $\mathbb{R}^2$) and
  Example 3.3 ($\|x|_u = x \vee 0 = \max\{x, 0\}$ on $\mathbb{R}$, identified with
  `Metric.upperAsymmetricNorm`).
- `forwardNormDist`, `backwardNormDist`, `IsForwardBanach`, `IsBackwardBanach` (`\label{BAsim}`,
  `main.tex:313–316`): Induced asymmetric distances $d(x, y) = \|y - x|$ (`p.quasiMetric`) and
  $\hat{d}(x, y) = \|x - y|$, $f$-Banach and $b$-Banach spaces, convexity of $f$-closures, and
  multiplicative characterization of `ForwardImpBackwardConvergence p.quasiMetric`.
- `IsForwardLipschitzWith`, `IsForwardLipschitz`, `forwardLipschitzConst`,
  `IsBackwardLipschitzWith`, `IsBackwardLipschitz`, `backwardLipschitzConst`,
  `IsForwardNonexpansive`, `IsBackwardNonexpansive`, `IsForwardContraction`,
  `IsBackwardContraction`, `IsForwardShrinkage`, `IsBackwardShrinkage` (`\label{df2}`,
  `main.tex:319–344`): Definition 3.5 mapping classes and their Lipschitz-constant
  characterizations.
- `exampleDistD1`, `exampleAsymmetricNormD1`, `exampleMapHalf`,
  `isForwardContraction_exampleMapHalf`, `not_isBackwardContraction_exampleMapHalf` (`\label{daa1}`,
  `main.tex:346–355`): Example 3.6 and its underlying strictly asymmetric $f$-Banach norm on
  $\mathbb{R}$.
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace PaperLib

namespace Papers.arxiv_2305_08856

variable {X : Type*}

/-! ### Section 3.0: Asymmetric normed spaces, Examples 3.2 & 3.3, and $f$- and $b$-Banach spaces -/

section AsymmetricNorms

variable [AddCommGroup X] [Module ℝ X]

/-- **Definition 3.1** (`\label{NA}`, `main.tex:292–301`): A function $p : X \to \mathbb{R}$ on a
real vector space $X$ is an *asymmetric norm* if it satisfies:
- AN1: $p(x) \ge 0$ for all $x \in X$;
- AN2: $p(x) = 0 \wedge p(-x) = 0 \iff x = 0$ for all $x \in X$;
- AN3: $p(\lambda \cdot x) = \lambda \, p(x)$ for all $\lambda \ge 0$ and $x \in X$;
- AN4: $p(x + y) \le p(x) + p(y)$ for all $x, y \in X$.
This coincides with the canonical shared carrier `Metric.AsymmetricNorm X`. -/
def IsAsymmetricNorm (p : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ p x) ∧
  (∀ x : X, (p x = 0 ∧ p (-x) = 0) ↔ x = 0) ∧
  (∀ (r : ℝ), 0 ≤ r → ∀ x : X, p (r • x) = r * p x) ∧
  (∀ x y : X, p (x + y) ≤ p x + p y)

theorem isAsymmetricNorm_def (p : X → ℝ) :
    IsAsymmetricNorm p =
      ((∀ x : X, 0 ≤ p x) ∧
        (∀ x : X, (p x = 0 ∧ p (-x) = 0) ↔ x = 0) ∧
        (∀ (r : ℝ), 0 ≤ r → ∀ x : X, p (r • x) = r * p x) ∧
        (∀ x y : X, p (x + y) ≤ p x + p y)) := by rfl

/-- Every canonical `Metric.AsymmetricNorm X` satisfies `IsAsymmetricNorm`. -/
theorem isAsymmetricNorm_coe (p : Metric.AsymmetricNorm X) :
    IsAsymmetricNorm (p : X → ℝ) :=
  ⟨p.nonneg,
    fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ p.eq_zero_of_eq_zero h1 h2,
      fun hx ↦ by subst hx; simp⟩,
    fun _ hr x ↦ p.map_smul_of_nonneg hr x,
    p.map_add_le⟩

/-- Construct a canonical `Metric.AsymmetricNorm X` from any function satisfying
`IsAsymmetricNorm`. -/
def IsAsymmetricNorm.toAsymmetricNorm {p : X → ℝ} (hp : IsAsymmetricNorm p) :
    Metric.AsymmetricNorm X where
  toFun := p
  nonneg' := hp.1
  eq_zero_of_eq_zero' x hx hnx := (hp.2.1 x).mp ⟨hx, hnx⟩
  smul_nonneg' := hp.2.2.1
  add_le' := hp.2.2.2

@[simp]
theorem IsAsymmetricNorm.toAsymmetricNorm_apply {p : X → ℝ} (hp : IsAsymmetricNorm p) (x : X) :
    hp.toAsymmetricNorm x = p x := by rfl

/-- The forward asymmetric distance $d(x, y) = \|y - x|$ induced by an asymmetric norm
(`main.tex:313`), coinciding with `p.quasiMetric`. -/
def forwardNormDist (p : Metric.AsymmetricNorm X) (x y : X) : ℝ :=
  p.quasiMetric x y

theorem forwardNormDist_def (p : Metric.AsymmetricNorm X) :
    forwardNormDist p = p.quasiMetric := by rfl

@[simp]
theorem forwardNormDist_apply (p : Metric.AsymmetricNorm X) (x y : X) :
    forwardNormDist p x y = p (y - x) := by rfl

/-- The backward asymmetric distance $\hat{d}(x, y) = \|x - y|$ induced by an asymmetric norm
(`main.tex:313`), coinciding with `QuasiUniformity.dualPremetric p.quasiMetric`. -/
def backwardNormDist (p : Metric.AsymmetricNorm X) (x y : X) : ℝ :=
  QuasiUniformity.dualPremetric p.quasiMetric x y

theorem backwardNormDist_def (p : Metric.AsymmetricNorm X) :
    backwardNormDist p = QuasiUniformity.dualPremetric p.quasiMetric := by rfl

@[simp]
theorem backwardNormDist_apply (p : Metric.AsymmetricNorm X) (x y : X) :
    backwardNormDist p x y = p (x - y) := by rfl

/-- **Definition 3.4** (`\label{BAsim}`, `main.tex:314–316`): The asymmetric normed space
$(X, \|\cdot|)$ is *$f$-Banach* if it is $f$-complete in $d(x, y) = \|y - x|$. -/
def IsForwardBanach (p : Metric.AsymmetricNorm X) : Prop :=
  IsForwardComplete p.quasiMetric

theorem isForwardBanach_def (p : Metric.AsymmetricNorm X) :
    IsForwardBanach p = IsForwardComplete p.quasiMetric := by rfl

@[simp]
theorem isForwardBanach_iff {p : Metric.AsymmetricNorm X} :
    IsForwardBanach p ↔ IsForwardComplete p.quasiMetric := by exact Iff.rfl

/-- **Definition 3.4** (`\label{BAsim}`, `main.tex:314–316`): The asymmetric normed space
$(X, \|\cdot|)$ is *$b$-Banach* if it is $b$-complete in $\hat{d}(x, y) = \|x - y|$. -/
def IsBackwardBanach (p : Metric.AsymmetricNorm X) : Prop :=
  IsBackwardComplete (backwardNormDist p)

theorem isBackwardBanach_def (p : Metric.AsymmetricNorm X) :
    IsBackwardBanach p = IsBackwardComplete (backwardNormDist p) := by rfl

@[simp]
theorem isBackwardBanach_iff {p : Metric.AsymmetricNorm X} :
    IsBackwardBanach p ↔ IsBackwardComplete (backwardNormDist p) := by exact Iff.rfl

/-- Subadditivity of an asymmetric norm over a finite convex combination:
$p(\sum_{i \in s} w_i \cdot v_i) \le \sum_{i \in s} w_i \, p(v_i)$ whenever $w_i \ge 0$. -/
theorem asymmetricNorm_sum_smul_le {ι : Type*} (p : Metric.AsymmetricNorm X) (s : Finset ι)
    (w : ι → ℝ) (v : ι → X) (hw : ∀ i ∈ s, 0 ≤ w i) :
    p (∑ i ∈ s, w i • v i) ≤ ∑ i ∈ s, w i * p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    calc p (w a • v a + ∑ i ∈ s, w i • v i)
        ≤ p (w a • v a) + p (∑ i ∈ s, w i • v i) := p.map_add_le _ _
      _ = w a * p (v a) + p (∑ i ∈ s, w i • v i) := by rw [p.map_smul_of_nonneg hwa]
      _ ≤ w a * p (v a) + ∑ i ∈ s, w i * p (v i) := add_le_add_right (ih hws) _

/-- In any asymmetric normed space $(X, p)$, the $f$-closure $\mathrm{cl}^f(K)$ of a convex subset
$K \subseteq X$ is convex (`main.tex:486`). -/
theorem Convex.forwardClosure (p : Metric.AsymmetricNorm X) {K : Set X} (hK : Convex ℝ K) :
    Convex ℝ (forwardClosure p.quasiMetric K) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_forwardClosure_iff] at hx₁ hx₂ ⊢
  intro ε hε
  obtain ⟨y₁, hy₁K, hy₁⟩ := hx₁ ε hε
  obtain ⟨y₂, hy₂K, hy₂⟩ := hx₂ ε hε
  refine ⟨a • y₁ + b • y₂, hK hy₁K hy₂K ha hb hab, ?_⟩
  change p ((a • y₁ + b • y₂) - (a • x₁ + b • x₂)) < ε
  have heq : (a • y₁ + b • y₂) - (a • x₁ + b • x₂) = a • (y₁ - x₁) + b • (y₂ - x₂) := by
    rw [smul_sub, smul_sub, add_sub_add_comm]
  rw [heq]
  calc p (a • (y₁ - x₁) + b • (y₂ - x₂))
      ≤ p (a • (y₁ - x₁)) + p (b • (y₂ - x₂)) := p.map_add_le _ _
    _ = a * p (y₁ - x₁) + b * p (y₂ - x₂) := by
        rw [p.map_smul_of_nonneg ha, p.map_smul_of_nonneg hb]
    _ < a * ε + b * ε := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hy₂
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy₁ hapos)
            (mul_le_mul_of_nonneg_left hy₂.le hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- In an asymmetric normed space $(X, p)$, $f$-convergence implies $b$-convergence if and only if
there exists a constant $C > 0$ such that $p(-z) \le C \, p(z)$ for all $z \in X$. -/
theorem forwardImpBackwardConvergence_iff_exists_neg_le_mul (p : Metric.AsymmetricNorm X) :
    ForwardImpBackwardConvergence p.quasiMetric ↔
      ∃ C > 0, ∀ z : X, p (-z) ≤ C * p z := by
  constructor
  · intro hfb
    by_contra! h
    have hex : ∀ n : ℕ, ∃ w : X, ((n : ℝ) + 1) * p w < p (-w) := fun n ↦
      h ((n : ℝ) + 1) (by positivity)
    choose w hw using hex
    let z : ℕ → X := fun n ↦ (p (-w n))⁻¹ • w n
    have hpw_pos : ∀ n : ℕ, 0 < p (-w n) := fun n ↦
      lt_of_le_of_lt (mul_nonneg (by positivity) (p.nonneg (w n))) (hw n)
    have hzf : ForwardConvergesTo p.quasiMetric z 0 := by
      rw [forwardConvergesTo_iff_forall_pos]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      change p (z n - 0) < ε
      rw [sub_zero]
      have hpos : 0 < p (-w n) := hpw_pos n
      have hzn : p (z n) = (p (-w n))⁻¹ * p (w n) :=
        p.map_smul_of_nonneg (inv_nonneg.mpr hpos.le) (w n)
      have hlt : (p (-w n))⁻¹ * p (w n) < 1 / ((n : ℝ) + 1) := by
        rw [inv_mul_lt_iff₀ hpos, mul_one_div, lt_div_iff₀ (by positivity), mul_comm]
        exact hw n
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    have hzb := backwardConvergesTo_iff_forall_pos.mp
      (forwardImpBackwardConvergence_iff.mp hfb z 0 hzf) (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := hzb
    have hN' : p (0 - z N) < 1 / 2 := hN N le_rfl
    have hpos : 0 < p (-w N) := hpw_pos N
    have hone : p (0 - z N) = 1 := by
      rw [zero_sub, show -z N = (p (-w N))⁻¹ • (-w N) by simp [z, smul_neg],
        p.map_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    linarith
  · rintro ⟨C, hC, hle⟩
    rw [forwardImpBackwardConvergence_iff]
    intro x x₀ hx
    rw [forwardConvergesTo_iff_forall_pos] at hx
    rw [backwardConvergesTo_iff_forall_pos]
    intro ε hε
    obtain ⟨N, hN⟩ := hx (ε / C) (div_pos hε hC)
    refine ⟨N, fun n hn ↦ ?_⟩
    change p (x₀ - x n) < ε
    have hneg : p (x₀ - x n) = p (-(x n - x₀)) := by rw [neg_sub]
    rw [hneg]
    calc p (-(x n - x₀)) ≤ C * p (x n - x₀) := hle (x n - x₀)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

end AsymmetricNorms

/-! ### Examples 3.2 and 3.3 -/

/-- **Example 3.2** (`\label{NAE!}`, `main.tex:302–304`): The asymmetric norm
$\|(x, y)| = \max\{0, y - x, y + x\}$ on $\mathbb{R} \times \mathbb{R}$. -/
def examplePlanarAsymmetricNorm : Metric.AsymmetricNorm (ℝ × ℝ) where
  toFun v := max 0 (max (v.2 - v.1) (v.2 + v.1))
  nonneg' _ := le_max_left 0 _
  eq_zero_of_eq_zero' v hv hnv := by
    have h1 : v.2 - v.1 ≤ 0 :=
      (le_max_left _ _).trans ((le_max_right 0 _).trans hv.le)
    have h2 : v.2 + v.1 ≤ 0 :=
      (le_max_right _ _).trans ((le_max_right 0 _).trans hv.le)
    have h3 : -v.2 - (-v.1) ≤ 0 :=
      (le_max_left _ _).trans ((le_max_right 0 _).trans hnv.le)
    have h4 : -v.2 + (-v.1) ≤ 0 :=
      (le_max_right _ _).trans ((le_max_right 0 _).trans hnv.le)
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith
  smul_nonneg' r hr v := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ hr, mul_max_of_nonneg _ _ hr, mul_zero, mul_sub, mul_add]
  add_le' u v := by
    refine max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _)) (max_le ?_ ?_)
    · have hu : u.2 - u.1 ≤ max 0 (max (u.2 - u.1) (u.2 + u.1)) :=
        (le_max_left _ _).trans (le_max_right 0 _)
      have hv : v.2 - v.1 ≤ max 0 (max (v.2 - v.1) (v.2 + v.1)) :=
        (le_max_left _ _).trans (le_max_right 0 _)
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
    · have hu : u.2 + u.1 ≤ max 0 (max (u.2 - u.1) (u.2 + u.1)) :=
        (le_max_right _ _).trans (le_max_right 0 _)
      have hv : v.2 + v.1 ≤ max 0 (max (v.2 - v.1) (v.2 + v.1)) :=
        (le_max_right _ _).trans (le_max_right 0 _)
      simp only [Prod.fst_add, Prod.snd_add]
      linarith

@[simp]
theorem examplePlanarAsymmetricNorm_apply (v : ℝ × ℝ) :
    examplePlanarAsymmetricNorm v = max 0 (max (v.2 - v.1) (v.2 + v.1)) := by rfl

theorem isAsymmetricNorm_examplePlanarAsymmetricNorm :
    IsAsymmetricNorm (examplePlanarAsymmetricNorm : ℝ × ℝ → ℝ) :=
  isAsymmetricNorm_coe examplePlanarAsymmetricNorm

/-- **Example 3.3** (`\label{upper}`, `main.tex:306–312`): The asymmetric norm
$\|x|_u = x \vee 0 = \max\{x, 0\}$ on $\mathbb{R}$, backed by `Metric.upperAsymmetricNorm`. -/
def exampleUpperAsymmetricNorm : Metric.AsymmetricNorm ℝ :=
  Metric.upperAsymmetricNorm

theorem exampleUpperAsymmetricNorm_def :
    exampleUpperAsymmetricNorm = Metric.upperAsymmetricNorm := by rfl

@[simp]
theorem exampleUpperAsymmetricNorm_apply (x : ℝ) :
    exampleUpperAsymmetricNorm x = max x 0 := by rfl

theorem isAsymmetricNorm_exampleUpperAsymmetricNorm :
    IsAsymmetricNorm (exampleUpperAsymmetricNorm : ℝ → ℝ) :=
  isAsymmetricNorm_coe exampleUpperAsymmetricNorm

/-! ### Definition 3.5: Lipschitz, non-expansive, contraction, and shrinkage maps -/

/-- **Definition 3.5** (`\label{df2}`, `main.tex:319–325`): $T : X \to X$ is
*$f$-Lipschitz with constant $k$* if $0 \le k$ and $d(Tx, Ty) \le k \, d(x, y)$ for all
$x, y \in X$. -/
def IsForwardLipschitzWith (d : X → X → ℝ) (k : ℝ) (T : X → X) : Prop :=
  0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y

theorem isForwardLipschitzWith_def (d : X → X → ℝ) (k : ℝ) (T : X → X) :
    IsForwardLipschitzWith d k T = (0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y) := by rfl

@[simp]
theorem isForwardLipschitzWith_iff {d : X → X → ℝ} {k : ℝ} {T : X → X} :
    IsForwardLipschitzWith d k T ↔ 0 ≤ k ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y := by
  exact Iff.rfl

/-- **Definition 3.5** (`\label{df2}`, `main.tex:319–325`): $T : X \to X$ is *$f$-Lipschitz* if
there exists $k \ge 0$ such that `IsForwardLipschitzWith d k T`. -/
def IsForwardLipschitz (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ k : ℝ, IsForwardLipschitzWith d k T

theorem isForwardLipschitz_def (d : X → X → ℝ) (T : X → X) :
    IsForwardLipschitz d T = ∃ k : ℝ, IsForwardLipschitzWith d k T := by rfl

/-- The *Lipschitz $f$-constant* $k_f$ of $T$ (`main.tex:324`): the smallest $k \ge 0$ satisfying
(\ref{Lip1}). -/
def forwardLipschitzConst (d : X → X → ℝ) (T : X → X) : ℝ :=
  sInf {k : ℝ | IsForwardLipschitzWith d k T}

theorem forwardLipschitzConst_def (d : X → X → ℝ) (T : X → X) :
    forwardLipschitzConst d T = sInf {k : ℝ | IsForwardLipschitzWith d k T} := by rfl

theorem forwardLipschitzConst_nonneg (d : X → X → ℝ) (T : X → X) :
    0 ≤ forwardLipschitzConst d T :=
  Real.sInf_nonneg fun _ hk ↦ hk.1

/-- The Lipschitz $f$-constant $k_f$ of any $f$-Lipschitz map $T$ is itself a valid $f$-Lipschitz
constant for $T$. -/
theorem IsForwardLipschitz.isForwardLipschitzWith_const {d : X → X → ℝ}
    [Metric.IsT0QuasiMetric d] {T : X → X} (hT : IsForwardLipschitz d T) :
    IsForwardLipschitzWith d (forwardLipschitzConst d T) T := by
  refine ⟨forwardLipschitzConst_nonneg d T, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.IsT0QuasiMetric.nonneg d x y) with h0 | hpos
  · rw [← h0, mul_zero]
    obtain ⟨k, _, hk⟩ := hT
    exact (hk x y).trans (by rw [← h0, mul_zero])
  · rw [← div_le_iff₀ hpos]
    exact le_csInf hT fun k hk ↦ (div_le_iff₀ hpos).mpr (hk.2 x y)

theorem forwardLipschitzConst_le {d : X → X → ℝ} {k : ℝ} {T : X → X}
    (hk : IsForwardLipschitzWith d k T) : forwardLipschitzConst d T ≤ k :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hk

/-- **Definition 3.5** (`\label{df2}`, `main.tex:326–331`): $T : X \to X$ is
*$b$-Lipschitz with constant $l$* if $0 \le l$ and $d(Tx, Ty) \le l \, d(y, x)$ for all
$x, y \in X$. -/
def IsBackwardLipschitzWith (d : X → X → ℝ) (l : ℝ) (T : X → X) : Prop :=
  0 ≤ l ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x

theorem isBackwardLipschitzWith_def (d : X → X → ℝ) (l : ℝ) (T : X → X) :
    IsBackwardLipschitzWith d l T = (0 ≤ l ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x) := by rfl

@[simp]
theorem isBackwardLipschitzWith_iff {d : X → X → ℝ} {l : ℝ} {T : X → X} :
    IsBackwardLipschitzWith d l T ↔ 0 ≤ l ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x := by
  exact Iff.rfl

/-- **Definition 3.5** (`\label{df2}`, `main.tex:326–331`): $T : X \to X$ is *$b$-Lipschitz* if
there exists $l \ge 0$ such that `IsBackwardLipschitzWith d l T`. -/
def IsBackwardLipschitz (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ l : ℝ, IsBackwardLipschitzWith d l T

theorem isBackwardLipschitz_def (d : X → X → ℝ) (T : X → X) :
    IsBackwardLipschitz d T = ∃ l : ℝ, IsBackwardLipschitzWith d l T := by rfl

/-- The *Lipschitz $b$-constant* $l_b$ of $T$ (`main.tex:330`): the smallest $l \ge 0$ satisfying
(\ref{Lip2}). -/
def backwardLipschitzConst (d : X → X → ℝ) (T : X → X) : ℝ :=
  sInf {l : ℝ | IsBackwardLipschitzWith d l T}

theorem backwardLipschitzConst_def (d : X → X → ℝ) (T : X → X) :
    backwardLipschitzConst d T = sInf {l : ℝ | IsBackwardLipschitzWith d l T} := by rfl

theorem backwardLipschitzConst_nonneg (d : X → X → ℝ) (T : X → X) :
    0 ≤ backwardLipschitzConst d T :=
  Real.sInf_nonneg fun _ hl ↦ hl.1

theorem IsBackwardLipschitz.isBackwardLipschitzWith_const {d : X → X → ℝ}
    [Metric.IsT0QuasiMetric d] {T : X → X} (hT : IsBackwardLipschitz d T) :
    IsBackwardLipschitzWith d (backwardLipschitzConst d T) T := by
  refine ⟨backwardLipschitzConst_nonneg d T, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.IsT0QuasiMetric.nonneg d y x) with h0 | hpos
  · rw [← h0, mul_zero]
    obtain ⟨l, _, hl⟩ := hT
    exact (hl x y).trans (by rw [← h0, mul_zero])
  · rw [← div_le_iff₀ hpos]
    exact le_csInf hT fun l hl ↦ (div_le_iff₀ hpos).mpr (hl.2 x y)

theorem backwardLipschitzConst_le {d : X → X → ℝ} {l : ℝ} {T : X → X}
    (hl : IsBackwardLipschitzWith d l T) : backwardLipschitzConst d T ≤ l :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hl

/-- **Definition 3.5** (`main.tex:334`): $T : X \to X$ is *$f$-non-expansive* if $T$ is
$f$-Lipschitz with $0 \le k_f \le 1$ (equivalently $d(Tx, Ty) \le d(x, y)$ for all $x, y \in X$,
coinciding with `Metric.IsQuasiNonexpansive d d T`). -/
def IsForwardNonexpansive (d : X → X → ℝ) (T : X → X) : Prop :=
  Metric.IsQuasiNonexpansive d d T

theorem isForwardNonexpansive_def (d : X → X → ℝ) (T : X → X) :
    IsForwardNonexpansive d T = Metric.IsQuasiNonexpansive d d T := by rfl

@[simp]
theorem isForwardNonexpansive_iff {d : X → X → ℝ} {T : X → X} :
    IsForwardNonexpansive d T ↔ ∀ x y : X, d (T x) (T y) ≤ d x y := by exact Iff.rfl

theorem isForwardNonexpansive_iff_const_le_one {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {T : X → X} :
    IsForwardNonexpansive d T ↔
      IsForwardLipschitz d T ∧ forwardLipschitzConst d T ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hLip, hle⟩ x y ↦ ?_⟩
  · have h1 : IsForwardLipschitzWith d 1 T := ⟨zero_le_one, fun x y ↦ by simpa using h x y⟩
    exact ⟨⟨1, h1⟩, forwardLipschitzConst_le h1⟩
  · exact (hLip.isForwardLipschitzWith_const.2 x y).trans
      (mul_le_of_le_one_left (Metric.IsT0QuasiMetric.nonneg d x y) hle)

/-- Subset-localized $f$-non-expansiveness for a map $T : X \to X$ on $K \subseteq X$. -/
def IsForwardNonexpansiveOn (d : X → X → ℝ) (K : Set X) (T : X → X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, d (T x) (T y) ≤ d x y

theorem isForwardNonexpansiveOn_def (d : X → X → ℝ) (K : Set X) (T : X → X) :
    IsForwardNonexpansiveOn d K T = (∀ x ∈ K, ∀ y ∈ K, d (T x) (T y) ≤ d x y) := by rfl

@[simp]
theorem isForwardNonexpansiveOn_iff {d : X → X → ℝ} {K : Set X} {T : X → X} :
    IsForwardNonexpansiveOn d K T ↔ ∀ x ∈ K, ∀ y ∈ K, d (T x) (T y) ≤ d x y := by exact Iff.rfl

/-- **Definition 3.5** (`main.tex:334`): $T : X \to X$ is *$b$-non-expansive* if $T$ is
$b$-Lipschitz with $0 \le l_b \le 1$ (equivalently $d(Tx, Ty) \le d(y, x)$ for all $x, y \in X$). -/
def IsBackwardNonexpansive (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, d (T x) (T y) ≤ d y x

theorem isBackwardNonexpansive_def (d : X → X → ℝ) (T : X → X) :
    IsBackwardNonexpansive d T = (∀ x y : X, d (T x) (T y) ≤ d y x) := by rfl

@[simp]
theorem isBackwardNonexpansive_iff {d : X → X → ℝ} {T : X → X} :
    IsBackwardNonexpansive d T ↔ ∀ x y : X, d (T x) (T y) ≤ d y x := by exact Iff.rfl

theorem isBackwardNonexpansive_iff_const_le_one {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {T : X → X} :
    IsBackwardNonexpansive d T ↔
      IsBackwardLipschitz d T ∧ backwardLipschitzConst d T ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hLip, hle⟩ x y ↦ ?_⟩
  · have h1 : IsBackwardLipschitzWith d 1 T := ⟨zero_le_one, fun x y ↦ by simpa using h x y⟩
    exact ⟨⟨1, h1⟩, backwardLipschitzConst_le h1⟩
  · exact (hLip.isBackwardLipschitzWith_const.2 x y).trans
      (mul_le_of_le_one_left (Metric.IsT0QuasiMetric.nonneg d y x) hle)

/-- **Definition 3.5** (`main.tex:335`): $T : X \to X$ is an *$f$-contraction* if $T$ is
$f$-Lipschitz with $0 \le k_f < 1$ (equivalently, there exists $k \in [0, 1)$ such that
$d(Tx, Ty) \le k \, d(x, y)$ for all $x, y \in X$). -/
def IsForwardContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y

theorem isForwardContraction_def (d : X → X → ℝ) (T : X → X) :
    IsForwardContraction d T =
      (∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y) := by rfl

@[simp]
theorem isForwardContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsForwardContraction d T ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ k * d x y := by exact Iff.rfl

theorem isForwardContraction_iff_const_lt_one {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {T : X → X} :
    IsForwardContraction d T ↔
      IsForwardLipschitz d T ∧ forwardLipschitzConst d T < 1 := by
  refine ⟨fun ⟨k, hk0, hk1, hk⟩ ↦
    ⟨⟨k, hk0, hk⟩, (forwardLipschitzConst_le ⟨hk0, hk⟩).trans_lt hk1⟩,
    fun ⟨hLip, hlt⟩ ↦
      ⟨forwardLipschitzConst d T, forwardLipschitzConst_nonneg d T, hlt,
        hLip.isForwardLipschitzWith_const.2⟩⟩

/-- **Definition 3.5** (`main.tex:335`): $T : X \to X$ is a *$b$-contraction* if $T$ is
$b$-Lipschitz with $0 \le l_b < 1$ (equivalently, there exists $l \in [0, 1)$ such that
$d(Tx, Ty) \le l \, d(y, x)$ for all $x, y \in X$). -/
def IsBackwardContraction (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x

theorem isBackwardContraction_def (d : X → X → ℝ) (T : X → X) :
    IsBackwardContraction d T =
      (∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x) := by rfl

@[simp]
theorem isBackwardContraction_iff {d : X → X → ℝ} {T : X → X} :
    IsBackwardContraction d T ↔
      ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ x y : X, d (T x) (T y) ≤ l * d y x := by exact Iff.rfl

theorem isBackwardContraction_iff_const_lt_one {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {T : X → X} :
    IsBackwardContraction d T ↔
      IsBackwardLipschitz d T ∧ backwardLipschitzConst d T < 1 := by
  refine ⟨fun ⟨l, hl0, hl1, hl⟩ ↦
    ⟨⟨l, hl0, hl⟩, (backwardLipschitzConst_le ⟨hl0, hl⟩).trans_lt hl1⟩,
    fun ⟨hLip, hlt⟩ ↦
      ⟨backwardLipschitzConst d T, backwardLipschitzConst_nonneg d T, hlt,
        hLip.isBackwardLipschitzWith_const.2⟩⟩

/-- **Definition 3.5** (`\label{fct}`, `main.tex:337–340`): $T : X \to X$ is *$f$-shrinkage* if
$d(Tx, Ty) < d(x, y)$ for all $x, y \in X$ with $x \ne y$. -/
def IsForwardShrinkage (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, x ≠ y → d (T x) (T y) < d x y

theorem isForwardShrinkage_def (d : X → X → ℝ) (T : X → X) :
    IsForwardShrinkage d T = (∀ x y : X, x ≠ y → d (T x) (T y) < d x y) := by rfl

@[simp]
theorem isForwardShrinkage_iff {d : X → X → ℝ} {T : X → X} :
    IsForwardShrinkage d T ↔ ∀ x y : X, x ≠ y → d (T x) (T y) < d x y := by exact Iff.rfl

/-- Every $f$-shrinkage mapping on an asymmetric space $(X, d)$ is $f$-non-expansive. -/
theorem IsForwardShrinkage.isForwardNonexpansive {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    {T : X → X} (hT : IsForwardShrinkage d T) : IsForwardNonexpansive d T := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    simp [Metric.IsT0QuasiMetric.self d]
  · exact (hT x y hxy).le

/-- **Definition 3.5** (`\label{bct}`, `main.tex:341–344`): $T : X \to X$ is *$b$-shrinkage* if
$d(Tx, Ty) < d(y, x)$ for all $x, y \in X$ with $x \ne y$. -/
def IsBackwardShrinkage (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, x ≠ y → d (T x) (T y) < d y x

theorem isBackwardShrinkage_def (d : X → X → ℝ) (T : X → X) :
    IsBackwardShrinkage d T = (∀ x y : X, x ≠ y → d (T x) (T y) < d y x) := by rfl

@[simp]
theorem isBackwardShrinkage_iff {d : X → X → ℝ} {T : X → X} :
    IsBackwardShrinkage d T ↔ ∀ x y : X, x ≠ y → d (T x) (T y) < d y x := by exact Iff.rfl

/-! ### Example 3.6 -/

/-- **Example 3.6** (`\label{daa1}`, `main.tex:346–355`): The function
$d_1 : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ defined by $d_1(x, y) = y - x$ if $y \ge x$ and
$\frac{1}{4}(x - y)$ if $x > y$. -/
def exampleDistD1 (x y : ℝ) : ℝ :=
  if x ≤ y then y - x else (1 / 4 : ℝ) * (x - y)

theorem exampleDistD1_def :
    exampleDistD1 = fun x y : ℝ ↦ if x ≤ y then y - x else (1 / 4 : ℝ) * (x - y) := by rfl

@[simp]
theorem exampleDistD1_apply (x y : ℝ) :
    exampleDistD1 x y = if x ≤ y then y - x else (1 / 4 : ℝ) * (x - y) := by rfl

theorem exampleDistD1_eq_max (x y : ℝ) :
    exampleDistD1 x y = max (y - x) ((1 / 4 : ℝ) * (x - y)) := by
  rw [exampleDistD1_apply]
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · push Not at h
    exact (max_eq_right (by linarith)).symm

/-- The strictly asymmetric norm $\|z|_{d_1} = \max(z, -\frac{1}{4}z)$ on $\mathbb{R}$ inducing
`exampleDistD1` via $d_1(x, y) = \|y - x|_{d_1}$. -/
def exampleAsymmetricNormD1 : Metric.AsymmetricNorm ℝ where
  toFun z := max z (-(1 / 4 : ℝ) * z)
  nonneg' z := by linarith [le_max_left z (-(1 / 4 : ℝ) * z), le_max_right z (-(1 / 4 : ℝ) * z)]
  eq_zero_of_eq_zero' z hz hnz := by
    have h1 : z ≤ 0 := (le_max_left z (-(1 / 4 : ℝ) * z)).trans hz.le
    have h2 : -z ≤ 0 := (le_max_left (-z) (-(1 / 4 : ℝ) * (-z))).trans hnz.le
    linarith
  smul_nonneg' r hr z := by
    simp only [smul_eq_mul]
    rw [show -(1 / 4 : ℝ) * (r * z) = r * (-(1 / 4 : ℝ) * z) by ring,
      ← mul_max_of_nonneg _ _ hr]
  add_le' u v := max_le
    (by linarith [le_max_left u (-(1 / 4 : ℝ) * u), le_max_left v (-(1 / 4 : ℝ) * v)])
    (by linarith [le_max_right u (-(1 / 4 : ℝ) * u), le_max_right v (-(1 / 4 : ℝ) * v)])

@[simp]
theorem exampleAsymmetricNormD1_apply (z : ℝ) :
    exampleAsymmetricNormD1 z = max z (-(1 / 4 : ℝ) * z) := by rfl

@[simp]
theorem exampleAsymmetricNormD1_quasiMetric :
    exampleAsymmetricNormD1.quasiMetric = exampleDistD1 := by
  ext x y
  rw [Metric.AsymmetricNorm.quasiMetric_apply, exampleAsymmetricNormD1_apply, exampleDistD1_eq_max]
  congr 1
  ring

/-- **Example 3.6** (`\label{daa1}`, `main.tex:346–355`): $(\mathbb{R}, d_1)$ is an asymmetric
space. -/
instance instIsT0QuasiMetricExampleDistD1 : Metric.IsT0QuasiMetric exampleDistD1 := by
  rw [← exampleAsymmetricNormD1_quasiMetric]
  infer_instance

theorem isAsymmetricDistance_exampleDistD1 : IsAsymmetricDistance exampleDistD1 :=
  isAsymmetricDistance_iff_isT0QuasiMetric.mpr inferInstance

/-- The halving map $Tx = \frac{1}{2}x$ on $\mathbb{R}$ from **Example 3.6** (`\label{daa1}`,
`main.tex:354`). -/
def exampleMapHalf (x : ℝ) : ℝ := (1 / 2 : ℝ) * x

theorem exampleMapHalf_def : exampleMapHalf = fun x : ℝ ↦ (1 / 2 : ℝ) * x := by rfl

@[simp]
theorem exampleMapHalf_apply (x : ℝ) : exampleMapHalf x = (1 / 2 : ℝ) * x := by rfl

/-- **Example 3.6** (`\label{daa1}`, `main.tex:346–355`): For $(\mathbb{R}, d_1)$, the mapping
$Tx = \frac{1}{2}x$ is an $f$-contraction (with $k = 1/2$) but *not* a $b$-contraction. -/
theorem isForwardContraction_exampleMapHalf :
    IsForwardContraction exampleDistD1 exampleMapHalf := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [exampleDistD1_eq_max, exampleMapHalf_apply]
  refine max_le ?_ ?_
  · linarith [le_max_left (y - x) ((1 / 4 : ℝ) * (x - y))]
  · linarith [le_max_right (y - x) ((1 / 4 : ℝ) * (x - y))]

theorem not_isBackwardContraction_exampleMapHalf :
    ¬ IsBackwardContraction exampleDistD1 exampleMapHalf := by
  rintro ⟨l, _, hl1, hl⟩
  have h01 := hl 0 1
  have hd01 : exampleDistD1 (exampleMapHalf 0) (exampleMapHalf 1) = 1 / 2 := by
    norm_num [exampleDistD1_apply, exampleMapHalf_apply]
  have hd10 : exampleDistD1 1 0 = 1 / 4 := by
    norm_num [exampleDistD1_apply]
  rw [hd01, hd10] at h01
  linarith

end Papers.arxiv_2305_08856

end
