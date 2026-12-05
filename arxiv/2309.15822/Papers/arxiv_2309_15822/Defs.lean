module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Sewell, "Methods of self-assessment
   of confidence for secondary school maths students, and the benefits or otherwise of using
   such methods", arXiv:2309.15822 (v1), https://arxiv.org/abs/2309.15822. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.LocalExtr

/-! # Core Definitions for Self-Assessment of Confidence Scoring Rules

Defines the domain intervals $I = (0, 1)$ and $J = (1/2, 1)$, Foster's linear scoring rule,
symmetric and asymmetric expected scoring rules, the binary Shannon information scoring rule,
the combined correctness-plus-SAC scoring rule, the random self-marking log-probability,
and the optimality and monotonicity conditions `(a)` and `(b)` of `arXiv:2309.15822v1`.

## Main declarations
* `Papers.arxiv_2309_15822.unitIoo`: open unit interval $(0, 1)$.
* `Papers.arxiv_2309_15822.upperHalfIoo`: upper half-interval $(1/2, 1)$.
* `Papers.arxiv_2309_15822.fosterExpectedScore`: Foster's expected score $p q + (1 - p)(-q)$.
* `Papers.arxiv_2309_15822.symExpectedScore`: symmetric expected score
  $p f(q) + (1 - p) f(1 - q)$.
* `Papers.arxiv_2309_15822.asymExpectedScore`: asymmetric expected score
  $p f(q) + (1 - p) g(q)$.
* `Papers.arxiv_2309_15822.shannonBinaryScore`: Shannon information score $\log_2(2 q)$.
* `Papers.arxiv_2309_15822.combinedBinaryScore`: combined $\pm 1$ correctness plus Shannon
  SAC expected score.
* `Papers.arxiv_2309_15822.selfMarkMatchLogProb`: expected log-probability
  $p \log q + (1 - p) \log(1 - q)$ of random self-marking matching truth.
* `Papers.arxiv_2309_15822.SatisfiesConditionC1`: Condition `(a)` requiring a
  single strict local maximum on $(0, 1)$ at $q = p$.
* `Papers.arxiv_2309_15822.SatisfiesConditionC2`: Condition `(b)` requiring
  $p \mapsto h(p, p)$ to be strictly increasing on $J$.
* `Papers.arxiv_2309_15822.IsValidSymWeight`,
  `Papers.arxiv_2309_15822.IsSharpSymWeight`: symmetric weight predicates for $m(q) = q f'(q)$.

## Source correspondence
* `ms.tex`: Section 1 (`ms.tex:120-129`), Section 2.1
  (Questions 1–3, Conditions (a)–(b), `ms.tex:156-186`),
  Section 2.2–2.3 (`ms.tex:215-216`, `ms.tex:232-235`, `ms.tex:278-282`), Section 2.5
  (`ms.tex:350-385`).
-/

@[expose] public section

namespace Papers.arxiv_2309_15822

open scoped Topology

/-- The open unit interval $I = (0, 1)$ of non-boundary confidence probabilities. -/
def unitIoo : Set ℝ :=
  Set.Ioo 0 1

/-- Unfolding lemma for `unitIoo`. -/
lemma unitIoo_def : unitIoo = Set.Ioo 0 1 :=
  rfl

/-- Membership characterization for `unitIoo`. -/
@[simp] lemma mem_unitIoo_iff {x : ℝ} : x ∈ unitIoo ↔ 0 < x ∧ x < 1 :=
  Iff.rfl

/-- Symmetry of `unitIoo` under $x \mapsto 1 - x$. -/
lemma one_sub_mem_unitIoo {x : ℝ} (hx : x ∈ unitIoo) : 1 - x ∈ unitIoo :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Convexity of `unitIoo`. -/
lemma convex_unitIoo : Convex ℝ unitIoo :=
  convex_Ioo 0 1

/-- Openness of `unitIoo`. -/
lemma isOpen_unitIoo : IsOpen unitIoo :=
  isOpen_Ioo

/-- The upper half-interval $J = (1/2, 1)$ used in Question 2. -/
noncomputable def upperHalfIoo : Set ℝ :=
  Set.Ioo (1 / 2) 1

/-- Unfolding lemma for `upperHalfIoo`. -/
lemma upperHalfIoo_def : upperHalfIoo = Set.Ioo (1 / 2) 1 :=
  rfl

/-- Membership characterization for `upperHalfIoo`. -/
@[simp] lemma mem_upperHalfIoo_iff {x : ℝ} : x ∈ upperHalfIoo ↔ 1 / 2 < x ∧ x < 1 :=
  Iff.rfl

/-- Convexity of `upperHalfIoo`. -/
lemma convex_upperHalfIoo : Convex ℝ upperHalfIoo :=
  convex_Ioo (1 / 2) 1

/-- Openness of `upperHalfIoo`. -/
lemma isOpen_upperHalfIoo : IsOpen upperHalfIoo :=
  isOpen_Ioo

/-- Foster's expected score $E(s) = p q + (1 - p)(-q)$ on the normalized $[0, 1]$ confidence
scale (`ms.tex:126`). -/
def fosterExpectedScore (p q : ℝ) : ℝ :=
  p * q + (1 - p) * (-q)

/-- Unfolding lemma for `fosterExpectedScore`. -/
lemma fosterExpectedScore_def (p q : ℝ) :
    fosterExpectedScore p q = p * q + (1 - p) * (-q) :=
  rfl

/-- Evaluation lemma for `fosterExpectedScore`. -/
@[simp] lemma fosterExpectedScore_apply (p q : ℝ) :
    fosterExpectedScore p q = p * q + (1 - p) * (-q) :=
  rfl

/-- Expected score $h(p, q) = p f(q) + (1 - p) f(1 - q)$ for a symmetric self-assessment scoring
rule where a correct answer scores $f(q)$ and a wrong answer scores $f(1 - q)$ (`ms.tex:163`). -/
def symExpectedScore (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  p * f q + (1 - p) * f (1 - q)

/-- Unfolding lemma for `symExpectedScore`. -/
lemma symExpectedScore_def (f : ℝ → ℝ) (p q : ℝ) :
    symExpectedScore f p q = p * f q + (1 - p) * f (1 - q) :=
  rfl

/-- Evaluation lemma for `symExpectedScore`. -/
@[simp] lemma symExpectedScore_apply (f : ℝ → ℝ) (p q : ℝ) :
    symExpectedScore f p q = p * f q + (1 - p) * f (1 - q) :=
  rfl

/-- Expected score $h(p, q) = p f(q) + (1 - p) g(q)$ for a general (asymmetric) self-assessment
scoring rule where a correct answer scores $f(q)$ and a wrong answer scores $g(q)$
(`ms.tex:179`). -/
def asymExpectedScore (f g : ℝ → ℝ) (p q : ℝ) : ℝ :=
  p * f q + (1 - p) * g q

/-- Unfolding lemma for `asymExpectedScore`. -/
lemma asymExpectedScore_def (f g : ℝ → ℝ) (p q : ℝ) :
    asymExpectedScore f g p q = p * f q + (1 - p) * g q :=
  rfl

/-- Evaluation lemma for `asymExpectedScore`. -/
@[simp] lemma asymExpectedScore_apply (f g : ℝ → ℝ) (p q : ℝ) :
    asymExpectedScore f g p q = p * f q + (1 - p) * g q :=
  rfl

/-- Binary Shannon-information scoring function $s(q) = \log_2(2 q) = \log(2 q) / \log 2$
(`ms.tex:215-223`). -/
noncomputable def shannonBinaryScore (q : ℝ) : ℝ :=
  Real.log (2 * q) / Real.log 2

/-- Unfolding lemma for `shannonBinaryScore`. -/
lemma shannonBinaryScore_def (q : ℝ) :
    shannonBinaryScore q = Real.log (2 * q) / Real.log 2 :=
  rfl

/-- Combined expected total score $p(1 + \log_2(2 q)) + (1 - p)(-1 + \log_2(2(1 - q)))$ when
scoring $+1$ for a right answer, $-1$ for a wrong answer, plus the binary Shannon SAC score
(`ms.tex:351-362`). -/
noncomputable def combinedBinaryScore (p q : ℝ) : ℝ :=
  p * (1 + shannonBinaryScore q) + (1 - p) * (-1 + shannonBinaryScore (1 - q))

/-- Unfolding lemma for `combinedBinaryScore`. -/
lemma combinedBinaryScore_def (p q : ℝ) :
    combinedBinaryScore p q =
      p * (1 + shannonBinaryScore q) + (1 - p) * (-1 + shannonBinaryScore (1 - q)) :=
  rfl

/-- Expected log-probability $p \log q + (1 - p) \log(1 - q)$ that a student randomly marking
a question right with probability $q$ and wrong with probability $1 - q$ matches the true
correctness state having probability $p$ (`ms.tex:379-383`). -/
noncomputable def selfMarkMatchLogProb (p q : ℝ) : ℝ :=
  p * Real.log q + (1 - p) * Real.log (1 - q)

/-- Unfolding lemma for `selfMarkMatchLogProb`. -/
lemma selfMarkMatchLogProb_def (p q : ℝ) :
    selfMarkMatchLogProb p q = p * Real.log q + (1 - p) * Real.log (1 - q) :=
  rfl

/-- Condition `(a)` (`ms.tex:168-169`): for every $p \in (0, 1)$, the map
$q \mapsto h(p, q)$ has a strict local maximum at $q = p$ and no other local maximum on
$(0, 1)$. -/
def SatisfiesConditionC1 (h : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ unitIoo,
    (∀ᶠ q in 𝓝 p, q ≠ p → h p q < h p p) ∧
    ∀ q' ∈ unitIoo, IsLocalMaxOn (h p) unitIoo q' → q' = p

/-- Unfolding lemma for `SatisfiesConditionC1`. -/
lemma satisfiesConditionC1_def (h : ℝ → ℝ → ℝ) :
    SatisfiesConditionC1 h ↔
      ∀ p ∈ unitIoo,
        (∀ᶠ q in 𝓝 p, q ≠ p → h p q < h p p) ∧
        ∀ q' ∈ unitIoo, IsLocalMaxOn (h p) unitIoo q' → q' = p :=
  Iff.rfl

/-- Condition `(b)` (`ms.tex:170`): the truthful-reporting expected score
$p \mapsto h(p, p)$ is strictly increasing on $J$. -/
def SatisfiesConditionC2 (h : ℝ → ℝ → ℝ) (J : Set ℝ) : Prop :=
  StrictMonoOn (fun p ↦ h p p) J

/-- Unfolding lemma for `SatisfiesConditionC2`. -/
lemma satisfiesConditionC2_def (h : ℝ → ℝ → ℝ) (J : Set ℝ) :
    SatisfiesConditionC2 h J ↔ StrictMonoOn (fun p ↦ h p p) J :=
  Iff.rfl

/-- The paper's positive symmetric weight predicate (`ms.tex:233-235`, `ms.tex:281-282`):
$m : (0, 1) \to \mathbb{R}$ is continuous on $(0, 1)$ and satisfies $m(x) = m(1 - x) > 0$
for all $x \in (0, 1)$. -/
def IsValidSymWeight (m : ℝ → ℝ) : Prop :=
  ContinuousOn m unitIoo ∧
  (∀ x ∈ unitIoo, m x = m (1 - x)) ∧
  (∀ x ∈ unitIoo, 0 < m x)

/-- Unfolding lemma for `IsValidSymWeight`. -/
lemma isValidSymWeight_def (m : ℝ → ℝ) :
    IsValidSymWeight m ↔
      ContinuousOn m unitIoo ∧
      (∀ x ∈ unitIoo, m x = m (1 - x)) ∧
      (∀ x ∈ unitIoo, 0 < m x) :=
  Iff.rfl

/-- Sharp symmetric weight predicate (`Errata.lean`): $m$ is continuous on $(0, 1)$, symmetric
($m(x) = m(1 - x)$), nonnegative on $(0, 1)$, and strictly positive on every nonempty open
subinterval $(a, b) \subseteq (0, 1)$. -/
def IsSharpSymWeight (m : ℝ → ℝ) : Prop :=
  ContinuousOn m unitIoo ∧
  (∀ x ∈ unitIoo, m x = m (1 - x)) ∧
  (∀ x ∈ unitIoo, 0 ≤ m x) ∧
  (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Set.Ioo a b, 0 < m x)

/-- Unfolding lemma for `IsSharpSymWeight`. -/
lemma isSharpSymWeight_def (m : ℝ → ℝ) :
    IsSharpSymWeight m ↔
      ContinuousOn m unitIoo ∧
      (∀ x ∈ unitIoo, m x = m (1 - x)) ∧
      (∀ x ∈ unitIoo, 0 ≤ m x) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Set.Ioo a b, 0 < m x) :=
  Iff.rfl

/-- Every everywhere-positive symmetric weight `IsValidSymWeight m` satisfies
`IsSharpSymWeight m`. -/
lemma IsValidSymWeight.isSharpSymWeight {m : ℝ → ℝ} (hm : IsValidSymWeight m) :
    IsSharpSymWeight m := by
  refine ⟨hm.1, hm.2.1, fun x hx ↦ (hm.2.2 x hx).le, fun a b ha hab hb ↦ ?_⟩
  refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hm.2.2 _ ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2309_15822

end
