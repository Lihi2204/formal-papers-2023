module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "Best
   proximity point of generalized $\theta-\phi-$proximal non-self contractions",
   arXiv:2309.08606, https://arxiv.org/abs/2309.08606. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08606.Defs

import Papers.arxiv_2309_08606.MainTheorems

/-!
# Worked Example and Source Discrepancy Counterexamples

Formalization of the triangular-number worked example from Section 3 of `arXiv:2309.08606v1`,
together with Lean 4 counterexamples documenting the discrepancies in the compiled source.

## Main declarations

- `triangularNum`, `triangularNum_def`, `triangularNum_zero`, `triangularNum_succ`,
  `strictMono_triangularNum`, `le_triangularNum`: triangular numbers $\lambda_n = n(n+1)/2$.
- `triangularSet`, `triangularSet_def`, `mem_triangularSet_iff`, `isClosed_triangularSet`,
  `TriangularSpace`: the closed discrete subspace $X = \{\lambda_n : n \ge 1\}$ in $\mathbb{R}$.
- `examplePt`, `examplePt_coe`, `examplePt_eq_iff`, `dist_examplePt`, `exampleA`, `exampleA_def`,
  `mem_exampleA_iff`, `exampleB`, `exampleB_def`, `mem_exampleB_iff`, `exampleT`,
  `exampleT_def`, `exampleT_apply_three_mul`: subsets $A = \{\lambda_{3n} : n \ge 1\}$ and
  $B = \{\lambda_{3n-1} : n \ge 1\}$ with $T : A \to B$ sending $\lambda_{3n} \mapsto
  \lambda_{3n-1}$.
- `exampleA_nonempty`, `exampleB_nonempty`, `isClosed_exampleA`, `isClosed_exampleB`,
  `setInfDist_exampleA_exampleB`, `proximalSubset_exampleA_exampleB`,
  `proximalSubset_exampleB_exampleA`, `hasPProperty_exampleA_exampleB`,
  `hasWeakPProperty_exampleA_exampleB`, `isApproximativelyCompactWRT_exampleA_exampleB`,
  `mapsTo_proximal_exampleT`, `continuous_exampleT`,
  `isGenThetaPhiProximalContraction2_exampleT`,
  `isGenThetaPhiProximalContraction2_exampleT_global`, `example_unique_bestProximityPoint`:
  verification of all hypotheses and unique best proximity point $\lambda_3 = 6$ with
  $T(\lambda_3) = \lambda_2 = 3$.
- `IsLiteralContraction1WithBound`, `IsLiteralContraction2WithBound`, `IsUnboundedContraction1`,
  `IsUnboundedContraction2`, `erratum1_uniqueness_counterexample`,
  `erratum1_domain_zero_counterexample`, `erratum2_existence_counterexample`,
  `erratum3_example_discrepancy`, `not_rpow_half_contraction_exampleT`: literal compiled
  definitions and counterexamples establishing the three source discrepancies.

## Source correspondence

- Source: `main.tex` (`arXiv:2309.08606v1`).
- Section 3, Example 3.6 (`main.tex:551–605`): `TriangularSpace`, `exampleA`, `exampleB`,
  `exampleT`, `isGenThetaPhiProximalContraction2_exampleT`,
  `isGenThetaPhiProximalContraction2_exampleT_global`, and `example_unique_bestProximityPoint`.
- Section 3, Definitions 3.1–3.2 and Theorems 3.3–3.5 (`main.tex:131–549`):
  `erratum1_uniqueness_counterexample`, `erratum1_domain_zero_counterexample`,
  `erratum2_existence_counterexample`, `erratum3_example_discrepancy`, and
  `not_rpow_half_contraction_exampleT`.

## Formalization Notes

- Distinctness side condition (Definitions 3.1 and 3.2, `main.tex:143,159`): the side conditions
  are printed as $u_1 \neq v_1$ and $T u_1 \neq T v_1$ instead of $u_1 \neq u_2$ and
  $T u_1 \neq T u_2$. Under the literal side conditions, `id` on $[0, 1]$ vacuously satisfies
  both contractions while having multiple best proximity points
  (`erratum1_uniqueness_counterexample`), and a constant map allows $u_1 = u_2$ with
  $d(u_1, u_2) = 0 \notin (0, \infty)$ (`erratum1_domain_zero_counterexample`).
- Parameter sum bound (Definitions 3.1 and 3.2, `main.tex:133,147`): the parameter bound
  $a + b + c + 2h \le 1$ is printed as `$a+b++2ch$`. Without $a + b + c + 2h \le 1$,
  $T(x) = 2x$ on $[1, \infty)$ satisfies the contraction condition with $a = 3, b = c = h = 0$,
  $\theta(t) = e^t$, and $\varphi(t) = t^{3/4}$ while admitting no best proximity point
  (`erratum2_existence_counterexample`).
- Worked example discrepancies (Example 3.6, `main.tex:563–601`): $A_0 = \{\lambda_3\} \neq A$
  (`erratum3_example_discrepancy`), $\theta(t) = e^t + 1 \notin \Theta$
  (`not_isThetaFunction_exp_add_one`), and $\varphi(t) = t^{1/2}$ fails globally at
  $(\lambda_3, \lambda_9)$ (`not_rpow_half_contraction_exampleT`), while still validating
  `IsGenThetaPhiProximalContraction2 exampleT` on $A_0 \times A_0$
  (`isGenThetaPhiProximalContraction2_exampleT`), whereas $\theta(t) = e^t$ and
  $\varphi(t) = \frac{1}{2} t + \frac{1}{2} \in \Phi$ validate the global contraction inequality
  (`isGenThetaPhiProximalContraction2_exampleT_global`).
-/

public section

open Set Filter PaperLib.FixedPoint
open scoped Topology

namespace Papers.arxiv_2309_08606

section WorkedExample

/-- The $n$-th triangular number $\lambda_n = \frac{n(n + 1)}{2}$. -/
@[nolint defsWithUnderscore]
noncomputable def triangularNum (n : ℕ) : ℝ := (n * (n + 1) : ℝ) / 2

/-- Unfolding identity for `triangularNum`. -/
theorem triangularNum_def (n : ℕ) :
    triangularNum n = (n * (n + 1) : ℝ) / 2 := by
  rfl

/-- Evaluation of `triangularNum` at $0$. -/
@[simp]
theorem triangularNum_zero : triangularNum 0 = 0 := by
  rw [triangularNum_def]
  norm_num

/-- Recurrence identity $\lambda_{n+1} = \lambda_n + (n + 1)$ for triangular numbers. -/
theorem triangularNum_succ (n : ℕ) :
    triangularNum (n + 1) = triangularNum n + (n + 1 : ℝ) := by
  rw [triangularNum_def, triangularNum_def]
  push_cast
  ring

/-- The sequence of triangular numbers is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_triangularNum : StrictMono triangularNum := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [triangularNum_succ]
  have hpos : (0 : ℝ) < n + 1 := by positivity
  linarith

/-- Linear lower bound $n \le \lambda_n$ for all $n \in \mathbb{N}$. -/
theorem le_triangularNum (n : ℕ) : (n : ℝ) ≤ triangularNum n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    rw [triangularNum_def]
    nlinarith

private lemma two_le_sub_triangularNum_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    2 ≤ triangularNum m - triangularNum n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnm1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
  rw [triangularNum_def, triangularNum_def]
  have hprod : 4 ≤ ((m : ℝ) - n) * ((m : ℝ) + n + 1) := by nlinarith
  linarith

private lemma two_le_dist_triangularNum_of_ne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hne : n ≠ m) : 2 ≤ dist (triangularNum n) (triangularNum m) := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [two_le_sub_triangularNum_of_lt hn hnm])]
    exact two_le_sub_triangularNum_of_lt hn hnm
  · rw [abs_of_nonneg (by linarith [two_le_sub_triangularNum_of_lt hm hmn])]
    exact two_le_sub_triangularNum_of_lt hm hmn

/-- The set $X = \{\lambda_n : n \in \mathbb{N},\, n \ge 1\}$ of positive triangular numbers in
$\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def triangularSet : Set ℝ := { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = triangularNum n }

/-- Unfolding identity for `triangularSet`. -/
theorem triangularSet_def :
    triangularSet = { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = triangularNum n } := by
  rfl

/-- Membership characterization for `triangularSet`. -/
@[simp]
theorem mem_triangularSet_iff {x : ℝ} :
    x ∈ triangularSet ↔ ∃ n : ℕ, 1 ≤ n ∧ x = triangularNum n :=
  Iff.rfl

/-- The set of positive triangular numbers is closed in $\mathbb{R}$. -/
theorem isClosed_triangularSet : IsClosed triangularSet := by
  refine IsSeqClosed.isClosed fun u x hu htend ↦ ?_
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq 1 zero_lt_one
  have hconst : ∀ k ≥ K, u k = u K := by
    intro k hk
    obtain ⟨nk, hnk, hukk⟩ := mem_triangularSet_iff.mp (hu k)
    obtain ⟨nK, hnK, huKK⟩ := mem_triangularSet_iff.mp (hu K)
    by_contra hne
    have hne_idx : nk ≠ nK := fun h ↦ hne (by rw [hukk, huKK, h])
    have h2 : 2 ≤ dist (u k) (u K) := by
      rw [hukk, huKK]
      exact two_le_dist_triangularNum_of_ne hnk hnK hne_idx
    linarith [hK k hk K le_rfl]
  have htendK : Tendsto u atTop (nhds (u K)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ (hconst k hk).symm⟩)
  rw [tendsto_nhds_unique htend htendK]
  exact hu K

/-- The metric subspace $X = \{\lambda_n : n \ge 1\} \subseteq \mathbb{R}$ equipped with the
inherited Euclidean metric. -/
@[nolint defsWithUnderscore]
abbrev TriangularSpace : Type := triangularSet

local instance instCompleteSpaceTriangularSpace : CompleteSpace TriangularSpace :=
  isClosed_triangularSet.completeSpace_coe

local instance instDiscreteTopologyTriangularSpace : DiscreteTopology TriangularSpace := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨ny, hny, hy_eq⟩ := mem_triangularSet_iff.mp y.2
      obtain ⟨nx, hnx, hx_eq⟩ := mem_triangularSet_iff.mp x.2
      have hidx : ny = nx := by
        by_contra hne
        have h2 : 2 ≤ dist y x := by
          change 2 ≤ dist y.1 x.1
          rw [hy_eq, hx_eq]
          exact two_le_dist_triangularNum_of_ne hny hnx hne
        linarith
      exact Subtype.ext (by rw [hy_eq, hx_eq, hidx])
    · rintro rfl
      simp
  rw [← hball]
  exact Metric.isOpen_ball

/-- Canonical point $\lambda_n \in X$ for $n \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def examplePt (n : ℕ) (hn : 1 ≤ n) : TriangularSpace :=
  ⟨triangularNum n, mem_triangularSet_iff.mpr ⟨n, hn, rfl⟩⟩

/-- Unfolding identity for `examplePt`. -/
theorem examplePt_def (n : ℕ) (hn : 1 ≤ n) :
    examplePt n hn = ⟨triangularNum n, mem_triangularSet_iff.mpr ⟨n, hn, rfl⟩⟩ := by
  rfl

/-- Coercion of `examplePt n hn` to $\mathbb{R}$ is `triangularNum n`. -/
@[simp]
theorem examplePt_coe (n : ℕ) (hn : 1 ≤ n) :
    (examplePt n hn : ℝ) = triangularNum n := by
  rfl

/-- Injectivity characterization for `examplePt`. -/
@[simp]
theorem examplePt_eq_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    examplePt n hn = examplePt m hm ↔ n = m := by
  rw [Subtype.ext_iff, examplePt_coe, examplePt_coe,
    strictMono_triangularNum.injective.eq_iff]

/-- Distance formula between two points of `TriangularSpace` indexed by `examplePt`. -/
theorem dist_examplePt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    dist (examplePt n hn) (examplePt m hm) = |triangularNum n - triangularNum m| := by
  rfl

/-- The subset $A = \{\lambda_{3n} : n \ge 1\} \subseteq X$. -/
@[nolint defsWithUnderscore]
def exampleA : Set TriangularSpace :=
  { x | ∃ n : ℕ, 1 ≤ n ∧ x.1 = triangularNum (3 * n) }

/-- Unfolding identity for `exampleA`. -/
theorem exampleA_def :
    exampleA = { x : TriangularSpace | ∃ n : ℕ, 1 ≤ n ∧ x.1 = triangularNum (3 * n) } := by
  rfl

/-- Membership characterization for `exampleA`. -/
@[simp]
theorem mem_exampleA_iff {x : TriangularSpace} :
    x ∈ exampleA ↔ ∃ n : ℕ, 1 ≤ n ∧ x.1 = triangularNum (3 * n) :=
  Iff.rfl

/-- The subset $B = \{\lambda_{3n-1} : n \ge 1\} \subseteq X$. -/
@[nolint defsWithUnderscore]
def exampleB : Set TriangularSpace :=
  { y | ∃ n : ℕ, 1 ≤ n ∧ y.1 = triangularNum (3 * n - 1) }

/-- Unfolding identity for `exampleB`. -/
theorem exampleB_def :
    exampleB = { y : TriangularSpace | ∃ n : ℕ, 1 ≤ n ∧ y.1 = triangularNum (3 * n - 1) } := by
  rfl

/-- Membership characterization for `exampleB`. -/
@[simp]
theorem mem_exampleB_iff {y : TriangularSpace} :
    y ∈ exampleB ↔ ∃ n : ℕ, 1 ≤ n ∧ y.1 = triangularNum (3 * n - 1) :=
  Iff.rfl

/-- The mapping $T : A \to B$ sending $\lambda_{3n} \mapsto \lambda_{3n-1}$ for $n \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def exampleT (x : exampleA) : exampleB :=
  ⟨examplePt (3 * (mem_exampleA_iff.mp x.2).choose - 1)
    (by have := (mem_exampleA_iff.mp x.2).choose_spec.1; omega),
    mem_exampleB_iff.mpr
      ⟨(mem_exampleA_iff.mp x.2).choose, (mem_exampleA_iff.mp x.2).choose_spec.1,
        examplePt_coe _ _⟩⟩

/-- Unfolding identity for `exampleT`. -/
theorem exampleT_def (x : exampleA) :
    exampleT x =
      ⟨examplePt (3 * (mem_exampleA_iff.mp x.2).choose - 1)
        (by have := (mem_exampleA_iff.mp x.2).choose_spec.1; omega),
        mem_exampleB_iff.mpr
          ⟨(mem_exampleA_iff.mp x.2).choose, (mem_exampleA_iff.mp x.2).choose_spec.1,
            examplePt_coe _ _⟩⟩ := by
  rfl

/-- Action of `exampleT` on $\lambda_{3n} \in A$ for $n \ge 1$. -/
theorem exampleT_apply_three_mul {n : ℕ} (hn : 1 ≤ n)
    {x : exampleA} (hx : (x : TriangularSpace) = examplePt (3 * n) (by omega)) :
    (exampleT x : TriangularSpace) = examplePt (3 * n - 1) (by omega) := by
  rw [exampleT_def]
  have h1 : (x : TriangularSpace).1 = triangularNum (3 * n) := by rw [hx, examplePt_coe]
  have h2 := (mem_exampleA_iff.mp x.2).choose_spec.2
  have hmul : 3 * (mem_exampleA_iff.mp x.2).choose = 3 * n :=
    strictMono_triangularNum.injective (h2.symm.trans h1)
  simp only [examplePt_eq_iff]
  omega

private lemma eq_examplePt_of_mem_exampleA {x : TriangularSpace} (hx : x ∈ exampleA) :
    ∃ n : ℕ, ∃ hn : 1 ≤ n, x = examplePt (3 * n) (by omega) := by
  obtain ⟨n, hn, hxn⟩ := mem_exampleA_iff.mp hx
  exact ⟨n, hn, Subtype.ext hxn⟩

private lemma eq_examplePt_of_mem_exampleB {y : TriangularSpace} (hy : y ∈ exampleB) :
    ∃ m : ℕ, ∃ hm : 1 ≤ m, y = examplePt (3 * m - 1) (by omega) := by
  obtain ⟨m, hm, hym⟩ := mem_exampleB_iff.mp hy
  exact ⟨m, hm, Subtype.ext hym⟩

private lemma three_le_dist_examplePt {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    3 ≤ dist (examplePt (3 * n) (by omega)) (examplePt (3 * m - 1) (by omega)) ∧
      (dist (examplePt (3 * n) (by omega)) (examplePt (3 * m - 1) (by omega)) = 3 ↔
        n = 1 ∧ m = 1) := by
  rw [dist_examplePt]
  rcases le_or_gt m n with hmn | hnm
  · have hk : 3 * n = (3 * n - 1) + 1 := by omega
    have htri_le : triangularNum (3 * m - 1) ≤ triangularNum (3 * n - 1) :=
      strictMono_triangularNum.monotone (by omega)
    have hdiff : triangularNum (3 * n) - triangularNum (3 * m - 1) =
        (triangularNum (3 * n - 1) - triangularNum (3 * m - 1)) +
          ((3 * n - 1 : ℕ) + 1 : ℝ) := by
      conv_lhs => rw [hk, triangularNum_succ]
      ring
    have h3n : (3 : ℝ) ≤ ((3 * n - 1 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ (3 * n - 1) + 1)
    rw [abs_of_nonneg (by linarith)]
    refine ⟨by linarith, ⟨fun heq ↦ ?_, ?_⟩⟩
    · have hn_eq : n = 1 := by
        have h3eq : ((3 * n - 1 : ℕ) + 1 : ℝ) = 3 := by linarith
        have : (3 * n - 1) + 1 = 3 := by exact_mod_cast h3eq
        omega
      have hm_eq_idx : 3 * m - 1 = 3 * n - 1 :=
        strictMono_triangularNum.injective (by linarith)
      exact ⟨hn_eq, by omega⟩
    · rintro ⟨rfl, rfl⟩
      norm_num [triangularNum_def]
  · have htri_le : triangularNum (3 * n + 1) ≤ triangularNum (3 * m - 1) :=
      strictMono_triangularNum.monotone (by omega)
    have hsucc := triangularNum_succ (3 * n)
    have h4 : (4 : ℝ) ≤ ((3 * n : ℕ) + 1 : ℝ) := by exact_mod_cast (by omega : 4 ≤ 3 * n + 1)
    have hgt3 : 3 < triangularNum (3 * m - 1) - triangularNum (3 * n) := by linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine ⟨hgt3.le, ⟨fun heq ↦ by linarith, fun h ↦ ?_⟩⟩
    rcases h with ⟨rfl, rfl⟩
    omega

/-- The subset `exampleA` is nonempty (containing $\lambda_3 = 6$). -/
theorem exampleA_nonempty : exampleA.Nonempty :=
  ⟨examplePt 3 (by omega), mem_exampleA_iff.mpr ⟨1, by omega, rfl⟩⟩

/-- The subset `exampleB` is nonempty (containing $\lambda_2 = 3$). -/
theorem exampleB_nonempty : exampleB.Nonempty :=
  ⟨examplePt 2 (by omega), mem_exampleB_iff.mpr ⟨1, by omega, rfl⟩⟩

/-- The subset `exampleA` is closed in `TriangularSpace`. -/
theorem isClosed_exampleA : IsClosed exampleA :=
  isClosed_discrete exampleA

/-- The subset `exampleB` is closed in `TriangularSpace`. -/
theorem isClosed_exampleB : IsClosed exampleB :=
  isClosed_discrete exampleB

/-- The set-to-set infimum distance between `exampleA` and `exampleB` is $3$. -/
theorem setInfDist_exampleA_exampleB : Metric.setInfDist exampleA exampleB = 3 := by
  refine le_antisymm ?_ ?_
  · have hdist : dist (examplePt 3 (by omega)) (examplePt 2 (by omega)) = 3 :=
      (three_le_dist_examplePt (n := 1) (m := 1) le_rfl le_rfl).2.mpr ⟨rfl, rfl⟩
    exact (Metric.setInfDist_le_dist
      (mem_exampleA_iff.mpr ⟨1, by omega, rfl⟩ : examplePt 3 (by omega) ∈ exampleA)
      (mem_exampleB_iff.mpr ⟨1, by omega, rfl⟩ : examplePt 2 (by omega) ∈ exampleB)).trans_eq
      hdist
  · refine (Metric.le_setInfDist_iff exampleA_nonempty exampleB_nonempty).mpr fun x hx y hy ↦ ?_
    obtain ⟨n, hn, rfl⟩ := eq_examplePt_of_mem_exampleA hx
    obtain ⟨m, hm, rfl⟩ := eq_examplePt_of_mem_exampleB hy
    exact (three_le_dist_examplePt hn hm).1

/-- The left proximal subset $A_0$ of `(exampleA, exampleB)` is the singleton $\{\lambda_3\}$. -/
theorem proximalSubset_exampleA_exampleB :
    Metric.proximalSubset exampleA exampleB = {examplePt 3 (by omega)} := by
  ext x
  rw [Metric.mem_proximalSubset_iff, setInfDist_exampleA_exampleB, mem_singleton_iff]
  constructor
  · rintro ⟨hx, y, hy, hdist⟩
    obtain ⟨n, hn, rfl⟩ := eq_examplePt_of_mem_exampleA hx
    obtain ⟨m, hm, rfl⟩ := eq_examplePt_of_mem_exampleB hy
    obtain ⟨rfl, _⟩ := (three_le_dist_examplePt hn hm).2.mp hdist
    rfl
  · rintro rfl
    refine ⟨mem_exampleA_iff.mpr ⟨1, by omega, rfl⟩, examplePt 2 (by omega),
      mem_exampleB_iff.mpr ⟨1, by omega, rfl⟩, ?_⟩
    exact (three_le_dist_examplePt (n := 1) (m := 1) le_rfl le_rfl).2.mpr ⟨rfl, rfl⟩

/-- The right proximal subset $B_0$ of `(exampleA, exampleB)` is the singleton $\{\lambda_2\}$. -/
theorem proximalSubset_exampleB_exampleA :
    Metric.proximalSubset exampleB exampleA = {examplePt 2 (by omega)} := by
  ext y
  rw [Metric.mem_proximalSubset_symm_iff, setInfDist_exampleA_exampleB, mem_singleton_iff]
  constructor
  · rintro ⟨hy, x, hx, hdist⟩
    obtain ⟨n, hn, rfl⟩ := eq_examplePt_of_mem_exampleA hx
    obtain ⟨m, hm, rfl⟩ := eq_examplePt_of_mem_exampleB hy
    obtain ⟨_, rfl⟩ := (three_le_dist_examplePt hn hm).2.mp hdist
    rfl
  · rintro rfl
    refine ⟨mem_exampleB_iff.mpr ⟨1, by omega, rfl⟩, examplePt 3 (by omega),
      mem_exampleA_iff.mpr ⟨1, by omega, rfl⟩, ?_⟩
    exact (three_le_dist_examplePt (n := 1) (m := 1) le_rfl le_rfl).2.mpr ⟨rfl, rfl⟩

/-- The pair `(exampleA, exampleB)` satisfies Sankar Raj's $P$-property. -/
theorem hasPProperty_exampleA_exampleB : Metric.HasPProperty exampleA exampleB := by
  rw [Metric.hasPProperty_iff, proximalSubset_exampleA_exampleB, proximalSubset_exampleB_exampleA]
  refine ⟨singleton_nonempty _, fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ _ _ ↦ ?_⟩
  rcases hx₁ with rfl; rcases hx₂ with rfl; rcases hy₁ with rfl; rcases hy₂ with rfl
  simp

/-- The pair `(exampleA, exampleB)` satisfies the weak $P$-property. -/
theorem hasWeakPProperty_exampleA_exampleB : Metric.HasWeakPProperty exampleA exampleB :=
  hasPProperty_exampleA_exampleB.hasWeakPProperty

/-- The set `exampleA` is approximately compact with respect to `exampleB`. -/
theorem isApproximativelyCompactWRT_exampleA_exampleB :
    Metric.IsApproximativelyCompactWRT exampleA exampleB := by
  refine isClosed_exampleA.isApproximativelyCompactWRT_of_subseq fun u _ ⟨y, _, htend⟩ ↦ ?_
  let R : ℝ := y.1 + Metric.infDist y exampleA + 1
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let S : Set TriangularSpace := { x : TriangularSpace | dist y x ≤ Metric.infDist y exampleA + 1 }
  have hS_finite : S.Finite := by
    let f : ℕ → TriangularSpace := fun n ↦ if h : 1 ≤ n then examplePt n h else y
    refine ((Set.finite_Iio N).image f).subset fun x hx ↦ ?_
    obtain ⟨n, hn, hxn⟩ := mem_triangularSet_iff.mp x.2
    have hdist : dist y x ≤ Metric.infDist y exampleA + 1 := hx
    have h2 : x.1 - y.1 ≤ dist y x := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact le_abs_self _
    have hn_lt : n < N := Nat.cast_lt.mp (lt_of_le_of_lt (by linarith [le_triangularNum n]) hN)
    refine ⟨n, hn_lt, ?_⟩
    simp only [f]
    split_ifs
    exact Subtype.ext hxn.symm
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (lt_add_one (Metric.infDist y exampleA))))
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    hS_finite.isCompact.tendsto_subseq (fun k ↦ hK (k + K) (Nat.le_add_left K k))
  exact ⟨v, fun k ↦ φ k + K, hφ.add_const K, hv⟩

/-- The mapping `exampleT` sends the proximal subset $A_0$ into $B_0$. -/
theorem mapsTo_proximal_exampleT :
    ∀ x : exampleA, (x : TriangularSpace) ∈ Metric.proximalSubset exampleA exampleB →
      (exampleT x : TriangularSpace) ∈ Metric.proximalSubset exampleB exampleA := by
  intro x hx
  rw [proximalSubset_exampleA_exampleB, mem_singleton_iff] at hx
  rw [proximalSubset_exampleB_exampleA, mem_singleton_iff]
  exact exampleT_apply_three_mul le_rfl hx

/-- The mapping `exampleT` is continuous on `exampleA`. -/
theorem continuous_exampleT : Continuous exampleT :=
  continuous_of_discreteTopology

private lemma dist_exampleT_add_three_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    {x y : exampleA} (hx : (x : TriangularSpace) = examplePt (3 * n) (by omega))
    (hy : (y : TriangularSpace) = examplePt (3 * m) (by omega)) :
    dist (exampleT x : TriangularSpace) (exampleT y : TriangularSpace) + 3 ≤
      dist (x : TriangularSpace) (y : TriangularSpace) := by
  rw [exampleT_apply_three_mul hn hx, exampleT_apply_three_mul (by omega) hy, hx, hy,
    dist_examplePt, dist_examplePt]
  have hn_succ : 3 * n = (3 * n - 1) + 1 := by omega
  have hm_succ : 3 * m = (3 * m - 1) + 1 := by omega
  have hle1 := strictMono_triangularNum.monotone (by omega : 3 * n ≤ 3 * m)
  have hle2 := strictMono_triangularNum.monotone (by omega : 3 * n - 1 ≤ 3 * m - 1)
  rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
  have htn : triangularNum (3 * n) = triangularNum (3 * n - 1) + (3 * n : ℝ) := by
    have hcast : ((3 * n - 1 : ℕ) + 1 : ℝ) = 3 * n := by exact_mod_cast hn_succ.symm
    conv_lhs => rw [hn_succ, triangularNum_succ, hcast]
  have htm : triangularNum (3 * m) = triangularNum (3 * m - 1) + (3 * m : ℝ) := by
    have hcast : ((3 * m - 1 : ℕ) + 1 : ℝ) = 3 * m := by exact_mod_cast hm_succ.symm
    conv_lhs => rw [hm_succ, triangularNum_succ, hcast]
  have hmn_real : (3 * n : ℝ) + 3 ≤ (3 * m : ℝ) := by
    exact_mod_cast (by omega : 3 * n + 3 ≤ 3 * m)
  linarith

/-- Global $\theta$-$\phi$ contraction inequality on `exampleA` with $\theta(t) = \exp(t)$ and
$\varphi(t) = \frac{1}{2} t + \frac{1}{2}$ for all distinct images $T u_1 \neq T u_2$. -/
theorem isGenThetaPhiProximalContraction2_exampleT_global :
    ∃ θ φ : ℝ → ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
      ∀ u₁ u₂ : exampleA, exampleT u₁ ≠ exampleT u₂ →
        θ (dist (exampleT u₁ : TriangularSpace) (exampleT u₂ : TriangularSpace)) ≤
          φ (θ (dist (u₁ : TriangularSpace) (u₂ : TriangularSpace))) := by
  refine ⟨Real.exp, fun t : ℝ ↦ (1 / 2 : ℝ) * t + (1 - 1 / 2), isThetaFunction_exp,
    isPhiFunction_linear (c := 1 / 2) (by norm_num) (by norm_num), fun u₁ u₂ hne ↦ ?_⟩
  obtain ⟨n, hn, hu₁⟩ := eq_examplePt_of_mem_exampleA u₁.2
  obtain ⟨m, hm, hu₂⟩ := eq_examplePt_of_mem_exampleA u₂.2
  have hnm : n ≠ m := fun heq ↦ hne (Subtype.ext (by
    rw [exampleT_apply_three_mul hn hu₁, exampleT_apply_three_mul hm hu₂, examplePt_eq_iff]
    omega))
  have hdist_le : dist (exampleT u₁ : TriangularSpace) (exampleT u₂ : TriangularSpace) ≤
      dist (u₁ : TriangularSpace) (u₂ : TriangularSpace) - 3 := by
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · linarith [dist_exampleT_add_three_le hn hlt hu₁ hu₂]
    · rw [dist_comm (exampleT u₁ : TriangularSpace), dist_comm (u₁ : TriangularSpace)]
      linarith [dist_exampleT_add_three_le hm hgt hu₂ hu₁]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp3 : (2 : ℝ) < Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith
  have hexp_le : Real.exp (dist (exampleT u₁ : TriangularSpace) (exampleT u₂ : TriangularSpace)) ≤
      Real.exp (-3) * Real.exp (dist (u₁ : TriangularSpace) (u₂ : TriangularSpace)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp3.le
  have hmul := mul_le_mul_of_nonneg_right hexp_neg3
    (Real.exp_pos (dist (u₁ : TriangularSpace) (u₂ : TriangularSpace))).le
  linarith

/-- The mapping `exampleT` is a generalized $\theta$-$\phi$-proximal contraction of the second
kind on `(exampleA, exampleB)` witnessed by $\theta(t) = \exp(t)$ and $\varphi(t) = t^{1/2}$. -/
theorem isGenThetaPhiProximalContraction2_exampleT :
    IsGenThetaPhiProximalContraction2 exampleT := by
  rw [isGenThetaPhiProximalContraction2_iff]
  refine ⟨Real.exp, fun t : ℝ ↦ t ^ (1 / 2 : ℝ), 1, 0, 0, 0,
    isThetaFunction_exp, isPhiFunction_rpow (by norm_num) (by norm_num),
    zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
    fun u₁ u₂ v₁ v₂ hne h₁ h₂ ↦ ?_⟩
  have hu₁_prox : (u₁ : TriangularSpace) ∈ Metric.proximalSubset exampleA exampleB :=
    Metric.mem_proximalSubset_iff.mpr ⟨u₁.2, (exampleT v₁ : TriangularSpace), (exampleT v₁).2, h₁⟩
  have hu₂_prox : (u₂ : TriangularSpace) ∈ Metric.proximalSubset exampleA exampleB :=
    Metric.mem_proximalSubset_iff.mpr ⟨u₂.2, (exampleT v₂ : TriangularSpace), (exampleT v₂).2, h₂⟩
  rw [proximalSubset_exampleA_exampleB, mem_singleton_iff] at hu₁_prox hu₂_prox
  exact False.elim (hne (congrArg exampleT (Subtype.ext (hu₁_prox.trans hu₂_prox.symm))))

/-- The worked example admits a unique best proximity point in `exampleA`, namely $\lambda_3 = 6$
with $T(\lambda_3) = \lambda_2 = 3$. -/
theorem example_unique_bestProximityPoint :
    (∃! u : exampleA, Metric.IsBestProximityPoint exampleA exampleB exampleT u) ∧
      Metric.IsBestProximityPoint exampleA exampleB exampleT
        ⟨examplePt 3 (by omega), mem_exampleA_iff.mpr ⟨1, le_rfl, examplePt_coe _ _⟩⟩ := by
  refine ⟨(theorem_3_4 isClosed_exampleA mapsTo_proximal_exampleT
    hasWeakPProperty_exampleA_exampleB continuous_exampleT
    isGenThetaPhiProximalContraction2_exampleT).1, ?_⟩
  rw [Metric.isBestProximityPoint_iff, setInfDist_exampleA_exampleB,
    exampleT_apply_three_mul le_rfl rfl]
  exact (three_le_dist_examplePt (n := 1) (m := 1) le_rfl le_rfl).2.mpr ⟨rfl, rfl⟩

end WorkedExample

section ErrataCounterexamples

/-- Literal compiled contraction condition of the first kind using $u_1 \neq v_1$ in place of
$u_1 \neq u_2$ while retaining $a + b + c + 2h \le 1$. -/
@[nolint defsWithUnderscore]
def IsLiteralContraction1WithBound {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
    ∀ u₁ u₂ v₁ v₂ : A, u₁ ≠ v₁ →
      dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
      dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
      let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X)) (dist (u₁ : X) (v₁ : X))
        (dist (u₂ : X) (v₂ : X)) (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
      0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsLiteralContraction1WithBound`. -/
theorem isLiteralContraction1WithBound_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsLiteralContraction1WithBound T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
        ∀ u₁ u₂ v₁ v₂ : A, u₁ ≠ v₁ →
          dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
          dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
          let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X)) (dist (u₁ : X) (v₁ : X))
            (dist (u₂ : X) (v₂ : X)) (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
          0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)) := by
  rfl

/-- Literal compiled contraction condition of the second kind using $T u_1 \neq T v_1$ in place of
$T u_1 \neq T u_2$ while retaining $a + b + c + 2h \le 1$. -/
@[nolint defsWithUnderscore]
def IsLiteralContraction2WithBound {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
    ∀ u₁ u₂ v₁ v₂ : A, T u₁ ≠ T v₁ →
      dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
      dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
      let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
        (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
        (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
      0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsLiteralContraction2WithBound`. -/
theorem isLiteralContraction2WithBound_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsLiteralContraction2WithBound T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ a + b + c + 2 * h ≤ 1 ∧ c ≠ 1 ∧
        ∀ u₁ u₂ v₁ v₂ : A, T u₁ ≠ T v₁ →
          dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
          dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
          let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
            (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
            (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
          0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)) := by
  rfl

/-- Generalized $\theta$-$\phi$-proximal contraction of the first kind omitting the parameter sum
bound $a + b + c + 2h \le 1$. -/
@[nolint defsWithUnderscore]
def IsUnboundedContraction1 {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≠ 1 ∧
    ∀ u₁ u₂ v₁ v₂ : A, u₁ ≠ u₂ →
      dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
      dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
      let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X)) (dist (u₁ : X) (v₁ : X))
        (dist (u₂ : X) (v₂ : X)) (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
      0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsUnboundedContraction1`. -/
theorem isUnboundedContraction1_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsUnboundedContraction1 T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≠ 1 ∧
        ∀ u₁ u₂ v₁ v₂ : A, u₁ ≠ u₂ →
          dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
          dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
          let R := proximalLinearComb a b c h (dist (v₁ : X) (v₂ : X)) (dist (u₁ : X) (v₁ : X))
            (dist (u₂ : X) (v₂ : X)) (dist (v₁ : X) (u₂ : X)) (dist (v₂ : X) (u₁ : X))
          0 < R ∧ θ (dist (u₁ : X) (u₂ : X)) ≤ φ (θ R)) := by
  rfl

/-- Generalized $\theta$-$\phi$-proximal contraction of the second kind omitting the parameter sum
bound $a + b + c + 2h \le 1$. -/
@[nolint defsWithUnderscore]
def IsUnboundedContraction2 {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) : Prop :=
  ∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≠ 1 ∧
    ∀ u₁ u₂ v₁ v₂ : A, T u₁ ≠ T u₂ →
      dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
      dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
      let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
        (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
        (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
      0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)

/-- Unfolding identity for `IsUnboundedContraction2`. -/
theorem isUnboundedContraction2_def {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (T : A → B) :
    IsUnboundedContraction2 T =
      (∃ θ φ : ℝ → ℝ, ∃ a b c h : ℝ, IsThetaFunction θ ∧ IsPhiFunction φ ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ h ∧ c ≠ 1 ∧
        ∀ u₁ u₂ v₁ v₂ : A, T u₁ ≠ T u₂ →
          dist (u₁ : X) (T v₁ : X) = Metric.setInfDist A B →
          dist (u₂ : X) (T v₂ : X) = Metric.setInfDist A B →
          let R := proximalLinearComb a b c h (dist (T v₁ : X) (T v₂ : X))
            (dist (T u₁ : X) (T v₁ : X)) (dist (T u₂ : X) (T v₂ : X))
            (dist (T v₁ : X) (T u₂ : X)) (dist (T v₂ : X) (T u₁ : X))
          0 < R ∧ θ (dist (T u₁ : X) (T u₂ : X)) ≤ φ (θ R)) := by
  rfl

private lemma dist_two_mul (x y : ℝ) : dist (2 * x) (2 * y) = 2 * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Counterexample to uniqueness under the literal side conditions $u_1 \neq v_1$ and
$T u_1 \neq T v_1$: the identity map on $[0, 1]$ satisfies all metric, topological, and literal
contraction hypotheses while admitting both $0$ and $1$ as best proximity points. -/
theorem erratum1_uniqueness_counterexample :
    let A : Set ℝ := Icc (0 : ℝ) 1
    let B : Set ℝ := Icc (0 : ℝ) 1
    let T : A → B := id
    let p₀ : A := ⟨0, by simp [A]⟩
    let p₁ : A := ⟨1, by simp [A]⟩
    A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧
      Metric.IsApproximativelyCompactWRT B A ∧ Metric.IsApproximativelyCompactWRT A B ∧
      (∀ x : A, (x : ℝ) ∈ Metric.proximalSubset A B →
        (T x : ℝ) ∈ Metric.proximalSubset B A) ∧
      Metric.HasWeakPProperty A B ∧ Continuous T ∧
      IsLiteralContraction1WithBound T ∧
      IsLiteralContraction2WithBound T ∧
      Metric.IsBestProximityPoint A B T p₀ ∧
      Metric.IsBestProximityPoint A B T p₁ ∧
      p₀ ≠ p₁ ∧ T p₀ ≠ T p₁ := by
  dsimp only
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hset : Metric.setInfDist (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = 0 := Metric.setInfDist_self _
  refine ⟨hne, hne, isClosed_Icc, isClosed_Icc,
    Metric.isApproximativelyCompactWRT_self _, Metric.isApproximativelyCompactWRT_self _,
    fun x hx ↦ hx, Metric.hasWeakPProperty_self hne, continuous_id, ?_, ?_, ?_, ?_,
    fun h ↦ zero_ne_one (congrArg Subtype.val h), fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  · refine ⟨Real.exp, fun t : ℝ ↦ (1 / 2 : ℝ) * t + (1 - 1 / 2), 1, 0, 0, 0,
      isThetaFunction_exp, isPhiFunction_linear (c := 1 / 2) (by norm_num) (by norm_num),
      zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
      fun u₁ _ v₁ _ hne_uv h₁ _ ↦ ?_⟩
    rw [hset, dist_eq_zero] at h₁
    exact False.elim (hne_uv (Subtype.ext h₁))
  · refine ⟨Real.exp, fun t : ℝ ↦ (1 / 2 : ℝ) * t + (1 - 1 / 2), 1, 0, 0, 0,
      isThetaFunction_exp, isPhiFunction_linear (c := 1 / 2) (by norm_num) (by norm_num),
      zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
      fun u₁ _ v₁ _ hne_uv h₁ _ ↦ ?_⟩
    rw [hset, dist_eq_zero] at h₁
    exact False.elim (hne_uv (congrArg id (Subtype.ext h₁)))
  · rw [Metric.isBestProximityPoint_iff, hset, id_eq, dist_self]
  · rw [Metric.isBestProximityPoint_iff, hset, id_eq, dist_self]

/-- Counterexample showing that the literal side condition $u_1 \neq v_1$ permits $u_1 = u_2$,
evaluating $\theta(d(u_1, u_2))$ at $d(u_1, u_2) = 0 \notin (0, \infty)$. -/
theorem erratum1_domain_zero_counterexample :
    let A : Set ℝ := Icc (0 : ℝ) 1
    let B : Set ℝ := Icc (0 : ℝ) 1
    let T : A → B := fun _ ↦ ⟨0, by simp [B]⟩
    let u₁ : A := ⟨0, by simp [A]⟩
    let u₂ : A := ⟨0, by simp [A]⟩
    let v₁ : A := ⟨1, by simp [A]⟩
    let v₂ : A := ⟨1, by simp [A]⟩
    u₁ ≠ v₁ ∧
      dist (u₁ : ℝ) (T v₁ : ℝ) = Metric.setInfDist A B ∧
      dist (u₂ : ℝ) (T v₂ : ℝ) = Metric.setInfDist A B ∧
      dist (u₁ : ℝ) (u₂ : ℝ) = 0 ∧ dist (u₁ : ℝ) (u₂ : ℝ) ∉ Ioi (0 : ℝ) := by
  dsimp only
  have hset : Metric.setInfDist (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) = 0 := Metric.setInfDist_self _
  refine ⟨fun h ↦ zero_ne_one (congrArg Subtype.val h), ?_, ?_, dist_self 0, by simp⟩
  · rw [hset, dist_self]
  · rw [hset, dist_self]

/-- Counterexample to existence when the parameter sum bound $a + b + c + 2h \le 1$ is omitted:
$T(x) = 2x$ on $[1, \infty)$ satisfies all metric, topological, and unbounded contraction
hypotheses (with $a = 3$, $b = c = h = 0$, $\theta(t) = e^t$, and $\varphi(t) = t^{3/4}$) yet has
no best proximity point. -/
theorem erratum2_existence_counterexample :
    let A : Set ℝ := Ici (1 : ℝ)
    let B : Set ℝ := Ici (1 : ℝ)
    let T : A → B := fun x ↦ ⟨2 * x.1, by have := x.2; rw [mem_Ici] at this ⊢; linarith⟩
    A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧
      Metric.IsApproximativelyCompactWRT B A ∧ Metric.IsApproximativelyCompactWRT A B ∧
      (∀ x : A, (x : ℝ) ∈ Metric.proximalSubset A B →
        (T x : ℝ) ∈ Metric.proximalSubset B A) ∧
      Metric.HasWeakPProperty A B ∧ Continuous T ∧
      IsUnboundedContraction1 T ∧
      IsUnboundedContraction2 T ∧
      ∀ u : A, ¬ Metric.IsBestProximityPoint A B T u := by
  dsimp only
  have hne : (Ici (1 : ℝ)).Nonempty := ⟨1, self_mem_Ici⟩
  have hset : Metric.setInfDist (Ici (1 : ℝ)) (Ici (1 : ℝ)) = 0 := Metric.setInfDist_self _
  let T : Ici (1 : ℝ) → Ici (1 : ℝ) :=
    fun x ↦ ⟨2 * x.1, by have := x.2; rw [mem_Ici] at this ⊢; linarith⟩
  have hcont : Continuous T :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  refine ⟨hne, hne, isClosed_Ici, isClosed_Ici,
    Metric.isApproximativelyCompactWRT_self _, Metric.isApproximativelyCompactWRT_self _,
    fun x _ ↦ by rw [Metric.proximalSubset_self]; exact (T x).2,
    Metric.hasWeakPProperty_self hne, hcont, ?_, ?_, ?_⟩
  · refine ⟨Real.exp, fun t : ℝ ↦ t ^ (3 / 4 : ℝ), 3, 0, 0, 0,
      isThetaFunction_exp, isPhiFunction_rpow (by norm_num) (by norm_num),
      by norm_num, le_rfl, le_rfl, le_rfl, by norm_num,
      fun u₁ u₂ v₁ v₂ hne_u h₁ h₂ ↦ ?_⟩
    rw [hset, dist_eq_zero] at h₁ h₂
    have hu₁ : (u₁ : ℝ) = 2 * (v₁ : ℝ) := h₁
    have hu₂ : (u₂ : ℝ) = 2 * (v₂ : ℝ) := h₂
    have hv_pos : 0 < dist (v₁ : ℝ) (v₂ : ℝ) :=
      dist_pos.mpr fun h ↦ hne_u (Subtype.ext (by rw [hu₁, hu₂, h]))
    have hR : proximalLinearComb 3 0 0 0 (dist (v₁ : ℝ) (v₂ : ℝ))
        (dist (u₁ : ℝ) (v₁ : ℝ)) (dist (u₂ : ℝ) (v₂ : ℝ))
        (dist (v₁ : ℝ) (u₂ : ℝ)) (dist (v₂ : ℝ) (u₁ : ℝ)) = 3 * dist (v₁ : ℝ) (v₂ : ℝ) := by
      rw [proximalLinearComb_apply]
      ring
    dsimp only
    rw [hR]
    refine ⟨by positivity, ?_⟩
    rw [hu₁, hu₂, dist_two_mul, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ⟨Real.exp, fun t : ℝ ↦ t ^ (3 / 4 : ℝ), 3, 0, 0, 0,
      isThetaFunction_exp, isPhiFunction_rpow (by norm_num) (by norm_num),
      by norm_num, le_rfl, le_rfl, le_rfl, by norm_num,
      fun u₁ u₂ v₁ v₂ hne_Tu h₁ h₂ ↦ ?_⟩
    rw [hset, dist_eq_zero] at h₁ h₂
    have hu₁ : (u₁ : ℝ) = 2 * (v₁ : ℝ) := h₁
    have hu₂ : (u₂ : ℝ) = 2 * (v₂ : ℝ) := h₂
    have hTv_pos : 0 < dist (2 * (v₁ : ℝ)) (2 * (v₂ : ℝ)) :=
      dist_pos.mpr fun h ↦ hne_Tu (Subtype.ext (by
        change 2 * (u₁ : ℝ) = 2 * (u₂ : ℝ)
        rw [hu₁, hu₂, h]))
    have hR : proximalLinearComb 3 0 0 0 (dist (T v₁ : ℝ) (T v₂ : ℝ))
        (dist (T u₁ : ℝ) (T v₁ : ℝ)) (dist (T u₂ : ℝ) (T v₂ : ℝ))
        (dist (T v₁ : ℝ) (T u₂ : ℝ)) (dist (T v₂ : ℝ) (T u₁ : ℝ)) =
        3 * dist (2 * (v₁ : ℝ)) (2 * (v₂ : ℝ)) := by
      rw [proximalLinearComb_apply]
      change 3 * dist (2 * (v₁ : ℝ)) (2 * (v₂ : ℝ)) + 0 * _ + 0 * _ + 0 * _ = _
      ring
    dsimp only
    rw [hR]
    refine ⟨by positivity, ?_⟩
    rw [hu₁, hu₂, dist_two_mul, ← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · intro u hu
    rw [Metric.isBestProximityPoint_iff, hset, dist_eq_zero] at hu
    change (u : ℝ) = 2 * (u : ℝ) at hu
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := u.2
    linarith

/-- Discrepancies in the worked example: $\lambda_6 \in A \setminus A_0$ (so $A_0 \neq A$) and
$t \mapsto \exp(t) + 1 \notin \Theta$. -/
theorem erratum3_example_discrepancy :
    examplePt 6 (by omega) ∈ exampleA ∧
      examplePt 6 (by omega) ∉ Metric.proximalSubset exampleA exampleB ∧
      Metric.proximalSubset exampleA exampleB ≠ exampleA ∧
      ¬ IsThetaFunction (fun t : ℝ ↦ Real.exp t + 1) := by
  refine ⟨mem_exampleA_iff.mpr ⟨2, by omega, rfl⟩, ?_, ?_, not_isThetaFunction_exp_add_one⟩
  · intro hmem
    rw [proximalSubset_exampleA_exampleB, mem_singleton_iff, examplePt_eq_iff] at hmem
    omega
  · intro heq
    have hmemA : examplePt 6 (by omega) ∈ exampleA := mem_exampleA_iff.mpr ⟨2, by omega, rfl⟩
    have hmem : examplePt 6 (by omega) ∈ Metric.proximalSubset exampleA exampleB :=
      heq.symm ▸ hmemA
    rw [proximalSubset_exampleA_exampleB, mem_singleton_iff, examplePt_eq_iff] at hmem
    omega

/-- Counterexample showing that $\varphi(t) = t^{1/2}$ fails the global contraction inequality
on `exampleA` at the pair $(\lambda_3, \lambda_9)$ where $d(T\lambda_3, T\lambda_9) = 33$ and
$d(\lambda_3, \lambda_9) = 39$. -/
theorem not_rpow_half_contraction_exampleT :
    let u₁ : exampleA :=
      ⟨examplePt 3 (by omega), mem_exampleA_iff.mpr ⟨1, le_rfl, examplePt_coe _ _⟩⟩
    let u₂ : exampleA :=
      ⟨examplePt 9 (by omega), mem_exampleA_iff.mpr ⟨3, by omega, examplePt_coe _ _⟩⟩
    ¬ (Real.exp (dist (exampleT u₁ : TriangularSpace) (exampleT u₂ : TriangularSpace)) ≤
      (Real.exp (dist (u₁ : TriangularSpace) (u₂ : TriangularSpace))) ^ (1 / 2 : ℝ)) := by
  dsimp only
  rw [exampleT_apply_three_mul (n := 1) le_rfl rfl,
    exampleT_apply_three_mul (n := 3) (by omega) rfl, dist_examplePt, dist_examplePt]
  have h1 : |triangularNum 2 - triangularNum 8| = 33 := by norm_num [triangularNum_def]
  have h2 : |triangularNum 3 - triangularNum 9| = 39 := by norm_num [triangularNum_def]
  rw [h1, h2, ← Real.exp_mul]
  intro hle
  linarith [Real.exp_le_exp.mp hle]

end ErrataCounterexamples

end Papers.arxiv_2309_08606
