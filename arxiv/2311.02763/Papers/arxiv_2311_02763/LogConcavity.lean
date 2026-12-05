module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Levin, Erik Learned-Miller,
   "Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring Constraints on
   Frequencies or Their Partial Sums", arXiv:2311.02763, https://arxiv.org/abs/2311.02763.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02763.PartialSumMConvex
public import Papers.arxiv_2311_02763.RectangleMConvex

/-!
# Strong and Complete Log-Concavity of Constrained Multinomial Likelihoods

Formalizes the main statistical consequences of Bruce Levin and Erik Learned-Miller,
*Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring Constraints on
Frequencies or Their Partial Sums* (`arXiv:2311.02763v1`), combining Theorems 3.1 and 3.2 with
Brändén–Huh's characterizations of Lorentzian, strongly log-concave, and completely log-concave
polynomials (Section 2, items `(a)`–`(c)` and Theorem 3.10).

## Main declarations

- `Papers.arxiv_2311_02763.iterDirDerivList`,
  `Papers.arxiv_2311_02763.IsCompletelyLogConcave`:
  iterated directional derivatives $D_{a_1} \cdots D_{a_k} f$ along nonnegative direction vectors
  and complete log-concavity on the positive orthant $(0, \infty)^I$.
- `Papers.arxiv_2311_02763.isCompletelyLogConcave_of_isLorentzian`,
  `Papers.arxiv_2311_02763.IsCompletelyLogConcave.isStronglyLogConcave`,
  `Papers.arxiv_2311_02763.isLorentzian_iff_isCompletelyLogConcave`,
  `Papers.arxiv_2311_02763.lorentzian_equivalences`:
  equivalence of Lorentzian, strongly log-concave, completely log-concave, and M-convex-support
  quadratic-Hessian conditions for homogeneous real polynomials (Section 2, `(a)`–`(c)`).
- `Papers.arxiv_2311_02763.isLorentzian_censoredLikelihoodPoly_iff`:
  **Brändén–Huh Theorem 3.10**: for $C \subseteq \Omega_{m,n}$, the likelihood polynomial
  `censoredLikelihoodPoly C` is Lorentzian of degree $n$ if and only if $C$ is M-convex.
- `Papers.arxiv_2311_02763.isLorentzian_censoredLikelihoodPoly_rectFinset`,
  `Papers.arxiv_2311_02763.isStronglyLogConcave_censoredLikelihoodPoly_rectFinset`,
  `Papers.arxiv_2311_02763.isCompletelyLogConcave_censoredLikelihoodPoly_rectFinset`,
  `Papers.arxiv_2311_02763.log_concave_censoredLikelihood_rectFinset`:
  Lorentzianity, strong log-concavity, complete log-concavity, and simplex log-concavity of the
  rectangular interval-censored multinomial likelihood $L(p \mid R_{m,n}(l, u))$.
- `Papers.arxiv_2311_02763.isLorentzian_censoredLikelihoodPoly_partialSumFinset`,
  `Papers.arxiv_2311_02763.isStronglyLogConcave_censoredLikelihoodPoly_partialSumFinset`,
  `Papers.arxiv_2311_02763.isCompletelyLogConcave_censoredLikelihoodPoly_partialSumFinset`,
  `Papers.arxiv_2311_02763.log_concave_censoredLikelihood_partialSumFinset`:
  Lorentzianity, strong log-concavity, complete log-concavity, and simplex log-concavity of the
  partial-sum interval-censored multinomial likelihood $L(p \mid W_{m,n}(l, u))$.
- `Papers.arxiv_2311_02763.main_theorems_intended_domain_witness`:
  concrete non-degenerate instantiation on $m = 3, n = 4$ verifying joint inhabitation of all
  hypotheses.

## Source correspondence

- `start.tex` (Abstract, lines 41–43) and
  `main.tex`:
  - Section 2, `(a)`–`(c)` (lines 35–39): `iterDirDerivList`, `IsCompletelyLogConcave`,
    `isCompletelyLogConcave_of_isLorentzian`, `IsCompletelyLogConcave.isStronglyLogConcave`,
    `isLorentzian_iff_isCompletelyLogConcave`, `lorentzian_equivalences`.
  - Section 2, Brändén–Huh Theorem 3.10 (line 42): `isLorentzian_censoredLikelihoodPoly_iff`,
    `concaveOn_log_eval_censoredLikelihoodPoly_of_isMConvex`,
    `log_concave_censoredLikelihood_of_isMConvex`.
  - Section 1 & Section 2 main results for $R_{m,n}(l, u)$ and $W_{m,n}(l, u)$ (lines 2, 42–43):
    `isLorentzian_censoredLikelihoodPoly_rectFinset`,
    `isStronglyLogConcave_censoredLikelihoodPoly_rectFinset`,
    `isCompletelyLogConcave_censoredLikelihoodPoly_rectFinset`,
    `log_concave_censoredLikelihood_rectFinset`,
    `isLorentzian_censoredLikelihoodPoly_partialSumFinset`,
    `isStronglyLogConcave_censoredLikelihoodPoly_partialSumFinset`,
    `isCompletelyLogConcave_censoredLikelihoodPoly_partialSumFinset`,
    `log_concave_censoredLikelihood_partialSumFinset`.
-/

@[expose] public section

open Convexity Finset MvPolynomial
open scoped NNReal

namespace Papers.arxiv_2311_02763

/-! ### 1. Completely Log-Concave Polynomials and Brändén–Huh Equivalences `(a)`–`(c)` -/

/-- Iterated directional derivative $D_{a_1} \cdots D_{a_k} f$ along a list of direction vectors
`as : List (I → R)`, where $D_a = \sum_{j \in I} a_j \, \partial / \partial w_j$. -/
noncomputable def iterDirDerivList {I R : Type*} [CommRing R] [Fintype I] :
    List (I → R) → MvPolynomial I R → MvPolynomial I R
  | [], f => f
  | a :: as, f => MvPolynomial.dirDeriv a (iterDirDerivList as f)

@[simp]
lemma iterDirDerivList_nil {I R : Type*} [CommRing R] [Fintype I] (f : MvPolynomial I R) :
    iterDirDerivList [] f = f := rfl

@[simp]
lemma iterDirDerivList_cons {I R : Type*} [CommRing R] [Fintype I]
    (a : I → R) (as : List (I → R)) (f : MvPolynomial I R) :
    iterDirDerivList (a :: as) f = MvPolynomial.dirDeriv a (iterDirDerivList as f) := rfl

lemma iterDirDerivList_append {I R : Type*} [CommRing R] [Fintype I]
    (as bs : List (I → R)) (f : MvPolynomial I R) :
    iterDirDerivList (as ++ bs) f = iterDirDerivList as (iterDirDerivList bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

private lemma iterDirDerivList_isLorentzian {I : Type*} [Fintype I]
    {as : List (I → ℝ)} (has : ∀ a ∈ as, ∀ j : I, 0 ≤ a j) :
    ∀ {d : ℕ} {f : MvPolynomial I ℝ}, f.IsLorentzian d →
      (iterDirDerivList as f).IsLorentzian (d - as.length) := by
  induction as with
  | nil =>
    intro d f hf
    simpa using hf
  | cons a as ih =>
    intro d f hf
    have ha : ∀ j : I, 0 ≤ a j := has a (List.mem_cons_self ..)
    have has' : ∀ b ∈ as, ∀ j : I, 0 ≤ b j := fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    simp only [iterDirDerivList_cons, List.length_cons, Nat.sub_succ]
    exact (ih has' hf).dirDeriv ha

private lemma dirDeriv_single_eq_pderiv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i : I) (f : MvPolynomial I R) :
    MvPolynomial.dirDeriv (Pi.single i 1) f = MvPolynomial.pderiv i f := by
  rw [MvPolynomial.dirDeriv_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma exists_list_iterPDeriv_eq {I : Type*} [Fintype I] (α : I →₀ ℕ) :
    ∃ as : List (I → ℝ),
      (∀ a ∈ as, ∀ j : I, 0 ≤ a j) ∧
        ∀ f : MvPolynomial I ℝ, MvPolynomial.iterPDeriv α f = iterDirDerivList as f := by
  classical
  induction α using Finsupp.induction_linear with
  | zero =>
    refine ⟨[], fun _ h ↦ by simp at h, fun f ↦ ?_⟩
    simp
  | add β γ ihβ ihγ =>
    obtain ⟨bs, hbs, hfeqβ⟩ := ihβ
    obtain ⟨cs, hcs, hfeqγ⟩ := ihγ
    refine ⟨bs ++ cs, fun a ha ↦ ?_, fun f ↦ ?_⟩
    · rcases List.mem_append.mp ha with hb | hc
      · exact hbs a hb
      · exact hcs a hc
    · rw [MvPolynomial.iterPDeriv_add]
      change MvPolynomial.iterPDeriv β (MvPolynomial.iterPDeriv γ f) = iterDirDerivList (bs ++ cs) f
      rw [hfeqγ, hfeqβ, iterDirDerivList_append]
  | single i k =>
    induction k with
    | zero =>
      refine ⟨[], fun _ h ↦ by simp at h, fun f ↦ ?_⟩
      simp
    | succ k ihk =>
      obtain ⟨as, has, hfeq⟩ := ihk
      refine ⟨Pi.single i (1 : ℝ) :: as, fun a ha ↦ ?_, fun f ↦ ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
        · exact has a ha'
      · rw [show Finsupp.single i (k + 1) = Finsupp.single i 1 + Finsupp.single i k by
            rw [← Finsupp.single_add]; congr 1; omega,
          MvPolynomial.iterPDeriv_add]
        change MvPolynomial.iterPDeriv (Finsupp.single i 1)
          (MvPolynomial.iterPDeriv (Finsupp.single i k) f) =
            iterDirDerivList (Pi.single i (1 : ℝ) :: as) f
        rw [MvPolynomial.iterPDeriv_single, pow_one, hfeq, iterDirDerivList_cons,
          dirDeriv_single_eq_pderiv]
        rfl

/-- **Definition `(b)` (`main.tex:37`)**: a multivariate real polynomial
$f \in \mathbb{R}[w_i : i \in I]$ is *completely log-concave* if it has nonnegative coefficients
and for every $k \ge 0$ and every family of nonnegative direction vectors
$a_1, \dots, a_k \in \mathbb{R}_{\ge 0}^I$, the iterated directional derivative
$D_{a_1} \cdots D_{a_k} f$ is identically zero or log-concave on the positive orthant
$(0, \infty)^I$. -/
def IsCompletelyLogConcave {I : Type*} [Fintype I] (f : MvPolynomial I ℝ) : Prop :=
  (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
    ∀ (as : List (I → ℝ)), (∀ a ∈ as, ∀ j : I, 0 ≤ a j) →
      iterDirDerivList as f = 0 ∨
        ConcaveOn ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ))
          (fun z ↦ Real.log (MvPolynomial.eval z (iterDirDerivList as f)))

lemma isCompletelyLogConcave_def {I : Type*} [Fintype I] (f : MvPolynomial I ℝ) :
    IsCompletelyLogConcave f =
      ((∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
        ∀ (as : List (I → ℝ)), (∀ a ∈ as, ∀ j : I, 0 ≤ a j) →
          iterDirDerivList as f = 0 ∨
            ConcaveOn ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ))
              (fun z ↦ Real.log (MvPolynomial.eval z (iterDirDerivList as f)))) := rfl

@[simp, grind =]
lemma isCompletelyLogConcave_iff {I : Type*} [Fintype I] {f : MvPolynomial I ℝ} :
    IsCompletelyLogConcave f ↔
      (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
        ∀ (as : List (I → ℝ)), (∀ a ∈ as, ∀ j : I, 0 ≤ a j) →
          iterDirDerivList as f = 0 ∨
            ConcaveOn ℝ (Set.pi Set.univ fun _ : I ↦ Set.Ioi (0 : ℝ))
              (fun z ↦ Real.log (MvPolynomial.eval z (iterDirDerivList as f))) := Iff.rfl

/-- Every Lorentzian polynomial over $\mathbb{R}$ is completely log-concave. -/
theorem isCompletelyLogConcave_of_isLorentzian {I : Type*} [Fintype I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hf : f.IsLorentzian d) :
    IsCompletelyLogConcave f := by
  refine ⟨hf.coeff_nonneg, fun as has ↦ ?_⟩
  by_cases h0 : iterDirDerivList as f = 0
  · exact Or.inl h0
  · exact Or.inr ((iterDirDerivList_isLorentzian has hf).concaveOn_log_eval h0)

/-- Every completely log-concave polynomial is strongly log-concave (by specializing directional
derivatives to the coordinate directions $a_r = e_{j_r}$). -/
theorem IsCompletelyLogConcave.isStronglyLogConcave {I : Type*} [Fintype I]
    {f : MvPolynomial I ℝ} (hclc : IsCompletelyLogConcave f) :
    f.IsStronglyLogConcave := by
  refine ⟨hclc.1, fun α ↦ ?_⟩
  obtain ⟨as, has, hfeq⟩ := exists_list_iterPDeriv_eq α
  rw [hfeq f]
  exact hclc.2 as has

/-- **Brändén–Huh Theorem 2.30 (`main.tex:37`, item `(b)`)**: a homogeneous polynomial $f$ of
degree $d$ over $\mathbb{R}$ is Lorentzian if and only if it is completely log-concave. -/
theorem isLorentzian_iff_isCompletelyLogConcave {I : Type*} [Fintype I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hdeg : f.IsHomogeneous d) :
    f.IsLorentzian d ↔ IsCompletelyLogConcave f :=
  ⟨isCompletelyLogConcave_of_isLorentzian,
    fun hclc ↦ hclc.isStronglyLogConcave.isLorentzian hdeg⟩

/-- **Summary of Brändén–Huh Characterizations `(a)`–`(c)` (`main.tex:35-39`)**: for a
homogeneous polynomial $f \in \mathbb{R}[w_i : i \in I]$ of degree $d$, Lorentzianity is
equivalent to strong log-concavity, to complete log-concavity, and to M-convexity of
$\mathrm{supp}(f)$ together with Lorentzian quadratic Hessians of order-$2$ derivatives. -/
theorem lorentzian_equivalences {I : Type*} [Fintype I] {d : ℕ}
    {f : MvPolynomial I ℝ} (hdeg : f.IsHomogeneous d) :
    (f.IsLorentzian d ↔ f.IsStronglyLogConcave) ∧
    (f.IsLorentzian d ↔ IsCompletelyLogConcave f) ∧
    (f.IsLorentzian d ↔ f.HasLorentzianQuadDerivs d ∧ IsMConvex (f.support : Set (I →₀ ℕ))) :=
  ⟨MvPolynomial.isLorentzian_iff_isStronglyLogConcave hdeg,
    isLorentzian_iff_isCompletelyLogConcave hdeg,
    MvPolynomial.isLorentzian_iff⟩

/-! ### 2. Brändén–Huh Theorem 3.10 for Constrained Multinomial Likelihoods -/

/-- **Brändén–Huh Theorem 3.10 (`main.tex:42`)**: for any subset $C \subseteq \Omega_{m,n}$ of
the discrete simplex, the multinomial likelihood polynomial
$\sum_{x \in C} \binom{n}{x} w^x$ is Lorentzian of degree $n$ if and only if $C$ is M-convex. -/
theorem isLorentzian_censoredLikelihoodPoly_iff {m n : ℕ} {C : Finset (Fin m → ℕ)}
    (hC : C ⊆ discreteSimplex m n) :
    (censoredLikelihoodPoly C).IsLorentzian n ↔
      IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ)) := by
  constructor
  · intro hlor
    have hsupp := hlor.isMConvex_support
    rwa [support_censoredLikelihoodPoly] at hsupp
  · intro hM
    rw [censoredLikelihoodPoly_eq_factorial_smul_expGenPoly hC]
    refine (MvPolynomial.isLorentzian_expGenPoly hM fun α hα ↦
      degree_of_mem_toFinsuppFinset_of_subset_discreteSimplex hC hα).smul_of_nonneg ?_
    exact Nat.cast_nonneg _

theorem isStronglyLogConcave_censoredLikelihoodPoly_of_isMConvex {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n)
    (hM : IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ))) :
    (censoredLikelihoodPoly C).IsStronglyLogConcave :=
  ((isLorentzian_censoredLikelihoodPoly_iff hC).mpr hM).isStronglyLogConcave

theorem isCompletelyLogConcave_censoredLikelihoodPoly_of_isMConvex {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n)
    (hM : IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ))) :
    IsCompletelyLogConcave (censoredLikelihoodPoly C) :=
  isCompletelyLogConcave_of_isLorentzian ((isLorentzian_censoredLikelihoodPoly_iff hC).mpr hM)

/-- When $C \subseteq \Omega_{m,n}$ is nonempty, its likelihood generating polynomial is nonzero. -/
theorem censoredLikelihoodPoly_ne_zero_of_nonempty {m : ℕ} {C : Finset (Fin m → ℕ)}
    (hne : C.Nonempty) :
    censoredLikelihoodPoly C ≠ 0 := by
  intro h0
  have hsupp := support_censoredLikelihoodPoly C
  rw [h0, MvPolynomial.support_zero] at hsupp
  exact (toFinsuppFinset_nonempty.mpr hne).ne_empty hsupp.symm

/-- For every nonempty M-convex subset $C \subseteq \Omega_{m,n}$,
$w \mapsto \log \sum_{x \in C} \binom{n}{x} w^x$ is concave on the positive orthant
$(0, \infty)^m$. -/
theorem concaveOn_log_eval_censoredLikelihoodPoly_of_isMConvex {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n)
    (hM : IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ))) (hne : C.Nonempty) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi (0 : ℝ))
      (fun z ↦ Real.log (MvPolynomial.eval z (censoredLikelihoodPoly C))) :=
  ((isLorentzian_censoredLikelihoodPoly_iff hC).mpr hM).concaveOn_log_eval
    (censoredLikelihoodPoly_ne_zero_of_nonempty hne)

/-- The convex combination $a p + b q$ of two probability vectors $p, q \in \Delta_m$
($a + b = 1$) has coordinate sum equal to $1$. -/
theorem convexComb_weightsReal_sum_eq_one {m : ℕ}
    (p q : StdSimplex ℝ≥0 (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    ∑ j : Fin m, (a • weightsReal p + b • weightsReal q) j = 1 := by
  have hp1 : ∑ j : Fin m, weightsReal p j = 1 := by
    simp only [weightsReal_apply]; exact_mod_cast p.total_of_fintype
  have hq1 : ∑ j : Fin m, weightsReal q j = 1 := by
    simp only [weightsReal_apply]; exact_mod_cast q.total_of_fintype
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp1, hq1]
  linarith

/-- **Log-Concavity of Constrained Multinomial Likelihood on the Positive Simplex**: for every
nonempty M-convex subset $C \subseteq \Omega_{m,n}$, any strictly positive probability vectors
$p, q \in \Delta_m$ ($p_j > 0, q_j > 0$), and any convex weights $a, b \ge 0$ with $a + b = 1$,
$$a \log L(p \mid C) + b \log L(q \mid C) \le \log L(a p + b q \mid C).$$ -/
theorem log_concave_censoredLikelihood_of_isMConvex {m n : ℕ}
    {C : Finset (Fin m → ℕ)} (hC : C ⊆ discreteSimplex m n)
    (hM : IsMConvex (toFinsuppFinset C : Set (Fin m →₀ ℕ))) (hne : C.Nonempty)
    (p q : StdSimplex ℝ≥0 (Fin m)) (hp : ∀ j : Fin m, 0 < p.weights j)
    (hq : ∀ j : Fin m, 0 < q.weights j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let r_vec : Fin m → ℝ := a • weightsReal p + b • weightsReal q
    have hr0 : ∀ j : Fin m, 0 ≤ r_vec j := fun j ↦
      add_nonneg (mul_nonneg ha (p.weights j).coe_nonneg)
        (mul_nonneg hb (q.weights j).coe_nonneg)
    have hr1 : ∑ j : Fin m, r_vec j = 1 := convexComb_weightsReal_sum_eq_one p q hab
    a * Real.log (censoredLikelihood n C p) + b * Real.log (censoredLikelihood n C q) ≤
      Real.log (censoredLikelihood n C (stdSimplexOfReal r_vec hr0 hr1)) := by
  intro r_vec hr0 hr1
  have hconc := concaveOn_log_eval_censoredLikelihoodPoly_of_isMConvex hC hM hne
  have hp_pos : weightsReal p ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) :=
    fun j _ ↦ hp j
  have hq_pos : weightsReal q ∈ Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) :=
    fun j _ ↦ hq j
  have hineq := hconc.2 hp_pos hq_pos ha hb hab
  dsimp only [smul_eq_mul] at hineq
  rw [censoredLikelihood_eq_eval_poly hC p, censoredLikelihood_eq_eval_poly hC q,
    censoredLikelihood_eq_eval_poly hC (stdSimplexOfReal r_vec hr0 hr1),
    weightsReal_stdSimplexOfReal]
  exact hineq

/-! ### 3. Main Theorems: Log-Concavity Under Rectangular and Partial-Sum Interval Censoring -/

/-- **Main Theorem (Rectangular Censoring, Lorentzian)**: for every rectangular subset
$R = R_{m,n}(l, u) \subseteq \Omega_{m,n}$, its multinomial likelihood generating polynomial
`censoredLikelihoodPoly R` is Lorentzian of degree $n$. -/
theorem isLorentzian_censoredLikelihoodPoly_rectFinset (m n : ℕ) (l u : Fin m → ℕ) :
    (censoredLikelihoodPoly (rectFinset n l u)).IsLorentzian n :=
  (isLorentzian_censoredLikelihoodPoly_iff (rectFinset_subset_discreteSimplex l u)).mpr
    (isMConvex_rectFinset m n l u)

/-- **Main Theorem (Rectangular Censoring, Strong Log-Concavity)**: for every rectangular subset
$R = R_{m,n}(l, u) \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly R` is strongly log-concave. -/
theorem isStronglyLogConcave_censoredLikelihoodPoly_rectFinset (m n : ℕ) (l u : Fin m → ℕ) :
    (censoredLikelihoodPoly (rectFinset n l u)).IsStronglyLogConcave :=
  (isLorentzian_censoredLikelihoodPoly_rectFinset m n l u).isStronglyLogConcave

/-- **Main Theorem (Rectangular Censoring, Complete Log-Concavity)**: for every rectangular
subset $R = R_{m,n}(l, u) \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly R` is completely
log-concave. -/
theorem isCompletelyLogConcave_censoredLikelihoodPoly_rectFinset (m n : ℕ) (l u : Fin m → ℕ) :
    IsCompletelyLogConcave (censoredLikelihoodPoly (rectFinset n l u)) :=
  isCompletelyLogConcave_of_isLorentzian
    (isLorentzian_censoredLikelihoodPoly_rectFinset m n l u)

/-- **Main Theorem (Rectangular Censoring, Simplex Log-Concavity)**: for every nonempty
rectangular subset $R = R_{m,n}(l, u)$, the multinomial likelihood $p \mapsto L(p \mid R)$ is
log-concave on the positive continuous simplex $\{p \in \Delta_m : p_j > 0\}$. -/
theorem log_concave_censoredLikelihood_rectFinset {m n : ℕ} {l u : Fin m → ℕ}
    (hne : (rectFinset n l u).Nonempty)
    (p q : StdSimplex ℝ≥0 (Fin m)) (hp : ∀ j : Fin m, 0 < p.weights j)
    (hq : ∀ j : Fin m, 0 < q.weights j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let r_vec : Fin m → ℝ := a • weightsReal p + b • weightsReal q
    have hr0 : ∀ j : Fin m, 0 ≤ r_vec j := fun j ↦
      add_nonneg (mul_nonneg ha (p.weights j).coe_nonneg)
        (mul_nonneg hb (q.weights j).coe_nonneg)
    have hr1 : ∑ j : Fin m, r_vec j = 1 := convexComb_weightsReal_sum_eq_one p q hab
    a * Real.log (censoredLikelihood n (rectFinset n l u) p) +
      b * Real.log (censoredLikelihood n (rectFinset n l u) q) ≤
      Real.log (censoredLikelihood n (rectFinset n l u) (stdSimplexOfReal r_vec hr0 hr1)) :=
  log_concave_censoredLikelihood_of_isMConvex (rectFinset_subset_discreteSimplex l u)
    (isMConvex_rectFinset m n l u) hne p q hp hq ha hb hab

/-- **Main Theorem (Partial-Sum Censoring, Lorentzian)**: for every partial sum rectangle
$W = W_{m,n}(l, u) \subseteq \Omega_{m,n}$, its multinomial likelihood generating polynomial
`censoredLikelihoodPoly W` is Lorentzian of degree $n$. -/
theorem isLorentzian_censoredLikelihoodPoly_partialSumFinset (m n : ℕ) (l u : Fin (m - 1) → ℕ) :
    (censoredLikelihoodPoly (partialSumFinset n l u)).IsLorentzian n :=
  (isLorentzian_censoredLikelihoodPoly_iff (partialSumFinset_subset_discreteSimplex l u)).mpr
    (isMConvex_partialSumFinset m n l u)

/-- **Main Theorem (Partial-Sum Censoring, Strong Log-Concavity)**: for every partial sum
rectangle $W = W_{m,n}(l, u) \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly W` is strongly
log-concave. -/
theorem isStronglyLogConcave_censoredLikelihoodPoly_partialSumFinset
    (m n : ℕ) (l u : Fin (m - 1) → ℕ) :
    (censoredLikelihoodPoly (partialSumFinset n l u)).IsStronglyLogConcave :=
  (isLorentzian_censoredLikelihoodPoly_partialSumFinset m n l u).isStronglyLogConcave

/-- **Main Theorem (Partial-Sum Censoring, Complete Log-Concavity)**: for every partial sum
rectangle $W = W_{m,n}(l, u) \subseteq \Omega_{m,n}$, `censoredLikelihoodPoly W` is completely
log-concave. -/
theorem isCompletelyLogConcave_censoredLikelihoodPoly_partialSumFinset
    (m n : ℕ) (l u : Fin (m - 1) → ℕ) :
    IsCompletelyLogConcave (censoredLikelihoodPoly (partialSumFinset n l u)) :=
  isCompletelyLogConcave_of_isLorentzian
    (isLorentzian_censoredLikelihoodPoly_partialSumFinset m n l u)

/-- **Main Theorem (Partial-Sum Censoring, Simplex Log-Concavity)**: for every $m \ge 2$ and
valid partial-sum bounds $l, u$ (`IsPartialSumBounds n l u`), the partial sum rectangle
$W = W_{m,n}(l, u)$ is nonempty and its multinomial likelihood $p \mapsto L(p \mid W)$ is
log-concave on the positive continuous simplex $\{p \in \Delta_m : p_j > 0\}$. -/
theorem log_concave_censoredLikelihood_partialSumFinset {m n : ℕ} (hm : 2 ≤ m)
    {l u : Fin (m - 1) → ℕ} (hb : IsPartialSumBounds n l u)
    (p q : StdSimplex ℝ≥0 (Fin m)) (hp : ∀ j : Fin m, 0 < p.weights j)
    (hq : ∀ j : Fin m, 0 < q.weights j) {a b : ℝ} (ha : 0 ≤ a) (hb_nonneg : 0 ≤ b)
    (hab : a + b = 1) :
    let r_vec : Fin m → ℝ := a • weightsReal p + b • weightsReal q
    have hr0 : ∀ j : Fin m, 0 ≤ r_vec j := fun j ↦
      add_nonneg (mul_nonneg ha (p.weights j).coe_nonneg)
        (mul_nonneg hb_nonneg (q.weights j).coe_nonneg)
    have hr1 : ∑ j : Fin m, r_vec j = 1 := convexComb_weightsReal_sum_eq_one p q hab
    a * Real.log (censoredLikelihood n (partialSumFinset n l u) p) +
      b * Real.log (censoredLikelihood n (partialSumFinset n l u) q) ≤
      Real.log (censoredLikelihood n (partialSumFinset n l u) (stdSimplexOfReal r_vec hr0 hr1)) :=
  log_concave_censoredLikelihood_of_isMConvex (partialSumFinset_subset_discreteSimplex l u)
    (isMConvex_partialSumFinset m n l u) (partialSumFinset_nonempty hm hb)
    p q hp hq ha hb_nonneg hab

/-! ### 4. Jointly Inhabited Intended-Domain Instantiation -/

/-- Non-degenerate intended-domain witness ($m = 3 \ge 2$, $n = 4 \ge 2$, interior simplex
points, valid rectangular bounds $R_{3,4}((0,1,1), (2,3,2))$, and valid partial sum bounds
$W_{3,4}((1,2), (2,3))$) confirming joint satisfiability of all main theorem hypotheses. -/
theorem main_theorems_intended_domain_witness :
    let lR : Fin 3 → ℕ := ![0, 1, 1]
    let uR : Fin 3 → ℕ := ![2, 3, 2]
    let lW : Fin 2 → ℕ := ![1, 2]
    let uW : Fin 2 → ℕ := ![2, 3]
    IsRectBounds 4 lR uR ∧ (rectFinset 4 lR uR).Nonempty ∧
      (censoredLikelihoodPoly (rectFinset 4 lR uR)).IsLorentzian 4 ∧
      (censoredLikelihoodPoly (rectFinset 4 lR uR)).IsStronglyLogConcave ∧
      IsCompletelyLogConcave (censoredLikelihoodPoly (rectFinset 4 lR uR)) ∧
      @IsPartialSumBounds 3 4 lW uW ∧ (@partialSumFinset 3 4 lW uW).Nonempty ∧
      (censoredLikelihoodPoly (@partialSumFinset 3 4 lW uW)).IsLorentzian 4 ∧
      (censoredLikelihoodPoly (@partialSumFinset 3 4 lW uW)).IsStronglyLogConcave ∧
      IsCompletelyLogConcave (censoredLikelihoodPoly (@partialSumFinset 3 4 lW uW)) := by
  refine ⟨?_, ?_, isLorentzian_censoredLikelihoodPoly_rectFinset 3 4 _ _,
    isStronglyLogConcave_censoredLikelihoodPoly_rectFinset 3 4 _ _,
    isCompletelyLogConcave_censoredLikelihoodPoly_rectFinset 3 4 _ _,
    ?_, partialSumFinset_nonempty (by omega) ?_,
    isLorentzian_censoredLikelihoodPoly_partialSumFinset 3 4 _ _,
    isStronglyLogConcave_censoredLikelihoodPoly_partialSumFinset 3 4 _ _,
    isCompletelyLogConcave_censoredLikelihoodPoly_partialSumFinset 3 4 _ _⟩
  · intro j; fin_cases j <;> simp
  · refine ⟨![1, 2, 1], mem_rectFinset.mpr ⟨by simp [Fin.sum_univ_three], fun j ↦ ?_⟩⟩
    fin_cases j <;> simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro k; fin_cases k <;> simp
    · intro k; fin_cases k <;> simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro k; fin_cases k <;> simp
    · intro k; fin_cases k <;> simp

end Papers.arxiv_2311_02763
