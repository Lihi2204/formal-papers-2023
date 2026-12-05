module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, "Expansivity and periodicity
   in algebraic subshifts", arXiv:2301.06868 (v1), https://arxiv.org/abs/2301.06868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Algebraic.LaurentPolynomial
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Configurations, Periodicity, Annihilators, Periodizers, Half-Spaces, and Subspace Fibers

Foundational definitions and basic algebraic/topological properties for multidimensional
configurations $c : \mathbb{Z}^d \to \mathbb{Z}$, subshifts $X \subseteq A^{\mathbb{Z}^d}$,
periodicity and strong periodicity, pattern complexity, formal Laurent polynomial convolution,
annihilator and periodizer ideals $\mathrm{Ann}(c)$, $\mathrm{Per}(c)$, $\mathrm{Ann}(X)$,
$\mathrm{Per}(X)$, discrete half-spaces $H_{\vec{u}}$, directional determinism, expansive linear
subspaces, and subspace fibers $f \restriction S$.

## Main declarations

- `Papers.arxiv_2301_06868.Grid`, `Papers.arxiv_2301_06868.IntConfig`,
  `Papers.arxiv_2301_06868.ComplexConfig`, `Papers.arxiv_2301_06868.IsFinitaryConfig`,
  `Papers.arxiv_2301_06868.HasFiniteAlphabet`: $d$-dimensional integer and complex configurations
  and finite-alphabet condition.
- `Papers.arxiv_2301_06868.translate`, `Papers.arxiv_2301_06868.IsPeriodicWith`,
  `Papers.arxiv_2301_06868.IsPeriodic`, `Papers.arxiv_2301_06868.IsStronglyPeriodic`,
  `Papers.arxiv_2301_06868.stdBasisInt`,
  `Papers.arxiv_2301_06868.exists_coord_period_of_isStronglyPeriodic`: translation
  $\tau^{\vec{t}}$, periodicity, strong periodicity, and automatic existence of coordinate periods
  $k \vec{e}_i$.
- `Papers.arxiv_2301_06868.shapePatterns`, `Papers.arxiv_2301_06868.subshiftShapePatterns`,
  `Papers.arxiv_2301_06868.HasLowComplexityOn`, `Papers.arxiv_2301_06868.HasLowComplexity`,
  `Papers.arxiv_2301_06868.HasLowComplexitySubshiftOn`: $D$-patterns $\mathcal{L}_D(c)$ and
  $\mathcal{L}_D(X)$ and low pattern complexity $|\mathcal{L}_D(c)| \le |D|$.
- `Papers.arxiv_2301_06868.LaurentPolyC`, `Papers.arxiv_2301_06868.intToComplexPoly`,
  `Papers.arxiv_2301_06868.polySupport`, `Papers.arxiv_2301_06868.diffBinomialC`,
  `Papers.arxiv_2301_06868.diffBinomialZ`, `Papers.arxiv_2301_06868.convolveC`,
  `Papers.arxiv_2301_06868.convolveZ`: complex and integer $d$-variate Laurent polynomials,
  support $\mathrm{Supp}(f)$, difference binomials $\vec{x}^{\vec{t}} - 1$, and formal convolution
  $(fc)_{\vec{u}} = \sum_{\vec{v} \in \mathrm{Supp}(f)} f_{\vec{v}} c_{\vec{u} - \vec{v}}$.
- `Papers.arxiv_2301_06868.annihilatorIdeal`, `Papers.arxiv_2301_06868.periodizerIdeal`,
  `Papers.arxiv_2301_06868.subshiftAnnihilatorIdeal`,
  `Papers.arxiv_2301_06868.subshiftPeriodizerIdeal`: annihilator and periodizer ideals of
  configurations and subshifts in $\mathbb{C}[\vec{x}^{\pm 1}]$.
- `Papers.arxiv_2301_06868.gridToEuclidean`, `Papers.arxiv_2301_06868.discreteHalfSpace`,
  `Papers.arxiv_2301_06868.IsDeterministicInDir`,
  `Papers.arxiv_2301_06868.orthogonalHyperplane`,
  `Papers.arxiv_2301_06868.IsExpansiveSubspace`: discrete half-spaces $H_{\vec{u}}$, directional
  determinism, and expansive $(d-1)$-dimensional subspaces.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 2 (`\label{sec:preliminaries}`, lines 144–290, 301–311, 337–340): configurations,
  translations, periodicity, strong periodicity, patterns, low complexity, subshifts, orbit closure,
  Laurent polynomial formal power series product, annihilator and periodizer ideals.
- Section 4 (`\label{sec:expansivity}`, lines 450–474, 507–510): open discrete half-spaces
  $H_{\vec{u}}$, directional determinism, and expansive subspaces
  $S = \langle \vec{u} \rangle^\perp$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06868

open Finset Function Ideal Set SymbolicDynamics.FullShift Topology
open scoped BigOperators InnerProductSpace Pointwise

/-! ### Grid, configurations, translations, and periodicity -/

/-- The $d$-dimensional integer grid $\mathbb{Z}^d$. -/
abbrev Grid (d : ℕ) : Type := Fin d → ℤ

/-- An integer-valued $d$-dimensional configuration $c : \mathbb{Z}^d \to \mathbb{Z}$. -/
abbrev IntConfig (d : ℕ) : Type := Grid d → ℤ

/-- A complex-valued $d$-dimensional configuration $c : \mathbb{Z}^d \to \mathbb{C}$. -/
abbrev ComplexConfig (d : ℕ) : Type := Grid d → ℂ

variable {d : ℕ}

/-- Canonical coercion of an integer configuration $c : \mathbb{Z}^d \to \mathbb{Z}$ to a
complex configuration $\mathbb{Z}^d \to \mathbb{C}$. -/
def intToComplexConfig (c : IntConfig d) : ComplexConfig d := fun u ↦ (c u : ℂ)

@[simp, grind =] lemma intToComplexConfig_apply (c : IntConfig d) (u : Grid d) :
    intToComplexConfig c u = (c u : ℂ) := rfl

/-- The canonical coercion `intToComplexConfig` is injective. -/
lemma intToComplexConfig_injective : Injective (intToComplexConfig (d := d)) := by
  intro c₁ c₂ h; funext u; exact Int.cast_injective (congrFun h u)

/-- A configuration $c : \mathbb{Z}^d \to A$ is finitary if its range of values is finite
(i.e. it uses a finite alphabet $A \subseteq \mathbb{Z}$ or $A \subseteq \mathbb{C}$). -/
def IsFinitaryConfig {α : Type*} (c : Grid d → α) : Prop := (Set.range c).Finite

@[simp, grind =] lemma isFinitaryConfig_iff {α : Type*} {c : Grid d → α} :
    IsFinitaryConfig c ↔ (Set.range c).Finite := Iff.rfl

/-- A set of configurations $X \subseteq \alpha^{\mathbb{Z}^d}$ uses a finite alphabet if the
union of ranges of all $c \in X$ is finite. -/
def HasFiniteAlphabet {α : Type*} (X : Set (Grid d → α)) : Prop :=
  (⋃ c ∈ X, Set.range c).Finite

@[simp, grind =] lemma hasFiniteAlphabet_iff {α : Type*} {X : Set (Grid d → α)} :
    HasFiniteAlphabet X ↔ (⋃ c ∈ X, Set.range c).Finite := Iff.rfl

/-- Every configuration belonging to a finite-alphabet set is finitary. -/
lemma HasFiniteAlphabet.isFinitaryConfig {α : Type*} {X : Set (Grid d → α)}
    (hX : HasFiniteAlphabet X) {c : Grid d → α} (hc : c ∈ X) :
    IsFinitaryConfig c :=
  hX.subset (subset_biUnion_of_mem hc)

/-- The translation operator $\tau^{\vec{t}}(c)_{\vec{u}} = c_{\vec{u} + \vec{t}}$, coinciding with
`SymbolicDynamics.FullShift.shift t c`. -/
def translate {α : Type*} (t : Grid d) (c : Grid d → α) : Grid d → α :=
  SymbolicDynamics.FullShift.shift t c

@[simp, grind =] lemma translate_apply {α : Type*} (t : Grid d) (c : Grid d → α) (u : Grid d) :
    translate t c u = c (u + t) := by
  simp [translate, SymbolicDynamics.FullShift.shift_apply, add_comm]

/-- `translate` coincides with `SymbolicDynamics.FullShift.shift`. -/
lemma translate_eq_shift {α : Type*} (t : Grid d) (c : Grid d → α) :
    translate t c = SymbolicDynamics.FullShift.shift t c := rfl

@[simp] lemma translate_zero {α : Type*} (c : Grid d → α) : translate (0 : Grid d) c = c := by
  ext u; simp

/-- Grid translations compose additively. -/
lemma translate_add {α : Type*} (t₁ t₂ : Grid d) (c : Grid d → α) :
    translate (t₁ + t₂) c = translate t₂ (translate t₁ c) := by
  ext u; simp only [translate_apply]; rw [add_assoc, add_comm t₂ t₁, ← add_assoc]

/-- The $i$-th standard unit coordinate vector $\vec{e}_i \in \mathbb{Z}^d$. -/
def stdBasisInt (d : ℕ) (i : Fin d) : Grid d := Pi.single i 1

@[simp, grind =] lemma stdBasisInt_apply (i j : Fin d) :
    stdBasisInt d i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

/-- Embedding a grid vector $\vec{u} \in \mathbb{Z}^d$ into $\mathbb{R}^d$ (as a function
$\mathrm{Fin}\ d \to \mathbb{R}$). -/
def gridToReal (u : Grid d) : Fin d → ℝ := fun i ↦ (u i : ℝ)

@[simp, grind =] lemma gridToReal_apply (u : Grid d) (i : Fin d) : gridToReal u i = (u i : ℝ) := rfl
@[simp] lemma gridToReal_zero : gridToReal (0 : Grid d) = 0 := by ext i; simp
@[simp] lemma gridToReal_add (u v : Grid d) :
    gridToReal (u + v) = gridToReal u + gridToReal v := by ext i; simp
@[simp] lemma gridToReal_neg (u : Grid d) : gridToReal (-u) = -gridToReal u := by ext i; simp
@[simp] lemma gridToReal_sub (u v : Grid d) :
    gridToReal (u - v) = gridToReal u - gridToReal v := by ext i; simp

/-- Integer scalar multiplication on `Grid d` maps to real scalar multiplication under
`gridToReal`. -/
lemma gridToReal_smul (k : ℤ) (u : Grid d) :
    gridToReal (k • u) = (k : ℝ) • gridToReal u := by ext i; simp

/-- The embedding `gridToReal` is injective. -/
lemma gridToReal_injective : Injective (gridToReal (d := d)) := by
  intro u v h; funext i; exact Int.cast_injective (congrFun h i)

@[simp] lemma gridToReal_eq_zero_iff {u : Grid d} : gridToReal u = 0 ↔ u = 0 :=
  ⟨fun h ↦ gridToReal_injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Embedding a grid vector $\vec{u} \in \mathbb{Z}^d$ into the Euclidean space $\mathbb{R}^d$. -/
noncomputable def gridToEuclidean (u : Grid d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (gridToReal u)

@[simp, grind =] lemma gridToEuclidean_apply (u : Grid d) (i : Fin d) :
    gridToEuclidean u i = (u i : ℝ) := rfl
@[simp] lemma gridToEuclidean_zero : gridToEuclidean (0 : Grid d) = 0 := by ext i; simp
@[simp] lemma gridToEuclidean_add (u v : Grid d) :
    gridToEuclidean (u + v) = gridToEuclidean u + gridToEuclidean v := by ext i; simp
@[simp] lemma gridToEuclidean_neg (u : Grid d) : gridToEuclidean (-u) = -gridToEuclidean u := by
  ext i; simp
@[simp] lemma gridToEuclidean_sub (u v : Grid d) :
    gridToEuclidean (u - v) = gridToEuclidean u - gridToEuclidean v := by ext i; simp

/-- Integer scalar multiplication on `Grid d` maps to real scalar multiplication under
`gridToEuclidean`. -/
lemma gridToEuclidean_zsmul (k : ℤ) (u : Grid d) :
    gridToEuclidean (k • u) = (k : ℝ) • gridToEuclidean u := by ext i; simp

/-- The embedding `gridToEuclidean` is injective. -/
lemma gridToEuclidean_injective : Injective (gridToEuclidean (d := d)) := by
  intro u v h; funext i
  exact Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h)

@[simp] lemma gridToEuclidean_eq_zero_iff {u : Grid d} : gridToEuclidean u = 0 ↔ u = 0 :=
  ⟨fun h ↦ gridToEuclidean_injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- A configuration $c$ is $\vec{t}$-periodic if $\tau^{\vec{t}}(c) = c$. -/
def IsPeriodicWith {α : Type*} (c : Grid d → α) (t : Grid d) : Prop := translate t c = c

@[simp, grind =] lemma isPeriodicWith_iff {α : Type*} {c : Grid d → α} {t : Grid d} :
    IsPeriodicWith c t ↔ ∀ u : Grid d, c (u + t) = c u := by
  simp [IsPeriodicWith, funext_iff]

/-- Every configuration is $0$-periodic. -/
lemma IsPeriodicWith.zero {α : Type*} (c : Grid d → α) : IsPeriodicWith c 0 := by
  simp [IsPeriodicWith]

/-- The sum of two period vectors is a period vector. -/
lemma IsPeriodicWith.add {α : Type*} {c : Grid d → α} {t₁ t₂ : Grid d}
    (h₁ : IsPeriodicWith c t₁) (h₂ : IsPeriodicWith c t₂) :
    IsPeriodicWith c (t₁ + t₂) := by
  rw [IsPeriodicWith, translate_add, h₁, h₂]

/-- The negation of a period vector is a period vector. -/
lemma IsPeriodicWith.neg {α : Type*} {c : Grid d → α} {t : Grid d} (h : IsPeriodicWith c t) :
    IsPeriodicWith c (-t) := by
  rw [isPeriodicWith_iff] at h ⊢
  intro u; have := h (u + -t); simpa [add_assoc] using this.symm

/-- Integer multiples of a period vector are period vectors. -/
lemma IsPeriodicWith.zsmul {α : Type*} {c : Grid d → α} {t : Grid d}
    (h : IsPeriodicWith c t) (k : ℤ) :
    IsPeriodicWith c (k • t) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul]; exact ih.add h
  | pred n ih => rw [sub_eq_add_neg, add_smul, neg_one_smul]; exact ih.add h.neg

/-- A configuration $c$ is periodic if it is $\vec{t}$-periodic for some non-zero
$\vec{t} \in \mathbb{Z}^d$. -/
def IsPeriodic {α : Type*} (c : Grid d → α) : Prop :=
  ∃ t : Grid d, t ≠ 0 ∧ IsPeriodicWith c t

@[simp, grind =] lemma isPeriodic_iff {α : Type*} {c : Grid d → α} :
    IsPeriodic c ↔ ∃ t : Grid d, t ≠ 0 ∧ IsPeriodicWith c t := Iff.rfl

/-- A configuration $c$ is strongly periodic if there exist $d$ linearly independent vectors of
periodicity $\vec{t}_1, \dots, \vec{t}_d \in \mathbb{Z}^d$ (viewed as vectors in $\mathbb{R}^d$). -/
def IsStronglyPeriodic {α : Type*} (c : Grid d → α) : Prop :=
  ∃ t : Fin d → Grid d,
    LinearIndependent ℝ (fun i ↦ gridToReal (t i)) ∧ ∀ i : Fin d, IsPeriodicWith c (t i)

@[simp, grind =] lemma isStronglyPeriodic_iff {α : Type*} {c : Grid d → α} :
    IsStronglyPeriodic c ↔
      ∃ t : Fin d → Grid d,
        LinearIndependent ℝ (fun i ↦ gridToReal (t i)) ∧
          ∀ i : Fin d, IsPeriodicWith c (t i) := Iff.rfl

/-- Constant configurations are strongly periodic in every dimension $d$. -/
lemma isStronglyPeriodic_const {α : Type*} (a : α) :
    IsStronglyPeriodic (fun _ : Grid d ↦ a) := by
  refine ⟨stdBasisInt d, ?_, fun i ↦ by simp [isPeriodicWith_iff]⟩
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hgi := congrFun hg i
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridToReal_apply, stdBasisInt_apply,
    hi] using hgi

/-- A configuration is strongly periodic if and only if it has positive coordinate periods
$k \vec{e}_1, \dots, k \vec{e}_d$ for some integer $k > 0$. -/
theorem isStronglyPeriodic_iff_exists_coord_period {α : Type*} {c : Grid d → α} :
    IsStronglyPeriodic c ↔
      ∃ k : ℕ, 0 < k ∧ ∀ i : Fin d, IsPeriodicWith c ((k : ℤ) • stdBasisInt d i) := by
  constructor
  · rintro ⟨t, hlin, hper⟩
    have hlinQ : LinearIndependent ℚ (fun i : Fin d ↦ fun j : Fin d ↦ (t i j : ℚ)) := by
      rw [linearIndependent_iff'] at hlin ⊢
      intro s g hg i hi
      apply (Rat.cast_injective (α := ℝ))
      rw [Rat.cast_zero]
      refine hlin s (fun j ↦ (g j : ℝ)) ?_ i hi
      ext k
      have hgk := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        gridToReal_apply] at hgk ⊢
      exact_mod_cast hgk
    have hspanQ :
        ⊤ ≤ Submodule.span ℚ (Set.range (fun i : Fin d ↦ fun j : Fin d ↦ (t i j : ℚ))) := by
      rw [top_le_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hlinQ, Module.finrank_pi, Fintype.card_fin]
    have hcoord : ∀ i : Fin d, ∃ (m : ℕ) (a : Fin d → ℤ), 0 < m ∧
        (m : ℤ) • stdBasisInt d i = ∑ j : Fin d, a j • t j := by
      intro i
      have hi : (Pi.single i (1 : ℚ) : Fin d → ℚ) ∈
          Submodule.span ℚ (Set.range (fun j : Fin d ↦ fun k : Fin d ↦ (t j k : ℚ))) :=
        hspanQ trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hi
      rcases hi with ⟨q, hq⟩
      let M : ℕ := ∏ j : Fin d, (q j).den
      have hM_pos : 0 < M := Finset.prod_pos fun j _ ↦ (q j).pos
      let A : Fin d → ℤ := fun j ↦ (q j).num * ↑(∏ l ∈ Finset.univ.erase j, (q l).den)
      refine ⟨M, A, hM_pos, ?_⟩
      ext k
      have hqk := congrFun hq k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hqk
      have hM_cast : ∀ j : Fin d, (M : ℚ) * q j = (A j : ℚ) := by
        intro j
        have hprod : (M : ℚ) = ((q j).den : ℚ) * ∏ l ∈ Finset.univ.erase j, ((q l).den : ℚ) := by
          dsimp [M]; push_cast
          exact (Finset.mul_prod_erase Finset.univ
            (fun l ↦ ((q l).den : ℚ)) (Finset.mem_univ j)).symm
        calc
          (M : ℚ) * q j =
              (∏ l ∈ Finset.univ.erase j, ((q l).den : ℚ)) * (q j * ((q j).den : ℚ)) := by
            rw [hprod]; ring
          _ = (A j : ℚ) := by
            rw [Rat.mul_den_eq_num]; dsimp [A]; push_cast; ring
      have hsum : ∑ j : Fin d, (A j : ℚ) * (t j k : ℚ) =
          (M : ℚ) * (Pi.single i (1 : ℚ) : Fin d → ℚ) k := by
        rw [← hqk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, hM_cast j]
      apply (Int.cast_injective (α := ℚ))
      have hLHS : (((M : ℤ) • stdBasisInt d i) k : ℚ) =
          (M : ℚ) * (Pi.single i (1 : ℚ) : Fin d → ℚ) k := by
        by_cases hki : k = i
        · subst hki; simp [stdBasisInt]
        · simp [stdBasisInt, Pi.single_eq_of_ne hki]
      have hRHS : ((∑ j : Fin d, A j • t j) k : ℚ) =
          ∑ j : Fin d, (A j : ℚ) * (t j k : ℚ) := by simp [Finset.sum_apply]
      rw [hLHS, hRHS, hsum]
    choose m a hm_pos hma using hcoord
    refine ⟨∏ i : Fin d, m i, Finset.prod_pos (fun i _ ↦ hm_pos i), fun i ↦ ?_⟩
    have hprod_eq : ((∏ j : Fin d, m j : ℕ) : ℤ) • stdBasisInt d i =
        (∏ j ∈ Finset.univ.erase i, (m j : ℤ)) • ((m i : ℤ) • stdBasisInt d i) := by
      rw [← mul_smul, mul_comm]; congr 1; push_cast
      exact (Finset.mul_prod_erase Finset.univ (fun j ↦ (m j : ℤ)) (Finset.mem_univ i)).symm
    rw [hprod_eq]
    refine IsPeriodicWith.zsmul ?_ _
    rw [hma i]
    have hsum_per : ∀ s : Finset (Fin d), IsPeriodicWith c (∑ j ∈ s, a i j • t j) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact IsPeriodicWith.zero c
      | cons j s hjs ih => rw [Finset.sum_cons]; exact ((hper j).zsmul (a i j)).add ih
    exact hsum_per Finset.univ
  · rintro ⟨k, hk_pos, hper⟩
    refine ⟨fun i ↦ (k : ℤ) • stdBasisInt d i, ?_, hper⟩
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hgi := congrFun hg i
    have hgi' : g i * (k : ℝ) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridToReal_apply, stdBasisInt_apply,
        hi] using hgi
    exact (mul_eq_zero.mp hgi').resolve_right (Nat.cast_ne_zero.mpr hk_pos.ne')

/-- A strongly periodic configuration automatically has coordinate periods $k \vec{e}_1, \dots,
$k \vec{e}_d$ for some $k > 0$. -/
theorem exists_coord_period_of_isStronglyPeriodic {α : Type*} {c : Grid d → α}
    (hc : IsStronglyPeriodic c) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : Fin d, IsPeriodicWith c ((k : ℤ) • stdBasisInt d i) :=
  isStronglyPeriodic_iff_exists_coord_period.mp hc

/-! ### Patterns and pattern complexity -/

/-- The set $\mathcal{L}_D(c)$ of $D$-patterns ($D \to \alpha$) appearing in a configuration $c$.
-/
def shapePatterns {α : Type*} (c : Grid d → α) (D : Finset (Grid d)) : Set (D → α) :=
  Set.range (fun t : Grid d ↦ fun u : D ↦ translate t c u.1)

@[simp, grind =] lemma mem_shapePatterns_iff {α : Type*} {c : Grid d → α} {D : Finset (Grid d)}
    {p : D → α} :
    p ∈ shapePatterns c D ↔ ∃ t : Grid d, ∀ u : D, c (u.1 + t) = p u := by
  simp [shapePatterns, funext_iff]

/-- The set $\mathcal{L}_D(X) = \bigcup_{c \in X} \mathcal{L}_D(c)$ of $D$-patterns appearing in
elements of a set of configurations $X$. -/
def subshiftShapePatterns {α : Type*} (X : Set (Grid d → α)) (D : Finset (Grid d)) :
    Set (D → α) :=
  ⋃ c ∈ X, shapePatterns c D

@[simp, grind =] lemma mem_subshiftShapePatterns_iff {α : Type*} {X : Set (Grid d → α)}
    {D : Finset (Grid d)} {p : D → α} :
    p ∈ subshiftShapePatterns X D ↔ ∃ c ∈ X, p ∈ shapePatterns c D := by
  simp [subshiftShapePatterns]

/-- A configuration $c$ has low complexity with respect to a finite shape $D \subseteq \mathbb{Z}^d$
if $\mathcal{L}_D(c)$ is finite and $|\mathcal{L}_D(c)| \le |D|$. -/
def HasLowComplexityOn {α : Type*} (c : Grid d → α) (D : Finset (Grid d)) : Prop :=
  (shapePatterns c D).Finite ∧ (shapePatterns c D).ncard ≤ D.card

@[simp, grind =] lemma hasLowComplexityOn_iff {α : Type*} {c : Grid d → α} {D : Finset (Grid d)} :
    HasLowComplexityOn c D ↔
      (shapePatterns c D).Finite ∧ (shapePatterns c D).ncard ≤ D.card := Iff.rfl

/-- A configuration $c$ is a low-complexity configuration if it has low complexity with respect to
some finite shape $D \subseteq \mathbb{Z}^d$. -/
def HasLowComplexity {α : Type*} (c : Grid d → α) : Prop :=
  ∃ D : Finset (Grid d), HasLowComplexityOn c D

@[simp, grind =] lemma hasLowComplexity_iff {α : Type*} {c : Grid d → α} :
    HasLowComplexity c ↔ ∃ D : Finset (Grid d), HasLowComplexityOn c D := Iff.rfl

/-- A set of configurations $X \subseteq \alpha^{\mathbb{Z}^d}$ has low complexity with respect to
a finite shape $D$ if $\mathcal{L}_D(X)$ is finite and $|\mathcal{L}_D(X)| \le |D|$. -/
def HasLowComplexitySubshiftOn {α : Type*} (X : Set (Grid d → α)) (D : Finset (Grid d)) : Prop :=
  (subshiftShapePatterns X D).Finite ∧ (subshiftShapePatterns X D).ncard ≤ D.card

@[simp, grind =] lemma hasLowComplexitySubshiftOn_iff {α : Type*} {X : Set (Grid d → α)}
    {D : Finset (Grid d)} :
    HasLowComplexitySubshiftOn X D ↔
      (subshiftShapePatterns X D).Finite ∧ (subshiftShapePatterns X D).ncard ≤ D.card := Iff.rfl

/-! ### Laurent polynomials, formal convolution, annihilators, and periodizers -/

/-- The ring $\mathbb{C}[x_1^{\pm 1}, \dots, x_d^{\pm 1}]$ of $d$-variate Laurent polynomials with
complex coefficients. -/
abbrev LaurentPolyC (d : ℕ) : Type := AddMonoidAlgebra ℂ (Grid d)

/-- The canonical ring homomorphism
$\mathbb{Z}[\vec{x}^{\pm 1}] \to \mathbb{C}[\vec{x}^{\pm 1}]$. -/
noncomputable def intToComplexPoly (d : ℕ) : LaurentPolynomialZ d →+* LaurentPolyC d :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom (LaurentPolyC d))
    (AddMonoidAlgebra.of ℂ (Grid d)) (fun _ _ ↦ Commute.all _ _)

@[simp, grind =] lemma intToComplexPoly_apply_coeff (f : LaurentPolynomialZ d) (u : Grid d) :
    (intToComplexPoly d f).coeff u = (f.coeff u : ℂ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg => simp [ihf, ihg]
  | single v a =>
    rw [intToComplexPoly, AddMonoidAlgebra.liftNCRingHom_single]
    change ((a : LaurentPolyC d) * AddMonoidAlgebra.single v 1).coeff u =
      ((AddMonoidAlgebra.single v a : LaurentPolynomialZ d).coeff u : ℂ)
    have hmul : (a : LaurentPolyC d) * AddMonoidAlgebra.single v 1 =
        AddMonoidAlgebra.single v (a : ℂ) := by
      change AddMonoidAlgebra.single (0 : Grid d) (a : ℂ) * AddMonoidAlgebra.single v 1 =
        AddMonoidAlgebra.single v (a : ℂ)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hmul]; simp [Finsupp.single_apply, apply_ite Int.cast]

/-- The canonical ring homomorphism `intToComplexPoly d` is injective. -/
lemma intToComplexPoly_injective : Injective (intToComplexPoly d) := by
  intro f g h; ext u
  have hu := congrArg (fun p : LaurentPolyC d ↦ p.coeff u) h
  simp only [intToComplexPoly_apply_coeff] at hu; exact Int.cast_injective hu

/-- The monomial $a \vec{x}^{\vec{u}} \in \mathbb{C}[\vec{x}^{\pm 1}]$. -/
noncomputable def monomialC (d : ℕ) (u : Grid d) (a : ℂ) : LaurentPolyC d :=
  AddMonoidAlgebra.single u a

/-- The monic monomial $\vec{x}^{\vec{u}} \in \mathbb{C}[\vec{x}^{\pm 1}]$. -/
noncomputable def uMonomialC (d : ℕ) (u : Grid d) : LaurentPolyC d := monomialC d u 1

@[simp] lemma intToComplexPoly_monomialZ (u : Grid d) (a : ℤ) :
    intToComplexPoly d (LaurentPolynomialZ.monomialZ d u a) = monomialC d u (a : ℂ) := by
  ext v; simp [LaurentPolynomialZ.monomialZ_def, monomialC, Finsupp.single_apply,
    apply_ite Int.cast]

@[simp] lemma intToComplexPoly_uMonomial (u : Grid d) :
    intToComplexPoly d (LaurentPolynomialZ.uMonomial d u) = uMonomialC d u := by
  simp [LaurentPolynomialZ.uMonomial_def, uMonomialC]

@[simp] lemma uMonomialC_zero : uMonomialC d 0 = 1 := AddMonoidAlgebra.one_def.symm
@[simp] lemma uMonomialC_mul (u v : Grid d) :
    uMonomialC d u * uMonomialC d v = uMonomialC d (u + v) := by simp [uMonomialC, monomialC]
@[simp] lemma uMonomialC_ne_zero (u : Grid d) : uMonomialC d u ≠ 0 := by
  simp [uMonomialC, monomialC]

/-- The support $\mathrm{Supp}(f) = \{\vec{u} \in \mathbb{Z}^d \mid f_{\vec{u}} \neq 0\}$ of a
Laurent polynomial. -/
def polySupport {R : Type*} [Semiring R] (f : AddMonoidAlgebra R (Grid d)) : Finset (Grid d) :=
  f.coeff.support

@[simp, grind =] lemma mem_polySupport_iff {R : Type*} [Semiring R]
    {f : AddMonoidAlgebra R (Grid d)} {u : Grid d} :
    u ∈ polySupport f ↔ f.coeff u ≠ 0 := Finsupp.mem_support_iff

@[simp] lemma polySupport_zero {R : Type*} [Semiring R] :
    polySupport (0 : AddMonoidAlgebra R (Grid d)) = ∅ := Finsupp.support_zero

@[simp] lemma polySupport_eq_empty_iff {R : Type*} [Semiring R]
    {f : AddMonoidAlgebra R (Grid d)} :
    polySupport f = ∅ ↔ f = 0 := by
  rw [polySupport, Finsupp.support_eq_empty, ← AddMonoidAlgebra.coeff_zero,
    AddMonoidAlgebra.coeff_injective.eq_iff]

@[simp] lemma polySupport_intToComplexPoly (f : LaurentPolynomialZ d) :
    polySupport (intToComplexPoly d f) = polySupport f := by ext u; simp [mem_polySupport_iff]

@[simp] lemma polySupport_uMonomialC (u : Grid d) :
    polySupport (uMonomialC d u) = {u} := by simp [polySupport, uMonomialC, monomialC]

/-- Coefficient of $\vec{x}^{\vec{u}} f$ at position $\vec{v}$. -/
lemma coeff_uMonomialC_mul (u : Grid d) (f : LaurentPolyC d) (v : Grid d) :
    (uMonomialC d u * f).coeff v = f.coeff (v - u) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg => simp [mul_add, ihf, ihg]
  | single w a =>
    rw [uMonomialC, monomialC, AddMonoidAlgebra.single_mul_single, one_mul]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : u + w = v ↔ w = v - u :=
      ⟨fun h ↦ by rw [← h, add_sub_cancel_left], fun h ↦ by rw [h, add_sub_cancel]⟩
    simp [hiff]

/-- The support of $\vec{x}^{\vec{u}} f$ is the $\vec{u}$-translate of $\mathrm{Supp}(f)$. -/
lemma polySupport_uMonomialC_mul (u : Grid d) (f : LaurentPolyC d) :
    polySupport (uMonomialC d u * f) = (polySupport f).image (u + ·) := by
  ext v; simp only [mem_polySupport_iff, Finset.mem_image, coeff_uMonomialC_mul]
  exact ⟨fun hv ↦ ⟨v - u, hv, add_sub_cancel u v⟩, fun ⟨w, hw, h⟩ ↦ by simpa [← h] using hw⟩

/-- The difference binomial $\vec{x}^{\vec{t}} - 1 \in \mathbb{C}[\vec{x}^{\pm 1}]$. -/
noncomputable def diffBinomialC (d : ℕ) (t : Grid d) : LaurentPolyC d := uMonomialC d t - 1

/-- Definitional expansion of `diffBinomialC`. -/
lemma diffBinomialC_def (t : Grid d) : diffBinomialC d t = uMonomialC d t - 1 := rfl

/-- The integer difference binomial $\vec{x}^{\vec{t}} - 1 \in \mathbb{Z}[\vec{x}^{\pm 1}]$. -/
noncomputable def diffBinomialZ (d : ℕ) (t : Grid d) : LaurentPolynomialZ d :=
  LaurentPolynomialZ.uMonomial d t - 1

@[simp] lemma intToComplexPoly_diffBinomialZ (t : Grid d) :
    intToComplexPoly d (diffBinomialZ d t) = diffBinomialC d t := by
  simp [diffBinomialZ, diffBinomialC]

/-- Formal convolution product $(fc)_{\vec{u}} = \sum_{\vec{v} \in \mathrm{Supp}(f)} f_{\vec{v}}
c_{\vec{u} - \vec{v}}$ of a Laurent polynomial $f \in R[\vec{x}^{\pm 1}]$ and a configuration
$c : \mathbb{Z}^d \to R$. -/
noncomputable def convolve {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) : Grid d → R :=
  fun u ↦ ∑ v ∈ f.coeff.support, f.coeff v * c (u - v)

/-- Formal convolution of a complex Laurent polynomial $f \in \mathbb{C}[\vec{x}^{\pm 1}]$ with an
integer configuration $c : \mathbb{Z}^d \to \mathbb{Z}$ (viewed in $\mathbb{C}^{\mathbb{Z}^d}$). -/
noncomputable def convolveC (f : LaurentPolyC d) (c : IntConfig d) : ComplexConfig d :=
  convolve f (intToComplexConfig c)

/-- Formal convolution of an integer Laurent polynomial $f \in \mathbb{Z}[\vec{x}^{\pm 1}]$ with an
integer configuration $c : \mathbb{Z}^d \to \mathbb{Z}$. -/
noncomputable def convolveZ (f : LaurentPolynomialZ d) (c : IntConfig d) : IntConfig d :=
  convolve f c

@[simp, grind =] lemma convolve_apply {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) (u : Grid d) :
    convolve f c u = ∑ v ∈ f.coeff.support, f.coeff v * c (u - v) := rfl

@[simp, grind =] lemma convolveC_apply (f : LaurentPolyC d) (c : IntConfig d) (u : Grid d) :
    convolveC f c u = ∑ v ∈ f.coeff.support, f.coeff v * (c (u - v) : ℂ) := rfl

@[simp] lemma convolve_zero_left {R : Type*} [CommRing R] (c : Grid d → R) :
    convolve (0 : AddMonoidAlgebra R (Grid d)) c = 0 := by ext u; simp [convolve]

@[simp] lemma convolve_zero_right {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d)) :
    convolve f (0 : Grid d → R) = 0 := by ext u; simp [convolve]

/-- Convolution with a single monomial $a \vec{x}^{\vec{v}}$ shifts and scales the configuration. -/
lemma convolve_single {R : Type*} [CommRing R] (v : Grid d) (a : R) (c : Grid d → R)
    (u : Grid d) :
    convolve (AddMonoidAlgebra.single v a) c u = a * c (u - v) := by
  change (AddMonoidAlgebra.single v a).coeff.sum (fun w b ↦ b * c (u - w)) = a * c (u - v)
  simp [Finsupp.sum_single_index]

@[simp] lemma convolve_one_left {R : Type*} [CommRing R] (c : Grid d → R) :
    convolve (1 : AddMonoidAlgebra R (Grid d)) c = c := by
  ext u; rw [AddMonoidAlgebra.one_def, convolve_single, sub_zero, one_mul]

@[simp] lemma convolve_add_left {R : Type*} [CommRing R] (f g : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) :
    convolve (f + g) c = convolve f c + convolve g c := by
  ext u
  change (f + g).coeff.sum (fun v a ↦ a * c (u - v)) =
    f.coeff.sum (fun v a ↦ a * c (u - v)) + g.coeff.sum (fun v a ↦ a * c (u - v))
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

@[simp] lemma convolve_add_right {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (c₁ c₂ : Grid d → R) :
    convolve f (c₁ + c₂) = convolve f c₁ + convolve f c₂ := by
  ext u; simp [convolve_apply, mul_add, Finset.sum_add_distrib]

@[simp] lemma convolve_sub_left {R : Type*} [CommRing R] (f g : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) :
    convolve (f - g) c = convolve f c - convolve g c := by
  ext u
  change (f - g).coeff.sum (fun v a ↦ a * c (u - v)) =
    f.coeff.sum (fun v a ↦ a * c (u - v)) - g.coeff.sum (fun v a ↦ a * c (u - v))
  rw [AddMonoidAlgebra.coeff_sub, sub_eq_add_neg,
    Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
    Finsupp.sum_neg_index (fun _ ↦ by ring)]
  simp [sub_eq_add_neg]

@[simp] lemma convolve_sub_right {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (c₁ c₂ : Grid d → R) :
    convolve f (c₁ - c₂) = convolve f c₁ - convolve f c₂ := by
  ext u; simp [convolve_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] lemma convolve_neg_left {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) :
    convolve (-f) c = -convolve f c := by
  rw [← zero_sub, convolve_sub_left, convolve_zero_left, zero_sub]

/-- Convolution is associative with Laurent polynomial multiplication: $(fg)c = f(gc)$. -/
theorem convolve_mul {R : Type*} [CommRing R] (f g : AddMonoidAlgebra R (Grid d))
    (c : Grid d → R) :
    convolve (f * g) c = convolve f (convolve g c) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [add_mul, convolve_add_left, convolve_add_left, ih₁, ih₂]
  | single v a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, convolve_add_left, convolve_add_left, convolve_add_right, ih₁, ih₂]
    | single w b =>
      ext u; rw [AddMonoidAlgebra.single_mul_single, convolve_single, convolve_single]
      have hsub : convolve (AddMonoidAlgebra.single w b) c (u - v) = b * c (u - v - w) :=
        convolve_single w b c (u - v)
      rw [hsub, sub_sub, mul_assoc]

/-- Convolution commutes with grid translations $\tau^{\vec{t}}$. -/
theorem convolve_translate {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    (t : Grid d) (c : Grid d → R) :
    convolve f (translate t c) = translate t (convolve f c) := by
  ext u; simp only [convolve_apply, translate_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [sub_add_eq_add_sub]

@[simp] lemma convolveC_intToComplexPoly (f : LaurentPolynomialZ d) (c : IntConfig d) :
    convolveC (intToComplexPoly d f) c = intToComplexConfig (convolveZ f c) := by
  ext u
  have hsupp : (intToComplexPoly d f).coeff.support = f.coeff.support :=
    polySupport_intToComplexPoly f
  simp [convolveC, convolveZ, convolve, hsupp]

/-- Convolving a finitary configuration with any Laurent polynomial produces a finitary
configuration. -/
lemma IsFinitaryConfig.convolve {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    {c : Grid d → R} (hc : IsFinitaryConfig c) :
    IsFinitaryConfig (convolve f c) := by
  classical
  have : Finite (Set.range c) := hc
  let Φ : (f.coeff.support → Set.range c) → R :=
    fun p ↦ ∑ v : f.coeff.support, f.coeff v.1 * (p v).1
  refine (Set.finite_range Φ).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨fun v ↦ ⟨c (u - v.1), ⟨u - v.1, rfl⟩⟩, ?_⟩
  simp only [Φ, convolve_apply]
  exact Finset.sum_attach f.coeff.support (fun v ↦ f.coeff v * c (u - v))

/-- Convolution preserves periodic vectors: if $c$ is $\vec{t}$-periodic, so is $fc$. -/
lemma IsPeriodicWith.convolve {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    {c : Grid d → R} {t : Grid d} (hc : IsPeriodicWith c t) :
    IsPeriodicWith (convolve f c) t := by
  rw [IsPeriodicWith, ← convolve_translate, hc]

/-- Convolution preserves strong periodicity: if $c$ is strongly periodic, so is $fc$. -/
lemma IsStronglyPeriodic.convolve {R : Type*} [CommRing R] (f : AddMonoidAlgebra R (Grid d))
    {c : Grid d → R} (hc : IsStronglyPeriodic c) :
    IsStronglyPeriodic (convolve f c) := by
  rcases hc with ⟨t, hlin, hper⟩; exact ⟨t, hlin, fun i ↦ (hper i).convolve f⟩

/-- A configuration $c$ is $\vec{t}$-periodic if and only if $(\vec{x}^{\vec{t}} - 1)c = 0$. -/
theorem convolveC_diffBinomialC_eq_zero_iff (c : IntConfig d) (t : Grid d) :
    convolveC (diffBinomialC d t) c = 0 ↔ IsPeriodicWith c t := by
  rw [convolveC, diffBinomialC, convolve_sub_left, convolve_one_left]
  constructor
  · intro h; rw [isPeriodicWith_iff]; intro u
    have hu := congrFun (sub_eq_zero.mp h) (u + t)
    simp only [uMonomialC, monomialC, convolve_single, one_mul, add_sub_cancel_right,
      intToComplexConfig_apply] at hu
    exact Int.cast_injective hu.symm
  · intro h; ext u; rw [isPeriodicWith_iff] at h
    have hu := h (u - t); rw [sub_add_cancel] at hu; simp [uMonomialC, monomialC, hu]

/-- The annihilator ideal $\mathrm{Ann}(c) = \{f \in \mathbb{C}[\vec{x}^{\pm 1}] \mid fc = 0\}$ of
an integer configuration $c$. -/
noncomputable def annihilatorIdeal (c : IntConfig d) : Ideal (LaurentPolyC d) where
  carrier := {f : LaurentPolyC d | convolveC f c = 0}
  add_mem' {f g} hf hg := by
    change convolveC (f + g) c = 0; rw [convolveC, convolve_add_left]
    change convolveC f c + convolveC g c = 0; rw [hf, hg, add_zero]
  zero_mem' := convolve_zero_left _
  smul_mem' h {f} hf := by
    change convolveC (h * f) c = 0; rw [convolveC, convolve_mul]
    change convolve h (convolveC f c) = 0; rw [hf, convolve_zero_right]

@[simp, grind =] lemma mem_annihilatorIdeal_iff {c : IntConfig d} {f : LaurentPolyC d} :
    f ∈ annihilatorIdeal c ↔ convolveC f c = 0 := Iff.rfl

/-- The periodizer ideal $\mathrm{Per}(c) = \{f \in \mathbb{C}[\vec{x}^{\pm 1}] \mid fc \text{ is
strongly periodic}\}$ of an integer configuration $c$. -/
noncomputable def periodizerIdeal (c : IntConfig d) : Ideal (LaurentPolyC d) where
  carrier := {f : LaurentPolyC d | IsStronglyPeriodic (convolveC f c)}
  add_mem' {f g} hf hg := by
    change IsStronglyPeriodic (convolveC (f + g) c); rw [convolveC, convolve_add_left]
    rcases isStronglyPeriodic_iff_exists_coord_period.mp hf with ⟨k₁, hk₁, hper₁⟩
    rcases isStronglyPeriodic_iff_exists_coord_period.mp hg with ⟨k₂, hk₂, hper₂⟩
    refine isStronglyPeriodic_iff_exists_coord_period.mpr
      ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, fun i ↦ ?_⟩
    rw [isPeriodicWith_iff]; intro u
    have h₁ : IsPeriodicWith (convolveC f c) (((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i) := by
      have : ((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i =
          (k₂ : ℤ) • ((k₁ : ℤ) • stdBasisInt d i) := by rw [← mul_smul]; push_cast; ring_nf
      rw [this]; exact (hper₁ i).zsmul (k₂ : ℤ)
    have h₂ : IsPeriodicWith (convolveC g c) (((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i) := by
      have : ((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i =
          (k₁ : ℤ) • ((k₂ : ℤ) • stdBasisInt d i) := by rw [← mul_smul]; push_cast; ring_nf
      rw [this]; exact (hper₂ i).zsmul (k₁ : ℤ)
    change convolveC f c (u + ((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i) +
        convolveC g c (u + ((k₁ * k₂ : ℕ) : ℤ) • stdBasisInt d i) =
      convolveC f c u + convolveC g c u
    rw [isPeriodicWith_iff.mp h₁ u, isPeriodicWith_iff.mp h₂ u]
  zero_mem' := by
    change IsStronglyPeriodic (convolveC 0 c); rw [convolveC, convolve_zero_left]
    exact isStronglyPeriodic_const 0
  smul_mem' h {f} hf := by
    change IsStronglyPeriodic (convolveC (h * f) c); rw [convolveC, convolve_mul]
    exact IsStronglyPeriodic.convolve h hf

@[simp, grind =] lemma mem_periodizerIdeal_iff {c : IntConfig d} {f : LaurentPolyC d} :
    f ∈ periodizerIdeal c ↔ IsStronglyPeriodic (convolveC f c) := Iff.rfl

/-- Every annihilator of $c$ is a periodizer of $c$: $\mathrm{Ann}(c) \subseteq \mathrm{Per}(c)$.
-/
theorem annihilatorIdeal_le_periodizerIdeal (c : IntConfig d) :
    annihilatorIdeal c ≤ periodizerIdeal c := by
  intro f hf; rw [mem_periodizerIdeal_iff, mem_annihilatorIdeal_iff.mp hf]
  exact isStronglyPeriodic_const 0

/-- If $f \in \mathrm{Per}(c)$ and $\vec{t}$ is a period of $fc$, then
$f(\vec{x})(\vec{x}^{\vec{t}} - 1) \in \mathrm{Ann}(c)$. -/
theorem mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith {c : IntConfig d}
    {f : LaurentPolyC d} {t : Grid d} (hper : IsPeriodicWith (convolveC f c) t) :
    f * diffBinomialC d t ∈ annihilatorIdeal c := by
  rw [mem_annihilatorIdeal_iff, mul_comm, convolveC, convolve_mul]
  change convolve (diffBinomialC d t) (convolveC f c) = 0
  rw [diffBinomialC, convolve_sub_left, convolve_one_left, sub_eq_zero]; ext u
  have hu := isPeriodicWith_iff.mp hper (u - t); rw [sub_add_cancel] at hu
  rw [uMonomialC, monomialC, convolve_single, one_mul, hu]

/-- The annihilator ideal $\mathrm{Ann}(X) = \bigcap_{c \in X} \mathrm{Ann}(c)$ of a set of
integer configurations $X$. -/
noncomputable def subshiftAnnihilatorIdeal (X : Set (IntConfig d)) : Ideal (LaurentPolyC d) :=
  ⨅ c ∈ X, annihilatorIdeal c

@[simp, grind =] lemma mem_subshiftAnnihilatorIdeal_iff {X : Set (IntConfig d)}
    {f : LaurentPolyC d} :
    f ∈ subshiftAnnihilatorIdeal X ↔ ∀ c ∈ X, convolveC f c = 0 := by
  simp [subshiftAnnihilatorIdeal]

/-- The periodizer ideal $\mathrm{Per}(X) = \bigcap_{c \in X} \mathrm{Per}(c)$ of a set of
integer configurations $X$. -/
noncomputable def subshiftPeriodizerIdeal (X : Set (IntConfig d)) : Ideal (LaurentPolyC d) :=
  ⨅ c ∈ X, periodizerIdeal c

@[simp, grind =] lemma mem_subshiftPeriodizerIdeal_iff {X : Set (IntConfig d)}
    {f : LaurentPolyC d} :
    f ∈ subshiftPeriodizerIdeal X ↔ ∀ c ∈ X, IsStronglyPeriodic (convolveC f c) := by
  simp [subshiftPeriodizerIdeal]

/-- Every annihilator of a configuration set is a periodizer:
$\mathrm{Ann}(X) \subseteq \mathrm{Per}(X)$. -/
theorem subshiftAnnihilatorIdeal_le_subshiftPeriodizerIdeal (X : Set (IntConfig d)) :
    subshiftAnnihilatorIdeal X ≤ subshiftPeriodizerIdeal X :=
  iInf₂_mono fun c _ ↦ annihilatorIdeal_le_periodizerIdeal c

/-! ### Discrete half-spaces, directional determinism, and expansive subspaces -/

/-- The open discrete half-space $H_{\vec{u}} = \{\vec{x} \in \mathbb{Z}^d \mid \langle \vec{x},
\vec{u} \rangle < 0\}$ in direction $\vec{u} \in \mathbb{R}^d$. -/
def discreteHalfSpace (u : EuclideanSpace ℝ (Fin d)) : Set (Grid d) :=
  {x : Grid d | inner ℝ (gridToEuclidean x) u < 0}

@[simp, grind =] lemma mem_discreteHalfSpace_iff {u : EuclideanSpace ℝ (Fin d)} {x : Grid d} :
    x ∈ discreteHalfSpace u ↔ inner ℝ (gridToEuclidean x) u < 0 := Iff.rfl

/-- A set of configurations $X \subseteq \alpha^{\mathbb{Z}^d}$ is deterministic in the direction
of $\vec{u}$ if for all $c, c' \in X$,
$c \restriction_{H_{\vec{u}}} = c' \restriction_{H_{\vec{u}}} \implies c = c'$. -/
def IsDeterministicInDir {α : Type*} (X : Set (Grid d → α))
    (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ⦃c c' : Grid d → α⦄, c ∈ X → c' ∈ X →
    (∀ x ∈ discreteHalfSpace u, c x = c' x) → c = c'

@[simp, grind =] lemma isDeterministicInDir_iff {α : Type*} {X : Set (Grid d → α)}
    {u : EuclideanSpace ℝ (Fin d)} :
    IsDeterministicInDir X u ↔
      ∀ ⦃c c' : Grid d → α⦄, c ∈ X → c' ∈ X →
        (∀ x ∈ discreteHalfSpace u, c x = c' x) → c = c' := Iff.rfl

/-- The orthogonal complement hyperplane
$\langle \vec{u} \rangle^\perp = \{\vec{v} \in \mathbb{R}^d \mid
\langle \vec{u}, \vec{v} \rangle = 0\}$. -/
noncomputable def orthogonalHyperplane (u : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ( ℝ ∙ u )ᗮ

@[simp, grind =] lemma mem_orthogonalHyperplane_iff {u v : EuclideanSpace ℝ (Fin d)} :
    v ∈ orthogonalHyperplane u ↔ inner ℝ u v = 0 := by
  rw [orthogonalHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- A linear subspace $S \subseteq \mathbb{R}^d$ is an expansive space for a set of
configurations $X$ if $S = \langle \vec{u} \rangle^\perp$ for some non-zero
$\vec{u} \in \mathbb{R}^d$ and $X$ is deterministic in both directions $\vec{u}$ and $-\vec{u}$.
-/
def IsExpansiveSubspace {α : Type*} (X : Set (Grid d → α))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ S = orthogonalHyperplane u ∧
    IsDeterministicInDir X u ∧ IsDeterministicInDir X (-u)

@[simp, grind =] lemma isExpansiveSubspace_iff {α : Type*} {X : Set (Grid d → α)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} :
    IsExpansiveSubspace X S ↔
      ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ S = orthogonalHyperplane u ∧
        IsDeterministicInDir X u ∧ IsDeterministicInDir X (-u) := Iff.rfl

end Papers.arxiv_2301_06868
