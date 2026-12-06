module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04779.BernsteinIdentities

/-!
# Nonlinear Subinterval-Supremum Bernstein-Type Operator

This module formalizes the nonlinear subinterval-supremum Bernstein-type operator on
$C([0, 1], \mathbb{R})$ studied in Section 4, Example 2, of Sorin G. Gal and
Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear operator extensions
of Korovkin's theorems* (`arXiv:2302.04779v1`).

## Main declarations

- **Uniform partition subintervals on $[0, 1]$**:
  - `Papers.arxiv_2302_04779.bernsteinSubinterval`: the partition subinterval
    $[k/(n+1), (k+1)/(n+1)] \subseteq I$ for $0 \le k \le n$, together with
    `Papers.arxiv_2302_04779.bernsteinSubinterval_nonempty` and
    `Papers.arxiv_2302_04779.isCompact_bernsteinSubinterval`.
- **Nonlinear subinterval-supremum Bernstein-type operator**:
  - `Papers.arxiv_2302_04779.supBernsteinOp`: the nonlinear operator
    $T_n(f)(x) = \sum_{k=0}^n p_{n,k}(\varphi(x)) \sup_{t \in [k/(n+1), (k+1)/(n+1)]} f(t)$,
    its monotonicity (`Papers.arxiv_2302_04779.supBernsteinOp_mono`), subadditivity
    (`Papers.arxiv_2302_04779.supBernsteinOp_subadditive`), positive homogeneity
    (`Papers.arxiv_2302_04779.supBernsteinOp_smul_of_nonneg`), strong translatability
    (`Papers.arxiv_2302_04779.supBernsteinOp_add_const`), genuine nonlinearity
    (`Papers.arxiv_2302_04779.exists_supBernsteinOp_id_add_ne`), moment formulas
    (`Papers.arxiv_2302_04779.supBernsteinOp_neg_monomial_one_apply`,
    `Papers.arxiv_2302_04779.supBernsteinOp_monomial_two_apply`), and quadratic norm estimate
    `Papers.arxiv_2302_04779.norm_supBernsteinOp_quadExpr_le`.

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`), Section 4, Example 2:
- `Papers.arxiv_2302_04779.bernsteinSubinterval`
- `Papers.arxiv_2302_04779.supBernsteinOp`
- `Papers.arxiv_2302_04779.supBernsteinOp_quadExpr_apply`
- `Papers.arxiv_2302_04779.norm_supBernsteinOp_quadExpr_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04779

open scoped unitInterval

/-! ### Nonlinear subinterval-supremum Bernstein-type operator -/

/-- The $k$-th uniform partition subinterval $[k/(n+1), (k+1)/(n+1)] \subseteq I$ for
$0 \le k \le n$. -/
def bernsteinSubinterval (n : ℕ) (k : Fin (n + 1)) : Set I :=
  {t : I | (k : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)}

/-- Explicit set-builder characterization of `bernsteinSubinterval`. -/
theorem bernsteinSubinterval_def (n : ℕ) (k : Fin (n + 1)) :
    bernsteinSubinterval n k =
      {t : I | (k : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)} := by
  unfold bernsteinSubinterval
  rfl

@[simp, grind =]
theorem mem_bernsteinSubinterval (n : ℕ) (k : Fin (n + 1)) (t : I) :
    t ∈ bernsteinSubinterval n k ↔
      (k : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
  unfold bernsteinSubinterval
  rfl

private noncomputable def bernsteinSubintervalLeft (n : ℕ) (k : Fin (n + 1)) : I :=
  ⟨(k : ℝ) / ((n : ℝ) + 1), by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast k.is_le.trans (Nat.le_succ n)⟩

private noncomputable def bernsteinSubintervalRight (n : ℕ) (k : Fin (n + 1)) : I :=
  ⟨((k : ℝ) + 1) / ((n : ℝ) + 1), by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast Nat.succ_le_of_lt k.isLt⟩

private lemma bernsteinSubinterval_eq_Icc (n : ℕ) (k : Fin (n + 1)) :
    bernsteinSubinterval n k =
      Set.Icc (bernsteinSubintervalLeft n k) (bernsteinSubintervalRight n k) :=
  rfl

private lemma bernsteinSubintervalLeft_le_right (n : ℕ) (k : Fin (n + 1)) :
    bernsteinSubintervalLeft n k ≤ bernsteinSubintervalRight n k := by
  change (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)
  gcongr
  linarith

/-- Every partition subinterval `bernsteinSubinterval n k` is nonempty. -/
theorem bernsteinSubinterval_nonempty (n : ℕ) (k : Fin (n + 1)) :
    (bernsteinSubinterval n k).Nonempty := by
  rw [bernsteinSubinterval_eq_Icc]
  exact Set.nonempty_Icc.mpr (bernsteinSubintervalLeft_le_right n k)

/-- Every partition subinterval `bernsteinSubinterval n k` is compact in $I$. -/
theorem isCompact_bernsteinSubinterval (n : ℕ) (k : Fin (n + 1)) :
    IsCompact (bernsteinSubinterval n k) := by
  have hclosed : IsClosed (bernsteinSubinterval n k) :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  exact hclosed.isCompact

private lemma bddAbove_image_bernsteinSubinterval (n : ℕ) (k : Fin (n + 1)) (f : C(I, ℝ)) :
    BddAbove (f '' bernsteinSubinterval n k) :=
  ((isCompact_bernsteinSubinterval n k).image f.continuous).bddAbove

private lemma exists_mem_bernsteinSubinterval_eq_sSup (n : ℕ) (k : Fin (n + 1)) (f : C(I, ℝ)) :
    ∃ t₀ ∈ bernsteinSubinterval n k, f t₀ = sSup (f '' bernsteinSubinterval n k) :=
  Set.mem_image _ _ _ |>.mp <|
    ((isCompact_bernsteinSubinterval n k).image f.continuous).sSup_mem
      ((bernsteinSubinterval_nonempty n k).image f)

private lemma csSup_image_bernsteinSubinterval_of_monotone (n : ℕ) (k : Fin (n + 1))
    {f : C(I, ℝ)} (hf : Monotone f) :
    sSup (f '' bernsteinSubinterval n k) = f (bernsteinSubintervalRight n k) := by
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem f ?_, ?_⟩
  · rw [bernsteinSubinterval_eq_Icc]
    exact Set.right_mem_Icc.mpr (bernsteinSubintervalLeft_le_right n k)
  · rintro _ ⟨t, ht, rfl⟩
    rw [bernsteinSubinterval_eq_Icc] at ht
    exact hf ht.2

private lemma csSup_image_bernsteinSubinterval_of_antitone (n : ℕ) (k : Fin (n + 1))
    {f : C(I, ℝ)} (hf : Antitone f) :
    sSup (f '' bernsteinSubinterval n k) = f (bernsteinSubintervalLeft n k) := by
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem f ?_, ?_⟩
  · rw [bernsteinSubinterval_eq_Icc]
    exact Set.left_mem_Icc.mpr (bernsteinSubintervalLeft_le_right n k)
  · rintro _ ⟨t, ht, rfl⟩
    rw [bernsteinSubinterval_eq_Icc] at ht
    exact hf ht.1

section SupBernstein

variable (φ : C(I, I))

/-- The nonlinear Bernstein-type operator
$T_n(f)(x) = \sum_{k=0}^n p_{n,k}(\varphi(x)) \sup_{t \in [k/(n+1), (k+1)/(n+1)]} f(t)$ on
$C(I, \mathbb{R})$. -/
noncomputable def supBernsteinOp (n : ℕ) (f : C(I, ℝ)) : C(I, ℝ) :=
  ∑ k : Fin (n + 1), sSup (f '' bernsteinSubinterval n k) • (bernstein n k).comp φ

/-- Explicit sum definition of `supBernsteinOp`. -/
theorem supBernsteinOp_def (n : ℕ) (f : C(I, ℝ)) :
    supBernsteinOp φ n f =
      ∑ k : Fin (n + 1), sSup (f '' bernsteinSubinterval n k) • (bernstein n k).comp φ := by
  unfold supBernsteinOp
  rfl

@[simp, grind =]
theorem supBernsteinOp_apply (n : ℕ) (f : C(I, ℝ)) (x : I) :
    supBernsteinOp φ n f x =
      ∑ k : Fin (n + 1), bernstein n k (φ x) * sSup (f '' bernsteinSubinterval n k) := by
  simp [supBernsteinOp, mul_comm]

/-- Monotonicity of `supBernsteinOp φ n`. -/
theorem supBernsteinOp_mono (n : ℕ) : Monotone (supBernsteinOp φ n) := by
  intro f g hfg
  rw [ContinuousMap.le_def]
  intro x
  rw [supBernsteinOp_apply, supBernsteinOp_apply]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ bernstein_nonneg
  refine csSup_le ((bernsteinSubinterval_nonempty n k).image f) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hfg t).trans (le_csSup (bddAbove_image_bernsteinSubinterval n k g)
    (Set.mem_image_of_mem g ht))

/-- Subadditivity of `supBernsteinOp φ n`. -/
theorem supBernsteinOp_subadditive (n : ℕ) (f g : C(I, ℝ)) :
    supBernsteinOp φ n (f + g) ≤ supBernsteinOp φ n f + supBernsteinOp φ n g := by
  rw [ContinuousMap.le_def]
  intro x
  rw [ContinuousMap.add_apply, supBernsteinOp_apply, supBernsteinOp_apply, supBernsteinOp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_add]
  gcongr
  refine csSup_le ((bernsteinSubinterval_nonempty n k).image (f + g)) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact add_le_add
    (le_csSup (bddAbove_image_bernsteinSubinterval n k f) (Set.mem_image_of_mem f ht))
    (le_csSup (bddAbove_image_bernsteinSubinterval n k g) (Set.mem_image_of_mem g ht))

/-- Positive homogeneity of `supBernsteinOp φ n` for nonnegative scalars $\alpha \ge 0$. -/
theorem supBernsteinOp_smul_of_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (f : C(I, ℝ)) :
    supBernsteinOp φ n (α • f) = α • supBernsteinOp φ n f := by
  ext x
  rw [supBernsteinOp_apply, ContinuousMap.smul_apply, supBernsteinOp_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsup :
      sSup (⇑(α • f) '' bernsteinSubinterval n k) = α * sSup (⇑f '' bernsteinSubinterval n k) := by
    obtain ⟨t₀, ht₀, hft₀⟩ := exists_mem_bernsteinSubinterval_eq_sSup n k f
    refine IsGreatest.csSup_eq ⟨⟨t₀, ht₀, by simp [hft₀]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_image_bernsteinSubinterval n k f) (Set.mem_image_of_mem f ht)) hα
  rw [hsup]
  ring

/-- Strong translatability of `supBernsteinOp φ n` for all real constants
$\alpha \in \mathbb{R}$. -/
theorem supBernsteinOp_add_const (n : ℕ) (f : C(I, ℝ)) (α : ℝ) :
    supBernsteinOp φ n (f + α • 1) = supBernsteinOp φ n f + α • 1 := by
  ext x
  rw [supBernsteinOp_apply, ContinuousMap.add_apply, supBernsteinOp_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  have hsup : ∀ k : Fin (n + 1),
      sSup (⇑(f + α • (1 : C(I, ℝ))) '' bernsteinSubinterval n k) =
        sSup (⇑f '' bernsteinSubinterval n k) + α := fun k ↦ by
    obtain ⟨t₀, ht₀, hft₀⟩ := exists_mem_bernsteinSubinterval_eq_sSup n k f
    refine IsGreatest.csSup_eq ⟨⟨t₀, ht₀, by simp [hft₀]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one]
    have hft := le_csSup (bddAbove_image_bernsteinSubinterval n k f) (Set.mem_image_of_mem f ht)
    linarith
  calc
    (∑ k : Fin (n + 1),
        bernstein n k (φ x) * sSup (⇑(f + α • (1 : C(I, ℝ))) '' bernsteinSubinterval n k))
      = ∑ k : Fin (n + 1),
          (bernstein n k (φ x) * sSup (⇑f '' bernsteinSubinterval n k) +
            bernstein n k (φ x) * α) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsup k, mul_add]
    _ = (∑ k : Fin (n + 1), bernstein n k (φ x) * sSup (⇑f '' bernsteinSubinterval n k)) +
          (∑ k : Fin (n + 1), bernstein n k (φ x)) * α := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ k : Fin (n + 1), bernstein n k (φ x) * sSup (⇑f '' bernsteinSubinterval n k)) + α := by
        rw [bernstein.probability, one_mul]

/-- The nonlinear operator `supBernsteinOp φ n` is unital. -/
@[simp, grind =]
theorem supBernsteinOp_one (n : ℕ) : supBernsteinOp φ n 1 = 1 := by
  ext x
  rw [supBernsteinOp_apply, ContinuousMap.one_apply]
  have hsup : ∀ k : Fin (n + 1), sSup (⇑(1 : C(I, ℝ)) '' bernsteinSubinterval n k) = 1 :=
    fun k ↦ csSup_image_bernsteinSubinterval_of_monotone n k fun _ _ _ ↦ le_rfl
  simp_rw [hsup, mul_one]
  exact bernstein.probability n (φ x)

/-- For $\varphi = \mathrm{id}_I$ and every $n \in \mathbb{N}$, `supBernsteinOp (.id I) n` fails
to be additive on $C(I, \mathbb{R})$. -/
theorem exists_supBernsteinOp_id_add_ne (n : ℕ) :
    ∃ f g : C(I, ℝ),
      supBernsteinOp (.id I) n (f + g) ≠
        supBernsteinOp (.id I) n f + supBernsteinOp (.id I) n g := by
  refine ⟨unitIntervalMonomial 1, -unitIntervalMonomial 1, ?_⟩
  intro hEq
  have hval := congr_arg (fun h : C(I, ℝ) ↦ h 0) hEq
  have hsup0 : ∀ k : Fin (n + 1), sSup (⇑(0 : C(I, ℝ)) '' bernsteinSubinterval n k) = 0 :=
    fun k ↦ csSup_image_bernsteinSubinterval_of_monotone n k fun _ _ _ ↦ le_rfl
  have hlhs :
      supBernsteinOp (.id I) n (unitIntervalMonomial 1 + -unitIntervalMonomial 1) 0 = 0 := by
    rw [add_neg_cancel, supBernsteinOp_apply]
    simp_rw [hsup0, mul_zero, Finset.sum_const_zero]
  have hsup_pos : ∀ k : Fin (n + 1),
      sSup (⇑(unitIntervalMonomial 1) '' bernsteinSubinterval n k) =
        ((k : ℝ) + 1) / ((n : ℝ) + 1) := fun k ↦ by
    rw [csSup_image_bernsteinSubinterval_of_monotone n k fun a b hab ↦ by simpa using hab]
    simp [bernsteinSubintervalRight]
  have hsup_neg : ∀ k : Fin (n + 1),
      sSup (⇑(-unitIntervalMonomial 1 : C(I, ℝ)) '' bernsteinSubinterval n k) =
        -((k : ℝ) / ((n : ℝ) + 1)) := fun k ↦ by
    rw [csSup_image_bernsteinSubinterval_of_antitone n k fun a b hab ↦ by simpa using hab]
    simp [bernsteinSubintervalLeft]
  have hrhs :
      (supBernsteinOp (.id I) n (unitIntervalMonomial 1) +
        supBernsteinOp (.id I) n (-unitIntervalMonomial 1)) 0 = 1 / ((n : ℝ) + 1) := by
    rw [ContinuousMap.add_apply, supBernsteinOp_apply, supBernsteinOp_apply,
      ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin (n + 1),
        bernstein n k 0 * sSup (⇑(unitIntervalMonomial 1) '' bernsteinSubinterval n k) +
          bernstein n k 0 *
            sSup (⇑(-unitIntervalMonomial 1 : C(I, ℝ)) '' bernsteinSubinterval n k) =
          bernstein n k 0 * (1 / ((n : ℝ) + 1)) := fun k ↦ by
      rw [hsup_pos k, hsup_neg k]
      ring
    simp only [ContinuousMap.id_apply]
    simp_rw [hterm, ← Finset.sum_mul, bernstein.probability, one_mul]
  rw [hlhs, hrhs] at hval
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Pointwise evaluation of `supBernsteinOp φ n` on $-e_1$:
$T_n(-e_1)(x) = -\frac{n}{n+1} \varphi(x)$. -/
theorem supBernsteinOp_neg_monomial_one_apply (n : ℕ) (x : I) :
    supBernsteinOp φ n (-unitIntervalMonomial 1) x =
      -((n : ℝ) / ((n : ℝ) + 1)) * (φ x : ℝ) := by
  rw [supBernsteinOp_apply]
  have hsup : ∀ k : Fin (n + 1),
      sSup (⇑(-unitIntervalMonomial 1 : C(I, ℝ)) '' bernsteinSubinterval n k) =
        -((k : ℝ) / ((n : ℝ) + 1)) := fun k ↦ by
    rw [csSup_image_bernsteinSubinterval_of_antitone n k fun a b hab ↦ by simpa using hab]
    simp [bernsteinSubintervalLeft]
  calc
    (∑ k : Fin (n + 1),
        bernstein n k (φ x) *
          sSup (⇑(-unitIntervalMonomial 1 : C(I, ℝ)) '' bernsteinSubinterval n k))
      = -(1 / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1), (k : ℝ) * bernstein n k (φ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsup k]
        ring
    _ = -(1 / ((n : ℝ) + 1)) * ((n : ℝ) * (φ x : ℝ)) := by rw [sum_mul_bernstein]
    _ = -((n : ℝ) / ((n : ℝ) + 1)) * (φ x : ℝ) := by ring

/-- Pointwise evaluation of `supBernsteinOp φ n` on $e_2$ for $n \ge 1$. -/
theorem supBernsteinOp_monomial_two_apply {n : ℕ} (hn : 1 ≤ n) (x : I) :
    supBernsteinOp φ n (unitIntervalMonomial 2) x =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 *
        ((φ x : ℝ) ^ 2 + (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ)) +
      2 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 * (φ x : ℝ) +
      1 / ((n : ℝ) + 1) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [supBernsteinOp_apply]
  have hsup : ∀ k : Fin (n + 1),
      sSup (⇑(unitIntervalMonomial 2) '' bernsteinSubinterval n k) =
        (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 := fun k ↦ by
    have hmono : Monotone (unitIntervalMonomial 2) := fun a b hab ↦ by
      simp only [unitIntervalMonomial_apply]
      have ha : (0 : ℝ) ≤ (a : ℝ) := by unit_interval
      exact pow_le_pow_left₀ ha hab 2
    rw [csSup_image_bernsteinSubinterval_of_monotone n k hmono]
    simp [bernsteinSubintervalRight]
  have hsplit :
      (∑ k : Fin (n + 1),
        bernstein n k (φ x) * sSup (⇑(unitIntervalMonomial 2) '' bernsteinSubinterval n k)) =
      (1 / ((n : ℝ) + 1) ^ 2) *
        ((∑ k : Fin (n + 1), (k : ℝ) ^ 2 * bernstein n k (φ x)) +
          2 * (∑ k : Fin (n + 1), (k : ℝ) * bernstein n k (φ x)) +
          ∑ k : Fin (n + 1), bernstein n k (φ x)) := by
    have hsum :
        ((∑ k : Fin (n + 1), (k : ℝ) ^ 2 * bernstein n k (φ x)) +
          2 * (∑ k : Fin (n + 1), (k : ℝ) * bernstein n k (φ x)) +
          ∑ k : Fin (n + 1), bernstein n k (φ x)) =
        ∑ k : Fin (n + 1),
          ((k : ℝ) ^ 2 * bernstein n k (φ x) + 2 * ((k : ℝ) * bernstein n k (φ x)) +
            bernstein n k (φ x)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsup k]
    field_simp
    ring
  rw [hsplit, sum_sq_mul_bernstein, sum_mul_bernstein, bernstein.probability]
  field_simp
  ring

/-- Pointwise evaluation of the Korovkin quadratic test combination for `supBernsteinOp φ n`
when $n \ge 1$. -/
theorem supBernsteinOp_quadExpr_apply {n : ℕ} (hn : 1 ≤ n) (x : I) :
    (supBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
      2 • (compOp φ (-unitIntervalMonomial 1) * supBernsteinOp φ n (-unitIntervalMonomial 1)) +
      compOp φ (unitIntervalMonomial 2) * supBernsteinOp φ n 1) x =
      (3 * (n : ℝ) * (φ x : ℝ) + 1 - (φ x : ℝ) ^ 2 * ((n : ℝ) - 1)) / ((n : ℝ) + 1) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.mul_apply, ContinuousMap.nsmul_apply, ContinuousMap.mul_apply,
    supBernsteinOp_monomial_two_apply φ hn x, supBernsteinOp_neg_monomial_one_apply φ n x,
    supBernsteinOp_one, compOp_one, ContinuousMap.one_apply,
    compOp_apply, compOp_apply, ContinuousMap.neg_apply,
    unitIntervalMonomial_apply, unitIntervalMonomial_apply, pow_one, nsmul_eq_mul]
  field_simp
  ring

/-- Uniform norm estimate $\le \frac{4}{n}$ for the Korovkin quadratic test combination of
`supBernsteinOp φ n` when $n \ge 1$. -/
theorem norm_supBernsteinOp_quadExpr_le {n : ℕ} (hn : 1 ≤ n) :
    ‖supBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
      2 • (compOp φ (-unitIntervalMonomial 1) * supBernsteinOp φ n (-unitIntervalMonomial 1)) +
      compOp φ (unitIntervalMonomial 2) * supBernsteinOp φ n 1‖ ≤
      4 / (n : ℝ) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [supBernsteinOp_quadExpr_apply φ hn x]
  have h0 : (0 : ℝ) ≤ (φ x : ℝ) := by unit_interval
  have h1 : (φ x : ℝ) ≤ 1 := by unit_interval
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnum_nonneg : 0 ≤ 3 * (n : ℝ) * (φ x : ℝ) + 1 - (φ x : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hid :
        3 * (n : ℝ) * (φ x : ℝ) + 1 - (φ x : ℝ) ^ 2 * ((n : ℝ) - 1) =
          2 * (n : ℝ) * (φ x : ℝ) + (n : ℝ) * (φ x : ℝ) * (1 - (φ x : ℝ)) +
            (φ x : ℝ) ^ 2 + 1 := by
      ring
    rw [hid]
    have hsub : 0 ≤ 1 - (φ x : ℝ) := by linarith
    positivity
  have hnonneg :
      0 ≤ (3 * (n : ℝ) * (φ x : ℝ) + 1 - (φ x : ℝ) ^ 2 * ((n : ℝ) - 1)) /
        ((n : ℝ) + 1) ^ 2 := by
    positivity
  rw [Real.norm_of_nonneg hnonneg, div_le_div_iff₀ (by positivity) hn_pos]
  have hsq_nonneg : 0 ≤ (φ x : ℝ) ^ 2 * ((n : ℝ) - 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hnum_le :
      3 * (n : ℝ) * (φ x : ℝ) + 1 - (φ x : ℝ) ^ 2 * ((n : ℝ) - 1) ≤ 3 * (n : ℝ) + 1 := by
    nlinarith
  nlinarith

end SupBernstein

attribute [nolint defsWithUnderscore] bernsteinSubinterval supBernsteinOp

end Papers.arxiv_2302_04779
