module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Rio, Matthew England, "Data
   Augmentation for Mathematical Objects", arXiv:2307.06984, https://arxiv.org/abs/2307.06984.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06984.DataAugmentation
public import Papers.arxiv_2307_06984.Features
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples, Discrepancy Witnesses, and Joint Non-Vacuity

This module formally verifies every concrete mathematical example appearing in Tereso del Rio and
Matthew England, *Data Augmentation for Mathematical Objects* (`arXiv:2307.06984`), together with
joint non-vacuity witnesses on concrete three-variable polynomial systems and compiling witnesses
for two minor prose slips in the source LaTeX.

## Main results

* **Section 1.2 arrow-rotation dataset** (`arrowDataset_counts`, `arrowDataset_balanced`,
  `arrowDataset_augmented`): `4 + 35 + 56 + 173 = 268`, balanced to `67` per class, and augmented
  via `C₄` rotations to `1072` instances with `268` per class (`main.tex:123-124`).
* **Section 1.2 polynomial CAD example** (`renamePolySet_example1`,
  `isOptimalOrdering_example1_swap`, `negatePolySet_example1_nontrivial`): swapping `x₁ ↔ x₂`
  maps `{x₁² - x₂, x₃³ - 1}` to `{x₂² - x₁, x₃³ - 1}` and `x₂ ≻ x₁ ≻ x₃` (Ordering 2) to
  `x₁ ≻ x₂ ≻ x₃` (Ordering 0), while sign negation produces a distinct polynomial set with
  identical `minCADCells` and identical Florescu–England features (`main.tex:126`, `main.tex:352`).
* **Section 2.2 polynomial feature examples** (`evalFeature_example2_avg_x1`,
  `evalFeature_example2_contains_x2_and_slip`, `monomialSV_examples`): exact verification of the
  `3 / 2`, `1`, `4`, and `0` feature values on `{x₂² - x₂ x₁, x₃³ x₁ - x₁² + 1}`, plus the witness
  distinguishing `x₂` (sums `3, 0` → feature `1`) from `x₁` (sums `1, 3` → feature `2`)
  (`main.tex:161-163`).
* **Section 3 SMT-LIB counts and split prose slip** (`smtlib_dataset_counts_and_split_slip`):
  `406 + 93 + 135 + 51 + 202 + 132 = 1019`, augmented size `6114`, majority-class accuracy drop
  `406/1019 > 0.39` to `1/6 < 0.17`, and `815 / 1019 ≈ 0.80` rather than `0.20`
  (`main.tex:199-201`).
* **Section 5.3 symbolic expression commutativity** (`exprExample_commEquiv_and_denotation`):
  `x² + y * z` and `z * y + x²` are syntactically distinct trees with identical polynomial
  denotation (`main.tex:354`).
* **Unconditional non-vacuity** (`nonvacuity_cad_augmentation`): concrete two-problem
  three-variable CAD dataset whose `S₃`-orbit augmentation has `12` instances (`2` per ordering),
  all carrying optimal `minCADCells` labels and adapted `TauCeti.IsCAD` decompositions.
-/

public section

open MvPolynomial

namespace Papers.arxiv_2307_06984

/-! ### Section 1.2: Arrow-rotation dataset (`268 → 67 × 4 → 1072`) -/

/-- The four arrow orientations (down, left, up, right), modelled as the cyclic group
`Multiplicative (ZMod 4)` of `90°` rotations (`arXiv:2307.06984`, Section 1.2, `main.tex:123-124`).
-/
abbrev ArrowDir := Multiplicative (ZMod 4)

/-- Arrow pointing downwards (`0` quarter-turns). -/
def arrowDown : ArrowDir := Multiplicative.ofAdd 0

/-- Arrow pointing left (`1` quarter-turn clockwise). -/
def arrowLeft : ArrowDir := Multiplicative.ofAdd 1

/-- Arrow pointing upwards (`2` quarter-turns clockwise). -/
def arrowUp : ArrowDir := Multiplicative.ofAdd 2

/-- Arrow pointing right (`3` quarter-turns clockwise). -/
def arrowRight : ArrowDir := Multiplicative.ofAdd 3

/-- The Section 1.2 unbalanced dataset of `268` arrow images: `4` down, `35` left, `56` up,
and `173` right (`main.tex:123`). -/
def arrowDataset : List (Unit × ArrowDir) :=
  List.replicate 4 ((), arrowDown) ++
  List.replicate 35 ((), arrowLeft) ++
  List.replicate 56 ((), arrowUp) ++
  List.replicate 173 ((), arrowRight)

private theorem classCount_replicate {X L : Type*} [DecidableEq L] (k : ℕ) (x : X) (l₁ l₂ : L) :
    classCount (Multiset.ofList (List.replicate k (x, l₁))) l₂ = if l₁ = l₂ then k else 0 := by
  rw [classCount_eq_count, Multiset.map_coe, List.map_replicate, Multiset.coe_count,
    List.count_replicate]
  by_cases h : l₁ = l₂
  · subst h
    simp
  · simp [h]

/-- Exact size (`268`) and per-class counts (`4, 35, 56, 173`) of `arrowDataset`. -/
theorem arrowDataset_counts :
    arrowDataset.length = 268 ∧
    classCount (Multiset.ofList arrowDataset) arrowDown = 4 ∧
    classCount (Multiset.ofList arrowDataset) arrowLeft = 35 ∧
    classCount (Multiset.ofList arrowDataset) arrowUp = 56 ∧
    classCount (Multiset.ofList arrowDataset) arrowRight = 173 := by
  have hcc (d : ArrowDir) :
      classCount (Multiset.ofList arrowDataset) d =
        (if arrowDown = d then 4 else 0) + (if arrowLeft = d then 35 else 0) +
        (if arrowUp = d then 56 else 0) + (if arrowRight = d then 173 else 0) := by
    simp only [arrowDataset, ← Multiset.coe_add, classCount_add, classCount_replicate]
  refine ⟨by simp only [arrowDataset, List.length_append, List.length_replicate],
    ?_, ?_, ?_, ?_⟩
  · rw [hcc]; decide
  · rw [hcc]; decide
  · rw [hcc]; decide
  · rw [hcc]; decide

/-- Balancing `arrowDataset` by per-image rotations yields a dataset of size `268` containing
exactly `67` images in each of the four classes (`main.tex:124`). -/
theorem arrowDataset_balanced :
    ∃ g : Fin arrowDataset.length → ArrowDir,
      let D' : Multiset (Unit × ArrowDir) :=
        Multiset.ofList (List.ofFn fun i : Fin arrowDataset.length ↦
          ((), g i • (arrowDataset[i]).2))
      D'.card = 268 ∧ ∀ d : ArrowDir, classCount D' d = 67 := by
  obtain ⟨g, hcard, -, hdiv⟩ :=
    exists_balanced_relabel ArrowDir (fun _ _ ↦ ()) (isSimplyTransitive_self ArrowDir) arrowDataset
  have hlen : arrowDataset.length = 268 := arrowDataset_counts.1
  have hcardL : Fintype.card ArrowDir = 4 := by decide
  refine ⟨g, hcard.trans hlen, fun d ↦ ?_⟩
  have hdvd : Fintype.card ArrowDir ∣ arrowDataset.length := by
    rw [hcardL, hlen]
    decide
  rw [hdiv hdvd d, hcardL, hlen]

/-- Full `C₄`-orbit augmentation of `arrowDataset` yields `1072` images with exactly `268` of each
class (`main.tex:124`). -/
theorem arrowDataset_augmented :
    let Daug := augmentDataset ArrowDir (fun _ _ ↦ ()) (Multiset.ofList arrowDataset)
    Daug.card = 1072 ∧ ∀ d : ArrowDir, classCount Daug d = 268 := by
  have hlen : (Multiset.ofList arrowDataset).card = 268 := by
    simpa using arrowDataset_counts.1
  have hcardL : Fintype.card ArrowDir = 4 := by decide
  refine ⟨?_, ?_⟩
  · rw [card_augmentDataset, hcardL, hlen]
  · intro d
    rw [classCount_augmentDataset ArrowDir (fun _ _ ↦ ()) (isSimplyTransitive_self ArrowDir), hlen]

/-! ### Section 1.2 & Section 5.3: Polynomial CAD example `{x₁² - x₂, x₃³ - 1}` -/

/-- The Section 1.2 polynomial set `{x₁² - x₂, x₃³ - 1}` (`main.tex:126`), with variables indexed
`x₁ = X 0`, `x₂ = X 1`, `x₃ = X 2`. -/
noncomputable def example1PolySet : Finset (MvPolynomial (Fin 3) ℝ) := by
  classical
  exact {X 0 ^ 2 - X 1, X 2 ^ 3 - 1}

/-- The swapped polynomial set `{x₂² - x₁, x₃³ - 1}` obtained by swapping `x₁ ↔ x₂`
(`main.tex:126`). -/
noncomputable def example1PolySetSwapped : Finset (MvPolynomial (Fin 3) ℝ) := by
  classical
  exact {X 1 ^ 2 - X 0, X 2 ^ 3 - 1}

/-- Swapping variables `x₁ ↔ x₂` transforms `{x₁² - x₂, x₃³ - 1}` into `{x₂² - x₁, x₃³ - 1}`
(`main.tex:126`). -/
theorem renamePolySet_example1 :
    renamePolySet (Equiv.swap (0 : Fin 3) 1) example1PolySet = example1PolySetSwapped := by
  classical
  ext p
  simp only [mem_renamePolySet, example1PolySet, example1PolySetSwapped, Finset.mem_insert,
    Finset.mem_singleton]
  have h1 : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) (X 0 ^ 2 - X 1 : MvPolynomial (Fin 3) ℝ)
      = X 1 ^ 2 - X 0 := by
    simp [map_sub, map_pow, rename_X]
  have h2 : MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) (X 2 ^ 3 - 1 : MvPolynomial (Fin 3) ℝ)
      = X 2 ^ 3 - 1 := by
    simp [map_sub, map_pow, rename_X, Equiv.swap_apply_of_ne_of_ne]
  constructor
  · rintro ⟨q, rfl | rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨X 0 ^ 2 - X 1, Or.inl rfl, h1⟩
    · exact ⟨X 2 ^ 3 - 1, Or.inr rfl, h2⟩

/-- Swapping `x₁ ↔ x₂` maps Ordering 2 (`x₂ ≻ x₁ ≻ x₃`) to Ordering 0 (`x₁ ≻ x₂ ≻ x₃`)
(`main.tex:126`). -/
theorem ordering_example1_swap :
    Equiv.swap (0 : Fin 3) 1 * orderingOfFin6 2 = orderingOfFin6 0 := by
  rw [orderingOfFin6_two, orderingOfFin6_zero]
  exact Equiv.swap_mul_self 0 1

/-- Consequently, Ordering 2 is optimal for `{x₁² - x₂, x₃³ - 1}` (with respect to `minCADCells`,
or any renaming-invariant CAD cost) iff Ordering 0 is optimal for `{x₂² - x₁, x₃³ - 1}`
(`main.tex:126`). -/
theorem isOptimalOrdering_example1_swap :
    minCADCells example1PolySetSwapped (orderingOfFin6 0) =
      minCADCells example1PolySet (orderingOfFin6 2) ∧
    (IsOptimalOrdering minCADCells example1PolySetSwapped (orderingOfFin6 0) ↔
      IsOptimalOrdering minCADCells example1PolySet (orderingOfFin6 2)) := by
  rw [← renamePolySet_example1, ← ordering_example1_swap]
  exact ⟨minCADCells_rename _ _ _, isOptimalOrdering_minCADCells_rename_iff _ _ _⟩

/-- Substituting `(x₁, x₂, x₃) ↦ (-x₁, x₂, -x₃)` produces a genuinely distinct polynomial set
`{x₁² - x₂, -x₃³ - 1}` that preserves `minCADCells` for every ordering and preserves every
Florescu–England feature identically (`main.tex:352`). -/
theorem negatePolySet_example1_nontrivial :
    let s : Fin 3 → Bool := ![true, false, true]
    negatePolySet s example1PolySet ≠ example1PolySet ∧
    (∀ π : VariableOrdering 3,
      minCADCells (negatePolySet s example1PolySet) π = minCADCells example1PolySet π) ∧
    (∀ spec : FeatureSpec 3,
      evalFeature (negatePolySet s example1PolySet) spec = evalFeature example1PolySet spec) := by
  intro s
  refine ⟨?_, fun π ↦ minCADCells_negate s example1PolySet π,
    fun spec ↦ evalFeature_negatePolySet s example1PolySet spec⟩
  intro heq
  have hmem : negatePolyHom s (X 2 ^ 3 - 1) ∈ example1PolySet := by
    rw [← heq]
    exact mem_negatePolySet.mpr ⟨X 2 ^ 3 - 1, by classical simp [example1PolySet], rfl⟩
  have hneg : negatePolyHom s (X 2 ^ 3 - 1) = -(X 2 ^ 3) - 1 := by
    have hx : negatePolyHom s (X (2 : Fin 3)) = -(X 2) := by
      simp [negatePolyHom_X, s]
    rw [map_sub, map_pow, map_one, hx]
    ring
  rw [hneg] at hmem
  classical
  simp only [example1PolySet, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · have := congrArg (MvPolynomial.eval ![0, 0, (1 : ℝ)]) h
    norm_num at this
  · have := congrArg (MvPolynomial.eval ![0, 0, (1 : ℝ)]) h
    norm_num at this

/-! ### Section 2.2: Polynomial feature worked examples (`main.tex:161-163`) -/

/-- First polynomial `x₂² - x₂ x₁` in the Section 2.2 worked example (`main.tex:161`). -/
noncomputable def example2Poly1 : MvPolynomial (Fin 3) ℝ :=
  X 1 ^ 2 - X 1 * X 0

/-- Second polynomial `x₃³ x₁ - x₁² + 1` in the Section 2.2 worked example (`main.tex:161`). -/
noncomputable def example2Poly2 : MvPolynomial (Fin 3) ℝ :=
  X 2 ^ 3 * X 0 - X 0 ^ 2 + 1

/-- The Section 2.2 worked example set `{x₂² - x₂ x₁, x₃³ x₁ - x₁² + 1}` (`main.tex:161`). -/
noncomputable def example2PolySet : Finset (MvPolynomial (Fin 3) ℝ) := by
  classical
  exact {example2Poly1, example2Poly2}

private noncomputable def m020 : Fin 3 →₀ ℕ := Finsupp.single 1 2
private noncomputable def m110 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private noncomputable def m103 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 3
private noncomputable def m200 : Fin 3 →₀ ℕ := Finsupp.single 0 2
private noncomputable def m000 : Fin 3 →₀ ℕ := 0

private theorem m020_ne_m110 : m020 ≠ m110 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp [m020, m110] at this

private theorem m103_ne_m200 : m103 ≠ m200 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp [m103, m200] at this

private theorem m103_ne_m000 : m103 ≠ m000 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp [m103, m000] at this

private theorem m200_ne_m000 : m200 ≠ m000 := by
  intro h
  have := DFunLike.congr_fun h 0
  simp [m200, m000] at this

private theorem example2Poly1_eq_monomials :
    example2Poly1 = monomial m020 (1 : ℝ) + monomial m110 (-1 : ℝ) := by
  unfold example2Poly1 m020 m110
  rw [X_pow_eq_monomial, X, X, monomial_mul_monomial, one_mul, sub_eq_add_neg,
    ← map_neg (monomial _)]
  congr 2
  rw [add_comm]

private theorem example2Poly2_eq_monomials :
    example2Poly2 =
      monomial m103 (1 : ℝ) + monomial m200 (-1 : ℝ) + monomial m000 (1 : ℝ) := by
  have hm0 : monomial m000 (1 : ℝ) = (1 : MvPolynomial (Fin 3) ℝ) := by
    simp [m000]
  unfold example2Poly2 m103 m200
  rw [hm0, X_pow_eq_monomial, X_pow_eq_monomial, X, monomial_mul_monomial, one_mul,
    sub_eq_add_neg, ← map_neg (monomial _), add_comm (Finsupp.single (2 : Fin 3) 3)]

private theorem support_example2Poly1 :
    example2Poly1.support = ({m020, m110} : Finset (Fin 3 →₀ ℕ)) := by
  classical
  rw [example2Poly1_eq_monomials]
  ext m
  simp only [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : m020 = m
  · subst h1
    have hne : m110 ≠ m020 := m020_ne_m110.symm
    simp [hne]
  · by_cases h2 : m110 = m
    · subst h2
      simp [h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem support_example2Poly2 :
    example2Poly2.support = ({m103, m200, m000} : Finset (Fin 3 →₀ ℕ)) := by
  classical
  rw [example2Poly2_eq_monomials]
  ext m
  simp only [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : m103 = m
  · subst h1
    simp [m103_ne_m200.symm, m103_ne_m000.symm]
  · by_cases h2 : m200 = m
    · subst h2
      simp [h1, m200_ne_m000.symm]
    · by_cases h3 : m000 = m
      · subst h3
        simp [h1, h2]
      · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

private theorem example2Poly1_ne_example2Poly2 : example2Poly1 ≠ example2Poly2 := by
  intro h
  have := congrArg (MvPolynomial.eval ![0, 0, (0 : ℝ)]) h
  norm_num [example2Poly1, example2Poly2] at this

/-- **Section 2.2 worked example 1** (`main.tex:161`): on `{x₂² - x₂ x₁, x₃³ x₁ - x₁² + 1}`, the
average `x₁`-degree is `1 / 2` in the first polynomial and `1` in the second, giving feature sum
`3 / 2`. -/
theorem evalFeature_example2_avg_x1 :
    let spec : FeatureSpec 3 := ⟨0, .deg, false, .avg, false, .sum⟩
    polyFeature spec example2Poly1 = 1 / 2 ∧
    polyFeature spec example2Poly2 = 1 ∧
    evalFeature example2PolySet spec = 3 / 2 := by
  classical
  intro spec
  have hp1 : polyFeature spec example2Poly1 = 1 / 2 := by
    rw [polyFeature_deg_avg, support_example2Poly1,
      Finset.sum_pair m020_ne_m110, Finset.card_pair m020_ne_m110]
    simp [m020, m110]
  have hp2 : polyFeature spec example2Poly2 = 1 := by
    rw [polyFeature_deg_avg, support_example2Poly2,
      Finset.sum_insert (by simp [m103_ne_m200, m103_ne_m000]),
      Finset.sum_pair m200_ne_m000,
      Finset.card_insert_of_notMem (by simp [m103_ne_m200, m103_ne_m000]),
      Finset.card_pair m200_ne_m000]
    simp [m103, m200, m000]
    norm_num
  have hset : evalFeature example2PolySet spec = 3 / 2 := by
    rw [evalFeature_outerOp_sum _ _ rfl, example2PolySet,
      Finset.sum_pair example2Poly1_ne_example2Poly2, hp1, hp2]
    norm_num
  exact ⟨hp1, hp2, hset⟩

/-- **Section 2.2 worked example 2 & prose-variable-slip witness** (`main.tex:163`):
on `{x₂² - x₂ x₁, x₃³ x₁ - x₁² + 1}`, the sum of `x₂`-degrees is `3` in the first polynomial and
`0` in the second, so the sum of signs feature for `x₂` equals `1`. By contrast, the sum of
`x₁`-degrees is `1` and `3` respectively, giving feature value `2 ≠ 1` (documenting the minor
prose slip in `main.tex:163` where `x₁` was written for `x₂`). -/
theorem evalFeature_example2_contains_x2_and_slip :
    let sumX2 : FeatureSpec 3 := ⟨1, .deg, false, .sum, false, .sum⟩
    let sumX1 : FeatureSpec 3 := ⟨0, .deg, false, .sum, false, .sum⟩
    polyFeature sumX2 example2Poly1 = 3 ∧
    polyFeature sumX2 example2Poly2 = 0 ∧
    evalFeature example2PolySet (containsVarSpec 1) = 1 ∧
    polyFeature sumX1 example2Poly1 = 1 ∧
    polyFeature sumX1 example2Poly2 = 3 ∧
    evalFeature example2PolySet (containsVarSpec 0) = 2 := by
  classical
  intro sumX2 sumX1
  have hx2p1 : polyFeature sumX2 example2Poly1 = 3 := by
    rw [polyFeature_deg_sum, support_example2Poly1, Finset.sum_pair m020_ne_m110]
    simp [m020, m110]
    norm_num
  have hx2p2 : polyFeature sumX2 example2Poly2 = 0 := by
    rw [polyFeature_deg_sum, support_example2Poly2,
      Finset.sum_insert (by simp [m103_ne_m200, m103_ne_m000]),
      Finset.sum_pair m200_ne_m000]
    simp [m103, m200, m000]
  have hx1p1 : polyFeature sumX1 example2Poly1 = 1 := by
    rw [polyFeature_deg_sum, support_example2Poly1, Finset.sum_pair m020_ne_m110]
    simp [m020, m110]
  have hx1p2 : polyFeature sumX1 example2Poly2 = 3 := by
    rw [polyFeature_deg_sum, support_example2Poly2,
      Finset.sum_insert (by simp [m103_ne_m200, m103_ne_m000]),
      Finset.sum_pair m200_ne_m000]
    simp [m103, m200, m000]
    norm_num
  have hcont2_p1 : polyContainsVar 1 example2Poly1 := by
    rw [polyContainsVar_iff, support_example2Poly1]
    exact ⟨m020, by simp, by simp [m020]⟩
  have hcont2_p2 : ¬ polyContainsVar 1 example2Poly2 := by
    rw [polyContainsVar_iff, support_example2Poly2]
    rintro ⟨m, hm, hpos⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [m103, m200, m000] at hpos
  have hcont1_p1 : polyContainsVar 0 example2Poly1 := by
    rw [polyContainsVar_iff, support_example2Poly1]
    exact ⟨m110, by simp, by simp [m110]⟩
  have hcont1_p2 : polyContainsVar 0 example2Poly2 := by
    rw [polyContainsVar_iff, support_example2Poly2]
    exact ⟨m103, by simp, by simp [m103]⟩
  have hc2 : evalFeature example2PolySet (containsVarSpec 1) = 1 := by
    rw [evalFeature_containsVarSpec]
    have hfilt : example2PolySet.filter (polyContainsVar 1) = {example2Poly1} := by
      ext p
      simp only [Finset.mem_filter, example2PolySet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hp⟩
        · rfl
        · exact (hcont2_p2 hp).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hcont2_p1⟩
    rw [hfilt, Finset.card_singleton]
    norm_num
  have hc1 : evalFeature example2PolySet (containsVarSpec 0) = 2 := by
    rw [evalFeature_containsVarSpec]
    have hfilt : example2PolySet.filter (polyContainsVar 0) = example2PolySet := by
      ext p
      simp only [Finset.mem_filter, example2PolySet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hcont1_p1⟩
        · exact ⟨Or.inr rfl, hcont1_p2⟩
    rw [hfilt, example2PolySet, Finset.card_pair example2Poly1_ne_example2Poly2]
    norm_num
  exact ⟨hx2p1, hx2p2, hc2, hx1p1, hx1p2, hc1⟩

/-- **Section 2.2 `sv` examples** (`main.tex:163`): `sv_{x₁}` equals `4` for `x₁ x₂ x₃²` and `0`
for `x₂³ x₃`. -/
theorem monomialSV_examples :
    let m1 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
    let m2 : Fin 3 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 2 1
    monomialMetricValue .sv 0 m1 = 4 ∧ monomialMetricValue .sv 0 m2 = 0 := by
  intro m1 m2
  have hm1_0 : m1 0 = 1 := by simp [m1]
  have hm2_0 : m2 0 = 0 := by simp [m2]
  have hsum1 : m1.sum (fun _ d ↦ d) = 4 := by
    have hsup : m1.support ⊆ Finset.univ := Finset.subset_univ _
    rw [Finsupp.sum_of_support_subset _ hsup _ (fun _ _ ↦ rfl)]
    simp [Fin.sum_univ_three, m1]
  refine ⟨?_, ?_⟩
  · simp [monomialMetricValue_sv, hm1_0, hsum1]
  · simp [monomialMetricValue_sv, hm2_0]

/-! ### Section 3: SMT-LIB class counts and split-percentage prose slip -/

/-- Exact class-count sum (`1019`) and full `S₃`-orbit augmented size (`6114`) of the Section 3
SMT-LIB dataset (`main.tex:199`, `main.tex:217`), plus the split-percentage witness (`815 / 1019`
is `≈ 80%` rather than `20%`, addressing the prose slip in `main.tex:201`). -/
theorem smtlib_dataset_counts_and_split_slip :
    406 + 93 + 135 + 51 + 202 + 132 = 1019 ∧
    6 * 1019 = 6114 ∧
    (39 : ℝ) / 100 < (406 : ℝ) / 1019 ∧
    (1 : ℝ) / 6 < (17 : ℝ) / 100 ∧
    |(815 : ℝ) / 1019 - 4 / 5| < 1 / 1000 ∧
    (1 : ℝ) / 2 < |(815 : ℝ) / 1019 - 1 / 5| := by
  norm_num

/-! ### Section 5.3: Symbolic expression commutativity example (`main.tex:354`) -/

/-- Symbolic expression `x^2 + y * z` (`main.tex:354`). -/
def exprExampleLeft : SymExpr (Fin 3) ℝ :=
  .add (.pow (.var 0) 2) (.mul (.var 1) (.var 2))

/-- Commutatively reordered symbolic expression `z * y + x^2` (`main.tex:354`). -/
def exprExampleRight : SymExpr (Fin 3) ℝ :=
  .add (.mul (.var 2) (.var 1)) (.pow (.var 0) 2)

/-- `x^2 + y * z` and `z * y + x^2` are syntactically distinct trees related by `SymExpr.CommEquiv`
and denoting the exact same multivariate polynomial (`main.tex:354`). -/
theorem exprExample_commEquiv_and_denotation :
    exprExampleLeft ≠ exprExampleRight ∧
    SymExpr.CommEquiv exprExampleLeft exprExampleRight ∧
    exprExampleLeft.toMvPolynomial = exprExampleRight.toMvPolynomial := by
  have hne : exprExampleLeft ≠ exprExampleRight := by
    intro h
    cases h
  have heq : SymExpr.CommEquiv exprExampleLeft exprExampleRight :=
    SymExpr.CommEquiv.trans
      (SymExpr.CommEquiv.add_swap _ _)
      (SymExpr.CommEquiv.add_congr (SymExpr.CommEquiv.mul_swap _ _) (.refl _))
  exact ⟨hne, heq, heq.toMvPolynomial_eq⟩

/-! ### Unconditional non-vacuity witness on concrete three-variable CAD systems -/

/-- Joint non-vacuity witness for the full CAD data-augmentation pipeline: on the concrete
two-problem three-variable dataset `{example1PolySet, example2PolySet}`, optimal `minCADCells`
orderings exist unconditionally, full `S₃`-orbit augmentation produces `12` instances with
exactly `2` instances per Table 1 variable ordering, and every augmented instance carries both an
optimal `minCADCells` label and an adapted `TauCeti.IsCAD` decomposition. -/
theorem nonvacuity_cad_augmentation :
    ∃ (π₁ π₂ : VariableOrdering 3),
      let D : Multiset (Finset (MvPolynomial (Fin 3) ℝ) × VariableOrdering 3) :=
        (example1PolySet, π₁) ::ₘ {(example2PolySet, π₂)}
      (∀ p ∈ D, IsOptimalOrdering minCADCells p.1 p.2) ∧
      (augmentCADDataset D).card = 12 ∧
      (∀ π : VariableOrdering 3, classCount (augmentCADDataset D) π = 2) ∧
      (∀ q ∈ augmentCADDataset D,
        IsOptimalOrdering minCADCells q.1 q.2 ∧ ∃ 𝒞, IsAdaptedCAD 3 q.2 q.1 𝒞) := by
  obtain ⟨π₁, hπ₁⟩ := exists_isOptimalOrdering minCADCells example1PolySet
  obtain ⟨π₂, hπ₂⟩ := exists_isOptimalOrdering minCADCells example2PolySet
  have hD : ∀ p ∈ ((example1PolySet, π₁) ::ₘ {(example2PolySet, π₂)} :
      Multiset (Finset (MvPolynomial (Fin 3) ℝ) × VariableOrdering 3)),
      IsOptimalOrdering minCADCells p.1 p.2 := by
    intro p hp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hπ₁
    · exact hπ₂
  refine ⟨π₁, π₂, hD, ?_, ?_, ?_⟩
  · rw [card_augmentCADDataset_three]
    rfl
  · intro π
    rw [classCount_augmentCADDataset]
    rfl
  · intro q hq
    exact ⟨isOptimalOrdering_minCADCells_augmentCADDataset hD q hq,
      exists_isAdaptedCAD q.2 q.1⟩

end Papers.arxiv_2307_06984
