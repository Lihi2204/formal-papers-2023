module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shadi Shaqaqha and Nadeen Kdaisat, "Extraction Algorithm of Hom-Lie Algebras Based on Solvable
and Nilpotent Groups", arXiv:2303.14826 (arXiv:2303.14826v2),
https://arxiv.org/abs/2303.14826. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_14826.Preliminaries

/-!
# Solvable Hom-Lie Algebras (Section 3)

Formalization of Section 3 of *Extraction Algorithm of Hom-Lie Algebras Based on Solvable and
Nilpotent Groups* (`arXiv:2303.14826v2`) by Shadi Shaqaqha and Nadeen Kdaisat.

## Main declarations

- `Papers.arxiv_2303_14826.nilTestHomLie`,
  `Papers.arxiv_2303_14826.nilTestHomLie_jacobi_witness`,
  `Papers.arxiv_2303_14826.nilTestHomLie_not_lie`,
  `Papers.arxiv_2303_14826.nilTestHomLie_derivedSeries`,
  `Papers.arxiv_2303_14826.nilTestHomLie_isSolvableOfClass_even`,
  `Papers.arxiv_2303_14826.nilTestHomLie_isSolvableOfClass_odd`: the `n`-dimensional (`n ≥ 5`)
  zero-twist Hom-Lie algebra, its non-Lie Jacobi witness, exact derived series, and
  solvability class (`n / 2` for even `n`, `(n + 1) / 2` for odd `n`).
- `Papers.arxiv_2303_14826.IsMetabelian`, `Papers.arxiv_2303_14826.abelianQuotient_iff`,
  `Papers.arxiv_2303_14826.solvableSeries_iff`,
  `Papers.arxiv_2303_14826.solvableOfClassLe_iff_derivedSeries_solvable`,
  `Papers.arxiv_2303_14826.derivedSeries_le_solvableSeries`,
  `Papers.arxiv_2303_14826.solvableOfClassLe_iff_exists_solvableSeries`,
  `Papers.arxiv_2303_14826.solvableOfClass_one_iff_abelian`: metabelian Hom-Lie algebras,
  characterization of solvable series, and minimality of the derived series.
- `Papers.arxiv_2303_14826.morphism_derivedSeries`,
  `Papers.arxiv_2303_14826.matrixTwoEquivComplexTwo`,
  `Papers.arxiv_2303_14826.complexTwoHomLie_isSolvableOfClass_two`,
  `Papers.arxiv_2303_14826.complexTwoHomLie_isMetabelian`,
  `Papers.arxiv_2303_14826.complexTwoHomLie_not_abelian`,
  `Papers.arxiv_2303_14826.matrixTwoHomLie_isSolvableOfClass_two`,
  `Papers.arxiv_2303_14826.subalgebra_derivedSeries_le`,
  `Papers.arxiv_2303_14826.subalgebra_quotient_solvable`,
  `Papers.arxiv_2303_14826.extension_solvable`, `Papers.arxiv_2303_14826.prodQuotientEquiv`,
  `Papers.arxiv_2303_14826.prod_solvable`: morphism functoriality, the explicit isomorphism
  `matrixTwoHomLie ≃ complexTwoHomLie` of solvability class `2`, subalgebra/quotient closure,
  extensions, product quotients, and product bounds.

## Source correspondence

- `main.tex` (Section 3, `arXiv:2303.14826v2`):
  - Derived series & solvability Definitions (incl. metabelian) — `HomLieAlgebra.derivedSeries`,
    `HomLieAlgebra.IsSolvable`, `HomLieAlgebra.IsSolvableOfClass`,
    `HomLieAlgebra.IsSolvableOfClassLe`, `Papers.arxiv_2303_14826.IsMetabelian`
  - Example `\label{nil}` — `Papers.arxiv_2303_14826.nilTestHomLie`,
    `Papers.arxiv_2303_14826.nilTestHomLie_jacobi_witness`,
    `Papers.arxiv_2303_14826.nilTestHomLie_not_lie`,
    `Papers.arxiv_2303_14826.nilTestHomLie_derivedSeries`,
    `Papers.arxiv_2303_14826.nilTestHomLie_isSolvableOfClass_even`,
    `Papers.arxiv_2303_14826.nilTestHomLie_isSolvableOfClass_odd`
  - Definition `\label{defsol}` — `HomLieAlgebra.DescendingSeries.IsSolvable`
  - Lemma `\label{abelin}` — `Papers.arxiv_2303_14826.abelianQuotient_iff`
  - Corollary `\label{solvthm2}` — `Papers.arxiv_2303_14826.solvableSeries_iff`
  - Theorem `\label{solvthm}` —
    `Papers.arxiv_2303_14826.solvableOfClassLe_iff_derivedSeries_solvable`
  - Unlabelled Theorem (`L^(i) ⊆ L_i`) —
    `Papers.arxiv_2303_14826.derivedSeries_le_solvableSeries`
  - Theorem `\label{ser}` — `Papers.arxiv_2303_14826.solvableOfClassLe_iff_exists_solvableSeries`
  - Unlabelled Corollary (class `1` iff abelian) —
    `Papers.arxiv_2303_14826.solvableOfClass_one_iff_abelian`
  - Theorem `\label{morphsolv}` — `Papers.arxiv_2303_14826.morphism_derivedSeries`
  - Example `\label{isom}` — `Papers.arxiv_2303_14826.matrixTwoEquivComplexTwo`,
    `Papers.arxiv_2303_14826.complexTwoHomLie_isSolvableOfClass_two`,
    `Papers.arxiv_2303_14826.complexTwoHomLie_isMetabelian`,
    `Papers.arxiv_2303_14826.complexTwoHomLie_not_abelian`,
    `Papers.arxiv_2303_14826.matrixTwoHomLie_isSolvableOfClass_two`
  - Lemma `\label{solv}` — `Papers.arxiv_2303_14826.subalgebra_derivedSeries_le`
  - Theorem `\label{subsolv}` — `Papers.arxiv_2303_14826.subalgebra_quotient_solvable`
  - Theorem `\label{sol}` — `Papers.arxiv_2303_14826.extension_solvable`
  - Product ideal & quotient equivalence — `Papers.arxiv_2303_14826.prodQuotientEquiv`
  - Unlabelled Theorem (product solvability) — `Papers.arxiv_2303_14826.prod_solvable`

## Formalization notes

None for Section 3 (the non-triviality assumption `[Nontrivial L]` for solvability class `1`
iff abelian is handled as a standard standing hypothesis).
-/

@[expose] public section

namespace Papers.arxiv_2303_14826

open PaperLib

section NilTestAlgebra

variable (F : Type*) [Field F]

/-- Elementary bracket between basis vectors `e_a` and `e_b` (`0`-indexed) for `nilTestHomLie`:
`[e_a, e_b] = e_{a-1}` when `0 < a < b`, `[e_a, e_b] = -e_{b-1}` when `0 < b < a`, and `0`
otherwise. -/
def nilTestBasisBracket (n : ℕ) (a b : Fin n) : Fin n → F :=
  if h1 : 0 < a.val ∧ a.val < b.val then
    Pi.single ⟨a.val - 1, by omega⟩ 1
  else if h2 : 0 < b.val ∧ b.val < a.val then
    -Pi.single ⟨b.val - 1, by omega⟩ 1
  else 0

/-- Definitional formula for `nilTestBasisBracket`. -/
theorem nilTestBasisBracket_def (n : ℕ) (a b : Fin n) :
    nilTestBasisBracket F n a b =
      if 0 < a.val ∧ a.val < b.val then
        Pi.single ⟨a.val - 1, by omega⟩ 1
      else if 0 < b.val ∧ b.val < a.val then
        -Pi.single ⟨b.val - 1, by omega⟩ 1
      else 0 := rfl

/-- Evaluation of `nilTestBasisBracket` when `0 < a < b`. -/
theorem nilTestBasisBracket_of_lt {n : ℕ} {a b : Fin n} (ha : 0 < a.val) (hab : a.val < b.val) :
    nilTestBasisBracket F n a b = Pi.single ⟨a.val - 1, by omega⟩ 1 := by
  dsimp only [nilTestBasisBracket]
  split_ifs with h1
  · rfl
  · exact absurd ⟨ha, hab⟩ h1
  · exact absurd ⟨ha, hab⟩ h1

/-- Evaluation of `nilTestBasisBracket` when `0 < b < a`. -/
theorem nilTestBasisBracket_of_gt {n : ℕ} {a b : Fin n} (hb : 0 < b.val) (hba : b.val < a.val) :
    nilTestBasisBracket F n a b = -Pi.single ⟨b.val - 1, by omega⟩ 1 := by
  dsimp only [nilTestBasisBracket]
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exact absurd ⟨hb, hba⟩ h2

/-- Vanishing of `nilTestBasisBracket` outside the ordered positive pairs. -/
theorem nilTestBasisBracket_of_not {n : ℕ} {a b : Fin n} (h1 : ¬ (0 < a.val ∧ a.val < b.val))
    (h2 : ¬ (0 < b.val ∧ b.val < a.val)) :
    nilTestBasisBracket F n a b = 0 := by
  dsimp only [nilTestBasisBracket]
  split_ifs
  rfl

private lemma nilTestBasisBracket_self (n : ℕ) (a : Fin n) :
    nilTestBasisBracket F n a a = 0 := by
  simp [nilTestBasisBracket]

/-- Skew-symmetry of `nilTestBasisBracket`. -/
theorem nilTestBasisBracket_skew (n : ℕ) (a b : Fin n) :
    nilTestBasisBracket F n a b = -nilTestBasisBracket F n b a := by
  dsimp only [nilTestBasisBracket]
  split_ifs <;> first | simp | (exfalso; omega)

/-- Bilinear bracket on `Fin n → F` induced by `nilTestBasisBracket F n`. -/
def nilTestBracket (n : ℕ) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun x :=
    { toFun := fun y ↦ ∑ a : Fin n, ∑ b : Fin n, (x a * y b) • nilTestBasisBracket F n a b
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← smul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul, ← Finset.smul_sum,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]

/-- Evaluation formula for `nilTestBracket`. -/
theorem nilTestBracket_apply (n : ℕ) (x y : Fin n → F) :
    nilTestBracket F n x y = ∑ a : Fin n, ∑ b : Fin n, (x a * y b) • nilTestBasisBracket F n a b :=
  rfl

/-- Evaluation of `nilTestBracket` at a coordinate `k : Fin n`. -/
theorem nilTestBracket_coord (n : ℕ) (x y : Fin n → F) (k : Fin n) :
    nilTestBracket F n x y k =
      ∑ a : Fin n, ∑ b : Fin n, (x a * y b) * nilTestBasisBracket F n a b k := by
  rw [nilTestBracket_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Evaluation of `nilTestBracket` on standard basis vectors `Pi.single a 1`. -/
@[simp]
theorem nilTestBracket_single (n : ℕ) (a b : Fin n) :
    nilTestBracket F n (Pi.single a (1 : F)) (Pi.single b (1 : F)) =
      nilTestBasisBracket F n a b := by
  simp only [nilTestBracket, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [hb']
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    simp [ha']
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Skew-symmetry of `nilTestBracket`. -/
theorem nilTestBracket_skew (n : ℕ) (x y : Fin n → F) :
    nilTestBracket F n x y = -nilTestBracket F n y x := by
  change (∑ a : Fin n, ∑ b : Fin n, (x a * y b) • nilTestBasisBracket F n a b) =
    -(∑ a : Fin n, ∑ b : Fin n, (y a * x b) • nilTestBasisBracket F n a b)
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nilTestBasisBracket_skew F n a b, mul_comm (x a) (y b), smul_neg]

/-- The `n`-dimensional zero-twist multiplicative Hom-Lie algebra `(F^n, [·, ·], 0)` from
Example `\label{nil}` (`n ≥ 5`). -/
def nilTestHomLie (n : ℕ) : HomLieAlgebra F (Fin n → F) :=
  HomLieAlgebra.ofZeroTwist F (Fin n → F) (nilTestBracket F n) (nilTestBracket_skew F n)

/-- Bracket of `nilTestHomLie` equals `nilTestBracket`. -/
@[simp, grind =]
theorem nilTestHomLie_bracket (n : ℕ) (x y : Fin n → F) :
    (nilTestHomLie F n).bracket x y = nilTestBracket F n x y := rfl

/-- `nilTestHomLie F n` is multiplicative. -/
instance instIsMultiplicativeNilTestHomLie (n : ℕ) : (nilTestHomLie F n).IsMultiplicative :=
  HomLieAlgebra.instIsMultiplicativeOfZeroTwist _ _

/-- Exact computation `[e₁, [e₃, e₄]] + [e₃, [e₄, e₁]] + [e₄, [e₁, e₃]] = e₀` (`0`-indexed)
in `nilTestHomLie F n` for `n ≥ 5`. -/
theorem nilTestHomLie_jacobi_witness {n : ℕ} (hn : 5 ≤ n) :
    let e : Fin n → (Fin n → F) := fun k ↦ Pi.single k 1
    (nilTestHomLie F n).bracket (e ⟨1, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨3, by omega⟩) (e ⟨4, by omega⟩)) +
      (nilTestHomLie F n).bracket (e ⟨3, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨4, by omega⟩) (e ⟨1, by omega⟩)) +
      (nilTestHomLie F n).bracket (e ⟨4, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨1, by omega⟩) (e ⟨3, by omega⟩)) =
      e ⟨0, by omega⟩ := by
  intro e
  have b34 : (nilTestHomLie F n).bracket (e ⟨3, by omega⟩) (e ⟨4, by omega⟩) =
      e ⟨2, by omega⟩ := by
    change nilTestBracket F n (Pi.single ⟨3, by omega⟩ 1) (Pi.single ⟨4, by omega⟩ 1) =
      Pi.single ⟨2, by omega⟩ 1
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  have b12 : (nilTestHomLie F n).bracket (e ⟨1, by omega⟩) (e ⟨2, by omega⟩) =
      e ⟨0, by omega⟩ := by
    change nilTestBracket F n (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨2, by omega⟩ 1) =
      Pi.single ⟨0, by omega⟩ 1
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  have b41 : (nilTestHomLie F n).bracket (e ⟨4, by omega⟩) (e ⟨1, by omega⟩) =
      -e ⟨0, by omega⟩ := by
    change nilTestBracket F n (Pi.single ⟨4, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1) =
      -Pi.single ⟨0, by omega⟩ 1
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  have b30 : (nilTestHomLie F n).bracket (e ⟨3, by omega⟩) (e ⟨0, by omega⟩) = 0 := by
    change nilTestBracket F n (Pi.single ⟨3, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1) = 0
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  have b13 : (nilTestHomLie F n).bracket (e ⟨1, by omega⟩) (e ⟨3, by omega⟩) =
      e ⟨0, by omega⟩ := by
    change nilTestBracket F n (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨3, by omega⟩ 1) =
      Pi.single ⟨0, by omega⟩ 1
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  have b40 : (nilTestHomLie F n).bracket (e ⟨4, by omega⟩) (e ⟨0, by omega⟩) = 0 := by
    change nilTestBracket F n (Pi.single ⟨4, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1) = 0
    rw [nilTestBracket_single]
    simp [nilTestBasisBracket]
  rw [b34, b12, b41, map_neg, b30, neg_zero, b13, b40, add_zero, add_zero]

/-- For `n ≥ 5`, `nilTestHomLie F n` fails the ordinary Lie Jacobi identity:
`[e₁, [e₃, e₄]] + [e₃, [e₄, e₁]] + [e₄, [e₁, e₃]] = e₀ ≠ 0` (`0`-indexed). -/
theorem nilTestHomLie_not_lie {n : ℕ} (hn : 5 ≤ n) :
    let e : Fin n → (Fin n → F) := fun k ↦ Pi.single k 1
    (nilTestHomLie F n).bracket (e ⟨1, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨3, by omega⟩) (e ⟨4, by omega⟩)) +
      (nilTestHomLie F n).bracket (e ⟨3, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨4, by omega⟩) (e ⟨1, by omega⟩)) +
      (nilTestHomLie F n).bracket (e ⟨4, by omega⟩)
        ((nilTestHomLie F n).bracket (e ⟨1, by omega⟩) (e ⟨3, by omega⟩)) ≠ 0 := by
  intro e h
  rw [nilTestHomLie_jacobi_witness F hn] at h
  have h0 := congrFun h ⟨0, by omega⟩
  simp at h0

/-- Submodule `Span{e_0, ..., e_{m-1}} ⊆ F^n` consisting of vectors supported on indices `< m`. -/
def prefixSubmodule (n m : ℕ) : Submodule F (Fin n → F) where
  carrier := {x : Fin n → F | ∀ k : Fin n, m ≤ k.val → x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  smul_mem' r _ hx k hk := by simp [hx k hk]

/-- Membership in `prefixSubmodule`. -/
@[simp]
theorem mem_prefixSubmodule {n m : ℕ} {x : Fin n → F} :
    x ∈ prefixSubmodule F n m ↔ ∀ k : Fin n, m ≤ k.val → x k = 0 := Iff.rfl

/-- `prefixSubmodule F n m = ⊤` when `n ≤ m`. -/
theorem prefixSubmodule_eq_top {n m : ℕ} (h : n ≤ m) : prefixSubmodule F n m = ⊤ := by
  ext x
  simp only [mem_prefixSubmodule, Submodule.mem_top, iff_true]
  intro k hk
  omega

/-- `prefixSubmodule F n 0 = ⊥`. -/
@[simp]
theorem prefixSubmodule_zero (n : ℕ) : prefixSubmodule F n 0 = ⊥ := by
  ext x
  simp only [mem_prefixSubmodule, Nat.zero_le, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ funext h, fun h k ↦ by simp [h]⟩

/-- `prefixSubmodule F n m ≠ ⊥` whenever `0 < m` and `0 < n`. -/
theorem prefixSubmodule_ne_bot {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    prefixSubmodule F n m ≠ ⊥ := by
  intro hbot
  have hmem : (Pi.single ⟨0, hn⟩ (1 : F)) ∈ prefixSubmodule F n m := by
    intro k hk
    have hkne : k ≠ ⟨0, hn⟩ := by
      intro heq
      rw [heq] at hk
      exact absurd hk (by simp; omega)
    simp [hkne]
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem ⟨0, hn⟩
  simp at h0

/-- Exact bracket formula `[prefixSubmodule F n m, prefixSubmodule F n m] =
prefixSubmodule F n (m - 2)` for `m ≤ n`. -/
theorem bracketSubmodule_prefix_self {n m : ℕ} (hm : m ≤ n) :
    HomLieAlgebra.bracketSubmodule (nilTestHomLie F n)
        (prefixSubmodule F n m) (prefixSubmodule F n m) =
      prefixSubmodule F n (m - 2) := by
  refine le_antisymm ?_ ?_
  · rw [HomLieAlgebra.bracketSubmodule_le_iff]
    intro x hx y hy k hk
    change nilTestBracket F n x y k = 0
    simp only [nilTestBracket, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases ha : m ≤ a.val
    · simp [hx a ha]
    · by_cases hb : m ≤ b.val
      · simp [hy b hb]
      · have ham : a.val < m := Nat.lt_of_not_le ha
        have hbm : b.val < m := Nat.lt_of_not_le hb
        have hzero : nilTestBasisBracket F n a b k = 0 := by
          dsimp only [nilTestBasisBracket]
          split_ifs with h1 h2
          · have hne : (⟨a.val - 1, by omega⟩ : Fin n) ≠ k := by
              intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
            simp [hne]
          · have hne : (⟨b.val - 1, by omega⟩ : Fin n) ≠ k := by
              intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
            simp [hne]
          · rfl
        simp [hzero]
  · intro w hw
    have hsum : w = ∑ c : Fin n, w c • Pi.single c (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    by_cases hc : m - 2 ≤ c.val
    · rw [hw c hc, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ (w c) ?_
      have hclt : c.val + 2 < m := by omega
      have h1 : (Pi.single ⟨c.val + 1, by omega⟩ (1 : F)) ∈ prefixSubmodule F n m := by
        intro k hk
        have hne : k ≠ ⟨c.val + 1, by omega⟩ := by
          intro heq; rw [heq] at hk; exact absurd hk (by simp; omega)
        simp [hne]
      have h2 : (Pi.single ⟨c.val + 2, by omega⟩ (1 : F)) ∈ prefixSubmodule F n m := by
        intro k hk
        have hne : k ≠ ⟨c.val + 2, by omega⟩ := by
          intro heq; rw [heq] at hk; exact absurd hk (by simp; omega)
        simp [hne]
      have hbr := HomLieAlgebra.bracket_mem_bracketSubmodule (nilTestHomLie F n) h1 h2
      have heq : (nilTestHomLie F n).bracket
          (Pi.single ⟨c.val + 1, by omega⟩ (1 : F))
          (Pi.single ⟨c.val + 2, by omega⟩ (1 : F)) = Pi.single c (1 : F) := by
        change nilTestBracket F n _ _ = _
        rw [nilTestBracket_single]
        dsimp only [nilTestBasisBracket]
        split_ifs with h1' h2'
        · simp
        · exfalso; omega
        · exfalso; omega
      rwa [heq] at hbr

/-- Exact derived series of `nilTestHomLie F n`: `L^(i) = Span{e_0, ..., e_{n - 2i - 1}}`. -/
theorem nilTestHomLie_derivedSeries (n i : ℕ) :
    (HomLieAlgebra.derivedSeries (nilTestHomLie F n) i).toSubmodule =
      prefixSubmodule F n (n - 2 * i) := by
  induction i with
  | zero =>
    rw [HomLieAlgebra.derivedSeries_zero, HomLieSubalgebra.top_toSubmodule, Nat.mul_zero,
      Nat.sub_zero, prefixSubmodule_eq_top F (le_refl n)]
  | succ k ih =>
    rw [HomLieAlgebra.derivedSeries_succ_toSubmodule, ih,
      bracketSubmodule_prefix_self F (Nat.sub_le n (2 * k))]
    have hsub : n - 2 * k - 2 = n - 2 * (k + 1) := by omega
    rw [hsub]

/-- For even `n = 2k` (`n ≥ 5`), `nilTestHomLie F n` is solvable of class `n / 2`. -/
theorem nilTestHomLie_isSolvableOfClass_even {n : ℕ} (hn : 5 ≤ n) (heven : Even n) :
    HomLieAlgebra.IsSolvableOfClass (nilTestHomLie F n) (n / 2) := by
  obtain ⟨k, rfl⟩ := heven
  have hk2 : 2 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, HomLieAlgebra.isSolvableOfClass_iff]
  refine ⟨?_, fun _ hbot ↦ ?_⟩
  · rw [← HomLieSubalgebra.toSubmodule_inj, nilTestHomLie_derivedSeries,
      HomLieSubalgebra.bot_toSubmodule, show k + k - 2 * k = 0 by omega, prefixSubmodule_zero]
  · rw [← HomLieSubalgebra.toSubmodule_inj, nilTestHomLie_derivedSeries,
      HomLieSubalgebra.bot_toSubmodule] at hbot
    exact prefixSubmodule_ne_bot F (by omega) (by omega) hbot

/-- For odd `n = 2k + 1` (`n ≥ 5`), `nilTestHomLie F n` is solvable of class `(n + 1) / 2`. -/
theorem nilTestHomLie_isSolvableOfClass_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    HomLieAlgebra.IsSolvableOfClass (nilTestHomLie F n) ((n + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hodd
  have hk2 : 2 ≤ k := by omega
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv, HomLieAlgebra.isSolvableOfClass_iff]
  refine ⟨?_, fun _ hbot ↦ ?_⟩
  · rw [← HomLieSubalgebra.toSubmodule_inj, nilTestHomLie_derivedSeries,
      HomLieSubalgebra.bot_toSubmodule, show 2 * k + 1 - 2 * (k + 1) = 0 by omega,
      prefixSubmodule_zero]
  · rw [← HomLieSubalgebra.toSubmodule_inj, nilTestHomLie_derivedSeries,
      HomLieSubalgebra.bot_toSubmodule] at hbot
    exact prefixSubmodule_ne_bot F (by omega) (by omega) hbot

end NilTestAlgebra

section Section3Theorems

variable {F : Type*} [Field F]

/-- **Lemma `\label{abelin}`**: A Hom-Lie subalgebra `S` is a Hom-Lie ideal with abelian quotient
`L ⧸ S` if and only if `[L, L] ⊆ S`. -/
theorem abelianQuotient_iff {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) (S : HomLieSubalgebra H) :
    (∃ hI : ∀ x ∈ S, ∀ y : L, H.bracket x y ∈ S,
      (HomLieIdeal.Quotient.homLieAlgebra
        ⟨S.toSubmodule, S.twist_mem', fun {x _} hx ↦ hI x hx _⟩).IsAbelian) ↔
      HomLieAlgebra.bracketSubmodule H ⊤ ⊤ ≤ S.toSubmodule :=
  HomLieAlgebra.isIdeal_and_abelian_quotient_iff H S

/-- **Corollary `\label{solvthm2}`**: A descending series `L = L₀ ⊇ ⋯ ⊇ Lₙ = {0}` is solvable
if and only if `[L_i, L_i] ⊆ L_{i+1}` for all `i < n`. -/
theorem solvableSeries_iff {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} {n : ℕ} (D : HomLieAlgebra.DescendingSeries H n) :
    D.IsSolvable ↔
      ∀ i : Fin n,
        HomLieAlgebra.bracketSubmodule H
            (D.step i.castSucc).toSubmodule (D.step i.castSucc).toSubmodule ≤
          (D.step i.succ).toSubmodule :=
  D.isSolvable_iff_bracket_le

/-- **Theorem `\label{solvthm}`**: `H` is solvable of class `≤ k` if and only if the truncated
derived series is a solvable series of length `k`. -/
theorem solvableOfClassLe_iff_derivedSeries_solvable {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] (k : ℕ) :
    HomLieAlgebra.IsSolvableOfClassLe H k ↔
      ∃ hk : HomLieAlgebra.derivedSeries H k = ⊥,
        (HomLieAlgebra.derivedSeriesTrunc H hk).IsSolvable :=
  ⟨fun hk ↦ ⟨hk, HomLieAlgebra.isSolvable_derivedSeriesTrunc H hk⟩, fun ⟨hk, _⟩ ↦ hk⟩

/-- **Unlabelled Theorem (`L^(i) ⊆ L_i`)**: For any solvable series `L = L₀ ⊇ ⋯ ⊇ Lₙ = {0}`,
`L^(i) ⊆ L_i` for every `i ≤ n`. -/
theorem derivedSeries_le_solvableSeries {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] {n : ℕ}
    (D : HomLieAlgebra.DescendingSeries H n) (hD : D.IsSolvable) (i : Fin (n + 1)) :
    HomLieAlgebra.derivedSeries H i.val ≤ D.step i :=
  HomLieAlgebra.derivedSeries_le_of_isSolvable D hD i

/-- **Theorem `\label{ser}`**: `H` is solvable of class `≤ k` if and only if `H` admits a
solvable series of length `k`. -/
theorem solvableOfClassLe_iff_exists_solvableSeries {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] (k : ℕ) :
    HomLieAlgebra.IsSolvableOfClassLe H k ↔
      ∃ D : HomLieAlgebra.DescendingSeries H k, D.IsSolvable :=
  HomLieAlgebra.isSolvableOfClassLe_iff_exists_solvableSeries H k

/-- **Unlabelled Corollary**: A nontrivial multiplicative Hom-Lie algebra is solvable of class `1`
if and only if it is abelian. -/
theorem solvableOfClass_one_iff_abelian {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] [Nontrivial L] :
    HomLieAlgebra.IsSolvableOfClass H 1 ↔ H.IsAbelian :=
  HomLieAlgebra.isSolvableOfClass_one_iff_isAbelian H

/-- **Theorem `\label{morphsolv}`**: For any morphism `φ : H₁ → H₂` of multiplicative Hom-Lie
algebras, (i) `(φ(L₁))^(i) = φ(L₁^(i))`, (ii) if `H₁` is solvable of class `k` then `φ(L₁)` is
solvable of class `≤ k`, and (iii) if `φ` is an equivalence, `H₁` is solvable of class `k` iff
`H₂` is solvable of class `k`. -/
theorem morphism_derivedSeries {L₁ L₂ : Type*} [AddCommGroup L₁] [Module F L₁]
    [AddCommGroup L₂] [Module F L₂] {H₁ : HomLieAlgebra F L₁} {H₂ : HomLieAlgebra F L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] :
    (∀ (φ : HomLieHom H₁ H₂) (i : ℕ),
      (HomLieAlgebra.derivedSeries H₁ i).map φ =
        (HomLieAlgebra.derivedSeries (HomLieHom.range φ).toHomLieAlgebra i).map
          (HomLieHom.range φ).incl) ∧
    (∀ (φ : HomLieHom H₁ H₂) (k : ℕ),
      HomLieAlgebra.IsSolvableOfClass H₁ k →
        HomLieAlgebra.IsSolvableOfClassLe (HomLieHom.range φ).toHomLieAlgebra k) ∧
    (HomLieEquiv H₁ H₂ → ∀ k : ℕ,
      HomLieAlgebra.IsSolvableOfClass H₁ k ↔ HomLieAlgebra.IsSolvableOfClass H₂ k) :=
  ⟨fun φ i ↦ HomLieAlgebra.derivedSeries_map φ i,
    fun φ _ hk ↦ hk.isSolvableOfClassLe.range φ,
    fun eqv k ↦ HomLieEquiv.isSolvableOfClass_iff eqv k⟩

/-- **Lemma `\label{solv}`**: For any Hom-Lie subalgebra `S` of `H`, `S^(i) ⊆ H^(i)`. -/
theorem subalgebra_derivedSeries_le {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] (S : HomLieSubalgebra H) (i : ℕ) :
    (HomLieAlgebra.derivedSeries S.toHomLieAlgebra i).map S.incl ≤
      HomLieAlgebra.derivedSeries H i :=
  HomLieAlgebra.derivedSeries_subalgebra_le S i

/-- **Theorem `\label{subsolv}`**: Every Hom-Lie subalgebra and every quotient of a solvable
Hom-Lie algebra of class `k` is solvable of class `≤ k`. -/
theorem subalgebra_quotient_solvable {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] {k : ℕ}
    (hk : HomLieAlgebra.IsSolvableOfClass H k) :
    (∀ S : HomLieSubalgebra H, HomLieAlgebra.IsSolvableOfClassLe S.toHomLieAlgebra k) ∧
      (∀ I : HomLieIdeal H,
        HomLieAlgebra.IsSolvableOfClassLe (HomLieIdeal.Quotient.homLieAlgebra I) k) :=
  ⟨fun S ↦ hk.isSolvableOfClassLe.subalgebra S, fun I ↦ hk.isSolvableOfClassLe.quotient I⟩

/-- **Theorem `\label{sol}`**: If `I` is a Hom-Lie ideal solvable of class `k` and `L ⧸ I` is
solvable of class `m`, then `L` is solvable of class `≤ k + m`. -/
theorem extension_solvable {L : Type*} [AddCommGroup L] [Module F L]
    {H : HomLieAlgebra F L} [H.IsMultiplicative] (I : HomLieIdeal H) {k m : ℕ}
    (hk : HomLieAlgebra.IsSolvableOfClass I.toHomLieAlgebra k)
    (hm : HomLieAlgebra.IsSolvableOfClass (HomLieIdeal.Quotient.homLieAlgebra I) m) :
    HomLieAlgebra.IsSolvableOfClassLe H (k + m) :=
  HomLieAlgebra.isSolvableOfClassLe_add_of_ideal I hk.isSolvableOfClassLe hm.isSolvableOfClassLe

/-- A multiplicative Hom-Lie algebra is *metabelian* if it is solvable of class at most `2`. -/
def IsMetabelian {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] : Prop :=
  HomLieAlgebra.IsSolvableOfClassLe H 2

/-- Unfolding lemma for `IsMetabelian`. -/
@[simp, grind =]
theorem isMetabelian_iff {L : Type*} [AddCommGroup L] [Module F L]
    (H : HomLieAlgebra F L) [H.IsMultiplicative] :
    IsMetabelian (F := F) H ↔ HomLieAlgebra.IsSolvableOfClassLe H 2 := Iff.rfl

/-- Product ideal quotient isomorphism `(L₁ × L₂) ⧸ (H₁ × H₂) ≃ (L₁ ⧸ H₁) × (L₂ ⧸ H₂)`. -/
noncomputable def prodQuotientEquiv {L₁ L₂ : Type*} [AddCommGroup L₁] [Module F L₁]
    [AddCommGroup L₂] [Module F L₂] {H₁ : HomLieAlgebra F L₁} {H₂ : HomLieAlgebra F L₂}
    (I₁ : HomLieIdeal H₁) (I₂ : HomLieIdeal H₂) :
    HomLieEquiv (HomLieIdeal.Quotient.homLieAlgebra (I₁.prod I₂))
      ((HomLieIdeal.Quotient.homLieAlgebra I₁).prod
        (HomLieIdeal.Quotient.homLieAlgebra I₂)) :=
  HomLieIdeal.prodQuotientEquiv I₁ I₂

/-- **Unlabelled Theorem (product solvability)**: If `H₁` and `H₂` are solvable of classes `k`
and `m`, then `H₁.prod H₂` is solvable of class `≤ k + m`. -/
theorem prod_solvable {L₁ L₂ : Type*} [AddCommGroup L₁] [Module F L₁]
    [AddCommGroup L₂] [Module F L₂] {H₁ : HomLieAlgebra F L₁} {H₂ : HomLieAlgebra F L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : HomLieAlgebra.IsSolvableOfClass H₁ k) (hm : HomLieAlgebra.IsSolvableOfClass H₂ m) :
    HomLieAlgebra.IsSolvableOfClassLe (H₁.prod H₂) (k + m) :=
  HomLieAlgebra.isSolvableOfClassLe_prod hk.isSolvableOfClassLe hm.isSolvableOfClassLe

end Section3Theorems

section ExampleIsom

open scoped Matrix

/-- Diagonal subspace `{(x, x) | x ∈ ℂ} ⊆ ℂ × ℂ`. -/
def complexTwoDiagSubmodule : Submodule ℂ (ℂ × ℂ) where
  carrier := {p : ℂ × ℂ | p.1 = p.2}
  zero_mem' := rfl
  add_mem' hx hy := by simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *; rw [hx, hy]
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd] at *
    rw [hx]

/-- Exact formula `(complexTwoHomLie).derivedSeries 1 = {(x, x) | x ∈ ℂ}`. -/
theorem complexTwoHomLie_derivedSeries_one :
    (HomLieAlgebra.derivedSeries complexTwoHomLie 1).toSubmodule = complexTwoDiagSubmodule := by
  rw [HomLieAlgebra.derivedSeries_succ_toSubmodule, HomLieAlgebra.derivedSeries_zero,
    HomLieSubalgebra.top_toSubmodule]
  refine le_antisymm ?_ ?_
  · rw [HomLieAlgebra.bracketSubmodule_le_iff]
    intro x _ y _
    change (complexTwoHomLie.bracket x y).1 = (complexTwoHomLie.bracket x y).2
    simp
  · rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    have hbr : complexTwoHomLie.bracket ((-Complex.I, (0 : ℂ))) ((0 : ℂ), x) = (x, x) := by
      ext <;> simp [← mul_assoc]
    rw [← hbr]
    exact HomLieAlgebra.bracket_mem_bracketSubmodule complexTwoHomLie trivial trivial

/-- `complexTwoHomLie` is solvable of class `2`. -/
theorem complexTwoHomLie_isSolvableOfClass_two :
    HomLieAlgebra.IsSolvableOfClass complexTwoHomLie 2 := by
  rw [HomLieAlgebra.isSolvableOfClass_iff]
  refine ⟨?_, fun _ hbot ↦ ?_⟩
  · rw [← HomLieSubalgebra.toSubmodule_inj, HomLieAlgebra.derivedSeries_succ_toSubmodule,
      complexTwoHomLie_derivedSeries_one, HomLieSubalgebra.bot_toSubmodule, eq_bot_iff,
      HomLieAlgebra.bracketSubmodule_le_iff]
    intro x (hx : x.1 = x.2) y (hy : y.1 = y.2)
    rw [Submodule.mem_bot]
    ext <;> simp [hx, hy]
  · rw [← HomLieSubalgebra.toSubmodule_inj, complexTwoHomLie_derivedSeries_one,
      HomLieSubalgebra.bot_toSubmodule] at hbot
    have hmem : ((1 : ℂ), (1 : ℂ)) ∈ complexTwoDiagSubmodule := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := (Prod.ext_iff.mp hmem).1
    norm_num at h1

/-- `complexTwoHomLie` is metabelian (solvable of class at most `2`). -/
theorem complexTwoHomLie_isMetabelian : IsMetabelian (F := ℂ) complexTwoHomLie :=
  complexTwoHomLie_isSolvableOfClass_two.isSolvableOfClassLe

/-- `complexTwoHomLie` is not abelian (a non-degenerate metabelian witness). -/
theorem complexTwoHomLie_not_abelian : ¬ complexTwoHomLie.IsAbelian := by
  intro h
  have h1 := congrArg Prod.fst (h.bracket_apply (1, 0) (0, 1))
  simp at h1

/-- Explicit Hom-Lie algebra isomorphism `matrixTwoHomLie ≃ complexTwoHomLie` sending
`[[i(x+y)/2, x], [y, -i(x+y)/2]] ↦ (x, y)` (Example `\label{isom}`). -/
noncomputable def matrixTwoEquivComplexTwo : HomLieEquiv matrixTwoHomLie complexTwoHomLie where
  toLinearEquiv :=
    { toFun := fun A ↦ (A.1 0 1, A.1 1 0)
      invFun := fun p ↦ ⟨matrixTwoParam p, LinearMap.mem_range_self _ p⟩
      left_inv := fun A ↦ by
        obtain ⟨x, y, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
        apply Subtype.ext
        dsimp only
        rw [hx]
        simp
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_twist' A := by
    apply Prod.ext
    · change (-A.1ᵀ) 0 1 = -(A.1 1 0)
      simp
    · change (-A.1ᵀ) 1 0 = -(A.1 0 1)
      simp
  map_bracket' A B := by
    obtain ⟨x₁, y₁, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
    obtain ⟨x₂, y₂, hy⟩ := mem_matrixTwoSubmodule_iff.mp B.2
    change ((matrixTwoHomLie.bracket A B : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
        (matrixTwoHomLie.bracket A B : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      (Complex.I * (A.1 0 1 * B.1 1 0 - A.1 1 0 * B.1 0 1),
       Complex.I * (A.1 0 1 * B.1 1 0 - A.1 1 0 * B.1 0 1))
    rw [matrixTwoHomLie_bracket, hx, hy, transpose_bracket_matrixTwoParam]
    simp

/-- `matrixTwoHomLie` is solvable of class `2` (Example `\label{isom}`). -/
theorem matrixTwoHomLie_isSolvableOfClass_two :
    HomLieAlgebra.IsSolvableOfClass matrixTwoHomLie 2 :=
  (HomLieEquiv.isSolvableOfClass_iff matrixTwoEquivComplexTwo 2).mpr
    complexTwoHomLie_isSolvableOfClass_two

end ExampleIsom

end Papers.arxiv_2303_14826
