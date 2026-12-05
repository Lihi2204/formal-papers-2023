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

public import Papers.arxiv_2301_06868.MainTheorems
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Canonical Subshifts, SFTs, Orbit Closures, and Two-Dimensional Line Polynomials

Canonical `SymbolicDynamics.FullShift.Subshift` versions of the main results over finite
integer alphabets $A \subseteq \mathbb{Z}$, clopen cylinders, allowed-pattern SFTs, orbit
closures, non-triviality of annihilators from periodizers, and the 2D line-polynomial theorem.

## Main declarations

- Canonical `Subshift` API (`alphabetConfigToInt`, `subshiftToIntSet`,
  `isClosed_subshiftToIntSet`, `mapsTo_translate_subshiftToIntSet`,
  `hasFiniteAlphabet_subshiftToIntSet`, `subshift_finite_iff_subshiftToIntSet_finite`) and
  canonical `Subshift` main-theorem wrappers (`subshift_annihilator_decomposition_canonical`,
  `subshift_isDeterministicInDir_of_periodizer_corner`,
  `subshift_finite_of_isDeterministicInEveryDir`,
  `subshift_isExpansiveSubspace_of_prod_diffBinomialC`,
  `subshift_exists_prod_diffBinomialC_of_periodizer`,
  `subshift_isExpansiveSubspace_of_periodizer_supp_inter_eq_zero`,
  `subshift_finite_and_stronglyPeriodic_of_unique_inner_periodizer`,
  `subshift_exists_finite_subspaces_containing_nonExpansive`,
  `subshift_finite_nonExpansive_hyperplanes_of_codim_two_periodizer`).
- Cylinders, allowed-pattern SFTs, orbit closures, languages, and periodizer-to-annihilator:
  `isClopen_cylinder_alphabet`, `allowedShapeSubshift`, `isOfFiniteType_allowedShapeSubshift`,
  `hasLowComplexitySubshiftOn_allowedShapeSubshift`, `orbitClosure`, `orbitClosureSubshift`,
  `isClosed_orbitClosure`, `mapsTo_translate_orbitClosure`, `mem_orbitClosure_self`,
  `hasFiniteAlphabet_orbitClosure`, `orbitClosureSubshift_le_iff`, `orbitClosureSubshift_eq_sInf`,
  `mem_orbitClosure_iff_forall_shapePatterns_subset`, `configLanguage`, `subshiftLanguage`,
  `subshiftToIntSet_orbitClosureSubshift`, `mem_orbitClosureSubshift_iff_configLanguage_subset`,
  `HasLowComplexityOn.orbitClosure`, `subshiftAnnihilatorIdeal_orbitClosure`,
  `periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure`,
  `exists_nonzero_annihilator_of_nonzero_periodizer`.
- Hyperplane normals and `finrank`-hypothesis expansivity:
  `exists_unitNormal_of_finrank_add_one_eq`,
  `isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator_of_finrank`,
  `subshift_isExpansiveSubspace_of_prod_diffBinomialC_of_finrank`,
  `isExpansiveSubspace_of_periodizer_supp_inter_eq_zero_of_finrank`,
  `subshift_isExpansiveSubspace_of_periodizer_of_finrank`.
- Two-dimensional line polynomials and 1D/2D coprimality: `IsLinePolynomial`,
  `isStronglyPeriodic_of_periodizer_no_linePolynomial_factor`,
  `one_notMem_span_coord_diffBinomialC`, `isUnit_of_dvd_coord_diffBinomialC`,
  `one_mem_ideal_iff_isUnit_of_dvd_laurentC`.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`).
- Section 2 (`\label{sec:preliminaries}`, lines 170–220, 282–285): pattern languages, cylinders,
  SFTs, low-complexity SFTs, orbit closures, and non-zero annihilators from periodizers.
- Canonical `Subshift` and `finrank` forms: Theorem 1', Lemma 2, Theorem 2, Lemma 3
  (`\label{lem:lemx}`, lines 559–579), Theorem 3 (`\label{thm:main}`, lines 583–595),
  Corollary 1, and Corollary 2.
- Section 4 (`\label{sec:expansivity}`, lines 890–918): 2D line polynomials, strong periodicity
  without line-polynomial factors, non-generation of $1$ by $x - 1$ and $y - 1$, and 1D Laurent
  polynomial common-divisor characterization of unit ideals.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06868

open Finset Function Ideal Set SymbolicDynamics.FullShift Topology
open scoped BigOperators InnerProductSpace

/-! ### Canonical `SymbolicDynamics.FullShift.Subshift` API over integer alphabets -/

/-- Canonical embedding of $A^{\mathbb{Z}^d}$ into $\mathbb{Z}^{\mathbb{Z}^d}$. -/
def alphabetConfigToInt {d : ℕ} {A : Set ℤ} (c : Grid d → A) : IntConfig d := fun u ↦ (c u).1
/-- Explicit formula for `alphabetConfigToInt`. -/
lemma alphabetConfigToInt_def {d : ℕ} {A : Set ℤ} (c : Grid d → A) :
    alphabetConfigToInt c = fun u ↦ (c u).1 := by rfl
/-- Coordinatewise evaluation of `alphabetConfigToInt`. -/
@[simp, grind =] lemma alphabetConfigToInt_apply {d : ℕ} {A : Set ℤ}
    (c : Grid d → A) (u : Grid d) : alphabetConfigToInt c u = (c u).1 := by rfl
/-- The embedding `alphabetConfigToInt` is injective. -/
lemma alphabetConfigToInt_injective {d : ℕ} {A : Set ℤ} :
    Injective (alphabetConfigToInt (d := d) (A := A)) :=
  fun _ _ h ↦ funext fun u ↦ Subtype.ext (congrFun h u)
/-- The embedding `alphabetConfigToInt` is continuous for the product topologies. -/
lemma continuous_alphabetConfigToInt {d : ℕ} {A : Set ℤ} :
    Continuous (alphabetConfigToInt (d := d) (A := A)) :=
  continuous_pi fun u ↦ continuous_subtype_val.comp (continuous_apply u)
/-- Translation commutes with `alphabetConfigToInt` and `SymbolicDynamics.FullShift.shift`. -/
lemma translate_alphabetConfigToInt {d : ℕ} {A : Set ℤ} (t : Grid d) (c : Grid d → A) :
    translate t (alphabetConfigToInt c) = alphabetConfigToInt (shift t c) := by
  ext u; simp [shift_apply, add_comm]
private lemma isStronglyPeriodic_alphabetConfigToInt_iff {d : ℕ} {A : Set ℤ} {c : Grid d → A} :
    IsStronglyPeriodic (alphabetConfigToInt c) ↔ IsStronglyPeriodic c := by
  simp only [isStronglyPeriodic_iff, isPeriodicWith_iff,
    alphabetConfigToInt_apply, Subtype.ext_iff]
/-- Underlying set of integer configurations of a subshift $X \subseteq A^{\mathbb{Z}^d}$. -/
def subshiftToIntSet {d : ℕ} {A : Set ℤ} (X : Subshift A (Grid d)) : Set (IntConfig d) :=
  alphabetConfigToInt '' (X : Set (Grid d → A))
/-- Explicit formula for `subshiftToIntSet`. -/
lemma subshiftToIntSet_def {d : ℕ} {A : Set ℤ} (X : Subshift A (Grid d)) :
    subshiftToIntSet X = alphabetConfigToInt '' (X : Set (Grid d → A)) := by rfl
/-- Membership characterization for `subshiftToIntSet`. -/
@[simp, grind =] lemma mem_subshiftToIntSet_iff {d : ℕ} {A : Set ℤ}
    {X : Subshift A (Grid d)} {c : IntConfig d} :
    c ∈ subshiftToIntSet X ↔ ∃ x ∈ X, alphabetConfigToInt x = c := by
  rw [subshiftToIntSet_def]; exact Set.mem_image _ _ _
/-- Over a finite alphabet $A \subseteq \mathbb{Z}$, `subshiftToIntSet X` is closed. -/
theorem isClosed_subshiftToIntSet {d : ℕ} {A : Set ℤ} [Finite A] (X : Subshift A (Grid d)) :
    IsClosed (subshiftToIntSet X) := by
  have : CompactSpace A := Finite.compactSpace; rw [subshiftToIntSet_def]
  exact (X.isClosed.isCompact.image continuous_alphabetConfigToInt).isClosed
/-- For any subshift $X \subseteq A^{\mathbb{Z}^d}$, `subshiftToIntSet X` is shift-invariant. -/
theorem mapsTo_translate_subshiftToIntSet {d : ℕ} {A : Set ℤ} (X : Subshift A (Grid d))
    (t : Grid d) : MapsTo (translate t) (subshiftToIntSet X) (subshiftToIntSet X) := by
  rintro _ ⟨c, hc, rfl⟩; rw [translate_alphabetConfigToInt]; exact ⟨shift t c, X.mapsTo t hc, rfl⟩
/-- Over a finite alphabet $A$, `subshiftToIntSet X` uses a finite alphabet. -/
theorem hasFiniteAlphabet_subshiftToIntSet {d : ℕ} {A : Set ℤ} [Finite A]
    (X : Subshift A (Grid d)) : HasFiniteAlphabet (subshiftToIntSet X) := by
  refine A.toFinite.subset fun z hz ↦ ?_; rcases Set.mem_iUnion₂.mp hz with ⟨_, hm, u, rfl⟩
  rcases mem_subshiftToIntSet_iff.mp hm with ⟨c, _, rfl⟩; exact (c u).2
/-- A subshift $X$ is finite if and only if `subshiftToIntSet X` is finite. -/
theorem subshift_finite_iff_subshiftToIntSet_finite {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d)) : (X : Set (Grid d → A)).Finite ↔ (subshiftToIntSet X).Finite := by
  rw [subshiftToIntSet_def]; exact (Set.finite_image_iff alphabetConfigToInt_injective.injOn).symm
private lemma isDeterministicInDir_subshiftToIntSet_iff {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d)) (u : EuclideanSpace ℝ (Fin d)) :
    IsDeterministicInDir (subshiftToIntSet X) u ↔ IsDeterministicInDir (X : Set (Grid d → A)) u :=
  ⟨fun h _ _ hc hc' ha ↦ alphabetConfigToInt_injective (h (mem_subshiftToIntSet_iff.mpr
    ⟨_, hc, rfl⟩) (mem_subshiftToIntSet_iff.mpr ⟨_, hc', rfl⟩) fun _ hx ↦
    congrArg Subtype.val (ha _ hx)), fun h _ _ hc hc' ha ↦ by
    rcases mem_subshiftToIntSet_iff.mp hc with ⟨_, hcX, rfl⟩
    rcases mem_subshiftToIntSet_iff.mp hc' with ⟨_, hc'X, rfl⟩
    exact congrArg alphabetConfigToInt (h hcX hc'X fun _ hx ↦ Subtype.ext (ha _ hx))⟩
private lemma isExpansiveSubspace_subshiftToIntSet_iff {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d)) (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsExpansiveSubspace (subshiftToIntSet X) S ↔ IsExpansiveSubspace (X : Set (Grid d → A)) S := by
  simp only [isExpansiveSubspace_iff, isDeterministicInDir_subshiftToIntSet_iff]
private lemma subshift_finite_and_periodic_of_intSet {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d))
    (h : (subshiftToIntSet X).Finite ∧ ∀ c ∈ subshiftToIntSet X, IsStronglyPeriodic c) :
    (X : Set (Grid d → A)).Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c :=
  ⟨(subshift_finite_iff_subshiftToIntSet_finite X).mpr h.1, fun c hc ↦
    isStronglyPeriodic_alphabetConfigToInt_iff.mp
      (h.2 _ (mem_subshiftToIntSet_iff.mpr ⟨c, hc, rfl⟩))⟩

/-! ### Canonical `Subshift` versions of the main theorems -/

/-- Annihilator decomposition for a canonical subshift $X \subseteq A^{\mathbb{Z}^d}$. -/
theorem subshift_annihilator_decomposition_canonical {d : ℕ} {A : Set ℤ} [Finite A]
    (X : Subshift A (Grid d)) {f : LaurentPolyC d}
    (hf : f ∈ subshiftAnnihilatorIdeal (subshiftToIntSet X)) {u : Grid d}
    (hu : u ∈ polySupport f) :
    ∃ (m : ℕ) (t : Fin m → Grid d) (u_supp : Fin m → Grid d),
      Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)]) ∧
      (∀ i : Fin m, u_supp i ∈ polySupport f ∧ u_supp i ≠ u ∧
        AreParallel (t i) (u_supp i - u)) ∧
      (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal (subshiftToIntSet X) :=
  subshift_annihilator_decomposition (hasFiniteAlphabet_subshiftToIntSet X) hf hu
/-- Corner-periodizer criterion for directional determinism of a canonical subshift $X$. -/
theorem subshift_isDeterministicInDir_of_periodizer_corner {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d)) {f : LaurentPolyC d}
    (hf : f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X)) (h0 : (0 : Grid d) ∈ polySupport f)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hsupp : ∀ v ∈ polySupport f, v ≠ 0 → -v ∈ discreteHalfSpace u) :
    IsDeterministicInDir (X : Set (Grid d → A)) u :=
  (isDeterministicInDir_subshiftToIntSet_iff X u).mp
    (isDeterministicInDir_of_periodizer_corner hf h0 hu hsupp)
/-- A subshift $X \subseteq A^{\mathbb{Z}^d}$ deterministic in all non-zero directions is finite
and strongly periodic. -/
theorem subshift_finite_of_isDeterministicInEveryDir {d : ℕ} {A : Set ℤ} [Finite A]
    (X : Subshift A (Grid d)) (hdet : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      IsDeterministicInDir (X : Set (Grid d → A)) u) :
    (X : Set (Grid d → A)).Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c :=
  subshift_finite_and_periodic_of_intSet X <| finite_of_isDeterministicInEveryDir
    (isClosed_subshiftToIntSet X) (mapsTo_translate_subshiftToIntSet X)
    (hasFiniteAlphabet_subshiftToIntSet X) fun u hu ↦
      (isDeterministicInDir_subshiftToIntSet_iff X u).mpr (hdet u hu)
/-- Expansive hyperplane criterion from a difference-binomial product in $\mathrm{Ann}(X)$. -/
theorem subshift_isExpansiveSubspace_of_prod_diffBinomialC {d : ℕ} {A : Set ℤ}
    (X : Subshift A (Grid d)) {m : ℕ} {t : Fin m → Grid d}
    (hann : (∏ i : Fin m, diffBinomialC d (t i)) ∈
      subshiftAnnihilatorIdeal (subshiftToIntSet X))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hS : S = orthogonalHyperplane u)
    (ht : ∀ i : Fin m, gridToEuclidean (t i) ∉ S) :
    IsExpansiveSubspace (X : Set (Grid d → A)) S :=
  (isExpansiveSubspace_subshiftToIntSet_iff X S).mp
    (isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator hann hu hS ht)
/-- Difference-binomial annihilator outside $S$ from a periodizer with
$\mathrm{Supp}(f) \cap S = \{\vec{0}\}$. -/
theorem subshift_exists_prod_diffBinomialC_of_periodizer {d : ℕ} {A : Set ℤ} [Finite A]
    (X : Subshift A (Grid d)) {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hS : S ≠ ⊤)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X))
    (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    ∃ (m : ℕ) (t : Fin m → Grid d),
      Pairwise (fun i j ↦ LinearIndependent ℝ ![gridToReal (t i), gridToReal (t j)]) ∧
      (∀ i : Fin m, gridToEuclidean (t i) ∉ S) ∧
      (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal (subshiftToIntSet X) :=
  exists_prod_diffBinomialC_not_mem_subspace_of_periodizer (isClosed_subshiftToIntSet X)
    (mapsTo_translate_subshiftToIntSet X) (hasFiniteAlphabet_subshiftToIntSet X) hS hf h0 hsupp
/-- Expansivity of $S = \langle \vec{u} \rangle^\perp$ from a periodizer with
$\mathrm{Supp}(f) \cap S = \{\vec{0}\}$. -/
theorem subshift_isExpansiveSubspace_of_periodizer_supp_inter_eq_zero {d : ℕ} {A : Set ℤ}
    [Finite A] (X : Subshift A (Grid d))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hS : S = orthogonalHyperplane u) {f : LaurentPolyC d}
    (hf : f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X)) (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    IsExpansiveSubspace (X : Set (Grid d → A)) S :=
  (isExpansiveSubspace_subshiftToIntSet_iff X S).mp
    (isExpansiveSubspace_of_periodizer_supp_inter_eq_zero (isClosed_subshiftToIntSet X)
      (mapsTo_translate_subshiftToIntSet X) (hasFiniteAlphabet_subshiftToIntSet X) hu hS hf h0
      hsupp)
/-- Finiteness and strong periodicity of a subshift $X$ from unique-inner-product periodizers. -/
theorem subshift_finite_and_stronglyPeriodic_of_unique_inner_periodizer {d : ℕ} {A : Set ℤ}
    [Finite A] (X : Subshift A (Grid d))
    (huniq : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ∃ f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X), ∃ v ∈ polySupport f,
        ∀ v' ∈ polySupport f, v' ≠ v →
          inner ℝ (gridToEuclidean v) u ≠ inner ℝ (gridToEuclidean v') u) :
    (X : Set (Grid d → A)).Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c :=
  subshift_finite_and_periodic_of_intSet X
    (finite_and_stronglyPeriodic_of_unique_inner_periodizer (isClosed_subshiftToIntSet X)
      (mapsTo_translate_subshiftToIntSet X) (hasFiniteAlphabet_subshiftToIntSet X) huniq)
/-- Finite covering of non-expansive hyperplanes of $X$ by $(k+1)$-dimensional subspaces. -/
theorem subshift_exists_finite_subspaces_containing_nonExpansive {d : ℕ} {A : Set ℤ} [Finite A]
    (X : Subshift A (Grid d)) {k : ℕ} (hk : k + 2 ≤ d)
    (hper : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ S = k →
      ∃ f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X), (0 : Grid d) ∈ polySupport f ∧
        ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    ∃ (n : ℕ) (S_list : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ i : Fin n, Module.finrank ℝ (S_list i) = k + 1) ∧
        ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
          ¬ IsExpansiveSubspace (X : Set (Grid d → A)) (orthogonalHyperplane u) →
          ∃ i : Fin n, S_list i ≤ orthogonalHyperplane u := by
  obtain ⟨n, S_list, hrank, hcov⟩ := exists_finite_subspaces_containing_nonExpansive
    (isClosed_subshiftToIntSet X) (mapsTo_translate_subshiftToIntSet X)
    (hasFiniteAlphabet_subshiftToIntSet X) hk hper
  exact ⟨n, S_list, hrank, fun u hu hnot ↦
    hcov u hu ((isExpansiveSubspace_subshiftToIntSet_iff X _).not.mpr hnot)⟩
/-- Finiteness of non-expansive hyperplanes of $X$ from codimension-$2$ periodizers. -/
theorem subshift_finite_nonExpansive_hyperplanes_of_codim_two_periodizer {d : ℕ} {A : Set ℤ}
    [Finite A] (X : Subshift A (Grid d)) (hd : 2 ≤ d)
    (hper : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ S = d - 2 →
      ∃ f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X), (0 : Grid d) ∈ polySupport f ∧
        ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    { H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) |
      (∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ H = orthogonalHyperplane u) ∧
        ¬ IsExpansiveSubspace (X : Set (Grid d → A)) H }.Finite :=
  (finite_nonExpansive_hyperplanes_of_codim_two_periodizer (isClosed_subshiftToIntSet X)
    (mapsTo_translate_subshiftToIntSet X) (hasFiniteAlphabet_subshiftToIntSet X) hd hper).subset
    fun H hH ↦ ⟨hH.1, (isExpansiveSubspace_subshiftToIntSet_iff X H).not.mpr hH.2⟩

/-! ### Hyperplane normal extraction and dimension-hypothesis expansivity criteria -/

/-- Every $(d-1)$-dimensional linear subspace $S \subseteq \mathbb{R}^d$ is the orthogonal
hyperplane $\langle \vec{u} \rangle^\perp$ of some non-zero vector $\vec{u} \in \mathbb{R}^d$.
-/
theorem exists_unitNormal_of_finrank_add_one_eq {d : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ S + 1 = d) :
    ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ S = orthogonalHyperplane u := by
  have horth_sum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rwa [finrank_euclideanSpace_fin] at h
  have horth_rank : Module.finrank ℝ Sᗮ = 1 := by omega
  have horth_ne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at horth_rank
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hline : (ℝ ∙ u) = Sᗮ := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u Sᗮ).mpr hu_mem)
    (by rw [finrank_span_singleton hu_ne, horth_rank])
  refine ⟨u, hu_ne, Submodule.ext fun v ↦ ?_⟩
  rw [mem_orthogonalHyperplane_iff, ← Submodule.mem_orthogonal_singleton_iff_inner_right, hline,
    Submodule.orthogonal_orthogonal]

/-- If $(\vec{x}^{\vec{t}_1} - 1)\cdots(\vec{x}^{\vec{t}_m} - 1) \in \mathrm{Ann}(X)$ and $S$
is a $(d-1)$-dimensional linear subspace of $\mathbb{R}^d$ with $\vec{t}_i \notin S$ for all
$i$, then $S$ is an expansive subspace for $X$. -/
theorem isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator_of_finrank
    {d : ℕ} {X : Set (IntConfig d)} {m : ℕ} {t : Fin m → Grid d}
    (hann : (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal X)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ S + 1 = d)
    (ht : ∀ i : Fin m, gridToEuclidean (t i) ∉ S) :
    IsExpansiveSubspace X S := by
  obtain ⟨u, hu, hS⟩ := exists_unitNormal_of_finrank_add_one_eq hdim
  exact isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator hann hu hS ht

/-- Canonical subshift version of the difference-binomial expansivity criterion for any
$(d-1)$-dimensional linear subspace $S \subseteq \mathbb{R}^d$. -/
theorem subshift_isExpansiveSubspace_of_prod_diffBinomialC_of_finrank
    {d : ℕ} {A : Set ℤ} (X : Subshift A (Grid d)) {m : ℕ} {t : Fin m → Grid d}
    (hann : (∏ i : Fin m, diffBinomialC d (t i)) ∈
      subshiftAnnihilatorIdeal (subshiftToIntSet X))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ S + 1 = d)
    (ht : ∀ i : Fin m, gridToEuclidean (t i) ∉ S) :
    IsExpansiveSubspace (X : Set (Grid d → A)) S := by
  obtain ⟨u, hu, hS⟩ := exists_unitNormal_of_finrank_add_one_eq hdim
  exact subshift_isExpansiveSubspace_of_prod_diffBinomialC X hann hu hS ht

/-- If $X$ is a closed, translation-invariant, finite-alphabet set of integer configurations, $S$
is a $(d-1)$-dimensional linear subspace of $\mathbb{R}^d$, and $f \in \mathrm{Per}(X)$
satisfies $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$, then $S$ is an expansive subspace for $X$. -/
theorem isExpansiveSubspace_of_periodizer_supp_inter_eq_zero_of_finrank
    {d : ℕ} {X : Set (IntConfig d)} (hclosed : IsClosed X)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) (hfin : HasFiniteAlphabet X)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ S + 1 = d)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal X)
    (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    IsExpansiveSubspace X S := by
  obtain ⟨u, hu, hS⟩ := exists_unitNormal_of_finrank_add_one_eq hdim
  exact isExpansiveSubspace_of_periodizer_supp_inter_eq_zero hclosed hshift hfin hu hS hf h0 hsupp

/-- Canonical subshift version of periodizer expansivity for any $(d-1)$-dimensional linear
subspace $S \subseteq \mathbb{R}^d$. -/
theorem subshift_isExpansiveSubspace_of_periodizer_of_finrank
    {d : ℕ} {A : Set ℤ} [Finite A] (X : Subshift A (Grid d))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ S + 1 = d)
    {f : LaurentPolyC d} (hf : f ∈ subshiftPeriodizerIdeal (subshiftToIntSet X))
    (h0 : (0 : Grid d) ∈ polySupport f)
    (hsupp : ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0) :
    IsExpansiveSubspace (X : Set (Grid d → A)) S := by
  obtain ⟨u, hu, hS⟩ := exists_unitNormal_of_finrank_add_one_eq hdim
  exact subshift_isExpansiveSubspace_of_periodizer_supp_inter_eq_zero X hu hS hf h0 hsupp

/-! ### Cylinders, allowed-pattern SFTs, orbit closures, and periodizer-to-annihilator -/

/-- Every finite cylinder in $A^{\mathbb{Z}^d}$ is clopen in the prodiscrete topology. -/
theorem isClopen_cylinder_alphabet {d : ℕ} {A : Set ℤ} (U : Finset (Grid d)) (x : Grid d → A) :
    IsClopen (cylinder U x) := by
  rw [cylinder_eq_set_pi]; exact ⟨isClosed_set_pi fun _ _ ↦ isClosed_discrete _,
    isOpen_set_pi U.finite_toSet fun _ _ ↦ isOpen_discrete _⟩
/-- The subshift $\{c \in A^{\mathbb{Z}^d} \mid \mathcal{L}_D(c) \subseteq P\}$ of allowed
$D$-patterns $P \subseteq A^D$. -/
def allowedShapeSubshift {d : ℕ} {A : Set ℤ} (D : Finset (Grid d))
    (P : Set (D → A)) : Subshift A (Grid d) where
  carrier := {c : Grid d → A | ∀ t : Grid d, (fun u : D ↦ c (u.1 + t)) ∈ P}
  isClosed := by rw [Set.ofPred_forall]; exact isClosed_iInter fun t ↦
    (isClosed_discrete P).preimage (continuous_pi fun u ↦ continuous_apply (u.1 + t))
  mapsTo g c hc t := by simpa [shift_apply, add_comm, add_left_comm] using hc (t + g)
/-- Underlying carrier of `allowedShapeSubshift D P`. -/
lemma allowedShapeSubshift_def {d : ℕ} {A : Set ℤ} (D : Finset (Grid d)) (P : Set (D → A)) :
    (allowedShapeSubshift D P : Set (Grid d → A)) =
      {c : Grid d → A | ∀ t : Grid d, (fun u : D ↦ c (u.1 + t)) ∈ P} := by rfl
/-- Membership characterization for `allowedShapeSubshift D P`. -/
@[simp, grind =] lemma mem_allowedShapeSubshift_iff {d : ℕ} {A : Set ℤ}
    {D : Finset (Grid d)} {P : Set (D → A)} {c : Grid d → A} :
    c ∈ allowedShapeSubshift D P ↔ ∀ t : Grid d, (fun u : D ↦ c (u.1 + t)) ∈ P := by rfl
/-- Over a finite inhabited alphabet $A \subseteq \mathbb{Z}$, `allowedShapeSubshift D P` is a
subshift of finite type. -/
theorem isOfFiniteType_allowedShapeSubshift {d : ℕ} {A : Set ℤ} [Finite A] [Inhabited A]
    (D : Finset (Grid d)) (P : Set (D → A)) :
    Subshift.IsOfFiniteType (allowedShapeSubshift D P) := by
  refine Subshift.HasWindow.isOfFiniteType (W := D)
    ⟨{p | p.support = D ∧ (fun u : D ↦ p.config u.1) ∉ P}, fun _ hp ↦ hp.1.le, ?_⟩
  ext c; rw [mem_allowedShapeSubshift_iff, Subshift.mem_ofForbidden_iff]
  refine ⟨fun hc p hp t hoc ↦ hp.2 ?_, fun hforb t ↦ by_contra fun hn ↦ ?_⟩
  · have heq : (fun u : D ↦ p.config u.1) = fun u : D ↦ c (u.1 + t) := funext fun u ↦ by
      rw [← Pattern.occursInAt_iff.mp hoc u.1 (hp.1.symm ▸ u.2), add_comm]
    exact heq ▸ hc t
  · let p := Pattern.fromConfig (shift t c) D; have hs := Pattern.fromConfig_support (shift t c) D
    have hcfg : (fun u : D ↦ p.config u.1) = fun u : D ↦ c (u.1 + t) := funext fun u ↦ by
      rw [Pattern.fromConfig_config_of_mem _ _ u.2, shift_apply, add_comm]
    exact hforb p ⟨hs, by rwa [hcfg]⟩ t (by rw [← Pattern.fromConfig_shift_eq_iff_occursInAt, hs])
/-- When $|P| \le |D|$, `allowedShapeSubshift D P` has low complexity on shape $D$. -/
theorem hasLowComplexitySubshiftOn_allowedShapeSubshift {d : ℕ} {A : Set ℤ} [Finite A]
    {D : Finset (Grid d)} {P : Set (D → A)} (hP : P.ncard ≤ D.card) :
    HasLowComplexitySubshiftOn (subshiftToIntSet (allowedShapeSubshift D P)) D := by
  let φ : (D → A) → (D → ℤ) := fun q u ↦ (q u).1; have hP_fin := Set.toFinite P
  have hsub : subshiftShapePatterns (subshiftToIntSet (allowedShapeSubshift D P)) D ⊆ φ '' P := by
    rintro q hq; rcases mem_subshiftShapePatterns_iff.mp hq with ⟨_, hm, hq_c⟩
    rcases mem_subshiftToIntSet_iff.mp hm with ⟨c, hcA, rfl⟩
    rcases mem_shapePatterns_iff.mp hq_c with ⟨t, ht⟩
    exact ⟨fun u : D ↦ c (u.1 + t), mem_allowedShapeSubshift_iff.mp hcA t, funext ht⟩
  exact ⟨(hP_fin.image φ).subset hsub,
    (Set.ncard_le_ncard hsub (hP_fin.image φ)).trans ((Set.ncard_image_le hP_fin).trans hP)⟩
/-- The orbit closure $\overline{\mathcal{O}(c)}$ of an integer configuration $c$. -/
def orbitClosure {d : ℕ} (c : IntConfig d) : Set (IntConfig d) :=
  closure (Set.range fun t : Grid d ↦ translate t c)
/-- Explicit formula for `orbitClosure`. -/
lemma orbitClosure_def {d : ℕ} (c : IntConfig d) :
    orbitClosure c = closure (Set.range fun t : Grid d ↦ translate t c) := by rfl
/-- The canonical subshift orbit closure of $c : \mathbb{Z}^d \to A$, defined as `hull {c}`. -/
abbrev orbitClosureSubshift {d : ℕ} {A : Set ℤ} (c : Grid d → A) : Subshift A (Grid d) :=
  Subshift.hull {c}
/-- The orbit closure of any configuration is closed. -/
theorem isClosed_orbitClosure {d : ℕ} (c : IntConfig d) : IsClosed (orbitClosure c) := by
  rw [orbitClosure_def]; exact isClosed_closure
/-- The orbit closure of any configuration is translation-invariant. -/
theorem mapsTo_translate_orbitClosure {d : ℕ} (c : IntConfig d) (t : Grid d) :
    MapsTo (translate t) (orbitClosure c) (orbitClosure c) := by
  rw [orbitClosure_def, show translate t = shift t from funext fun x ↦ translate_eq_shift t x]
  exact mapsTo_shift_closure fun _ ⟨s, hs⟩ ↦
    ⟨s + t, hs ▸ by dsimp; rw [← translate_eq_shift, translate_add]⟩
/-- Every configuration belongs to its own orbit closure. -/
@[simp] theorem mem_orbitClosure_self {d : ℕ} (c : IntConfig d) : c ∈ orbitClosure c := by
  rw [orbitClosure_def]; exact subset_closure ⟨0, translate_zero c⟩
/-- The orbit closure of a finitary configuration uses a finite alphabet. -/
theorem hasFiniteAlphabet_orbitClosure {d : ℕ} {c : IntConfig d} (hc : IsFinitaryConfig c) :
    HasFiniteAlphabet (orbitClosure c) := by
  rw [orbitClosure_def]
  have hcl : IsClosed {x : IntConfig d | ∀ u : Grid d, x u ∈ Set.range c} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun u ↦
      (isClosed_discrete _).preimage (continuous_apply u)
  refine hc.subset fun z hz ↦ ?_; rcases Set.mem_iUnion₂.mp hz with ⟨_, hc', u, rfl⟩
  refine closure_minimal ?_ hcl hc' u
  rintro _ ⟨t, rfl⟩ w; exact ⟨w + t, (translate_apply t c w).symm⟩
/-- `orbitClosureSubshift c ≤ X ↔ c ∈ X`. -/
theorem orbitClosureSubshift_le_iff {d : ℕ} {A : Set ℤ} {c : Grid d → A}
    {X : Subshift A (Grid d)} : orbitClosureSubshift c ≤ X ↔ c ∈ X := by
  simp [orbitClosureSubshift]
/-- The subshift orbit closure of $c$ equals the intersection of all subshifts containing $c$. -/
theorem orbitClosureSubshift_eq_sInf {d : ℕ} {A : Set ℤ} (c : Grid d → A) :
    orbitClosureSubshift c = sInf {X : Subshift A (Grid d) | c ∈ X} :=
  le_antisymm (le_sInf fun _ hX ↦ orbitClosureSubshift_le_iff.mpr hX)
    (sInf_le (Subshift.subset_hull {c} (Set.mem_singleton c)))
/-- $c' \in \overline{\mathcal{O}(c)}$ iff $\mathcal{L}_D(c') \subseteq \mathcal{L}_D(c)$ for
all finite shapes $D$. -/
theorem mem_orbitClosure_iff_forall_shapePatterns_subset {d : ℕ} {c c' : IntConfig d} :
    c' ∈ orbitClosure c ↔ ∀ D : Finset (Grid d), shapePatterns c' D ⊆ shapePatterns c D := by
  rw [orbitClosure_def, mem_closure_iff]; constructor
  · intro hcl D p hp; rcases mem_shapePatterns_iff.mp hp with ⟨s, hs⟩
    rcases hcl (⋂ u : D, (fun x : IntConfig d ↦ x (u.1 + s)) ⁻¹' {p u}) (isOpen_iInter_of_finite
      fun u ↦ (isOpen_discrete _).preimage (continuous_apply _)) (Set.mem_iInter.mpr hs)
      with ⟨_, hU, t, rfl⟩
    exact mem_shapePatterns_iff.mpr ⟨s + t, fun u ↦ by
      simpa [translate_apply, add_assoc] using Set.mem_iInter.mp hU u⟩
  · intro hsub O hO hc'O; obtain ⟨D, u, hu, hpi⟩ := isOpen_pi_iff.mp hO c' hc'O
    have hp0 : (fun v : D ↦ c' v.1) ∈ shapePatterns c' D :=
      mem_shapePatterns_iff.mpr ⟨0, fun v ↦ by simp⟩
    rcases mem_shapePatterns_iff.mp (hsub D hp0) with ⟨t, ht⟩
    refine ⟨translate t c, hpi fun i hi ↦ ?_, t, rfl⟩
    have hti := ht ⟨i, Finset.mem_coe.mp hi⟩; simp only [translate_apply] at hti ⊢
    rw [hti]; exact (hu i (Finset.mem_coe.mp hi)).2
private lemma subshiftShapePatterns_orbitClosure {d : ℕ} (c : IntConfig d) (D : Finset (Grid d)) :
    subshiftShapePatterns (orbitClosure c) D = shapePatterns c D :=
  Set.Subset.antisymm (fun _ hp ↦ let ⟨_, hc', hp'⟩ := mem_subshiftShapePatterns_iff.mp hp
    mem_orbitClosure_iff_forall_shapePatterns_subset.mp hc' D hp')
    (fun _ hp ↦ mem_subshiftShapePatterns_iff.mpr ⟨c, mem_orbitClosure_self c, hp⟩)
/-- The orbit closure of a low-complexity configuration on shape $D$ has low complexity on $D$. -/
theorem HasLowComplexityOn.orbitClosure {d : ℕ} {c : IntConfig d} {D : Finset (Grid d)}
    (h : HasLowComplexityOn c D) :
    HasLowComplexitySubshiftOn (Papers.arxiv_2301_06868.orbitClosure c) D := by
  rw [hasLowComplexitySubshiftOn_iff, subshiftShapePatterns_orbitClosure]; exact h
private lemma continuous_convolveC_local {d : ℕ} (f : LaurentPolyC d) :
    Continuous (convolveC f) := by
  refine continuous_pi fun u ↦ ?_
  have hEq : (fun c : IntConfig d ↦ convolveC f c u) =
      (fun p : f.coeff.support → ℤ ↦ ∑ v : f.coeff.support, f.coeff v.1 * (p v : ℂ)) ∘
        (fun c : IntConfig d ↦ fun v : f.coeff.support ↦ c (u - v.1)) :=
    funext fun c ↦ (Finset.sum_attach f.coeff.support (fun v ↦ f.coeff v * (c (u - v) : ℂ))).symm
  rw [hEq]; exact continuous_of_discreteTopology.comp (continuous_pi fun v ↦ continuous_apply _)
/-- The annihilator ideal of the orbit closure of $c$ coincides with $\mathrm{Ann}(c)$. -/
@[simp] theorem subshiftAnnihilatorIdeal_orbitClosure {d : ℕ} (c : IntConfig d) :
    subshiftAnnihilatorIdeal (orbitClosure c) = annihilatorIdeal c := by
  refine le_antisymm (fun _ hf ↦ mem_annihilatorIdeal_iff.mpr
    (mem_subshiftAnnihilatorIdeal_iff.mp hf c (mem_orbitClosure_self c))) fun f hf ↦ ?_
  rw [mem_subshiftAnnihilatorIdeal_iff, orbitClosure_def]
  refine fun _ hc' ↦ closure_minimal ?_ (isClosed_singleton.preimage (continuous_convolveC_local f))
    hc'
  rintro _ ⟨t, rfl⟩; ext u; simpa [convolveC_apply, translate_apply, sub_add_eq_add_sub] using
    congrFun (mem_annihilatorIdeal_iff.mp hf) (u + t)
/-- Every periodizer of $c$ is also a periodizer of its orbit closure. -/
theorem periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure {d : ℕ} (c : IntConfig d) :
    periodizerIdeal c ≤ subshiftPeriodizerIdeal (orbitClosure c) := by
  intro f hf; obtain ⟨k, hk, hper⟩ :=
    exists_coord_period_of_isStronglyPeriodic (mem_periodizerIdeal_iff.mp hf)
  rw [mem_subshiftPeriodizerIdeal_iff]; intro c' hc'
  refine isStronglyPeriodic_iff_exists_coord_period.mpr ⟨k, hk, fun i ↦ ?_⟩
  let t := (k : ℤ) • stdBasisInt d i
  have hann : f * diffBinomialC d t ∈ subshiftAnnihilatorIdeal (orbitClosure c) := by
    rw [subshiftAnnihilatorIdeal_orbitClosure]
    exact mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith (hper i)
  rw [isPeriodicWith_iff]; intro u
  have hu' := congrFun (mem_subshiftAnnihilatorIdeal_iff.mp hann c' hc') (u + t)
  rw [show convolveC (f * diffBinomialC d t) c' =
    convolve (uMonomialC d t) (convolveC f c') - convolveC f c' from by
      change convolve (f * diffBinomialC d t) (intToComplexConfig c') = _
      rw [mul_comm, convolve_mul, diffBinomialC_def, convolve_sub_left, convolve_one_left]; rfl,
    Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hu'
  have hsingle : convolve (uMonomialC d t) (convolveC f c') (u + t) = convolveC f c' u := by
    change convolve (AddMonoidAlgebra.single t (1 : ℂ)) (convolveC f c') (u + t) = _
    rw [convolve_single, one_mul, add_sub_cancel_right]
  exact (hsingle ▸ hu').symm
/-- In dimension $d \ge 1$, a non-zero periodizer of $c$ yields a non-zero annihilator of $c$. -/
theorem exists_nonzero_annihilator_of_nonzero_periodizer {d : ℕ} [NeZero d]
    {c : IntConfig d} {f : LaurentPolyC d} (hf : f ∈ periodizerIdeal c) (hne : f ≠ 0) :
    ∃ g ∈ annihilatorIdeal c, g ≠ 0 := by
  obtain ⟨k, _, hper⟩ := exists_coord_period_of_isStronglyPeriodic (mem_periodizerIdeal_iff.mp hf)
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩; let t := (k : ℤ) • stdBasisInt d i₀
  refine ⟨f * diffBinomialC d t,
    mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith (hper i₀), fun hg0 ↦ ?_⟩
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (polySupport f) (fun w ↦ w i₀)
    (Finset.nonempty_iff_ne_empty.mpr (polySupport_eq_empty_iff.not.mpr hne))
  have hc : (f * diffBinomialC d t).coeff (v + t) = f.coeff v - f.coeff (v + t) := by
    rw [show f * diffBinomialC d t = uMonomialC d t * f - f by rw [diffBinomialC_def]; ring,
      AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_uMonomialC_mul,
      add_sub_cancel_right]
  have hvt0 : f.coeff (v + t) = 0 := by
    by_contra hvt; have := hvmax (v + t) (mem_polySupport_iff.mpr hvt)
    have : (v + t) i₀ = v i₀ + (k : ℤ) := by simp [t, stdBasisInt_apply]
    omega
  rw [hg0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hvt0, sub_zero] at hc
  exact mem_polySupport_iff.mp hv hc.symm

/-- The full pattern language $\mathcal{L}(c)$ of a configuration $c : \mathbb{Z}^d \to A$,
consisting of all finite patterns appearing at some translate of $c$. -/
def configLanguage {d : ℕ} {A : Set ℤ} [Inhabited A] (c : Grid d → A) :
    Set (Pattern A (Grid d)) :=
  ⋃ D : Finset (Grid d), LanguageOn (Set.range fun t : Grid d ↦ shift t c) D

/-- Definitional expansion of `configLanguage`. -/
lemma configLanguage_def {d : ℕ} {A : Set ℤ} [Inhabited A] (c : Grid d → A) :
    configLanguage c =
      ⋃ D : Finset (Grid d), LanguageOn (Set.range fun t : Grid d ↦ shift t c) D := by rfl

/-- A finite pattern belongs to `configLanguage c` if and only if it occurs in `c` at some
grid translate. -/
@[simp, grind =] lemma mem_configLanguage_iff {d : ℕ} {A : Set ℤ} [Inhabited A]
    {c : Grid d → A} {p : Pattern A (Grid d)} :
    p ∈ configLanguage c ↔ ∃ t : Grid d, p.occursInAt c t := by
  simp only [configLanguage, Set.mem_iUnion, mem_languageOn_iff, Set.mem_range]
  constructor
  · rintro ⟨D, _, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, Pattern.fromConfig_shift_eq_iff_occursInAt.mp ?_⟩
    rw [Pattern.fromConfig_support]
  · rintro ⟨t, ht⟩
    exact ⟨p.support, shift t c, ⟨t, rfl⟩, Pattern.fromConfig_shift_eq_iff_occursInAt.mpr ht⟩

/-- The full pattern language $\mathcal{L}(X) = \bigcup_{c \in X} \mathcal{L}(c)$ of a
subshift $X \subseteq A^{\mathbb{Z}^d}$. -/
def subshiftLanguage {d : ℕ} {A : Set ℤ} [Inhabited A] (X : Subshift A (Grid d)) :
    Set (Pattern A (Grid d)) :=
  ⋃ c ∈ (X : Set (Grid d → A)), configLanguage c

/-- Definitional expansion of `subshiftLanguage`. -/
lemma subshiftLanguage_def {d : ℕ} {A : Set ℤ} [Inhabited A] (X : Subshift A (Grid d)) :
    subshiftLanguage X = ⋃ c ∈ (X : Set (Grid d → A)), configLanguage c := by rfl

/-- Membership characterization for `subshiftLanguage X`. -/
@[simp, grind =] lemma mem_subshiftLanguage_iff {d : ℕ} {A : Set ℤ} [Inhabited A]
    {X : Subshift A (Grid d)} {p : Pattern A (Grid d)} :
    p ∈ subshiftLanguage X ↔ ∃ c ∈ X, p ∈ configLanguage c := by
  simp [subshiftLanguage]

/-- Over a finite alphabet $A \subseteq \mathbb{Z}$, embedding the canonical orbit closure of
$c$ into $\mathbb{Z}^{\mathbb{Z}^d}$ recovers `orbitClosure (alphabetConfigToInt c)`. -/
theorem subshiftToIntSet_orbitClosureSubshift {d : ℕ} {A : Set ℤ} [Finite A]
    (c : Grid d → A) :
    subshiftToIntSet (orbitClosureSubshift c) = orbitClosure (alphabetConfigToInt c) := by
  have : CompactSpace A := Finite.compactSpace
  have hImg : alphabetConfigToInt '' (⋃ t : Grid d, shift t '' ({c} : Set (Grid d → A))) =
      Set.range fun t : Grid d ↦ translate t (alphabetConfigToInt c) := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, x', hx', rfl⟩, rfl⟩
      rw [hx']
      exact ⟨t, translate_alphabetConfigToInt t c⟩
    · rintro ⟨t, rfl⟩
      exact ⟨shift t c, ⟨t, c, rfl, rfl⟩, (translate_alphabetConfigToInt t c).symm⟩
  rw [subshiftToIntSet_def, orbitClosureSubshift, Subshift.coe_hull, orbitClosure_def, ← hImg]
  have hcomp : IsCompact (alphabetConfigToInt '' closure
      (⋃ t : Grid d, shift t '' ({c} : Set (Grid d → A)))) :=
    isClosed_closure.isCompact.image continuous_alphabetConfigToInt
  exact Subset.antisymm
    (image_closure_subset_closure_image continuous_alphabetConfigToInt)
    (closure_minimal (Set.image_mono subset_closure) hcomp.isClosed)

/-- A configuration $c'$ belongs to the orbit closure of $c$ if and only if every finite pattern
appearing in $c'$ also appears in $c$. -/
theorem mem_orbitClosureSubshift_iff_configLanguage_subset {d : ℕ} {A : Set ℤ} [Inhabited A]
    {c c' : Grid d → A} :
    c' ∈ orbitClosureSubshift c ↔ configLanguage c' ⊆ configLanguage c := by
  rw [orbitClosureSubshift, Subshift.mem_hull_iff, mem_closure_iff]
  constructor
  · intro hcl p hp
    rcases mem_configLanguage_iff.mp hp with ⟨s, hs⟩
    let U : Set (Grid d → A) :=
      ⋂ u ∈ p.support, (fun x : Grid d → A ↦ x (s + u)) ⁻¹' {p.config u}
    have hU_open : IsOpen U := p.support.finite_toSet.isOpen_biInter fun u _ ↦
      (isOpen_discrete _).preimage (continuous_apply (s + u))
    have hc'U : c' ∈ U := Set.mem_iInter₂.mpr fun u hu ↦ hs u hu
    obtain ⟨_, hmemU, hmemO⟩ := hcl U hU_open hc'U
    rcases Set.mem_iUnion.mp hmemO with ⟨t, x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact mem_configLanguage_iff.mpr ⟨t + s, fun u hu ↦ by
      simpa [shift_apply, add_assoc] using Set.mem_iInter₂.mp hmemU u hu⟩
  · intro hsub O hO hc'O
    obtain ⟨D, u, hu, hpi⟩ := isOpen_pi_iff.mp hO c' hc'O
    have hp0 : Pattern.fromConfig c' D ∈ configLanguage c' :=
      mem_configLanguage_iff.mpr ⟨0, fun v hv ↦ by
        rw [zero_add, Pattern.fromConfig_config_of_mem c' D hv]⟩
    obtain ⟨t, ht⟩ := mem_configLanguage_iff.mp (hsub hp0)
    refine ⟨shift t c, hpi fun i hi ↦ ?_, Set.mem_iUnion.mpr ⟨t, c, rfl, rfl⟩⟩
    have hiD : i ∈ D := Finset.mem_coe.mp hi
    have hti := ht i (by simpa [Pattern.fromConfig_support] using hiD)
    rw [Pattern.fromConfig_config_of_mem c' D hiD] at hti
    change shift t c i ∈ u i
    rw [shift_apply, hti]
    exact (hu i hiD).2

/-! ### Two-dimensional line polynomials and coprime non-generation remark -/

/-- A 2D Laurent polynomial is a line polynomial if it has at least two support points and all
support points lie on a single affine line in $\mathbb{R}^2$. -/
def IsLinePolynomial (p : LaurentPolyC 2) : Prop :=
  2 ≤ (polySupport p).card ∧ ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
    ∀ v ∈ polySupport p, ∀ w ∈ polySupport p, inner ℝ u (gridToEuclidean (v - w)) = 0
/-- Definitional expansion of `IsLinePolynomial`. -/
lemma isLinePolynomial_def (p : LaurentPolyC 2) :
    IsLinePolynomial p = (2 ≤ (polySupport p).card ∧ ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      ∀ v ∈ polySupport p, ∀ w ∈ polySupport p, inner ℝ u (gridToEuclidean (v - w)) = 0) := by rfl
/-- Characterization of `IsLinePolynomial`. -/
@[simp, grind =] lemma isLinePolynomial_iff {p : LaurentPolyC 2} :
    IsLinePolynomial p ↔ 2 ≤ (polySupport p).card ∧ ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      ∀ v ∈ polySupport p, ∀ w ∈ polySupport p, inner ℝ u (gridToEuclidean (v - w)) = 0 := by rfl

private lemma isUnit_of_card_support_eq_one {M : Type*} [AddCommGroup M]
    {f : AddMonoidAlgebra ℂ M} (hcard : f.coeff.support.card = 1) : IsUnit f := by
  classical
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard; let a := f.coeff m
  have ha : a ≠ 0 := Finsupp.mem_support_iff.mp (hm ▸ Finset.mem_singleton_self m)
  have hfeq : f = AddMonoidAlgebra.single m a := by
    ext k; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs with hmk
    · rw [← hmk]
    · exact Finsupp.notMem_support_iff.mp (by rw [hm]; simp [Ne.symm hmk])
  refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-m) a⁻¹, ?_⟩
  rw [hfeq, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha,
    AddMonoidAlgebra.one_def]
private lemma coeff_single_mul_zero {R M : Type*} [Semiring R] [AddCommGroup M]
    (l : M) (q : R) (F : AddMonoidAlgebra R M) :
    (AddMonoidAlgebra.single l q * F).coeff 0 = q * F.coeff (-l) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index
    (by simp), Finsupp.sum, Finset.sum_eq_single (-l)]
  · simp
  · exact fun _ _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (eq_neg_of_add_eq_zero_right h) hb
  · intro hm; simp [Finsupp.notMem_support_iff.mp hm]
private lemma exists_coprime_basis_orthogonalHyperplane {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) {z₁ : Grid 2} (hz₁_orth : gridToEuclidean z₁ ∈ orthogonalHyperplane u)
    (hz₁_ne : z₁ ≠ 0) :
    ∃ w₀ : Grid 2, ∃ e : Grid 2 ≃+ ℤ × ℤ, gridToEuclidean w₀ ∈ orthogonalHyperplane u ∧
      (∀ l k : ℤ, e.symm (l, k) =
        k • w₀ + l • ![-Int.gcdB (w₀ 0) (w₀ 1), Int.gcdA (w₀ 0) (w₀ 1)]) ∧
      (∀ l k : ℤ, gridToEuclidean (e.symm (l, k)) ∈ orthogonalHyperplane u ↔ l = 0) := by
  let g := Int.gcd (z₁ 0) (z₁ 1)
  have hg : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ hz₁_ne <| by
    rcases Int.gcd_eq_zero_iff.mp hg0 with ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  let w₀ : Grid 2 := ![z₁ 0 / (g : ℤ), z₁ 1 / (g : ℤ)]
  have hgw₀ : (g : ℤ) • w₀ = z₁ := by
    ext i; fin_cases i
    · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hgcd : Int.gcd (w₀ 0) (w₀ 1) = 1 := by
    have hm := Int.gcd_mul_left (g : ℤ) (w₀ 0) (w₀ 1)
    rw [show (g : ℤ) * w₀ 0 = z₁ 0 from congrFun hgw₀ 0,
      show (g : ℤ) * w₀ 1 = z₁ 1 from congrFun hgw₀ 1, Int.natAbs_natCast] at hm
    change g = g * Int.gcd (w₀ 0) (w₀ 1) at hm; nlinarith
  let a := Int.gcdA (w₀ 0) (w₀ 1); let b := Int.gcdB (w₀ 0) (w₀ 1)
  have hbez : w₀ 0 * a + w₀ 1 * b = 1 := by
    have h := Int.gcd_eq_gcd_ab (w₀ 0) (w₀ 1); rw [hgcd, Nat.cast_one] at h; exact h.symm
  have hw₀_orth : gridToEuclidean w₀ ∈ orthogonalHyperplane u := by
    have hm := (orthogonalHyperplane u).smul_mem (g : ℝ)⁻¹
      ((by rw [← hgw₀, gridToEuclidean_zsmul]; push_cast; rfl :
        gridToEuclidean z₁ = (g : ℝ) • gridToEuclidean w₀) ▸ hz₁_orth)
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hg.ne')] at hm
  let w₁ : Grid 2 := ![-b, a]
  let e : Grid 2 ≃+ ℤ × ℤ :=
    { toFun := fun z ↦ (-w₀ 1 * z 0 + w₀ 0 * z 1, z 0 * a + z 1 * b),
      invFun := fun p ↦ p.2 • w₀ + p.1 • w₁,
      left_inv := fun z ↦ by
        ext i; fin_cases i
        · dsimp [w₁]; linear_combination (z 0) * hbez
        · dsimp [w₁]; linear_combination (z 1) * hbez
      right_inv := fun ⟨l, k⟩ ↦ by
        ext <;> [ (dsimp [w₁]; linear_combination l * hbez);
                  (dsimp [w₁]; linear_combination k * hbez) ]
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring }
  have hw₁_orth : gridToEuclidean w₁ ∉ orthogonalHyperplane u := fun hw₁ ↦ by
    have hbezR : (w₀ 0 : ℝ) * a + (w₀ 1 : ℝ) * b = 1 := by exact_mod_cast hbez
    let c₀ := (a : ℝ) * u 0 + (b : ℝ) * u 1; let c₁ := -(w₀ 1 : ℝ) * u 0 + (w₀ 0 : ℝ) * u 1
    have hueq : u = c₀ • gridToEuclidean w₀ + c₁ • gridToEuclidean w₁ := by
      ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridToEuclidean_apply,
          Fin.isValue, c₀, c₁, w₁]
        push_cast; linear_combination -(u 0) * hbezR
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridToEuclidean_apply,
          Fin.isValue, c₀, c₁, w₁]
        push_cast; linear_combination -(u 1) * hbezR
    exact hu <| inner_self_eq_zero.mp <| mem_orthogonalHyperplane_iff.mp <| hueq ▸
      (orthogonalHyperplane u).add_mem ((orthogonalHyperplane u).smul_mem c₀ hw₀_orth)
        ((orthogonalHyperplane u).smul_mem c₁ hw₁)
  refine ⟨w₀, e, hw₀_orth, fun _ _ ↦ rfl, fun l k ↦ ⟨fun hmem ↦ ?_, fun hl0 ↦ ?_⟩⟩
  · change gridToEuclidean (k • w₀ + l • w₁) ∈ orthogonalHyperplane u at hmem
    rw [gridToEuclidean_add, gridToEuclidean_zsmul, gridToEuclidean_zsmul] at hmem
    have hl := (orthogonalHyperplane u).sub_mem hmem ((orthogonalHyperplane u).smul_mem k hw₀_orth)
    rw [add_sub_cancel_left] at hl; by_contra hl0
    have hm := (orthogonalHyperplane u).smul_mem (l : ℝ)⁻¹ hl
    rw [inv_smul_smul₀ (Int.cast_ne_zero.mpr hl0)] at hm; exact hw₁_orth hm
  · subst hl0; change gridToEuclidean (k • w₀ + (0 : ℤ) • w₁) ∈ orthogonalHyperplane u
    rw [zero_smul, add_zero, gridToEuclidean_zsmul]
    exact (orthogonalHyperplane u).smul_mem (k : ℝ) hw₀_orth
private noncomputable def gridLaurentEquiv (e : Grid 2 ≃+ ℤ × ℤ) :
    LaurentPolyC 2 ≃+* AddMonoidAlgebra (LaurentPolynomial ℂ) ℤ :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ e).trans AddMonoidAlgebra.curryRingEquiv
private lemma gridLaurentEquiv_coeff_coeff (e : Grid 2 ≃+ ℤ × ℤ) (p : LaurentPolyC 2) (l k : ℤ) :
    ((gridLaurentEquiv e p).coeff l).coeff k = p.coeff (e.symm (l, k)) := by
  simp [gridLaurentEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]

/-- A 2D finitary configuration with a non-zero periodizer having no line-polynomial factors is
strongly periodic. -/
theorem isStronglyPeriodic_of_periodizer_no_linePolynomial_factor {c : IntConfig 2}
    (hc : IsFinitaryConfig c) {f : LaurentPolyC 2} (hf : f ∈ periodizerIdeal c) (hne : f ≠ 0)
    (hnoline : ∀ p : LaurentPolyC 2, IsLinePolynomial p → ¬ (p ∣ f)) : IsStronglyPeriodic c := by
  classical
  let X := orbitClosure c; have hfX := periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure c hf
  refine (finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero
    (isClosed_orbitClosure c) (mapsTo_translate_orbitClosure c)
    (hasFiniteAlphabet_orbitClosure hc) fun u hu ↦ ?_).2 c (mem_orbitClosure_self c)
  by_cases hex : ∃ z₁ : Grid 2, gridToEuclidean z₁ ∈ orthogonalHyperplane u ∧ z₁ ≠ 0
  · rcases hex with ⟨z₁, hz₁, hzne⟩
    obtain ⟨w₀, e, hw₀, he_symm, he_orth⟩ := exists_coprime_basis_orthogonalHyperplane hu hz₁ hzne
    let Φ := gridLaurentEquiv e; let R₁ := LaurentPolynomial ℂ
    have : IsPrincipalIdealRing R₁ := IsLocalization.isPrincipalIdealRing
      (R := Polynomial ℂ) (Submonoid.powers Polynomial.X) R₁
    let F := Φ f; have hF : F ≠ 0 := (RingEquiv.map_ne_zero_iff Φ).mpr hne
    let J := Ideal.span (Set.range F.coeff); let d₀ := Submodule.IsPrincipal.generator J
    have hJ : J = Ideal.span {d₀} := (Submodule.IsPrincipal.span_singleton_generator J).symm
    have hdvd : ∀ l : ℤ, d₀ ∣ F.coeff l := fun l ↦
      Ideal.mem_span_singleton.mp (hJ ▸ Ideal.subset_span ⟨l, rfl⟩)
    have hd₀ : d₀ ≠ 0 := by
      obtain ⟨l₀, hl₀⟩ :=
        Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hF)
      exact fun h0 ↦ Finsupp.mem_support_iff.mp hl₀ (zero_dvd_iff.mp (h0 ▸ hdvd l₀))
    choose Q hQ using hdvd
    let G : AddMonoidAlgebra R₁ ℤ := ∑ l ∈ F.coeff.support, AddMonoidAlgebra.single l (Q l)
    have hFG : AddMonoidAlgebra.single 0 d₀ * G = F := by
      rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
        (AddMonoidAlgebra.sum_coeff_single F)
      rw [AddMonoidAlgebra.single_mul_single, zero_add, ← hQ l]
    let p₀ := Φ.symm (AddMonoidAlgebra.single 0 d₀)
    have hpsupp : polySupport p₀ = d₀.coeff.support.image (fun k : ℤ ↦ e.symm (0, k)) := by
      ext v; rw [mem_polySupport_iff, Finset.mem_image]; constructor
      · intro hv
        have hv' : ((Φ p₀).coeff (e v).1).coeff (e v).2 ≠ 0 := by
          rw [gridLaurentEquiv_coeff_coeff, e.symm_apply_apply]; exact hv
        simp only [p₀, RingEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at hv'
        have hl0 : (e v).1 = 0 := by by_contra h0; simp [Ne.symm h0] at hv'
        simp only [hl0, ↓reduceIte] at hv'; refine ⟨(e v).2, Finsupp.mem_support_iff.mpr hv', ?_⟩
        conv_rhs => rw [← e.symm_apply_apply v]; rw [← Prod.mk.eta (p := e v), hl0]
      · rintro ⟨k, hk, rfl⟩
        have hc := gridLaurentEquiv_coeff_coeff e p₀ 0 k
        have hv : ((Φ p₀).coeff 0).coeff k = d₀.coeff k := by
          dsimp [p₀]; rw [RingEquiv.apply_symm_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]; simp
        exact hc ▸ hv.symm ▸ Finsupp.mem_support_iff.mp hk
    have hlt : d₀.coeff.support.card < 2 := by
      by_contra! hge2
      refine hnoline p₀ (isLinePolynomial_iff.mpr ⟨?_, u, hu, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩)
          ⟨Φ.symm G, by rw [← map_mul, hFG, RingEquiv.symm_apply_apply]⟩
      · rw [hpsupp, Finset.card_image_of_injective _ fun _ _ hk ↦
          congrArg Prod.snd (e.symm.injective hk)]; exact hge2
      · rw [hpsupp, Finset.mem_image] at hv₁ hv₂
        rcases hv₁ with ⟨k₁, _, rfl⟩; rcases hv₂ with ⟨k₂, _, rfl⟩; rw [he_symm, he_symm]
        simp only [add_sub_add_right_eq_sub, ← sub_smul, gridToEuclidean_zsmul, inner_smul_right,
          mem_orthogonalHyperplane_iff.mp hw₀, mul_zero]
    have hcard : d₀.coeff.support.card = 1 := by
      have := Finset.card_pos.mpr
        (Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hd₀))
      omega
    obtain ⟨c_lin, hcsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp <| show (1 : R₁) ∈ J by
      rw [hJ, Ideal.span_singleton_eq_top.mpr (isUnit_of_card_support_eq_one hcard)]; trivial
    let P_cur : AddMonoidAlgebra R₁ ℤ := c_lin.sum fun l α ↦ AddMonoidAlgebra.single (-l) α
    have hPF0 : (P_cur * F).coeff 0 = 1 := by
      dsimp [P_cur, Finsupp.sum]; rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [coeff_single_mul_zero, neg_neg]; simpa [Finsupp.sum, smul_eq_mul] using hcsum
    let h := Φ.symm P_cur * f; have hh : Φ h = P_cur * F := by simp [h, F]
    refine ⟨h, (subshiftPeriodizerIdeal X).mul_mem_left _ hfX, ?_, fun v hv ↦ ?_⟩
    · rw [mem_polySupport_iff]; have h00 := gridLaurentEquiv_coeff_coeff e h 0 0
      rw [hh, hPF0, show e.symm (0, 0) = 0 from map_zero e.symm] at h00; rw [← h00]; simp
    · refine ⟨fun hvS ↦ ?_, fun hv0 ↦ by simp [hv0]⟩
      have hl0 : (e v).1 = 0 := (he_orth (e v).1 (e v).2).mp (by simpa using hvS)
      have hvk := gridLaurentEquiv_coeff_coeff e h (e v).1 (e v).2
      rw [e.symm_apply_apply, hh, hl0, hPF0] at hvk
      have hkne : (1 : R₁).coeff (e v).2 ≠ 0 := hvk ▸ mem_polySupport_iff.mp hv
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hkne
      have hk0 : (e v).2 = 0 := by by_contra h0; simp [Ne.symm h0] at hkne
      exact e.injective (Prod.ext (by simpa using hl0) (by simpa using hk0))
  · push Not at hex
    obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr (polySupport_eq_empty_iff.not.mpr hne)
    refine ⟨uMonomialC 2 (-v₀) * f, (subshiftPeriodizerIdeal X).mul_mem_left _ hfX, ?_, ?_⟩
    · rw [mem_polySupport_iff, coeff_uMonomialC_mul, zero_sub, neg_neg]
      exact mem_polySupport_iff.mp hv₀
    · exact fun v _ ↦ ⟨hex v, fun hv0 ↦ by simp [hv0]⟩

/-- The coordinate difference binomials $x_1 - 1$ and $x_2 - 1$ do not generate $1$. -/
theorem one_notMem_span_coord_diffBinomialC :
    (1 : LaurentPolyC 2) ∉
      Ideal.span {diffBinomialC 2 (stdBasisInt 2 0), diffBinomialC 2 (stdBasisInt 2 1)} := by
  let ev : LaurentPolyC 2 →+* ℂ := AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    (1 : Multiplicative (Grid 2) →* ℂ) (fun _ _ ↦ Commute.all _ _)
  have hev : ∀ t : Grid 2, ev (diffBinomialC 2 t) = 0 := fun t ↦ by
    rw [diffBinomialC_def, map_sub, map_one]; change ev (AddMonoidAlgebra.single t 1) - 1 = 0
    rw [AddMonoidAlgebra.liftNCRingHom_single]; simp
  have hle : Ideal.span {diffBinomialC 2 (stdBasisInt 2 0),
      diffBinomialC 2 (stdBasisInt 2 1)} ≤ RingHom.ker ev := Ideal.span_le.mpr fun _ hp ↦ by
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · exact hev _
    · rw [Set.mem_singleton_iff.mp hp']; exact hev _
  intro h1; have h0 := hle h1; rw [RingHom.mem_ker, map_one] at h0; exact one_ne_zero h0
private lemma card_support_eq_one_of_mul_supp_zero {R : Type*} [CommRing R] [IsDomain R]
    {P Q : AddMonoidAlgebra R ℤ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hsupp : ∀ l ∈ (P * Q).coeff.support, l = 0) : P.coeff.support.card = 1 := by
  classical
  have hPs := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hP)
  have hQs := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hQ)
  let M_P := P.coeff.support.max' hPs; let m_P := P.coeff.support.min' hPs
  let M_Q := Q.coeff.support.max' hQs; let m_Q := Q.coeff.support.min' hQs
  have hmax : M_P + M_Q = 0 := hsupp _ <| Finsupp.mem_support_iff.mpr <| by
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun x y hx hy hxy ↦
      ⟨le_antisymm (Finset.le_max' _ x hx) (by have := Finset.le_max' _ y hy; omega),
       le_antisymm (Finset.le_max' _ y hy) (by have := Finset.le_max' _ x hx; omega)⟩]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hPs))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hQs))
  have hmin : m_P + m_Q = 0 := hsupp _ <| Finsupp.mem_support_iff.mpr <| by
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun x y hx hy hxy ↦
      ⟨le_antisymm (by have := Finset.min'_le _ y hy; omega) (Finset.min'_le _ x hx),
       le_antisymm (by have := Finset.min'_le _ x hx; omega) (Finset.min'_le _ y hy)⟩]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hPs))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hQs))
  have := Finset.min'_le _ M_P (Finset.max'_mem _ hPs)
  have := Finset.min'_le _ M_Q (Finset.max'_mem _ hQs)
  refine Finset.card_eq_one.mpr ⟨M_P, Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have := Finset.min'_le _ x hx; have := Finset.le_max' _ x hx
    exact Finset.mem_singleton.mpr (by omega)
  · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem _ hPs
/-- Any common divisor of $x_1 - 1$ and $x_2 - 1$ in $\mathbb{C}[x_1^{\pm 1}, x_2^{\pm 1}]$ is a
unit. -/
theorem isUnit_of_dvd_coord_diffBinomialC {h : LaurentPolyC 2}
    (h0 : h ∣ diffBinomialC 2 (stdBasisInt 2 0)) (h1 : h ∣ diffBinomialC 2 (stdBasisInt 2 1)) :
    IsUnit h := by
  classical
  have hc : ∀ (i : Fin 2) (v : Grid 2), (diffBinomialC 2 (stdBasisInt 2 i)).coeff v =
      (if stdBasisInt 2 i = v then (1 : ℂ) else 0) - (if (0 : Grid 2) = v then 1 else 0) := by
    intro i v; rw [diffBinomialC_def, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      show uMonomialC 2 (stdBasisInt 2 i) = AddMonoidAlgebra.single (stdBasisInt 2 i) 1 from rfl,
      show (1 : LaurentPolyC 2) = AddMonoidAlgebra.single 0 1 from AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
  have hdne : ∀ i : Fin 2, diffBinomialC 2 (stdBasisInt 2 i) ≠ 0 := fun i hd0 ↦ by
    have hpc := congrArg (fun p : LaurentPolyC 2 ↦ p.coeff 0) hd0
    have hne : stdBasisInt 2 i ≠ 0 := fun h ↦ by simpa using congrFun h i
    rw [hc, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hpc; simp [hne] at hpc
  rcases h0 with ⟨q₀, hq₀⟩; rcases h1 with ⟨q₁, hq₁⟩
  have hh : h ≠ 0 := fun h0 ↦ hdne 0 (by rw [hq₀, h0, zero_mul])
  have hq₀n : q₀ ≠ 0 := fun h0' ↦ hdne 0 (by rw [hq₀, h0', mul_zero])
  have hq₁n : q₁ ≠ 0 := fun h1' ↦ hdne 1 (by rw [hq₁, h1', mul_zero])
  let e₀ : Grid 2 ≃+ ℤ × ℤ :=
    { toFun := fun v ↦ (v 1, v 0), invFun := fun p ↦ ![p.2, p.1],
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let e₁ : Grid 2 ≃+ ℤ × ℤ :=
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p ↦ ![p.1, p.2],
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hsz : ∀ (e : Grid 2 ≃+ ℤ × ℤ) (i : Fin 2), (e (stdBasisInt 2 i)).1 = 0 →
      ∀ l ∈ (gridLaurentEquiv e (diffBinomialC 2 (stdBasisInt 2 i))).coeff.support, l = 0 := by
    intro e i hei l hl
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr
      (AddMonoidAlgebra.coeff_eq_zero.not.mpr (Finsupp.mem_support_iff.mp hl))
    have hnc : (diffBinomialC 2 (stdBasisInt 2 i)).coeff (e.symm (l, k)) ≠ 0 :=
      (gridLaurentEquiv_coeff_coeff e _ l k) ▸ Finsupp.mem_support_iff.mp hk
    rw [hc] at hnc; by_cases h1e : stdBasisInt 2 i = e.symm (l, k)
    · have := congrArg (Prod.fst ∘ e) h1e; simpa [hei] using this.symm
    · by_cases h0e : (0 : Grid 2) = e.symm (l, k)
      · have := congrArg (Prod.fst ∘ e) h0e; simpa using this.symm
      · simp [h1e, h0e] at hnc
  obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.mp <| card_support_eq_one_of_mul_supp_zero
    ((RingEquiv.map_ne_zero_iff _).mpr hh) ((RingEquiv.map_ne_zero_iff _).mpr hq₀n)
    (by rw [← map_mul, ← hq₀]; exact hsz e₀ 0 (by simp [e₀, stdBasisInt_apply]))
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp <| card_support_eq_one_of_mul_supp_zero
    ((RingEquiv.map_ne_zero_iff _).mpr hh) ((RingEquiv.map_ne_zero_iff _).mpr hq₁n)
    (by rw [← map_mul, ← hq₁]; exact hsz e₁ 1 (by simp [e₁, stdBasisInt_apply]))
  have hsub : h.coeff.support ⊆ {![c₀, c₁]} := fun v hv ↦ by
    have hvn := Finsupp.mem_support_iff.mp hv
    have hve : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    have hv1 : v 1 ∈ (gridLaurentEquiv e₀ h).coeff.support := Finsupp.mem_support_iff.mpr fun h0 ↦
      hvn <| by simpa [e₀, hve, h0] using (gridLaurentEquiv_coeff_coeff e₀ h (v 1) (v 0)).symm
    have hv0 : v 0 ∈ (gridLaurentEquiv e₁ h).coeff.support := Finsupp.mem_support_iff.mpr fun h0 ↦
      hvn <| by simpa [e₁, hve, h0] using (gridLaurentEquiv_coeff_coeff e₁ h (v 0) (v 1)).symm
    refine Finset.mem_singleton.mpr ?_; ext i; fin_cases i
    · exact Finset.mem_singleton.mp (hc₀ ▸ hv0)
    · exact Finset.mem_singleton.mp (hc₁ ▸ hv1)
  have hle : h.coeff.support.card ≤ 1 := by simpa using Finset.card_le_card hsub
  have := Finset.card_pos.mpr
    (Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_eq_zero.not.mpr hh))
  exact isUnit_of_card_support_eq_one (by omega)

/-- In $\mathbb{C}[x^{\pm 1}]$, an ideal $I$ contains $1$ if and only if every common divisor of
all elements of $I$ is a unit. -/
theorem one_mem_ideal_iff_isUnit_of_dvd_laurentC (I : Ideal (LaurentPolynomial ℂ)) :
    (1 : LaurentPolynomial ℂ) ∈ I ↔
      ∀ h : LaurentPolynomial ℂ, (∀ p ∈ I, h ∣ p) → IsUnit h := by
  constructor
  · intro h1 h hdvd
    exact isUnit_of_dvd_one (hdvd 1 h1)
  · intro hdiv
    have : IsPrincipalIdealRing (LaurentPolynomial ℂ) := IsLocalization.isPrincipalIdealRing
      (R := Polynomial ℂ) (Submonoid.powers Polynomial.X) (LaurentPolynomial ℂ)
    let g := Submodule.IsPrincipal.generator I
    have hg_span : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg_unit : IsUnit g := hdiv g fun p hp ↦
      Ideal.mem_span_singleton.mp (hg_span ▸ hp)
    rw [hg_span, Ideal.span_singleton_eq_top.mpr hg_unit]
    trivial

end Papers.arxiv_2301_06868
