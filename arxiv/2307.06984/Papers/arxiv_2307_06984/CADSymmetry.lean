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

public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import Mathlib.Data.Set.Card
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Cylindrical Algebraic Decomposition Symmetries under Variable Renaming and Negation

This module formalizes the mathematical foundations of cylindrical algebraic decomposition (CAD)
variable orderings and coordinate symmetries from Tereso del Rio and Matthew England,
*Data Augmentation for Mathematical Objects* (`arXiv:2307.06984`, Sections 1.1–1.2, 2.3, 3, 5.3).

Built directly on `TauCeti.IsCAD`, `TauCeti.SignInvariant`, and
`TauCeti.exists_isCAD_signInvariant`, we formalize:

* **Variable orderings** `VariableOrdering n := Equiv.Perm (Fin n)` and CADs with respect to an
  explicit variable ordering (`IsCADForOrdering`, `IsAdaptedCAD`).
* **Variable-renaming symmetry** (Sections 1.2, 2.3, 3.1–3.2): permuting variables via `σ : Perm`
  gives a bijection between adapted CADs for `F` under ordering `π` and adapted CADs for
  `renamePolySet σ F` under ordering `σ * π`, preserving cell counts (`minCADCells_rename`) and
  optimal variable orderings (`isOptimalOrdering_rename_iff`).
* **Variable-negation symmetry** (Section 5.3): substituting any subset of variables with their
  negatives (`negatePolySet s F`) preserves `IsCADForOrdering` and `IsAdaptedCAD` for the *same*
  variable ordering `π`, reversing vertical stacks where the lifted coordinate is negated, and
  preserving minimum CAD cell counts (`minCADCells_negate`) and optimal orderings
  (`isOptimalOrdering_negate_iff`).
* **Quantifier-block invariance** (Section 1.1): real satisfiability of polynomial sign conditions
  is invariant under all variable permutations and negations, homogeneous quantifier blocks are
  permutation-invariant, whereas heterogeneous quantifier alternation is not.
* **Table 1 orderings** (Section 2.3): the explicit bijection `orderingOfFin6` between `Fin 6`
  and the six variable orderings of three variables.
-/

public section

open Function Set MvPolynomial TauCeti

namespace Papers.arxiv_2307_06984

/-! ### Variable orderings and coordinate permutations -/

/-- A CAD variable ordering on `n` variables, represented as a permutation `π` of `Fin n`:
position `0` holds the main (highest) variable `x_{π 0}` projected first, and position `n - 1`
holds the base variable `x_{π (n - 1)}`. -/
abbrev VariableOrdering (n : ℕ) := Equiv.Perm (Fin n)

/-- The action of a variable permutation `σ` on a cell `E ⊆ ℝ ^ n`, defined by pulling back along
coordinate reindexing `x ↦ x ∘ σ`. -/
def renameCell {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (fun x : Fin n → ℝ ↦ x ∘ σ) ⁻¹' E

/-- The action of a variable permutation `σ` on a family of cells `𝒞`. -/
def renameCAD {n : ℕ} (σ : Equiv.Perm (Fin n))
    (𝒞 : Set (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ)) :=
  renameCell σ '' 𝒞

/-- The action of a variable permutation `σ` on a finite set of real polynomials in `n` variables,
renaming variable `i` to `σ i`. -/
noncomputable def renamePolySet {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) : Finset (MvPolynomial (Fin n) ℝ) :=
  F.map (MvPolynomial.renameEquiv ℝ σ).toEquiv.toEmbedding

@[simp]
theorem mem_renameCell {n : ℕ} {σ : Equiv.Perm (Fin n)} {E : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ renameCell σ E ↔ x ∘ σ ∈ E := by
  rfl

@[simp]
theorem renameCell_one {n : ℕ} (E : Set (Fin n → ℝ)) :
    renameCell (1 : Equiv.Perm (Fin n)) E = E := by
  ext x
  rfl

theorem renameCell_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (E : Set (Fin n → ℝ)) :
    renameCell (σ₁ * σ₂) E = renameCell σ₁ (renameCell σ₂ E) := by
  ext x
  rfl

theorem renameCell_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Set (Fin n → ℝ)) :
    renameCell σ⁻¹ (renameCell σ E) = E := by
  rw [← renameCell_mul, inv_mul_cancel, renameCell_one]

theorem renameCell_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Set (Fin n → ℝ)) :
    renameCell σ (renameCell σ⁻¹ E) = E := by
  rw [← renameCell_mul, mul_inv_cancel, renameCell_one]

theorem renameCell_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Injective (renameCell σ) :=
  LeftInverse.injective (renameCell_inv_self σ)

@[simp]
theorem renameCAD_one {n : ℕ} (𝒞 : Set (Set (Fin n → ℝ))) :
    renameCAD (1 : Equiv.Perm (Fin n)) 𝒞 = 𝒞 := by
  simp [renameCAD]

theorem renameCAD_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) :
    renameCAD (σ₁ * σ₂) 𝒞 = renameCAD σ₁ (renameCAD σ₂ 𝒞) := by
  ext E
  simp only [renameCAD, Set.mem_image]
  constructor
  · rintro ⟨E₀, hE₀, rfl⟩
    exact ⟨renameCell σ₂ E₀, ⟨E₀, hE₀, rfl⟩, (renameCell_mul σ₁ σ₂ E₀).symm⟩
  · rintro ⟨_, ⟨E₀, hE₀, rfl⟩, rfl⟩
    exact ⟨E₀, hE₀, renameCell_mul σ₁ σ₂ E₀⟩

theorem renameCAD_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) :
    renameCAD σ⁻¹ (renameCAD σ 𝒞) = 𝒞 := by
  rw [← renameCAD_mul, inv_mul_cancel, renameCAD_one]

theorem renameCAD_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) :
    renameCAD σ (renameCAD σ⁻¹ 𝒞) = 𝒞 := by
  rw [← renameCAD_mul, mul_inv_cancel, renameCAD_one]

theorem ncard_renameCAD {n : ℕ} (σ : Equiv.Perm (Fin n)) (𝒞 : Set (Set (Fin n → ℝ))) :
    (renameCAD σ 𝒞).ncard = 𝒞.ncard :=
  Set.ncard_image_of_injective 𝒞 (renameCell_injective σ)

@[simp]
theorem mem_renamePolySet {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {F : Finset (MvPolynomial (Fin n) ℝ)} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ renamePolySet σ F ↔ ∃ q ∈ F, MvPolynomial.rename σ q = p := by
  simp only [renamePolySet, Finset.mem_map, Equiv.coe_toEmbedding]
  rfl

@[simp]
theorem card_renamePolySet {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    (renamePolySet σ F).card = F.card :=
  Finset.card_map _

/-- The underlying multiset of `renamePolySet σ F` is the mapped multiset of `F`. -/
theorem renamePolySet_val {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    (renamePolySet σ F).val = F.val.map (MvPolynomial.rename σ) := by
  simp only [renamePolySet, Finset.map_val]
  rfl

@[simp]
theorem renamePolySet_one {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ)) :
    renamePolySet (1 : Equiv.Perm (Fin n)) F = F := by
  ext p
  simp

theorem renamePolySet_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    renamePolySet (σ₁ * σ₂) F = renamePolySet σ₁ (renamePolySet σ₂ F) := by
  have hcomp (q : MvPolynomial (Fin n) ℝ) :
      MvPolynomial.rename (⇑(σ₁ * σ₂)) q = MvPolynomial.rename σ₁ (MvPolynomial.rename σ₂ q) := by
    rw [MvPolynomial.rename_rename]
    rfl
  ext p
  simp only [mem_renamePolySet]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨MvPolynomial.rename σ₂ q, ⟨q, hq, rfl⟩, (hcomp q).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, hcomp q⟩

theorem renamePolySet_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    renamePolySet σ⁻¹ (renamePolySet σ F) = F := by
  rw [← renamePolySet_mul, inv_mul_cancel, renamePolySet_one]

theorem renamePolySet_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    renamePolySet σ (renamePolySet σ⁻¹ F) = F := by
  rw [← renamePolySet_mul, mul_inv_cancel, renamePolySet_one]

/-! ### CADs with respect to a variable ordering -/

/-- A family `𝒞` of subsets of `ℝ ^ n` is a CAD with respect to variable ordering `π` if its
reindexed image in `π`-ordered coordinates is a `TauCeti.IsCAD`. -/
def IsCADForOrdering (n : ℕ) (π : VariableOrdering n)
    (𝒞 : Set (Set (Fin n → ℝ))) : Prop :=
  IsCAD n (renameCAD π⁻¹ 𝒞)

/-- A CAD `𝒞` of `ℝ ^ n` for variable ordering `π` is *adapted* to a finite set of polynomials `F`
if every polynomial in `F` is sign-invariant on every cell of `𝒞`. -/
def IsAdaptedCAD (n : ℕ) (π : VariableOrdering n)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (𝒞 : Set (Set (Fin n → ℝ))) : Prop :=
  IsCADForOrdering n π 𝒞 ∧
    ∀ f ∈ F, ∀ E ∈ 𝒞, SignInvariant (fun x ↦ eval x f) E

theorem isCADForOrdering_one_iff {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} :
    IsCADForOrdering n 1 𝒞 ↔ IsCAD n 𝒞 := by
  simp [IsCADForOrdering]

theorem isCADForOrdering_rename_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : VariableOrdering n)
    (𝒞 : Set (Set (Fin n → ℝ))) :
    IsCADForOrdering n (σ * π) (renameCAD σ 𝒞) ↔ IsCADForOrdering n π 𝒞 := by
  have h : renameCAD (σ * π)⁻¹ (renameCAD σ 𝒞) = renameCAD π⁻¹ 𝒞 := by
    rw [← renameCAD_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp only [IsCADForOrdering, h]

theorem signInvariant_eval_rename_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) ℝ) (E : Set (Fin n → ℝ)) :
    SignInvariant (fun x ↦ eval x (MvPolynomial.rename σ f)) (renameCell σ E) ↔
      SignInvariant (fun x ↦ eval x f) E := by
  simp only [signInvariant_def]
  constructor
  · intro h x hx y hy
    have hx' : x ∘ σ.symm ∈ renameCell σ E := by
      simp [renameCell, Function.comp_assoc, hx]
    have hy' : y ∘ σ.symm ∈ renameCell σ E := by
      simp [renameCell, Function.comp_assoc, hy]
    have hxy := h (x ∘ σ.symm) hx' (y ∘ σ.symm) hy'
    simpa [MvPolynomial.eval_rename, Function.comp_assoc] using hxy
  · intro h x hx y hy
    simpa [MvPolynomial.eval_rename] using h (x ∘ σ) hx (y ∘ σ) hy

/-- **Variable-renaming symmetry of adapted CADs** (`arXiv:2307.06984`, Sections 1.2 & 3.1–3.2):
renaming variables by `σ` maps adapted CADs for `F` under ordering `π` bijectively onto adapted
CADs for `renamePolySet σ F` under ordering `σ * π`. -/
theorem isAdaptedCAD_rename_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : VariableOrdering n)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (𝒞 : Set (Set (Fin n → ℝ))) :
    IsAdaptedCAD n (σ * π) (renamePolySet σ F) (renameCAD σ 𝒞) ↔
      IsAdaptedCAD n π F 𝒞 := by
  simp only [IsAdaptedCAD, isCADForOrdering_rename_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h f hf E hE
    have h' := h (MvPolynomial.rename σ f) (mem_renamePolySet.mpr ⟨f, hf, rfl⟩)
      (renameCell σ E) ⟨E, hE, rfl⟩
    exact (signInvariant_eval_rename_iff σ f E).mp h'
  · rintro h g hg E' ⟨E, hE, rfl⟩
    rcases mem_renamePolySet.mp hg with ⟨f, hf, rfl⟩
    exact (signInvariant_eval_rename_iff σ f E).mpr (h f hf E hE)

/-- Every finite set of real polynomials admits an adapted CAD for any variable ordering `π`. -/
theorem exists_isAdaptedCAD {n : ℕ} (π : VariableOrdering n)
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, IsAdaptedCAD n π F 𝒞 := by
  obtain ⟨𝒟, h𝒟, hsign⟩ := exists_isCAD_signInvariant (renamePolySet π⁻¹ F)
  refine ⟨renameCAD π 𝒟, ?_⟩
  have h0 : IsAdaptedCAD n 1 (renamePolySet π⁻¹ F) 𝒟 :=
    ⟨isCADForOrdering_one_iff.mpr h𝒟, hsign⟩
  have h1 := (isAdaptedCAD_rename_iff π 1 (renamePolySet π⁻¹ F) 𝒟).mpr h0
  rw [mul_one, renamePolySet_self_inv] at h1
  exact h1

/-- Every CAD for any variable ordering `π` is finite. -/
theorem IsCADForOrdering.finite {n : ℕ} {π : VariableOrdering n}
    {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCADForOrdering n π 𝒞) : 𝒞.Finite := by
  have hfin : (renameCAD π⁻¹ 𝒞).Finite := TauCeti.IsCAD.finite h
  rw [← renameCAD_self_inv π 𝒞]
  exact hfin.image _

/-- Every CAD for any variable ordering `π` is nonempty (it partitions `ℝ ^ n`). -/
theorem IsCADForOrdering.nonempty {n : ℕ} {π : VariableOrdering n}
    {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCADForOrdering n π 𝒞) : 𝒞.Nonempty := by
  have hpart := TauCeti.IsCAD.isPartition h
  have hcov : (0 : Fin n → ℝ) ∈ ⋃₀ renameCAD π⁻¹ 𝒞 := by
    rw [hpart.sUnion_eq_univ]
    trivial
  rcases Set.mem_sUnion.mp hcov with ⟨_, ⟨E, hE, _⟩, _⟩
  exact ⟨E, hE⟩

/-- Every cell of an ordered CAD is semialgebraic. -/
theorem IsCADForOrdering.isSemialgebraic {n : ℕ} {π : VariableOrdering n}
    {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCADForOrdering n π 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : IsSemialgebraic E := by
  have hE' : IsSemialgebraic (renameCell π⁻¹ E) :=
    TauCeti.IsCAD.isSemialgebraic h ⟨E, hE, rfl⟩
  have heq : E = (fun x : Fin n → ℝ ↦ x ∘ π) ⁻¹' renameCell π⁻¹ E := by
    change E = renameCell π (renameCell π⁻¹ E)
    exact (renameCell_self_inv π E).symm
  rw [heq]
  exact hE'.preimage_comp π

/-! ### Variable-negation symmetry (Section 5.3) -/

/-- Coordinate sign flip determined by a boolean mask `s : Fin n → Bool`: negates coordinate `i`
when `s i = true` and leaves it unchanged otherwise. -/
def negatePoint {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if s i then -x i else x i

/-- The action of a coordinate sign mask `s` on a cell `E ⊆ ℝ ^ n`. -/
def negateCell {n : ℕ} (s : Fin n → Bool) (E : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  negatePoint s ⁻¹' E

/-- The action of a coordinate sign mask `s` on a family of cells `𝒞`. -/
def negateCAD {n : ℕ} (s : Fin n → Bool)
    (𝒞 : Set (Set (Fin n → ℝ))) : Set (Set (Fin n → ℝ)) :=
  negateCell s '' 𝒞

/-- The algebra endomorphism of `MvPolynomial (Fin n) ℝ` substituting `X i ↦ -X i` whenever
`s i = true`. -/
noncomputable def negatePolyHom {n : ℕ} (s : Fin n → Bool) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i ↦ if s i then -(X i : MvPolynomial (Fin n) ℝ) else X i)

@[simp]
theorem negatePoint_negatePoint {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) :
    negatePoint s (negatePoint s x) = x := by
  funext i
  simp only [negatePoint]
  cases s i <;> simp

theorem negatePoint_involutive {n : ℕ} (s : Fin n → Bool) :
    Involutive (negatePoint s) :=
  negatePoint_negatePoint s

@[simp]
theorem mem_negateCell {n : ℕ} {s : Fin n → Bool} {E : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ negateCell s E ↔ negatePoint s x ∈ E := by
  rfl

@[simp]
theorem negateCell_negateCell {n : ℕ} (s : Fin n → Bool) (E : Set (Fin n → ℝ)) :
    negateCell s (negateCell s E) = E := by
  ext x
  simp [negateCell]

theorem negateCell_injective {n : ℕ} (s : Fin n → Bool) :
    Injective (negateCell s) :=
  LeftInverse.injective (negateCell_negateCell s)

@[simp]
theorem negateCAD_negateCAD {n : ℕ} (s : Fin n → Bool) (𝒞 : Set (Set (Fin n → ℝ))) :
    negateCAD s (negateCAD s 𝒞) = 𝒞 := by
  ext E
  simp only [negateCAD, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨E', hE', rfl⟩, rfl⟩
    simpa using hE'
  · intro hE
    exact ⟨negateCell s E, ⟨E, hE, rfl⟩, negateCell_negateCell s E⟩

theorem ncard_negateCAD {n : ℕ} (s : Fin n → Bool) (𝒞 : Set (Set (Fin n → ℝ))) :
    (negateCAD s 𝒞).ncard = 𝒞.ncard :=
  Set.ncard_image_of_injective 𝒞 (negateCell_injective s)

@[simp]
theorem eval_negatePolyHom {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (negatePolyHom s p) = eval (negatePoint s x) p := by
  have hcomp :
      (aeval x).comp (negatePolyHom s) = aeval (negatePoint s x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, negatePolyHom, aeval_X, negatePoint]
    cases hs : s i <;> simp
  have h := AlgHom.congr_fun hcomp p
  simp only [AlgHom.comp_apply] at h
  exact h

@[simp]
theorem negatePolyHom_X {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    negatePolyHom s (X i) = if s i then -(X i : MvPolynomial (Fin n) ℝ) else X i := by
  simp [negatePolyHom]

theorem negatePolyHom_comp_self {n : ℕ} (s : Fin n → Bool) :
    (negatePolyHom s).comp (negatePolyHom s) = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, negatePolyHom, aeval_X]
  cases hs : s i <;> simp [hs]

/-- `negatePolyHom s` packaged as an algebra equivalence (involution). -/
noncomputable def negatePolyEquiv {n : ℕ} (s : Fin n → Bool) :
    MvPolynomial (Fin n) ℝ ≃ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  AlgEquiv.ofAlgHom (negatePolyHom s) (negatePolyHom s)
    (negatePolyHom_comp_self s) (negatePolyHom_comp_self s)

/-- The action of a coordinate sign mask `s` on a finite set of real polynomials. -/
noncomputable def negatePolySet {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) : Finset (MvPolynomial (Fin n) ℝ) :=
  F.map (negatePolyEquiv s).toEquiv.toEmbedding

@[simp]
theorem mem_negatePolySet {n : ℕ} {s : Fin n → Bool}
    {F : Finset (MvPolynomial (Fin n) ℝ)} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ negatePolySet s F ↔ ∃ q ∈ F, negatePolyHom s q = p := by
  simp only [negatePolySet, Finset.mem_map, Equiv.coe_toEmbedding]
  rfl

@[simp]
theorem card_negatePolySet {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    (negatePolySet s F).card = F.card :=
  Finset.card_map _

/-- The underlying multiset of `negatePolySet s F` is the mapped multiset of `F`. -/
theorem negatePolySet_val {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    (negatePolySet s F).val = F.val.map (negatePolyHom s) := by
  simp only [negatePolySet, Finset.map_val]
  rfl

/-- Sign multiplier `∏ i, (if s i then -1 else 1) ^ (m i)` applied to monomial `m` under
coordinate sign mask `s`. -/
def signFactor {n : ℕ} (s : Fin n → Bool) (m : Fin n →₀ ℕ) : ℝ :=
  ∏ i : Fin n, (if s i then (-1 : ℝ) else 1) ^ (m i)

theorem signFactor_ne_zero {n : ℕ} (s : Fin n → Bool) (m : Fin n →₀ ℕ) :
    signFactor s m ≠ 0 := by
  unfold signFactor
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  cases s i <;> simp

private theorem negatePolyHom_monomial {n : ℕ} (s : Fin n → Bool) (d : Fin n →₀ ℕ) (c : ℝ) :
    negatePolyHom s (monomial d c) = monomial d (c * signFactor s d) := by
  have h1 : ∀ i : Fin n,
      (if s i then -(X i : MvPolynomial (Fin n) ℝ) else X i) ^ (d i) =
        C ((if s i then (-1 : ℝ) else 1) ^ (d i)) * (X i : MvPolynomial (Fin n) ℝ) ^ (d i) := by
    intro i
    cases s i
    · simp
    · simp only [↓reduceIte]
      have hneg : -(X i : MvPolynomial (Fin n) ℝ) = C (-1 : ℝ) * X i := by simp
      rw [hneg, mul_pow, map_pow]
  have h2 : d.prod (fun i k ↦ (if s i then -(X i : MvPolynomial (Fin n) ℝ) else X i) ^ k) =
      C (signFactor s d) * d.prod (fun i k ↦ (X i : MvPolynomial (Fin n) ℝ) ^ k) := by
    have hmul :
        d.prod (fun i k ↦ (if s i then -(X i : MvPolynomial (Fin n) ℝ) else X i) ^ k) =
        ∏ i ∈ d.support,
          (C ((if s i then (-1 : ℝ) else 1) ^ (d i)) * (X i : MvPolynomial (Fin n) ℝ) ^ (d i)) :=
      Finset.prod_congr rfl fun i _ ↦ h1 i
    rw [hmul, Finset.prod_mul_distrib, ← map_prod]
    have hsf : ∏ i ∈ d.support, (if s i then (-1 : ℝ) else 1) ^ (d i) = signFactor s d := by
      unfold signFactor
      refine Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ ?_
      have hdi : d i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hdi]
    rw [hsf]
    rfl
  rw [negatePolyHom, aeval_monomial, h2, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
    monomial_eq]

/-- Negating variables scales each monomial coefficient by `signFactor s m ∈ {-1, 1}`. -/
theorem coeff_negatePolyHom {n : ℕ} (s : Fin n → Bool) (p : MvPolynomial (Fin n) ℝ)
    (m : Fin n →₀ ℕ) :
    (negatePolyHom s p).coeff m = p.coeff m * signFactor s m := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    classical
    rw [negatePolyHom_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_mul]

/-- Substituting any subset of variables with their negatives preserves the monomial support of
every polynomial identically. -/
theorem support_negatePolyHom {n : ℕ} (s : Fin n → Bool) (p : MvPolynomial (Fin n) ℝ) :
    (negatePolyHom s p).support = p.support := by
  ext m
  simp only [mem_support_iff, coeff_negatePolyHom]
  exact mul_ne_zero_iff_right (signFactor_ne_zero s m)

@[simp]
theorem negatePolySet_negatePolySet {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    negatePolySet s (negatePolySet s F) = F := by
  ext p
  simp only [mem_negatePolySet]
  constructor
  · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
    have hcomp : negatePolyHom s (negatePolyHom s q) = q :=
      AlgHom.congr_fun (negatePolyHom_comp_self s) q
    rwa [hcomp]
  · intro hp
    refine ⟨negatePolyHom s p, ⟨p, hp, rfl⟩, ?_⟩
    exact AlgHom.congr_fun (negatePolyHom_comp_self s) p

private theorem continuous_negatePoint {n : ℕ} (s : Fin n → Bool) :
    Continuous (negatePoint s) := by
  refine continuous_pi fun i ↦ ?_
  simp only [negatePoint]
  cases s i
  · exact continuous_apply i
  · exact (continuous_apply i).neg

private theorem isSemialgebraic_negateCell {n : ℕ} (s : Fin n → Bool)
    {E : Set (Fin n → ℝ)} (hE : IsSemialgebraic E) :
    IsSemialgebraic (negateCell s E) := by
  have hfun : (fun x : Fin n → ℝ ↦ fun i ↦ eval x (if s i then -(X i) else X i)) =
      negatePoint s := by
    funext x i
    simp only [negatePoint]
    cases s i <;> simp
  change IsSemialgebraic (negatePoint s ⁻¹' E)
  rw [← hfun]
  exact hE.preimage_eval _

private theorem negatePoint_cons {n : ℕ} (s : Fin (n + 1) → Bool) (y : Fin (n + 1) → ℝ) :
    negatePoint s y =
      Fin.cons (if s 0 then -y 0 else y 0) (negatePoint (Fin.tail s) (Fin.tail y)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [negatePoint]
  · intro j
    rfl

private theorem fin_rev_castSucc_lt_iff {k : ℕ} (r : Fin k) (j : Fin (k + 1)) :
    r.rev.castSucc < j ↔ j.rev ≤ r.castSucc := by
  simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_rev]
  omega

private theorem fin_le_rev_castSucc_iff {k : ℕ} (r : Fin k) (j : Fin (k + 1)) :
    j ≤ r.rev.castSucc ↔ r.castSucc < j.rev := by
  simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_rev]
  omega

private theorem isSemialgebraicStack_negate_false {n k : ℕ} (s : Fin (n + 1) → Bool)
    (hs0 : s 0 = false) {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : IsSemialgebraicStack C θ) :
    let C' := negateCell (Fin.tail s) C
    let θ' : Fin k → C' → ℝ := fun i x ↦ θ i ⟨negatePoint (Fin.tail s) x.1, x.2⟩
    IsSemialgebraicStack C' θ' ∧ stackCells C' θ' = negateCell s '' stackCells C θ := by
  intro C' θ'
  have hmap : (fun y : Fin (n + 1) → ℝ ↦
      Fin.cons (y 0) (negatePoint (Fin.tail s) (Fin.tail y))) = negatePoint s := by
    funext y
    rw [negatePoint_cons s y, hs0]
    simp
  have hsec (i : Fin k) :
      cylinder C' '' sectionSet θ' i = negateCell s (cylinder C '' sectionSet θ i) := by
    dsimp only [C', θ', negateCell]
    rw [image_cylinder_sectionSet_comp θ (negatePoint (Fin.tail s)) i, hmap]
  have hsect (j : Fin (k + 1)) :
      cylinder C' '' sectorSet θ' j = negateCell s (cylinder C '' sectorSet θ j) := by
    dsimp only [C', θ', negateCell]
    rw [image_cylinder_sectorSet_comp θ (negatePoint (Fin.tail s)) j, hmap]
  have hcont : Continuous (fun x : C' ↦ (⟨negatePoint (Fin.tail s) x.1, x.2⟩ : C)) :=
    ((continuous_negatePoint (Fin.tail s)).comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨fun i ↦ (hθ.continuous i).comp hcont, fun x ↦ hθ.strictMono _,
    fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · rw [hsec]
    exact isSemialgebraic_negateCell s (hθ.isSemialgebraic_sectionSet i)
  · rw [hsect]
    exact isSemialgebraic_negateCell s (hθ.isSemialgebraic_sectorSet j)
  · dsimp only [C', θ', negateCell]
    rw [stackCells_comp θ (negatePoint (Fin.tail s)), hmap]
    rfl

private theorem isSemialgebraicStack_negate_true {n k : ℕ} (s : Fin (n + 1) → Bool)
    (hs0 : s 0 = true) {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : IsSemialgebraicStack C θ) :
    let C' := negateCell (Fin.tail s) C
    let θ' : Fin k → C' → ℝ := fun i x ↦ -θ i.rev ⟨negatePoint (Fin.tail s) x.1, x.2⟩
    IsSemialgebraicStack C' θ' ∧ stackCells C' θ' = negateCell s '' stackCells C θ := by
  intro C' θ'
  have htail (y : Fin (n + 1) → ℝ) :
      Fin.tail (negatePoint s y) = negatePoint (Fin.tail s) (Fin.tail y) := by
    rw [negatePoint_cons s y, Fin.tail_cons]
  have hzero (y : Fin (n + 1) → ℝ) : (negatePoint s y) 0 = -y 0 := by
    simp [negatePoint, hs0]
  have hsec (i : Fin k) :
      cylinder C' '' sectionSet θ' i = negateCell s (cylinder C '' sectionSet θ i.rev) := by
    ext y
    simp only [mem_image_cylinder, mem_sectionSet, mem_negateCell, htail, hzero, C', θ']
    refine exists_congr fun _ ↦ ?_
    constructor <;> intro h <;> linarith
  have hsect (j : Fin (k + 1)) :
      cylinder C' '' sectorSet θ' j = negateCell s (cylinder C '' sectorSet θ j.rev) := by
    ext y
    simp only [mem_image_cylinder, mem_sectorSet, mem_negateCell, htail, hzero, C', θ']
    refine exists_congr fun _ ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have := h2 r.rev (by simpa [Fin.rev_rev] using (fin_le_rev_castSucc_iff r j).mpr hr)
        simpa [Fin.rev_rev] using lt_neg.mp this
      · have := h1 r.rev (by simpa [Fin.rev_rev] using (fin_rev_castSucc_lt_iff r j).mpr hr)
        simpa [Fin.rev_rev] using neg_lt.mp this
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi' : j.rev ≤ i.rev.castSucc :=
          (fin_rev_castSucc_lt_iff i.rev j).mp (by simpa [Fin.rev_rev] using hi)
        exact neg_lt.mp (h2 i.rev hi')
      · have hi' : i.rev.castSucc < j.rev :=
          (fin_le_rev_castSucc_iff i.rev j).mp (by simpa [Fin.rev_rev] using hi)
        exact lt_neg.mp (h1 i.rev hi')
  have hcont : Continuous (fun x : C' ↦ (⟨negatePoint (Fin.tail s) x.1, x.2⟩ : C)) :=
    ((continuous_negatePoint (Fin.tail s)).comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨fun i ↦ ((hθ.continuous i.rev).comp hcont).neg,
    fun x i₁ i₂ hlt ↦ neg_lt_neg (hθ.strictMono _ (Fin.rev_strictAnti hlt)),
    fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · rw [hsec]
    exact isSemialgebraic_negateCell s (hθ.isSemialgebraic_sectionSet i.rev)
  · rw [hsect]
    exact isSemialgebraic_negateCell s (hθ.isSemialgebraic_sectorSet j.rev)
  · ext E
    simp only [mem_stackCells, Set.mem_image]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨cylinder C '' sectionSet θ i.rev, Or.inl ⟨i.rev, rfl⟩, (hsec i).symm⟩
      · exact ⟨cylinder C '' sectorSet θ j.rev, Or.inr ⟨j.rev, rfl⟩, (hsect j).symm⟩
    · rintro ⟨_, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · refine Or.inl ⟨i.rev, ?_⟩
        simpa [Fin.rev_rev] using hsec i.rev
      · refine Or.inr ⟨j.rev, ?_⟩
        simpa [Fin.rev_rev] using hsect j.rev

/-- Coordinate sign reflections preserve `TauCeti.IsCAD` for any sign mask `s`. -/
theorem isCAD_negateCAD {n : ℕ} (s : Fin n → Bool) {𝒞 : Set (Set (Fin n → ℝ))}
    (h𝒞 : IsCAD n 𝒞) : IsCAD n (negateCAD s 𝒞) := by
  induction h𝒞 with
  | zero =>
    have h0 : negateCAD s ({univ} : Set (Set (Fin 0 → ℝ))) = {univ} := by
      ext E
      simp [negateCAD, negateCell]
    rw [h0]
    exact .zero
  | @succ m 𝒟 k θ h𝒟 hstack ih =>
    classical
    let s' := Fin.tail s
    have h𝒟' : IsCAD m (negateCAD s' 𝒟) := ih s'
    have hcell : ∀ C' ∈ negateCAD s' 𝒟,
        ∃ k', ∃ θ' : Fin k' → C' → ℝ, IsSemialgebraicStack C' θ' ∧
          stackCells C' θ' = negateCell s '' stackCells (negateCell s' C')
            (θ (negateCell s' C')) := by
      rintro C' ⟨C, hC, rfl⟩
      rw [negateCell_negateCell]
      cases hs0 : s 0 with
      | false =>
        obtain ⟨h1, h2⟩ := isSemialgebraicStack_negate_false s hs0 (hstack C hC)
        exact ⟨k C, _, h1, h2⟩
      | true =>
        obtain ⟨h1, h2⟩ := isSemialgebraicStack_negate_true s hs0 (hstack C hC)
        exact ⟨k C, _, h1, h2⟩
    have hex : ∀ C' : Set (Fin m → ℝ),
        ∃ k', ∃ θ' : Fin k' → C' → ℝ, C' ∈ negateCAD s' 𝒟 →
          IsSemialgebraicStack C' θ' ∧
            stackCells C' θ' = negateCell s '' stackCells (negateCell s' C')
              (θ (negateCell s' C')) := by
      intro C'
      by_cases hC' : C' ∈ negateCAD s' 𝒟
      · obtain ⟨k', θ', h⟩ := hcell C' hC'
        exact ⟨k', θ', fun _ ↦ h⟩
      · exact ⟨0, Fin.elim0, fun h ↦ (hC' h).elim⟩
    choose k' θ' hθ' using hex
    have hcad := IsCAD.succ k' θ' h𝒟' (fun C' hC' ↦ (hθ' C' hC').1)
    convert hcad using 1
    ext E
    simp only [negateCAD, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨E₀, ⟨C, hC, hE₀⟩, rfl⟩
      refine ⟨negateCell s' C, ⟨C, hC, rfl⟩, ?_⟩
      rw [(hθ' (negateCell s' C) ⟨C, hC, rfl⟩).2, negateCell_negateCell]
      exact ⟨E₀, hE₀, rfl⟩
    · rintro ⟨C', ⟨C, hC, rfl⟩, hE⟩
      rw [(hθ' (negateCell s' C) ⟨C, hC, rfl⟩).2, negateCell_negateCell] at hE
      rcases hE with ⟨E₀, hE₀, rfl⟩
      exact ⟨E₀, ⟨C, hC, hE₀⟩, rfl⟩

private theorem renameCell_negateCell {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (E : Set (Fin n → ℝ)) :
    renameCell π⁻¹ (negateCell s E) = negateCell (s ∘ π) (renameCell π⁻¹ E) := by
  ext y
  simp only [mem_renameCell, mem_negateCell]
  have hcomp : negatePoint s (y ∘ ⇑π⁻¹) = negatePoint (s ∘ π) y ∘ ⇑π⁻¹ := by
    funext i
    simp [negatePoint]
  rw [hcomp]

private theorem renameCAD_negateCAD {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (𝒞 : Set (Set (Fin n → ℝ))) :
    renameCAD π⁻¹ (negateCAD s 𝒞) = negateCAD (s ∘ π) (renameCAD π⁻¹ 𝒞) := by
  simp only [renameCAD, negateCAD, ← Set.image_comp]
  congr 1
  funext E
  exact renameCell_negateCell π s E

/-- Coordinate sign reflections preserve `IsCADForOrdering` for the *same* variable ordering `π`. -/
theorem isCADForOrdering_negate_iff {n : ℕ} (s : Fin n → Bool) (π : VariableOrdering n)
    (𝒞 : Set (Set (Fin n → ℝ))) :
    IsCADForOrdering n π (negateCAD s 𝒞) ↔ IsCADForOrdering n π 𝒞 := by
  constructor
  · intro h
    have h' : IsCAD n (negateCAD (s ∘ π) (renameCAD π⁻¹ (negateCAD s 𝒞))) :=
      isCAD_negateCAD (s ∘ π) h
    rw [renameCAD_negateCAD, negateCAD_negateCAD] at h'
    exact h'
  · intro h
    simpa only [IsCADForOrdering, renameCAD_negateCAD] using isCAD_negateCAD (s ∘ π) h

theorem signInvariant_eval_negate_iff {n : ℕ} (s : Fin n → Bool)
    (f : MvPolynomial (Fin n) ℝ) (E : Set (Fin n → ℝ)) :
    SignInvariant (fun x ↦ eval x (negatePolyHom s f)) (negateCell s E) ↔
      SignInvariant (fun x ↦ eval x f) E := by
  simp only [signInvariant_def]
  constructor
  · intro h x hx y hy
    have hxy := h (negatePoint s x) (by simpa [negateCell] using hx)
      (negatePoint s y) (by simpa [negateCell] using hy)
    simpa [eval_negatePolyHom, negatePoint_negatePoint] using hxy
  · intro h x hx y hy
    simpa [eval_negatePolyHom] using h (negatePoint s x) hx (negatePoint s y) hy

/-- **Variable-negation symmetry of adapted CADs** (`arXiv:2307.06984`, Section 5.3):
substituting any subset of variables with their negatives preserves adapted CADs for the *same*
variable ordering `π`, without requiring any re-labelling. -/
theorem isAdaptedCAD_negate_iff {n : ℕ} (s : Fin n → Bool) (π : VariableOrdering n)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (𝒞 : Set (Set (Fin n → ℝ))) :
    IsAdaptedCAD n π (negatePolySet s F) (negateCAD s 𝒞) ↔ IsAdaptedCAD n π F 𝒞 := by
  simp only [IsAdaptedCAD, isCADForOrdering_negate_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h f hf E hE
    have h' := h (negatePolyHom s f) (mem_negatePolySet.mpr ⟨f, hf, rfl⟩)
      (negateCell s E) ⟨E, hE, rfl⟩
    exact (signInvariant_eval_negate_iff s f E).mp h'
  · rintro h g hg E' ⟨E, hE, rfl⟩
    rcases mem_negatePolySet.mp hg with ⟨f, hf, rfl⟩
    exact (signInvariant_eval_negate_iff s f E).mpr (h f hf E hE)

/-! ### Minimum CAD cell count and optimal variable orderings -/

/-- The minimum number of cells in an adapted CAD for `F` under variable ordering `π`. -/
noncomputable def minCADCells {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (π : VariableOrdering n) : ℕ :=
  sInf {m : ℕ | ∃ 𝒞, IsAdaptedCAD n π F 𝒞 ∧ 𝒞.ncard = m}

/-- The minimum CAD cell count is attained by an adapted CAD. -/
theorem exists_isAdaptedCAD_ncard_eq_minCADCells {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    ∃ 𝒞, IsAdaptedCAD n π F 𝒞 ∧ 𝒞.ncard = minCADCells F π := by
  obtain ⟨𝒞₀, h𝒞₀⟩ := exists_isAdaptedCAD π F
  have hne : {m : ℕ | ∃ 𝒞, IsAdaptedCAD n π F 𝒞 ∧ 𝒞.ncard = m}.Nonempty :=
    ⟨𝒞₀.ncard, 𝒞₀, h𝒞₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every adapted CAD has at least `minCADCells F π` cells. -/
theorem minCADCells_le_ncard {n : ℕ} {F : Finset (MvPolynomial (Fin n) ℝ)}
    {π : VariableOrdering n} {𝒞 : Set (Set (Fin n → ℝ))} (h𝒞 : IsAdaptedCAD n π F 𝒞) :
    minCADCells F π ≤ 𝒞.ncard :=
  Nat.sInf_le ⟨𝒞, h𝒞, rfl⟩

/-- Every adapted CAD has at least one cell, so `1 ≤ minCADCells F π`. -/
theorem one_le_minCADCells {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℝ))
    (π : VariableOrdering n) : 1 ≤ minCADCells F π := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isAdaptedCAD_ncard_eq_minCADCells F π
  rw [← hcard]
  exact Set.ncard_pos h𝒞.1.finite |>.mpr h𝒞.1.nonempty

/-- Renaming variables by `σ` preserves the minimum CAD cell count when the variable ordering is
updated from `π` to `σ * π`. -/
theorem minCADCells_rename {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    minCADCells (renamePolySet σ F) (σ * π) = minCADCells F π := by
  simp only [minCADCells]
  congr 1
  ext m
  constructor
  · rintro ⟨𝒞, h𝒞, rfl⟩
    refine ⟨renameCAD σ⁻¹ 𝒞, ?_, ncard_renameCAD σ⁻¹ 𝒞⟩
    have h' := (isAdaptedCAD_rename_iff σ π F (renameCAD σ⁻¹ 𝒞)).mp
    rw [renameCAD_self_inv] at h'
    exact h' h𝒞
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact ⟨renameCAD σ 𝒞, (isAdaptedCAD_rename_iff σ π F 𝒞).mpr h𝒞, ncard_renameCAD σ 𝒞⟩

/-- Negating any subset of variables preserves the minimum CAD cell count for the *same* variable
ordering `π`. -/
theorem minCADCells_negate {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    minCADCells (negatePolySet s F) π = minCADCells F π := by
  simp only [minCADCells]
  congr 1
  ext m
  constructor
  · rintro ⟨𝒞, h𝒞, rfl⟩
    refine ⟨negateCAD s 𝒞, ?_, ncard_negateCAD s 𝒞⟩
    have h' := (isAdaptedCAD_negate_iff s π F (negateCAD s 𝒞)).mp
    rw [negateCAD_negateCAD] at h'
    exact h' h𝒞
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact ⟨negateCAD s 𝒞, (isAdaptedCAD_negate_iff s π F 𝒞).mpr h𝒞, ncard_negateCAD s 𝒞⟩

/-- A variable ordering `π` is *optimal* for polynomial set `F` with respect to a cost metric
`cost` if it minimizes `cost F π'` over all variable orderings `π'`. -/
def IsOptimalOrdering {n : ℕ} {α : Type*} [LE α]
    (cost : Finset (MvPolynomial (Fin n) ℝ) → VariableOrdering n → α)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) : Prop :=
  ∀ π' : VariableOrdering n, cost F π ≤ cost F π'

/-- For any linearly ordered cost metric on variable orderings, an optimal ordering always
exists. -/
theorem exists_isOptimalOrdering {n : ℕ} {α : Type*} [LinearOrder α]
    (cost : Finset (MvPolynomial (Fin n) ℝ) → VariableOrdering n → α)
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ π : VariableOrdering n, IsOptimalOrdering cost F π := by
  obtain ⟨π, -, hmin⟩ := Finset.exists_min_image Finset.univ (cost F) Finset.univ_nonempty
  exact ⟨π, fun π' ↦ hmin π' (Finset.mem_univ π')⟩

/-- **Equivariance of optimal variable orderings under renaming** (`arXiv:2307.06984`, Sections
1.2, 2.3 & 3.1–3.2): for any renaming-invariant cost metric, `π` is optimal for `F` iff `σ * π`
is optimal for `renamePolySet σ F`. -/
theorem isOptimalOrdering_rename_iff {n : ℕ} {α : Type*} [LE α]
    (cost : Finset (MvPolynomial (Fin n) ℝ) → VariableOrdering n → α)
    (hcost : ∀ σ F π, cost (renamePolySet σ F) (σ * π) = cost F π)
    (σ : Equiv.Perm (Fin n)) (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    IsOptimalOrdering cost (renamePolySet σ F) (σ * π) ↔ IsOptimalOrdering cost F π := by
  constructor
  · intro h π'
    have h' := h (σ * π')
    rwa [hcost, hcost] at h'
  · intro h π'
    have hπ' : π' = σ * (σ⁻¹ * π') := by simp [← mul_assoc]
    rw [hπ', hcost, hcost]
    exact h (σ⁻¹ * π')

/-- **Invariance of optimal variable orderings under variable negation** (`arXiv:2307.06984`,
Section 5.3): for any negation-invariant cost metric, `π` is optimal for `F` iff `π` is optimal
for `negatePolySet s F`. -/
theorem isOptimalOrdering_negate_iff {n : ℕ} {α : Type*} [LE α]
    (cost : Finset (MvPolynomial (Fin n) ℝ) → VariableOrdering n → α)
    (hcost : ∀ s F π, cost (negatePolySet s F) π = cost F π)
    (s : Fin n → Bool) (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    IsOptimalOrdering cost (negatePolySet s F) π ↔ IsOptimalOrdering cost F π := by
  simp only [IsOptimalOrdering, hcost]

/-- Minimum-cell optimal variable orderings transform equivariantly under variable renaming. -/
theorem isOptimalOrdering_minCADCells_rename_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    IsOptimalOrdering minCADCells (renamePolySet σ F) (σ * π) ↔
      IsOptimalOrdering minCADCells F π :=
  isOptimalOrdering_rename_iff minCADCells minCADCells_rename σ F π

/-- Minimum-cell optimal variable orderings are invariant under variable negation. -/
theorem isOptimalOrdering_minCADCells_negate_iff {n : ℕ} (s : Fin n → Bool)
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : VariableOrdering n) :
    IsOptimalOrdering minCADCells (negatePolySet s F) π ↔
      IsOptimalOrdering minCADCells F π :=
  isOptimalOrdering_negate_iff minCADCells minCADCells_negate s F π

/-! ### Quantifier-block invariance and non-invariance (Section 1.1) -/

/-- Satisfiability of a real polynomial sign condition is invariant under arbitrary variable
permutations (`arXiv:2307.06984`, Section 1.1). -/
theorem satisfiable_rename_iff {n : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin n))
    (p : ι → MvPolynomial (Fin n) ℝ) (Φ : (ι → SignType) → Prop) :
    (∃ x : Fin n → ℝ, Φ fun i ↦ SignType.sign (eval x (MvPolynomial.rename σ (p i)))) ↔
      ∃ x : Fin n → ℝ, Φ fun i ↦ SignType.sign (eval x (p i)) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ σ, by simpa [MvPolynomial.eval_rename] using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ σ.symm, by simpa [MvPolynomial.eval_rename, Function.comp_assoc] using hx⟩

/-- Satisfiability of a real polynomial sign condition is invariant under coordinate sign
negations. -/
theorem satisfiable_negate_iff {n : ℕ} {ι : Type*} (s : Fin n → Bool)
    (p : ι → MvPolynomial (Fin n) ℝ) (Φ : (ι → SignType) → Prop) :
    (∃ x : Fin n → ℝ, Φ fun i ↦ SignType.sign (eval x (negatePolyHom s (p i)))) ↔
      ∃ x : Fin n → ℝ, Φ fun i ↦ SignType.sign (eval x (p i)) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨negatePoint s x, by simpa [eval_negatePolyHom] using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨negatePoint s x, by simpa [eval_negatePolyHom, negatePoint_negatePoint] using hx⟩

/-- Within a homogeneous existential quantifier block, permuting variables preserves truth
(`arXiv:2307.06984`, Section 1.1). -/
theorem exists_block_perm_iff {ι : Type*} (σ : Equiv.Perm ι) (P : (ι → ℝ) → Prop) :
    (∃ x : ι → ℝ, P (x ∘ σ)) ↔ ∃ x : ι → ℝ, P x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ σ, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x ∘ σ.symm, by simpa [Function.comp_assoc] using hx⟩

/-- Within a homogeneous universal quantifier block, permuting variables preserves truth
(`arXiv:2307.06984`, Section 1.1). -/
theorem forall_block_perm_iff {ι : Type*} (σ : Equiv.Perm ι) (P : (ι → ℝ) → Prop) :
    (∀ x : ι → ℝ, P (x ∘ σ)) ↔ ∀ x : ι → ℝ, P x := by
  constructor
  · intro h x
    simpa [Function.comp_assoc] using h (x ∘ σ.symm)
  · intro h x
    exact h (x ∘ σ)

/-- Within a two-block prenex formula `∃ x, ∀ y, P x y`, permuting variables independently inside
each quantifier block preserves truth. -/
theorem exists_forall_block_perm_iff {ι κ : Type*} (σ : Equiv.Perm ι) (τ : Equiv.Perm κ)
    (P : (ι → ℝ) → (κ → ℝ) → Prop) :
    (∃ x : ι → ℝ, ∀ y : κ → ℝ, P (x ∘ σ) (y ∘ τ)) ↔ ∃ x : ι → ℝ, ∀ y : κ → ℝ, P x y := by
  rw [exists_block_perm_iff σ (fun x ↦ ∀ y : κ → ℝ, P x (y ∘ τ))]
  exact exists_congr fun x ↦ forall_block_perm_iff τ (P x)

/-- Swapping variables across *different* quantifiers (`∀ x ∃ y` vs `∃ y ∀ x`) changes the truth
value of polynomial constraints in general, as illustrated by `x - y = 0` (`arXiv:2307.06984`,
Section 1.1). -/
theorem heterogeneous_quantifier_swap_not_equiv :
    let p : MvPolynomial (Fin 2) ℝ := X 0 - X 1
    (∀ x : ℝ, ∃ y : ℝ, eval ![x, y] p = 0) ∧ ¬ (∃ y : ℝ, ∀ x : ℝ, eval ![x, y] p = 0) := by
  refine ⟨fun x ↦ ⟨x, ?_⟩, ?_⟩
  · simp [sub_self]
  · rintro ⟨y, hy⟩
    have h := hy (y + 1)
    simp at h

/-! ### Table 1: The six variable orderings of three variables (Section 2.3) -/

/-- The number of variable orderings of `n` variables is `n!`. -/
theorem card_variableOrdering (n : ℕ) : Fintype.card (VariableOrdering n) = Nat.factorial n := by
  simpa [VariableOrdering] using Fintype.card_perm (α := Fin n)

/-- For sets of polynomials in three variables, there are six possible variable orderings
(`arXiv:2307.06984`, Section 2.3). -/
theorem card_variableOrdering_three : Fintype.card (VariableOrdering 3) = 6 := by
  rw [card_variableOrdering]
  decide

/-- Auxiliary map listing the six three-variable orderings of Table 1 (`arXiv:2307.06984`,
Section 2.3, `main.tex:179-193`):
- `0`: `x₁ ≻ x₂ ≻ x₃`
- `1`: `x₁ ≻ x₃ ≻ x₂`
- `2`: `x₂ ≻ x₁ ≻ x₃`
- `3`: `x₂ ≻ x₃ ≻ x₁`
- `4`: `x₃ ≻ x₁ ≻ x₂`
- `5`: `x₃ ≻ x₂ ≻ x₁` -/
def orderingOfFin6Fun : Fin 6 → VariableOrdering 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Equiv.swap 1 2
  | ⟨2, _⟩ => Equiv.swap 0 1
  | ⟨3, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
  | ⟨4, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
  | ⟨5, _⟩ => Equiv.swap 0 2

/-- Inverse lookup assigning each three-variable ordering its Table 1 index in `Fin 6`. -/
def fin6OfOrderingFun (π : VariableOrdering 3) : Fin 6 :=
  match π 0, π 1 with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 2 => 3
  | 2, 0 => 4
  | _, _ => 5

/-- The canonical bijection between `Fin 6` and the six variable orderings of three variables in
Table 1 (`arXiv:2307.06984`, Section 2.3). -/
def orderingOfFin6 : Fin 6 ≃ VariableOrdering 3 where
  toFun := orderingOfFin6Fun
  invFun := fin6OfOrderingFun
  left_inv := by decide
  right_inv := by decide

@[simp]
theorem orderingOfFin6_zero : orderingOfFin6 0 = 1 := by
  rfl

@[simp]
theorem orderingOfFin6_one : orderingOfFin6 1 = Equiv.swap 1 2 := by
  rfl

@[simp]
theorem orderingOfFin6_two : orderingOfFin6 2 = Equiv.swap 0 1 := by
  rfl

@[simp]
theorem orderingOfFin6_five : orderingOfFin6 5 = Equiv.swap 0 2 := by
  rfl

/-- Verifies the exact variable-position lists of all six rows of Table 1. -/
theorem orderingOfFin6_table :
    (orderingOfFin6 0 0, orderingOfFin6 0 1, orderingOfFin6 0 2) = (0, 1, 2) ∧
    (orderingOfFin6 1 0, orderingOfFin6 1 1, orderingOfFin6 1 2) = (0, 2, 1) ∧
    (orderingOfFin6 2 0, orderingOfFin6 2 1, orderingOfFin6 2 2) = (1, 0, 2) ∧
    (orderingOfFin6 3 0, orderingOfFin6 3 1, orderingOfFin6 3 2) = (1, 2, 0) ∧
    (orderingOfFin6 4 0, orderingOfFin6 4 1, orderingOfFin6 4 2) = (2, 0, 1) ∧
    (orderingOfFin6 5 0, orderingOfFin6 5 1, orderingOfFin6 5 2) = (2, 1, 0) := by
  decide

end Papers.arxiv_2307_06984
