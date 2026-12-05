module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiden A Bruen, "The Extension of the
   Desargues Theorem, the Converse, Symmetry and Enumeration", arXiv:2302.03243v1,
   https://arxiv.org/abs/2302.03243v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.NormNum

/-!
# Projective Dimension, Simplexes, Duality, and Perspectivity Foundations

Coordinate-free foundations for Section 2 (and the perspectivity predicates used in Sections 3, 8,
and 12) of Aiden A. Bruen, *"The Extension of the Desargues Theorem, the Converse, Symmetry and
Enumeration"* (`arXiv:2302.03243v1`), over arbitrary division rings `K` (and fields `K` for dual
reciprocity) on canonical projective spaces `ℙ K V` and `Projectivization.Subspace K V` under
standard Lean axioms.

## Main declarations

* `projDim`: projective dimension `(Module.finrank K L.submodule : ℤ) - 1`, with Grassmann's
  identity `projDim_sup_add_projDim_inf_eq` and finite-dimensional duality
  `projDim_dualAnnihilator`.
* `IsSimplex`, `simplexSubspan`, `simplexFace`: `n`-simplexes in `ℙ K V`, subspan Boolean-lattice
  API, face intersection dimension formula, and field-level polarity reciprocity
  `IsSimplex.dualSimplex`.
* `DisjointSimplexes`, `InPerspectiveFromPoint`, `InPerspectiveFromHyperplane`: vertex and
  hyperplane perspectivity for simplexes sharing no points or faces, together with dual face
  reciprocity `inPerspectiveFromPoint_iff_dualSimplex_face_le`.

## Source correspondence

Citing `BruenDesarguesExtension.tex`:

* Section 2: `projDim`, `projDim_sup_add_projDim_inf_eq`,
  `projDim_sup_eq`, `projDim_dualAnnihilator`, `IsSimplex`, `simplexSubspan`, `simplexFace`,
  `IsSimplex.projDim_simplexSubspan`, `IsSimplex.projDim_iInf_simplexFace`,
  `IsSimplex.dualSimplex`, `IsSimplex.simplexSubspan_dualSimplex`.
* Section 3: `DisjointSimplexes`, `InPerspectiveFromPoint`,
  `InPerspectiveFromPoint.edge_inter_nonempty`.
* Section 8 (, Definition 8.1): `InPerspectiveFromHyperplane`.

## Formalization Notes

None in Section 2; statement discrepancies in later sections are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_03243

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### Projective Dimension and Grassmann's Formula -/

section ProjectiveDimension

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The projective dimension `(Module.finrank K L.submodule : ℤ) - 1` of a projective subspace
`L : Projectivization.Subspace K V`. -/
noncomputable def projDim (L : Projectivization.Subspace K V) : ℤ :=
  (Module.finrank K L.submodule : ℤ) - 1

/-- Definitional unfolding of `projDim`. -/
theorem projDim_def (L : Projectivization.Subspace K V) :
    projDim L = (Module.finrank K L.submodule : ℤ) - 1 := by rfl

/-- The empty projective subspace `⊥` has projective dimension `-1`. -/
@[simp, grind =] theorem projDim_bot : projDim (⊥ : Projectivization.Subspace K V) = -1 := by
  rw [projDim_def, Projectivization.Subspace.submodule.map_bot, finrank_bot]; norm_num

/-- Every projective point spans a subspace of projective dimension `0`. -/
@[simp, grind =] theorem projDim_span_singleton (p : ℙ K V) :
    projDim (Projectivization.Subspace.span {p}) = 0 := by
  rw [projDim_def, Projectivization.Subspace.submodule_span_singleton,
    Projectivization.finrank_submodule]; norm_num

/-- The self-join `joinLine p p` has projective dimension `0`. -/
theorem projDim_joinLine_self (p : ℙ K V) : projDim (joinLine p p) = 0 := by
  rw [joinLine_self, projDim_span_singleton]

/-- The projective line joining two distinct points `p ≠ q` has projective dimension `1`. -/
theorem projDim_joinLine_of_ne {p q : ℙ K V} (hpq : p ≠ q) : projDim (joinLine p q) = 1 := by
  rw [projDim_def, finrank_submodule_joinLine_eq_two_iff.mpr hpq]; norm_num

/-- A finite-dimensional projective subspace has dimension `-1` if and only if it is `⊥`. -/
theorem projDim_eq_neg_one_iff (L : Projectivization.Subspace K V)
    [Module.Finite K L.submodule] : projDim L = -1 ↔ L = ⊥ := by
  rw [projDim_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule.map_bot]
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Every nonempty finite-dimensional projective subspace has nonnegative projective dimension. -/
theorem projDim_nonneg_of_ne_bot {L : Projectivization.Subspace K V}
    [Module.Finite K L.submodule] (hL : L ≠ ⊥) : 0 ≤ projDim L := by
  rw [projDim_def]
  have h0 : Module.finrank K L.submodule ≠ 0 := fun h ↦
    hL ((projDim_eq_neg_one_iff L).mp (by rw [projDim_def, h]; norm_num))
  omega

/-- Monotonicity of `projDim` under inclusion when the ambient subspace is finite-dimensional. -/
theorem projDim_mono {L M : Projectivization.Subspace K V} [Module.Finite K M.submodule]
    (h : L ≤ M) : projDim L ≤ projDim M := by
  have hle := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone h)
  rw [projDim_def, projDim_def]; omega

/-- Strict monotonicity of `projDim` under strict inclusion when `M.submodule` is
finite-dimensional. -/
theorem projDim_lt_of_lt {L M : Projectivization.Subspace K V} [Module.Finite K M.submodule]
    (h : L < M) : projDim L < projDim M := by
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (Projectivization.Subspace.submodule.strictMono h)
  rw [projDim_def, projDim_def]; omega

/-- **Projective Grassmann formula** (additive form). -/
theorem projDim_sup_add_projDim_inf_eq (L M : Projectivization.Subspace K V)
    [Module.Finite K L.submodule] [Module.Finite K M.submodule] :
    projDim (L ⊔ M) + projDim (L ⊓ M) = projDim L + projDim M := by
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L M
  simp only [projDim_def]; omega

/-- **Projective Grassmann formula** (subtraction form). -/
theorem projDim_sup_eq (L M : Projectivization.Subspace K V)
    [Module.Finite K L.submodule] [Module.Finite K M.submodule] :
    projDim (L ⊔ M) = projDim L + projDim M - projDim (L ⊓ M) := by
  have h := projDim_sup_add_projDim_inf_eq L M; omega

/-- Two skew projective lines (`projDim L = 1`, `projDim M = 1`, `L ⊓ M = ⊥`) span a `3`-space
(`projDim (L ⊔ M) = 3`). -/
theorem projDim_sup_eq_three_of_skew_lines {L M : Projectivization.Subspace K V}
    (hL : projDim L = 1) (hM : projDim M = 1) (hskew : L ⊓ M = ⊥) :
    projDim (L ⊔ M) = 3 := by
  have hLf : Module.Finite K L.submodule :=
    Module.finite_of_finrank_eq_succ (by rw [projDim_def] at hL; omega : _ = 2)
  have hMf : Module.Finite K M.submodule :=
    Module.finite_of_finrank_eq_succ (by rw [projDim_def] at hM; omega : _ = 2)
  rw [projDim_sup_eq, hL, hM, hskew, projDim_bot]; norm_num

/-- A hyperplane `H` (`finrank K (V ⧸ H.submodule) = 1`) has `projDim H = finrank K V - 2`. -/
theorem projDim_of_finrank_quotient_eq_one [FiniteDimensional K V]
    {H : Projectivization.Subspace K V} (hH : Module.finrank K (V ⧸ H.submodule) = 1) :
    projDim H = (Module.finrank K V : ℤ) - 2 := by
  have hq := H.submodule.finrank_quotient_add_finrank
  rw [projDim_def]; omega

/-- Projective duality dimension law: `projDim L + projDim L.dualAnnihilator = finrank F W - 2`.
-/
theorem projDim_dualAnnihilator {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (L : Projectivization.Subspace F W) :
    projDim L + projDim L.dualAnnihilator = (Module.finrank F W : ℤ) - 2 := by
  have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator L
  simp only [projDim_def]; omega

/-- Dual projective coannihilator dimension law in finite dimensions. -/
theorem projDim_dualCoannihilator {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (Λ : Projectivization.Subspace F (Module.Dual F W)) :
    projDim Λ + projDim Λ.dualCoannihilator = (Module.finrank F W : ℤ) - 2 := by
  have h := Projectivization.Subspace.finrank_submodule_add_finrank_dualCoannihilator Λ
  simp only [projDim_def]; omega

end ProjectiveDimension

/-! ### Section 2b: Simplexes, Subspans, Faces, and Duality Reciprocity -/

section SimplexBasics

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- An `n`-simplex in `ℙ K V` is an `(n + 1)`-tuple of projectively independent points spanning
`⊤`. -/
def IsSimplex {n : ℕ} (A : Fin (n + 1) → ℙ K V) : Prop :=
  Independent A ∧ Projectivization.Subspace.span (Set.range A) = ⊤

/-- Definitional unfolding of `IsSimplex`. -/
theorem isSimplex_def {n : ℕ} (A : Fin (n + 1) → ℙ K V) :
    IsSimplex A = (Independent A ∧ Projectivization.Subspace.span (Set.range A) = ⊤) := by rfl

/-- Characterization of `IsSimplex` by projective independence and spanning `⊤`. -/
@[grind =] theorem isSimplex_iff {n : ℕ} {A : Fin (n + 1) → ℙ K V} :
    IsSimplex A ↔ Independent A ∧ Projectivization.Subspace.span (Set.range A) = ⊤ := Iff.rfl

/-- The points of a simplex are projectively independent. -/
theorem IsSimplex.independent {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Independent A := hA.1

/-- The points of a simplex span `⊤`. -/
theorem IsSimplex.span_eq_top {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Projectivization.Subspace.span (Set.range A) = ⊤ := hA.2

/-- The vertices of a simplex are pairwise distinct. -/
theorem IsSimplex.injective {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Function.Injective A := fun _ _ hij ↦
  (independent_iff.mp hA.1).injective (congrArg Projectivization.rep hij)

/-- Canonical vertex representatives `(A i).rep` of a simplex `A` are `K`-linearly independent. -/
theorem IsSimplex.linearIndependent_rep {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    LinearIndependent K (fun i ↦ (A i).rep) :=
  independent_iff.mp hA.1

/-- Canonical vertex representatives `(A i).rep` of a simplex `A` span `⊤ : Submodule K V`. -/
theorem IsSimplex.span_rep_eq_top {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Submodule.span K (Set.range fun i ↦ (A i).rep) = ⊤ := by
  have hsub := congrArg Projectivization.Subspace.submodule hA.2
  rw [Projectivization.Subspace.submodule_span_eq_span_rep,
    Projectivization.Subspace.submodule.map_top, ← Set.range_comp] at hsub
  exact hsub

/-- The `K`-basis of `V` formed by the canonical representatives `(A i).rep` of a simplex `A`. -/
noncomputable def IsSimplex.basis {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Module.Basis (Fin (n + 1)) K V :=
  Module.Basis.mk hA.linearIndependent_rep hA.span_rep_eq_top.ge

/-- Evaluation of `hA.basis` at index `i` gives `(A i).rep`. -/
@[simp, grind =] theorem IsSimplex.basis_apply {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (i : Fin (n + 1)) : hA.basis i = (A i).rep :=
  Module.Basis.mk_apply hA.linearIndependent_rep hA.span_rep_eq_top.ge i

/-- If `ℙ K V` admits an `n`-simplex, then `V` is finite-dimensional over `K`. -/
theorem IsSimplex.finiteDimensional {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    FiniteDimensional K V := Module.Finite.of_basis hA.basis

/-- If `ℙ K V` admits an `n`-simplex, then `Module.finrank K V = n + 1`. -/
theorem IsSimplex.finrank_eq {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    Module.finrank K V = n + 1 := by
  rw [Module.finrank_eq_card_basis hA.basis, Fintype.card_fin]

/-- The ambient space of an `n`-simplex has projective dimension `n`. -/
theorem IsSimplex.projDim_top {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    projDim (⊤ : Projectivization.Subspace K V) = n := by
  rw [projDim_def, Projectivization.Subspace.submodule.map_top, finrank_top, hA.finrank_eq]; omega

/-- In a space of `finrank = n + 1`, an `(n + 1)`-tuple forms a simplex iff it spans `⊤`. -/
theorem isSimplex_iff_span_eq_top_of_finrank {n : ℕ}
    (hdim : Module.finrank K V = n + 1) (A : Fin (n + 1) → ℙ K V) :
    IsSimplex A ↔ Projectivization.Subspace.span (Set.range A) = ⊤ := by
  refine ⟨fun h ↦ h.2, fun hsp ↦ ⟨?_, hsp⟩⟩
  rw [independent_iff]
  have htop : ⊤ ≤ Submodule.span K (Set.range (Projectivization.rep ∘ A)) := by
    have hsub := congrArg Projectivization.Subspace.submodule hsp
    rw [Projectivization.Subspace.submodule_span_eq_span_rep,
      Projectivization.Subspace.submodule.map_top, ← Set.range_comp] at hsub
    exact hsub.ge
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop (by simp [hdim])

/-- Transport of `IsSimplex` along a `K`-linear equivalence `e : V ≃ₗ[K] W`. -/
theorem IsSimplex.mapEquiv {W : Type*} [AddCommGroup W] [Module K W]
    {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) (e : V ≃ₗ[K] W) :
    IsSimplex (Projectivization.mapEquiv e ∘ A) := by
  refine ⟨hA.1.map e.toLinearMap e.injective, ?_⟩
  have hcol := IsCollineation.mapEquiv e
  have hsp : hcol.subspaceOrderIso (Projectivization.Subspace.span (Set.range A)) =
      Projectivization.Subspace.span (Set.range (Projectivization.mapEquiv e ∘ A)) := by
    rw [hcol.subspaceOrderIso_span, ← Set.range_comp]
  rw [← hsp, hA.2, hcol.subspaceOrderIso.map_top]

/-- Reindexing a simplex by a permutation of `Fin (n + 1)` yields a simplex. -/
theorem IsSimplex.comp_equiv {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (e : Fin (n + 1) ≃ Fin (n + 1)) : IsSimplex (A ∘ e) :=
  ⟨hA.1.comp_injective e.injective,
    by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hA.2]⟩

/-- Every collineation maps a simplex to a simplex. -/
theorem IsSimplex.comp_isCollineation {L W : Type*} [DivisionRing L] [AddCommGroup W] [Module L W]
    {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) : IsSimplex (T ∘ A) := by
  refine ⟨(hT.independent_comp_iff A).mpr hA.1, ?_⟩
  rw [Set.range_comp, ← hT.subspaceOrderIso_span, hA.2, hT.subspaceOrderIso.map_top]

/-- Projective subspace spanned by the vertices `A i` for `i ∈ s`. -/
def simplexSubspan {n : ℕ} (A : Fin (n + 1) → ℙ K V) (s : Finset (Fin (n + 1))) :
    Projectivization.Subspace K V :=
  Projectivization.Subspace.span (A '' (s : Set (Fin (n + 1))))

/-- Definitional unfolding of `simplexSubspan`. -/
theorem simplexSubspan_def {n : ℕ} (A : Fin (n + 1) → ℙ K V) (s : Finset (Fin (n + 1))) :
    simplexSubspan A s = Projectivization.Subspace.span (A '' (s : Set (Fin (n + 1)))) := by rfl

/-- The subspan of the empty index set is `⊥`. -/
@[simp, grind =] theorem simplexSubspan_empty {n : ℕ} (A : Fin (n + 1) → ℙ K V) :
    simplexSubspan A ∅ = ⊥ := by simp [simplexSubspan_def]

/-- The subspan of a singleton `{i}` is `Projectivization.Subspace.span {A i}`. -/
@[simp, grind =] theorem simplexSubspan_singleton {n : ℕ} (A : Fin (n + 1) → ℙ K V)
    (i : Fin (n + 1)) : simplexSubspan A {i} = Projectivization.Subspace.span {A i} := by
  simp [simplexSubspan_def]

/-- The subspan of `{i, j}` is `joinLine (A i) (A j)`. -/
@[simp, grind =] theorem simplexSubspan_pair {n : ℕ} (A : Fin (n + 1) → ℙ K V)
    (i j : Fin (n + 1)) : simplexSubspan A {i, j} = joinLine (A i) (A j) := by
  simp [simplexSubspan_def, joinLine_def]

/-- For a simplex `A`, the subspan of `Finset.univ` is `⊤`. -/
@[simp] theorem simplexSubspan_univ {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    simplexSubspan A Finset.univ = ⊤ := by simp [simplexSubspan_def, hA.2]

/-- The subspan of `s ∪ t` is the supremum of the subspans of `s` and `t`. -/
@[simp, grind =] theorem simplexSubspan_union {n : ℕ} (A : Fin (n + 1) → ℙ K V)
    (s t : Finset (Fin (n + 1))) :
    simplexSubspan A (s ∪ t) = simplexSubspan A s ⊔ simplexSubspan A t := by
  rw [simplexSubspan_def, Finset.coe_union, Set.image_union,
    Projectivization.Subspace.span_union, simplexSubspan_def, simplexSubspan_def]

/-- Monotonicity of `simplexSubspan` in the index subset. -/
theorem simplexSubspan_mono {n : ℕ} (A : Fin (n + 1) → ℙ K V) {s t : Finset (Fin (n + 1))}
    (hst : s ⊆ t) : simplexSubspan A s ≤ simplexSubspan A t :=
  Projectivization.Subspace.span_le_span (Set.image_mono (Finset.coe_subset.mpr hst))

/-- Vertex membership in `simplexSubspan A s`: `A i ∈ simplexSubspan A s` whenever `i ∈ s`. -/
theorem mem_simplexSubspan_of_mem {n : ℕ} (A : Fin (n + 1) → ℙ K V)
    {s : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ s) :
    A i ∈ simplexSubspan A s := Projectivization.Subspace.subset_span _ ⟨i, hi, rfl⟩

/-- The `k`-th face of `A : Fin (n + 1) → ℙ K V`, spanned by the `n` vertices `A j` (`j ≠ k`). -/
def simplexFace {n : ℕ} (A : Fin (n + 1) → ℙ K V) (k : Fin (n + 1)) :
    Projectivization.Subspace K V :=
  Projectivization.Subspace.span (Set.range fun j : {j : Fin (n + 1) // j ≠ k} ↦ A j.1)

/-- Definitional unfolding of `simplexFace`. -/
theorem simplexFace_def {n : ℕ} (A : Fin (n + 1) → ℙ K V) (k : Fin (n + 1)) :
    simplexFace A k =
      Projectivization.Subspace.span (Set.range fun j : {j : Fin (n + 1) // j ≠ k} ↦ A j.1) := by
  rfl

/-- Every face `simplexFace A k` equals `simplexSubspan A (Finset.univ.erase k)`. -/
theorem simplexFace_eq_simplexSubspan {n : ℕ} (A : Fin (n + 1) → ℙ K V) (k : Fin (n + 1)) :
    simplexFace A k = simplexSubspan A (Finset.univ.erase k) := by
  rw [simplexFace_def, simplexSubspan_def]
  congr 1; ext p
  simp only [Set.mem_range, Subtype.exists, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp⟩, fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp⟩⟩

/-- Underlying `K`-submodule of `simplexSubspan A s`. -/
@[simp, grind =] theorem submodule_simplexSubspan {n : ℕ} (A : Fin (n + 1) → ℙ K V)
    (s : Finset (Fin (n + 1))) :
    (simplexSubspan A s).submodule = Submodule.span K ((fun i ↦ (A i).rep) '' (s : Set _)) := by
  rw [simplexSubspan_def, Projectivization.Subspace.submodule_span_eq_span_rep, Set.image_image]

private lemma mem_submodule_simplexSubspan_iff {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (s : Finset (Fin (n + 1))) {v : V} :
    v ∈ (simplexSubspan A s).submodule ↔ ∀ i : Fin (n + 1), i ∉ s → hA.basis.repr v i = 0 := by
  rw [submodule_simplexSubspan]
  refine ⟨fun hv i hi ↦ ?_, fun hzero ↦ ?_⟩
  · induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hjb : ((fun i ↦ (A i).rep) j) = hA.basis j := (hA.basis_apply j).symm
      rw [hjb, hA.basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun h ↦ hi (h ▸ hj))
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  · have hsum : v = ∑ i ∈ s, hA.basis.repr v i • (A i).rep := by
      conv_lhs => rw [← hA.basis.sum_repr v]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by
        rw [hzero i hi, zero_smul])]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.basis_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- For a simplex `A`, vertex `A i` lies in `simplexSubspan A s` if and only if `i ∈ s`. -/
theorem IsSimplex.mem_simplexSubspan_self_iff {n : ℕ}
    {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) {i : Fin (n + 1)}
    {s : Finset (Fin (n + 1))} : A i ∈ simplexSubspan A s ↔ i ∈ s := by
  conv_lhs => rw [← (A i).mk_rep]
  rw [← Projectivization.Subspace.mem_submodule_iff _ (rep_ne_zero (A i)),
    mem_submodule_simplexSubspan_iff hA s, ← hA.basis_apply i]
  refine ⟨fun h ↦ ?_, fun hi j hj ↦ ?_⟩
  · by_contra hi
    have h1 := h i hi
    rw [hA.basis.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · rw [hA.basis.repr_self]
    exact Finsupp.single_eq_of_ne (fun hji ↦ hj (hji ▸ hi))

/-- For a simplex `A`, vertex `A i` lies in `simplexFace A k` if and only if `i ≠ k`. -/
theorem IsSimplex.mem_simplexFace_self_iff {n : ℕ}
    {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) {i k : Fin (n + 1)} :
    A i ∈ simplexFace A k ↔ i ≠ k := by
  rw [simplexFace_eq_simplexSubspan, hA.mem_simplexSubspan_self_iff, Finset.mem_erase]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ i⟩⟩

/-- For a simplex `A`, `simplexSubspan A` preserves binary meets. -/
@[simp, grind =] theorem IsSimplex.simplexSubspan_inf {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (s t : Finset (Fin (n + 1))) :
    simplexSubspan A s ⊓ simplexSubspan A t = simplexSubspan A (s ∩ t) := by
  apply Projectivization.Subspace.submodule.injective; ext v
  simp only [Projectivization.Subspace.submodule_inf, Submodule.mem_inf,
    mem_submodule_simplexSubspan_iff hA, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨hs, ht⟩ i hi ↦ hi.elim (hs i) (ht i),
    fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩

/-- Inclusion of subspans of a simplex mirrors subset inclusion of index sets. -/
@[simp, grind =] theorem IsSimplex.simplexSubspan_le_iff {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) {s t : Finset (Fin (n + 1))} :
    simplexSubspan A s ≤ simplexSubspan A t ↔ s ⊆ t :=
  ⟨fun h _ hi ↦ hA.mem_simplexSubspan_self_iff.mp (h (mem_simplexSubspan_of_mem A hi)),
    simplexSubspan_mono A⟩

/-- Equality of subspans of a simplex is equivalent to equality of index sets. -/
@[simp, grind =] theorem IsSimplex.simplexSubspan_inj {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) {s t : Finset (Fin (n + 1))} :
    simplexSubspan A s = simplexSubspan A t ↔ s = t := by
  rw [le_antisymm_iff, hA.simplexSubspan_le_iff, hA.simplexSubspan_le_iff,
    ← Finset.Subset.antisymm_iff]

/-- Every subspan of a simplex has finite-dimensional underlying `K`-submodule. -/
theorem IsSimplex.finite_simplexSubspan {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (s : Finset (Fin (n + 1))) : Module.Finite K (simplexSubspan A s).submodule := by
  have := hA.finiteDimensional; infer_instance

/-- The `K`-dimension of `(simplexSubspan A s).submodule` equals `s.card`. -/
theorem IsSimplex.finrank_simplexSubspan {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (s : Finset (Fin (n + 1))) : Module.finrank K (simplexSubspan A s).submodule = s.card := by
  rw [submodule_simplexSubspan]
  let f : s → V := fun i ↦ (A i.1).rep
  have hf_rng : Set.range f = (fun i ↦ (A i).rep) '' (s : Set (Fin (n + 1))) := by
    ext x; simp [f]
  have hf_li : LinearIndependent K f :=
    hA.linearIndependent_rep.comp Subtype.val Subtype.val_injective
  rw [← hf_rng, finrank_span_eq_card hf_li, Fintype.card_coe]

/-- A `t`-subset (`s.card = t + 1`) of a simplex spans a subspace of `projDim = s.card - 1`. -/
theorem IsSimplex.projDim_simplexSubspan {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (s : Finset (Fin (n + 1))) : projDim (simplexSubspan A s) = (s.card : ℤ) - 1 := by
  rw [projDim_def, hA.finrank_simplexSubspan s]

/-- Every face of an `n`-simplex has underlying `K`-dimension `n`. -/
theorem IsSimplex.finrank_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) : Module.finrank K (simplexFace A k).submodule = n := by
  rw [simplexFace_eq_simplexSubspan, hA.finrank_simplexSubspan,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.add_sub_cancel]

/-- Every face of an `n`-simplex has projective dimension `n - 1`. -/
theorem IsSimplex.projDim_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) : projDim (simplexFace A k) = (n : ℤ) - 1 := by
  rw [projDim_def, hA.finrank_simplexFace k]

/-- Every face of a simplex is a hyperplane (`finrank K (V ⧸ (simplexFace A k).submodule) = 1`). -/
theorem IsSimplex.finrank_quotient_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (k : Fin (n + 1)) :
    Module.finrank K (V ⧸ (simplexFace A k).submodule) = 1 := by
  have := hA.finiteDimensional
  have hq := (simplexFace A k).submodule.finrank_quotient_add_finrank
  rw [hA.finrank_simplexFace k, hA.finrank_eq] at hq; omega

/-- The intersection of faces `⨅ k ∈ u, simplexFace A k` equals `simplexSubspan A (univ \ u)`. -/
theorem IsSimplex.iInf_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (u : Finset (Fin (n + 1))) :
    (⨅ k ∈ u, simplexFace A k) = simplexSubspan A (Finset.univ \ u) := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_iInf]
  simp_rw [Projectivization.Subspace.submodule_iInf]
  ext v
  simp only [Submodule.mem_iInf, mem_submodule_simplexSubspan_iff hA, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hfk := h k hk
    rw [simplexFace_eq_simplexSubspan, mem_submodule_simplexSubspan_iff hA] at hfk
    exact hfk k (by simp)
  · rw [simplexFace_eq_simplexSubspan, mem_submodule_simplexSubspan_iff hA]
    intro i hi
    have hik : i = k := by
      by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    exact hik ▸ h k hk

/-- The intersection of `m` faces of an `n`-simplex has `K`-dimension `n + 1 - m`. -/
theorem IsSimplex.finrank_iInf_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (u : Finset (Fin (n + 1))) :
    Module.finrank K (⨅ k ∈ u, simplexFace A k).submodule = n + 1 - u.card := by
  rw [hA.iInf_simplexFace u, hA.finrank_simplexSubspan, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_fin]

/-- The intersection of `m` faces of an `n`-simplex has projective dimension `n - m`. -/
theorem IsSimplex.projDim_iInf_simplexFace {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (u : Finset (Fin (n + 1))) :
    projDim (⨅ k ∈ u, simplexFace A k) = (n : ℤ) - u.card := by
  rw [projDim_def, hA.finrank_iInf_simplexFace u]
  have hle : u.card ≤ n + 1 := (Finset.card_le_univ u).trans (by simp)
  omega

end SimplexBasics

section SimplexDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Each vector in the dual basis of a simplex `hA` is nonzero. -/
theorem IsSimplex.dualBasis_ne_zero {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) : hA.basis.dualBasis k ≠ 0 :=
  hA.basis.dualBasis.ne_zero k

/-- The dual simplex of `A` in `ℙ K (Module.Dual K V)`, annihilating each face of `A`. -/
noncomputable def IsSimplex.dualSimplex {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) : ℙ K (Module.Dual K V) :=
  Projectivization.mk K (hA.basis.dualBasis k) (hA.dualBasis_ne_zero k)

/-- Definitional unfolding of `IsSimplex.dualSimplex`. -/
theorem IsSimplex.dualSimplex_def {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) :
    hA.dualSimplex k = Projectivization.mk K (hA.basis.dualBasis k) (hA.dualBasis_ne_zero k) := by
  rfl

/-- The dual family `hA.dualSimplex` is a simplex in `ℙ K (Module.Dual K V)`. -/
theorem IsSimplex.dualSimplex_isSimplex {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A) :
    IsSimplex hA.dualSimplex := by
  refine ⟨Independent.mk (fun k ↦ hA.basis.dualBasis k) hA.dualBasis_ne_zero
    hA.basis.dualBasis.linearIndependent, ?_⟩
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_span, Projectivization.Subspace.submodule.map_top,
    iSup_range]
  have hcongr : (⨆ i : Fin (n + 1), (hA.dualSimplex i).submodule) =
      ⨆ i : Fin (n + 1), (K ∙ hA.basis.dualBasis i) :=
    iSup_congr fun i ↦ by rw [hA.dualSimplex_def, submodule_mk]
  have hsp : (⨆ i : Fin (n + 1), K ∙ hA.basis.dualBasis i) =
      Submodule.span K (Set.range hA.basis.dualBasis) := by
    rw [Submodule.span_eq_iSup_of_singleton_spans, iSup_range]
  rw [hcongr, hsp, hA.basis.dualBasis.span_eq]

/-- The dual simplex vertex `hA.dualSimplex k` spans `(simplexFace A k).dualAnnihilator`. -/
theorem IsSimplex.span_dualSimplex_singleton {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (k : Fin (n + 1)) :
    Projectivization.Subspace.span {hA.dualSimplex k} = (simplexFace A k).dualAnnihilator := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_span_singleton, IsSimplex.dualSimplex_def, submodule_mk,
    Projectivization.Subspace.submodule_dualAnnihilator]
  ext φ; rw [Submodule.mem_span_singleton, Submodule.mem_dualAnnihilator]
  refine ⟨?_, fun hφ ↦ ⟨φ (hA.basis k), ?_⟩⟩
  · rintro ⟨a, rfl⟩ x hx
    have hx' : x ∈ (simplexFace A k).submodule := hx
    rw [simplexFace_eq_simplexSubspan, mem_submodule_simplexSubspan_iff hA] at hx'
    change a • hA.basis.dualBasis k x = 0
    rw [Module.Basis.dualBasis_apply, hx' k (by simp), smul_zero]
  · apply hA.basis.ext; intro j
    rw [LinearMap.smul_apply, Module.Basis.dualBasis_apply_self]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte, smul_zero]
      have hmem : (A j).rep ∈ (simplexFace A k).submodule := by
        rw [simplexFace_eq_simplexSubspan, submodule_simplexSubspan]
        exact Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩
      exact (hA.basis_apply j).symm ▸ (hφ (A j).rep hmem).symm

private lemma simplexSubspan_eq_iSup {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {n : ℕ} (B : Fin (n + 1) → ℙ L E) (s : Finset (Fin (n + 1))) :
    simplexSubspan B s = ⨆ k ∈ s, Projectivization.Subspace.span {B k} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.iSup_insert, ← ih, ← simplexSubspan_singleton, ← simplexSubspan_union,
      ← Finset.insert_eq]

/-- Reciprocity law for spans: `simplexSubspan hA.dualSimplex s` equals
`(simplexSubspan A (Finset.univ \ s)).dualAnnihilator`. -/
theorem IsSimplex.simplexSubspan_dualSimplex {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (s : Finset (Fin (n + 1))) :
    simplexSubspan hA.dualSimplex s = (simplexSubspan A (Finset.univ \ s)).dualAnnihilator := by
  have := hA.finiteDimensional
  have h3 : (⨅ k ∈ s, simplexFace A k).dualAnnihilator =
      ⨆ k ∈ s, (simplexFace A k).dualAnnihilator := by
    refine le_antisymm ?_ (iSup₂_le fun k hk ↦
      Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr (iInf₂_le k hk))
    have hco : (⨆ k ∈ s, (simplexFace A k).dualAnnihilator).dualCoannihilator ≤
        ⨅ k ∈ s, simplexFace A k := by
      refine le_iInf₂ fun k hk ↦ ?_
      rw [← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        Projectivization.Subspace.dualAnnihilator_dualCoannihilator]
      exact le_iSup₂ (f := fun k (_ : k ∈ s) ↦ (simplexFace A k).dualAnnihilator) k hk
    simpa [Projectivization.Subspace.dualAnnihilator_dualCoannihilator] using
      Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hco
  rw [simplexSubspan_eq_iSup, ← hA.iInf_simplexFace s, h3]
  exact iSup_congr fun k ↦ iSup_congr fun _ ↦ hA.span_dualSimplex_singleton k

/-- Dual annihilator of `simplexSubspan A s` is `simplexSubspan hA.dualSimplex (univ \ s)`. -/
theorem IsSimplex.dualAnnihilator_simplexSubspan {n : ℕ} {A : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (s : Finset (Fin (n + 1))) :
    (simplexSubspan A s).dualAnnihilator = simplexSubspan hA.dualSimplex (Finset.univ \ s) := by
  have hs : Finset.univ \ (Finset.univ \ s) = s := by ext x; simp
  rw [hA.simplexSubspan_dualSimplex, hs]

/-- Each face `simplexFace hA.dualSimplex k` is the dual annihilator of `span {A k}`. -/
theorem IsSimplex.simplexFace_dualSimplex {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (k : Fin (n + 1)) :
    simplexFace hA.dualSimplex k = (Projectivization.Subspace.span {A k}).dualAnnihilator := by
  rw [simplexFace_eq_simplexSubspan, hA.simplexSubspan_dualSimplex,
    show Finset.univ \ Finset.univ.erase k = ({k} : Finset (Fin (n + 1))) by ext x; simp,
    simplexSubspan_singleton]

/-- Dual annihilator of an edge `joinLine (A i) (A j)` is the meet of dual faces. -/
theorem IsSimplex.dualAnnihilator_joinLine {n : ℕ} {A : Fin (n + 1) → ℙ K V} (hA : IsSimplex A)
    (i j : Fin (n + 1)) :
    (joinLine (A i) (A j)).dualAnnihilator =
      simplexFace hA.dualSimplex i ⊓ simplexFace hA.dualSimplex j := by
  rw [joinLine_eq_sup, Projectivization.Subspace.dualAnnihilator_sup, hA.simplexFace_dualSimplex,
    hA.simplexFace_dualSimplex]

end SimplexDuality

/-! ### Perspectivity and Disjointness Definitions -/

section PerspectivityDefs

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma mem_span_singleton_iff {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {p q : ℙ L E} : p ∈ Projectivization.Subspace.span {q} ↔ p = q := by
  refine ⟨fun h ↦ Projectivization.submodule_injective ?_,
    fun h ↦ h ▸ Projectivization.Subspace.subset_span _ rfl⟩
  have hle : p.submodule ≤ q.submodule := by
    have := Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr h))
    simpa [Projectivization.Subspace.submodule_span_singleton] using this
  have := Module.finite_of_finrank_eq_succ q.finrank_submodule
  exact Submodule.eq_of_le_of_finrank_eq hle (by simp [Projectivization.finrank_submodule])

private lemma joinLine_eq_of_mem {L E : Type*} [DivisionRing L] [AddCommGroup E] [Module L E]
    {a b c d : ℙ L E} (hab : a ≠ b) (hcd : c ≠ d) (ha : a ∈ joinLine c d)
    (hb : b ∈ joinLine c d) : joinLine a b = joinLine c d := by
  apply Projectivization.Subspace.submodule.injective
  exact Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨ha, hb⟩))
    (by rw [finrank_submodule_joinLine_eq_two_iff.mpr hab,
      finrank_submodule_joinLine_eq_two_iff.mpr hcd])

/-- Two `n`-simplexes `A` and `B` share no vertex and no face. -/
def DisjointSimplexes {n : ℕ} (A B : Fin (n + 1) → ℙ K V) : Prop :=
  (∀ i j : Fin (n + 1), A i ≠ B j) ∧ (∀ j k : Fin (n + 1), simplexFace A j ≠ simplexFace B k)

/-- Definitional unfolding of `DisjointSimplexes`. -/
theorem disjointSimplexes_def {n : ℕ} (A B : Fin (n + 1) → ℙ K V) :
    DisjointSimplexes A B =
      ((∀ i j : Fin (n + 1), A i ≠ B j) ∧
        (∀ j k : Fin (n + 1), simplexFace A j ≠ simplexFace B k)) := by rfl

/-- Characterization of `DisjointSimplexes`. -/
@[grind =] theorem disjointSimplexes_iff {n : ℕ} {A B : Fin (n + 1) → ℙ K V} :
    DisjointSimplexes A B ↔
      (∀ i j : Fin (n + 1), A i ≠ B j) ∧
        (∀ j k : Fin (n + 1), simplexFace A j ≠ simplexFace B k) := Iff.rfl

/-- Symmetry of `DisjointSimplexes`. -/
theorem DisjointSimplexes.symm {n : ℕ} {A B : Fin (n + 1) → ℙ K V} (h : DisjointSimplexes A B) :
    DisjointSimplexes B A := ⟨fun i j hba ↦ h.1 j i hba.symm, fun j k hba ↦ h.2 k j hba.symm⟩

/-- Point disjointness extracted from `DisjointSimplexes`. -/
theorem DisjointSimplexes.ne_point {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (h : DisjointSimplexes A B) (i j : Fin (n + 1)) : A i ≠ B j := h.1 i j

/-- Face disjointness extracted from `DisjointSimplexes`. -/
theorem DisjointSimplexes.ne_face {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (h : DisjointSimplexes A B) (j k : Fin (n + 1)) : simplexFace A j ≠ simplexFace B k := h.2 j k

/-- Two tuples `A, B : Fin (n + 1) → ℙ K V` are in perspective from a point `V₀` if `V₀` lies
on every line `joinLine (A i) (B i)`. -/
def InPerspectiveFromPoint {n : ℕ} (A B : Fin (n + 1) → ℙ K V) (V₀ : ℙ K V) : Prop :=
  ∀ i : Fin (n + 1), V₀ ∈ joinLine (A i) (B i)

/-- Definitional unfolding of `InPerspectiveFromPoint`. -/
theorem inPerspectiveFromPoint_def {n : ℕ} (A B : Fin (n + 1) → ℙ K V) (V₀ : ℙ K V) :
    InPerspectiveFromPoint A B V₀ = (∀ i : Fin (n + 1), V₀ ∈ joinLine (A i) (B i)) := by rfl

/-- Characterization of `InPerspectiveFromPoint`. -/
@[grind =] theorem inPerspectiveFromPoint_iff {n : ℕ} {A B : Fin (n + 1) → ℙ K V} {V₀ : ℙ K V} :
    InPerspectiveFromPoint A B V₀ ↔ ∀ i : Fin (n + 1), V₀ ∈ joinLine (A i) (B i) := Iff.rfl

/-- Extraction of vertex-line incidence from `InPerspectiveFromPoint`. -/
theorem InPerspectiveFromPoint.mem_joinLine {n : ℕ} {A B : Fin (n + 1) → ℙ K V} {V₀ : ℙ K V}
    (h : InPerspectiveFromPoint A B V₀) (i : Fin (n + 1)) : V₀ ∈ joinLine (A i) (B i) := h i

/-- Symmetry of `InPerspectiveFromPoint`. -/
theorem InPerspectiveFromPoint.symm {n : ℕ} {A B : Fin (n + 1) → ℙ K V} {V₀ : ℙ K V}
    (h : InPerspectiveFromPoint A B V₀) : InPerspectiveFromPoint B A V₀ := fun i ↦ by
  rw [joinLine_comm]; exact h i

/-- When corresponding vertices are distinct, `InPerspectiveFromPoint A B V₀` is equivalent to the
existence of `(n + 1)` lines through `V₀` containing `A i` and `B i`. -/
theorem inPerspectiveFromPoint_iff_exists_line {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    {V₀ : ℙ K V} (hne : ∀ i : Fin (n + 1), A i ≠ B i) :
    InPerspectiveFromPoint A B V₀ ↔
      ∀ i : Fin (n + 1), ∃ L : Projectivization.Subspace K V,
        Module.finrank K L.submodule = 2 ∧ V₀ ∈ L ∧ A i ∈ L ∧ B i ∈ L := by
  refine ⟨fun h i ↦ ⟨joinLine (A i) (B i), finrank_submodule_joinLine_eq_two_iff.mpr (hne i),
    h i, mem_joinLine_left _ _, mem_joinLine_right _ _⟩, fun h i ↦ ?_⟩
  obtain ⟨L, hL2, hV, hA, hB⟩ := h i
  have := Module.finite_of_finrank_eq_succ hL2
  have heq : joinLine (A i) (B i) = L := by
    apply Projectivization.Subspace.submodule.injective
    exact Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hA, hB⟩))
      (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (hne i), hL2])
  exact heq ▸ hV

/-- Two `n`-simplexes `A, B` are in perspective from a hyperplane `H` if `H` has codimension `1`
and for every `2 ≤ s.card ≤ n`, `simplexSubspan A s ⊓ simplexSubspan B s` has vector dimension
`s.card - 1` and lies inside `H`. -/
def InPerspectiveFromHyperplane {n : ℕ} (A B : Fin (n + 1) → ℙ K V)
    (H : Projectivization.Subspace K V) : Prop :=
  Module.finrank K (V ⧸ H.submodule) = 1 ∧
    ∀ s : Finset (Fin (n + 1)), 2 ≤ s.card → s.card ≤ n →
      Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 ∧
        simplexSubspan A s ⊓ simplexSubspan B s ≤ H

/-- Definitional unfolding of `InPerspectiveFromHyperplane`. -/
theorem inPerspectiveFromHyperplane_def {n : ℕ} (A B : Fin (n + 1) → ℙ K V)
    (H : Projectivization.Subspace K V) :
    InPerspectiveFromHyperplane A B H =
      (Module.finrank K (V ⧸ H.submodule) = 1 ∧
        ∀ s : Finset (Fin (n + 1)), 2 ≤ s.card → s.card ≤ n →
          Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 ∧
            simplexSubspan A s ⊓ simplexSubspan B s ≤ H) := by rfl

/-- Characterization of `InPerspectiveFromHyperplane`. -/
@[grind =] theorem inPerspectiveFromHyperplane_iff {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    {H : Projectivization.Subspace K V} :
    InPerspectiveFromHyperplane A B H ↔
      Module.finrank K (V ⧸ H.submodule) = 1 ∧
        ∀ s : Finset (Fin (n + 1)), 2 ≤ s.card → s.card ≤ n →
          Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 ∧
            simplexSubspan A s ⊓ simplexSubspan B s ≤ H := Iff.rfl

/-- Codimension-`1` hyperplane hypothesis extracted from `InPerspectiveFromHyperplane`. -/
theorem InPerspectiveFromHyperplane.finrank_quotient {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    {H : Projectivization.Subspace K V} (h : InPerspectiveFromHyperplane A B H) :
    Module.finrank K (V ⧸ H.submodule) = 1 := h.1

/-- Corresponding subspan meet dimension and containment inside `H`. -/
theorem InPerspectiveFromHyperplane.subspan_inter {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    {H : Projectivization.Subspace K V} (h : InPerspectiveFromHyperplane A B H)
    {s : Finset (Fin (n + 1))} (hs2 : 2 ≤ s.card) (hsn : s.card ≤ n) :
    Module.finrank K (simplexSubspan A s ⊓ simplexSubspan B s).submodule = s.card - 1 ∧
      simplexSubspan A s ⊓ simplexSubspan B s ≤ H := h.2 s hs2 hsn

/-- Symmetry of `InPerspectiveFromHyperplane`. -/
theorem InPerspectiveFromHyperplane.symm {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    {H : Projectivization.Subspace K V} (h : InPerspectiveFromHyperplane A B H) :
    InPerspectiveFromHyperplane B A H := by
  refine ⟨h.1, fun s hs1 hs2 ↦ ?_⟩
  rw [show simplexSubspan B s ⊓ simplexSubspan A s = simplexSubspan A s ⊓ simplexSubspan B s by
    ext p; simp [and_comm]]
  exact h.2 s hs1 hs2

/-- Every pair of corresponding faces meets inside `H` under `InPerspectiveFromHyperplane`. -/
theorem InPerspectiveFromHyperplane.face_inter_le {n : ℕ} (hn : 2 ≤ n)
    {A B : Fin (n + 1) → ℙ K V} {H : Projectivization.Subspace K V}
    (h : InPerspectiveFromHyperplane A B H) (k : Fin (n + 1)) :
    simplexFace A k ⊓ simplexFace B k ≤ H := by
  rw [simplexFace_eq_simplexSubspan, simplexFace_eq_simplexSubspan]
  refine (h.2 (Finset.univ.erase k) ?_ ?_).2 <;>
    · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega

/-- Under `InPerspectiveFromPoint A B V₀` for two simplexes with distinct corresponding points,
every pair of corresponding edges intersects. -/
theorem InPerspectiveFromPoint.edge_inter_nonempty {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hpt : ∀ i : Fin (n + 1), A i ≠ B i) {V₀ : ℙ K V}
    (hpersp : InPerspectiveFromPoint A B V₀) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ((joinLine (A i) (A j) : Set (ℙ K V)) ∩ joinLine (B i) (B j)).Nonempty := by
  by_cases hVB : V₀ = B i
  · refine ⟨A j, mem_joinLine_right _ _, ?_⟩
    exact (joinLine_eq_of_mem (hB.injective.ne hij) (hpt j) (hVB ▸ hpersp j)
      (mem_joinLine_right _ _)) ▸ mem_joinLine_left _ _
  · exact veblen_young (hA.injective.ne hij) (hpersp i) (hpersp j) hVB

end PerspectivityDefs

section PerspectivityDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Dual simplexes of two disjoint simplexes are again disjoint in points and faces. -/
theorem DisjointSimplexes.dualSimplex {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (hdisj : DisjointSimplexes A B) :
    DisjointSimplexes hA.dualSimplex hB.dualSimplex := by
  refine ⟨fun i j hij ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hsp : Projectivization.Subspace.span {hA.dualSimplex i} =
        Projectivization.Subspace.span {hB.dualSimplex j} := by rw [hij]
    rw [hA.span_dualSimplex_singleton, hB.span_dualSimplex_singleton] at hsp
    exact hdisj.ne_face i j (Projectivization.Subspace.dualAnnihilator_injective hsp)
  · rw [hA.simplexFace_dualSimplex, hB.simplexFace_dualSimplex] at hjk
    have hmem : A j ∈ Projectivization.Subspace.span {B k} :=
      (Projectivization.Subspace.dualAnnihilator_injective hjk) ▸
        Projectivization.Subspace.subset_span _ rfl
    exact hdisj.ne_point j k (mem_span_singleton_iff.mp hmem)

/-- Duality between point-perspectivity and face-intersection containment in a hyperplane. -/
theorem inPerspectiveFromPoint_iff_dualSimplex_face_le {n : ℕ} {A B : Fin (n + 1) → ℙ K V}
    (hA : IsSimplex A) (hB : IsSimplex B) (V₀ : ℙ K V) :
    InPerspectiveFromPoint A B V₀ ↔
      ∀ i : Fin (n + 1), simplexFace hA.dualSimplex i ⊓ simplexFace hB.dualSimplex i ≤
        (Projectivization.Subspace.span {V₀}).dualAnnihilator := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hle : Projectivization.Subspace.span {V₀} ≤ joinLine (A i) (B i) :=
      Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr (h i))
    have hd := Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hle
    rwa [joinLine_eq_sup, Projectivization.Subspace.dualAnnihilator_sup,
      ← hA.simplexFace_dualSimplex, ← hB.simplexFace_dualSimplex] at hd
  · have hi := h i
    rw [hA.simplexFace_dualSimplex, hB.simplexFace_dualSimplex,
      ← Projectivization.Subspace.dualAnnihilator_sup, ← joinLine_eq_sup,
      Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff] at hi
    exact hi (Projectivization.Subspace.subset_span _ rfl)

end PerspectivityDuality

end Papers.arxiv_2302_03243
