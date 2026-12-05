module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.BorderCoverSpiral
public import Papers.arxiv_2303_06963.ProbUnification

/-!
# Section 6.3 (Part 2): Coherent Spiral Retracts and Nullary Unification Type of `FP(Ł, Ł)`

Completes Section 6.3 of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz
logic and MV-algebras*, `arXiv:2303.06963`):
- Concrete border probabilistic unification problem `borderSymbProblem`, its padded variant
  `borderSymbProblemPadded`, and the identification
  `borderProblemEquiv : MVEquiv (algOfSymb borderSymbProblem).algebra (freeQuotient 2 borderSet)`.
- Convex closures `spiralHullSet i` (`\overline{\mathscr{P}_i}`), proved to be rational polytopes,
  `ℤ`-retracts, and coherent sets whose quotients
  `freeQuotient (spiralDim i) (spiralHullSet i)` are coherent MV-algebras.
- Retraction/embedding pairs `(spiralHullEmbedHom i, spiralHullSurjHom i)` and coherent spiral
  diagram properties (`lemmaNullary1`, `lemmaNullary2`).
- Cofinal strictly ascending `ω`-chain `spiralChainOrderEmbedding` in
  `AlgUnifPoset (algOfSymb borderSymbProblem)`, genuine unifier-poset witnesses
  `erratum_unificationType_border_poset` and `erratum_unificationType_symbBorder_poset` for
  `README.md#formalization-notes` Item 3, and the main theorem `thmProbUnifNullary` proving that
  both the symbolic and
  algebraic probabilistic unification types of `FP(Ł, Ł)` are `UnificationType.nullary`.

## Main declarations

- `Papers.arxiv_2303_06963.borderSymbProblem`
- `Papers.arxiv_2303_06963.borderProblemEquiv`
- `Papers.arxiv_2303_06963.spiralHullSet`
- `Papers.arxiv_2303_06963.isCoherentMV_spiralHullQuotient`
- `Papers.arxiv_2303_06963.spiralHullSurjHom`, `Papers.arxiv_2303_06963.spiralHullEmbedHom`
- `Papers.arxiv_2303_06963.lemmaNullary1`, `Papers.arxiv_2303_06963.lemmaNullary2`
- `Papers.arxiv_2303_06963.spiralChainOrderEmbedding`
- `Papers.arxiv_2303_06963.erratum_unificationType_border_poset`,
  `Papers.arxiv_2303_06963.erratum_unificationType_symbBorder_poset`
- `Papers.arxiv_2303_06963.thmProbUnifNullary`

## Source correspondence

- Section 6.3 border unification problem (`main.tex:1338-1347`) — `borderEvents`,
  `borderModalLHS`, `borderSymbProblem`, `borderModalRHSPadded`, `borderSymbProblemPadded`,
  `borderProblemEquiv`
- Lemma 6.15 (, `main.tex:1363-1371`) — `spiralHullSet`,
  `isCoherentMV_spiralHullQuotient`, `spiralHullSurjHom`, `spiralHullEmbedHom`, `lemmaNullary1`
- Figure 3 & Lemma 6.16 (, , `main.tex:1373-1424`) —
  `spiralCoherentHom`, `spiralCoherentHom_step_eq`, `no_backward_hom_spiralHull`,
  `exists_factor_spiralHull_of_isCoherentMV`, `lemmaNullary2`
- Theorem 6.17 (`main.tex:1425-1430`) — `spiralAlgUnifier`, `spiralChainOrderEmbedding`,
  `spiralChain_cofinal`, `not_isMax_algUnifPoset_border`, `not_isMax_symbUnifPoset_border`,
  `posetUnificationType_algBorder_eq_nullary`, `posetUnificationType_symbBorder_eq_nullary`,
  `algebraicUnificationType_eq_nullary`, `symbolicUnificationType_eq_nullary`, `thmProbUnifNullary`

## Formalization Notes

- Item 3 of `README.md#formalization-notes` (`main.tex:1004`): the introductory poset
  unification-type classification omits solvability and maximal-element cofinality
  (`IsCompleteMaxPoset`). On the genuine algebraic and symbolic unifier posets of
  `borderSymbProblem`, `erratum_unificationType_border_poset` and
  `erratum_unificationType_symbBorder_poset` prove that each poset is nonempty, has no greatest
  element, has `{u | IsMax u} = ∅` (hence finite), and has nullary unification type under the
  repaired Ghilardi (1997) definition `posetUnificationType`.
-/

public section

namespace Papers.arxiv_2303_06963

section BorderUnificationProblem

open McNaughton

/-- Two-variable event context `ℰ = [x₀, x₁]` for the unit-square border unification problem. -/
@[expose] def borderEvents : List EventForm := [.var 0, .var 1]

/-- Definitional unfolding of `borderEvents`. -/
theorem borderEvents_def : borderEvents = [.var 0, .var 1] := by rfl

@[simp] theorem borderEvents_length : borderEvents.length = 2 := by rfl

/-- Duplicate-freeness of `borderEvents`. -/
theorem borderEvents_nodup : borderEvents.Nodup := by
  have heq : borderEvents = (List.finRange 2).map fun i : Fin 2 ↦ MVTerm.var i.1 := rfl
  rw [heq]
  exact (List.nodup_finRange 2).map fun _ _ h ↦ Fin.ext (MVTerm.var.inj h)

/-- The coherent set `𝒞_ℰ` of `borderEvents` is the full unit square `[0, 1]^2`. -/
theorem eventsCoherentSetCube_borderEvents :
    eventsCoherentSetCube borderEvents = Set.univ :=
  eventsCoherentSetCube_map_var_finRange 2

/-- Modal formula `P(x₀) ∨ ¬P(x₀) ∨ P(x₁) ∨ ¬P(x₁)` forming the left-hand side of the border
identity. -/
def borderModalLHS : ModalForm :=
  borderTerm.map borderEvents.get

/-- Explicit formula expansion of `borderModalLHS`. -/
theorem borderModalLHS_def :
    borderModalLHS =
      MVTerm.sup (MVTerm.sup (P (.var 0)) (.neg (P (.var 0))))
        (MVTerm.sup (P (.var 1)) (.neg (P (.var 1)))) := by rfl

/-- Symbolic probabilistic unification problem `ℐ = {P(x₀) ∨ ¬P(x₀) ∨ P(x₁) ∨ ¬P(x₁) = ⊤}`. -/
@[expose] def borderSymbProblem : SymbProbUnifProblem where
  events := borderEvents
  nodup := borderEvents_nodup
  eqs := [(borderModalLHS, .one)]
  events_sub p hp := by
    obtain rfl : p = (borderModalLHS, .one) := List.mem_singleton.mp hp
    refine ⟨modalEvents_map_get_subset borderEvents borderTerm, fun φ hφ ↦ ?_⟩
    rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero] at hφ
    exact False.elim (Finset.notMem_empty _ hφ)

private def paddedRHSTerm : MVTerm (Fin 2) :=
  MVTerm.inf (MVTerm.imp (.var 0) (.var 0)) (MVTerm.imp (.var 1) (.var 1))

/-- Padded right-hand side `(P(x₀) → P(x₀)) ∧ (P(x₁) → P(x₁))` over the same atomic modal
variables. -/
def borderModalRHSPadded : ModalForm :=
  paddedRHSTerm.map borderEvents.get

/-- Explicit formula expansion of `borderModalRHSPadded`. -/
theorem borderModalRHSPadded_def :
    borderModalRHSPadded =
      MVTerm.inf (MVTerm.imp (P (.var 0)) (P (.var 0)))
        (MVTerm.imp (P (.var 1)) (P (.var 1))) := by rfl

/-- Rewritten border unification problem sharing identical atomic modal variables on both sides. -/
@[expose] def borderSymbProblemPadded : SymbProbUnifProblem where
  events := borderEvents
  nodup := borderEvents_nodup
  eqs := [(borderModalLHS, borderModalRHSPadded)]
  events_sub p hp := by
    obtain rfl : p = (borderModalLHS, borderModalRHSPadded) := List.mem_singleton.mp hp
    exact ⟨modalEvents_map_get_subset borderEvents borderTerm,
      modalEvents_map_get_subset borderEvents paddedRHSTerm⟩

/-- The presentation polyhedron `𝒫_{ℐ•}` of `algOfSymb borderSymbProblem` equals `borderSet`. -/
theorem algOfSymb_borderSymbProblem_presPolyhedron :
    (algOfSymb borderSymbProblem).presPolyhedron = borderSet := by
  have htr : translateBulletFin borderEvents borderModalLHS = borderTerm :=
    translateBulletFin_map_get borderEvents_nodup borderTerm
  have h1 : translateBulletFin borderEvents (.one : ModalForm) = .one :=
    translateBulletFin_one borderEvents
  have hpres :
      ([(translateBulletFin borderEvents borderModalLHS,
          translateBulletFin borderEvents (.one : ModalForm))] :
        List (MVTerm (Fin 2) × MVTerm (Fin 2))) = [(borderTerm, .one)] :=
    congrArg₂ (fun a b ↦ [(a, b)]) htr h1
  let polyOf (ps : List (MVTerm (Fin 2) × MVTerm (Fin 2))) : Set (Fin 2 → unitInterval) :=
    (AlgProbUnifProblem.mk borderEvents borderEvents_nodup ps).presPolyhedron
  refine (congrArg polyOf hpres).trans ?_
  ext β
  dsimp only [polyOf, borderEvents]
  rw [AlgProbUnifProblem.presPolyhedron_def, AlgProbUnifProblem.presTerm_def,
    List.map_cons, List.map_nil, MVTerm.conjList_cons, MVTerm.conjList_nil,
    MVTerm.mem_oneset_iff, MVTerm.eval_inf, MVTerm.eval_one, MVAlgebra.mvInf_eq_mvMul_mvImp,
    MVAlgebra.mvImp_one, MVAlgebra.mvMul_one, MVTerm.eval_equiv_eq_one_iff, MVTerm.eval_one,
    ← MVTerm.mem_oneset_iff, borderTerm_oneset]

/-- The problem set `𝒞_ℰ ∩ 𝒫_{ℐ•}` of `algOfSymb borderSymbProblem` equals `[0, 1]^2 ∩ ℬ = ℬ`. -/
theorem algOfSymb_borderSymbProblem_problemSet :
    (algOfSymb borderSymbProblem).problemSet = borderSet := by
  have hcoh : eventsCoherentSetCube (algOfSymb borderSymbProblem).events = Set.univ :=
    eventsCoherentSetCube_borderEvents
  ext β
  exact ⟨fun h ↦ (congrArg (β ∈ ·) algOfSymb_borderSymbProblem_presPolyhedron).mp h.2,
    fun h ↦ ⟨(congrArg (β ∈ ·) hcoh).mpr (Set.mem_univ _),
      (congrArg (β ∈ ·) algOfSymb_borderSymbProblem_presPolyhedron).mpr h⟩⟩

/-- The padded problem `borderSymbProblemPadded` cuts out the same polyhedron `borderSet`. -/
theorem algOfSymb_borderSymbProblemPadded_problemSet :
    (algOfSymb borderSymbProblemPadded).problemSet = borderSet := by
  have htr : translateBulletFin borderEvents borderModalLHS = borderTerm :=
    translateBulletFin_map_get borderEvents_nodup borderTerm
  have hrhs : translateBulletFin borderEvents borderModalRHSPadded = paddedRHSTerm :=
    translateBulletFin_map_get borderEvents_nodup paddedRHSTerm
  have hpres :
      ([(translateBulletFin borderEvents borderModalLHS,
          translateBulletFin borderEvents borderModalRHSPadded)] :
        List (MVTerm (Fin 2) × MVTerm (Fin 2))) = [(borderTerm, paddedRHSTerm)] :=
    congrArg₂ (fun a b ↦ [(a, b)]) htr hrhs
  let polyOf (ps : List (MVTerm (Fin 2) × MVTerm (Fin 2))) : Set (Fin 2 → unitInterval) :=
    (AlgProbUnifProblem.mk borderEvents borderEvents_nodup ps).presPolyhedron
  have hp : (algOfSymb borderSymbProblemPadded).presPolyhedron = borderSet := by
    refine (congrArg polyOf hpres).trans ?_
    ext β
    dsimp only [polyOf, borderEvents, paddedRHSTerm]
    have hrhs1 :
        MVTerm.eval β (MVTerm.inf (MVTerm.imp (.var 0) (.var 0)) (MVTerm.imp (.var 1) (.var 1))) =
          MVAlgebra.mvOne := by
      rw [MVTerm.eval_inf, MVTerm.eval_imp, MVTerm.eval_imp, MVAlgebra.mvImp_self,
        MVAlgebra.mvImp_self, MVAlgebra.mvInf_eq_mvMul_mvImp, MVAlgebra.mvImp_one,
        MVAlgebra.mvMul_one]
    rw [AlgProbUnifProblem.presPolyhedron_def, AlgProbUnifProblem.presTerm_def,
      List.map_cons, List.map_nil, MVTerm.conjList_cons, MVTerm.conjList_nil,
      MVTerm.mem_oneset_iff, MVTerm.eval_inf, MVTerm.eval_one, MVAlgebra.mvInf_eq_mvMul_mvImp,
      MVAlgebra.mvImp_one, MVAlgebra.mvMul_one, MVTerm.eval_equiv_eq_one_iff, hrhs1,
      ← MVTerm.mem_oneset_iff, borderTerm_oneset]
  have hcoh : eventsCoherentSetCube (algOfSymb borderSymbProblemPadded).events = Set.univ :=
    eventsCoherentSetCube_borderEvents
  ext β
  exact ⟨fun h ↦ (congrArg (β ∈ ·) hp).mp h.2,
    fun h ↦ ⟨(congrArg (β ∈ ·) hcoh).mpr (Set.mem_univ _), (congrArg (β ∈ ·) hp).mpr h⟩⟩

/-- Canonical MV-isomorphism `A(ℐ) ≃_MV Free(2) / ℬ`. -/
noncomputable def borderProblemEquiv :
    MVEquiv (algOfSymb borderSymbProblem).algebra (freeQuotient 2 borderSet) := by
  have hsub1 : borderSet ⊆ (algOfSymb borderSymbProblem).problemSet :=
    algOfSymb_borderSymbProblem_problemSet.ge
  have hsub2 : (algOfSymb borderSymbProblem).problemSet ⊆ borderSet :=
    algOfSymb_borderSymbProblem_problemSet.le
  let f := MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset hsub1
  let g := MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset hsub2
  refine
    { toFun := f
      invFun := g
      left_inv := fun q ↦ by
        induction q using MVAlgebra.Filter.quotient_induction_on with | _ a =>
        exact rfl
      right_inv := fun q ↦ by
        induction q using MVAlgebra.Filter.quotient_induction_on with | _ a =>
        exact rfl
      map_mvZero' := f.map_mvZero
      map_mvNeg' := f.map_mvNeg
      map_mvAdd' := f.map_mvAdd }

@[simp] theorem borderProblemEquiv_quotientMk (a : MVAlgebra.FreeMVAlgebra (Fin 2)) :
    borderProblemEquiv
      ((MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb borderSymbProblem).problemSet).quotientMk a) =
      (MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMk a := by rfl

@[simp] theorem borderProblemEquiv_symm_quotientMk (a : MVAlgebra.FreeMVAlgebra (Fin 2)) :
    borderProblemEquiv.symm
      ((MVAlgebra.FreeMVAlgebra.polyFilter borderSet).quotientMk a) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb borderSymbProblem).problemSet).quotientMk a :=
  by rfl

end BorderUnificationProblem

section CoherentSpiralClosures

open McNaughton

/-- Convex closure `\overline{\mathscr{P}_i} ⊆ [0, 1]^{4(i+1)}` of the `i`-th squared spiral
`spiralSet i`. -/
noncomputable def spiralHullSet (i : ℕ) : Set (Fin (spiralDim i) → unitInterval) :=
  {x : Fin (spiralDim i) → unitInterval |
    (unitCubeEquiv x : Fin (spiralDim i) → ℝ) ∈ convexHull ℝ (cubeToReal (spiralSet i))}

/-- Definitional unfolding of `spiralHullSet`. -/
theorem spiralHullSet_def (i : ℕ) :
    spiralHullSet i =
      {x : Fin (spiralDim i) → unitInterval |
        (unitCubeEquiv x : Fin (spiralDim i) → ℝ) ∈ convexHull ℝ (cubeToReal (spiralSet i))} := by
  rfl

/-- Inclusion `\mathscr{P}_i ⊆ \overline{\mathscr{P}_i}`. -/
theorem spiralSet_subset_spiralHullSet (i : ℕ) : spiralSet i ⊆ spiralHullSet i :=
  subset_preimage_convexHull_unitCube (spiralSet i)

/-- `\overline{\mathscr{P}_i}` is a rational polytope in `[0, 1]^{4(i+1)}`. -/
theorem isRationalPolytopeCube_spiralHullSet (i : ℕ) :
    IsRationalPolytopeCube (spiralDim i) (spiralHullSet i) :=
  (isRationalPolyhedronCube_spiralSet i).convexHull_isRationalPolytopeCube

/-- `\overline{\mathscr{P}_i}` is a rational polyhedron in `[0, 1]^{4(i+1)}`. -/
theorem isRationalPolyhedronCube_spiralHullSet (i : ℕ) :
    IsRationalPolyhedronCube (spiralDim i) (spiralHullSet i) :=
  (isRationalPolytopeCube_spiralHullSet i).isRationalPolyhedronCube

/-- Real image of `spiralHullSet i` in `Fin (spiralDim i) → ℝ` is `convexHull ℝ (cubeToReal ...)`.
-/
theorem cubeToReal_spiralHullSet (i : ℕ) :
    cubeToReal (spiralHullSet i) = convexHull ℝ (cubeToReal (spiralSet i)) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy
    have hy_cube : y ∈ unitCube (spiralDim i) :=
      convexHull_min (IsRationalPolyhedron.subset_unitCube (isRationalPolyhedronCube_spiralSet i))
        (convex_unitCube (spiralDim i)) hy
    exact ⟨unitCubeEquiv.symm ⟨y, hy_cube⟩, hy, rfl⟩

/-- `cubeToReal (spiralHullSet i)` is convex in `ℝ^{4(i+1)}`. -/
theorem convex_cubeToReal_spiralHullSet (i : ℕ) : Convex ℝ (cubeToReal (spiralHullSet i)) :=
  (cubeToReal_spiralHullSet i).symm ▸ convex_convexHull ℝ (cubeToReal (spiralSet i))

/-- The Boolean origin `0` belongs to `\overline{\mathscr{P}_i}`. -/
theorem zero_mem_spiralHullSet (i : ℕ) :
    (0 : Fin (spiralDim i) → unitInterval) ∈ spiralHullSet i :=
  spiralSet_subset_spiralHullSet i (zero_mem_spiralSet i)

/-- Every quotient `Free(4(i+1)) / \overline{\mathscr{P}_i}` is a projective MV-algebra. -/
theorem isProjectiveMV_spiralHullQuotient (i : ℕ) :
    MVAlgebra.IsProjectiveMV (freeQuotient (spiralDim i) (spiralHullSet i)) := by
  let p0 : Fin (spiralDim i) → unitInterval := fun _ ↦ MVAlgebra.mvZero
  have hp0_eq : p0 = 0 := funext fun _ ↦ Subtype.ext coe_mvZero_icc
  have hp0 : p0 ∈ spiralHullSet i := hp0_eq ▸ zero_mem_spiralHullSet i
  have hpBool : ∀ j : Fin (spiralDim i), p0 j = MVAlgebra.mvZero ∨ p0 j = MVAlgebra.mvOne :=
    fun _ ↦ Or.inl rfl
  have hstar : StarConvex ℝ (fun j ↦ (p0 j : ℝ)) (cubeToReal (spiralHullSet i)) :=
    (convex_cubeToReal_spiralHullSet i).starConvex (mem_cubeToReal_iff.mpr hp0)
  exact @thmCabMund2 (spiralDim i) (spiralHullSet i)
    (isRationalPolyhedronCube_spiralHullSet i) p0 hp0 hpBool hstar

/-- Each `\overline{\mathscr{P}_i}` is a `ℤ`-retract of `[0, 1]^{4(i+1)}`. -/
theorem isZRetract_spiralHullSet (i : ℕ) : IsZRetract (spiralHullSet i) :=
  (propZRet_isZRetract_iff_isProjectiveMV
    (isRationalPolytopeCube_spiralHullSet i).isClosed
    (convex_cubeToReal_spiralHullSet i)).mpr (isProjectiveMV_spiralHullQuotient i)

/-- Each `\overline{\mathscr{P}_i}` is a coherent set. -/
theorem isCoherentSetCube_spiralHullSet (i : ℕ) : IsCoherentSetCube (spiralHullSet i) :=
  (propZRet_coherent_iff_isProjectiveMV
    (isRationalPolytopeCube_spiralHullSet i).isClosed
    (convex_cubeToReal_spiralHullSet i)).mpr (isProjectiveMV_spiralHullQuotient i)

/-- Each `Free(4(i+1)) / \overline{\mathscr{P}_i}` is a coherent MV-algebra. -/
theorem isCoherentMV_spiralHullQuotient (i : ℕ) :
    IsCoherentMV (freeQuotient (spiralDim i) (spiralHullSet i)) :=
  ⟨spiralDim i, spiralHullSet i, isCoherentSetCube_spiralHullSet i, ⟨MVEquiv.refl _⟩⟩

/-- Canonical surjective homomorphism
`k_i : Free(n_i) / \overline{\mathscr{P}_i} → Free(n_i) / \mathscr{P}_i` induced by
`\mathscr{P}_i ⊆ \overline{\mathscr{P}_i}`. -/
noncomputable def spiralHullSurjHom (i : ℕ) :
    MVHom (freeQuotient (spiralDim i) (spiralHullSet i))
      (freeQuotient (spiralDim i) (spiralSet i)) :=
  MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset (spiralSet_subset_spiralHullSet i)

@[simp] theorem spiralHullSurjHom_quotientMk (i : ℕ)
    (f : MVAlgebra.FreeMVAlgebra (Fin (spiralDim i))) :
    spiralHullSurjHom i
      ((MVAlgebra.FreeMVAlgebra.polyFilter (spiralHullSet i)).quotientMk f) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (spiralSet i)).quotientMk f := by rfl

/-- `spiralHullSurjHom i` (`k_i`) is surjective. -/
theorem spiralHullSurjHom_surjective (i : ℕ) :
    Function.Surjective (spiralHullSurjHom i) :=
  MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset_surjective (spiralSet_subset_spiralHullSet i)

/-- Projective section embedding
`j_i : Free(n_i) / \mathscr{P}_i → Free(n_i) / \overline{\mathscr{P}_i}` splitting `k_i`. -/
noncomputable def spiralHullEmbedHom (i : ℕ) :
    MVHom (freeQuotient (spiralDim i) (spiralSet i))
      (freeQuotient (spiralDim i) (spiralHullSet i)) :=
  (Classical.indefiniteDescription _
    (isProjectiveMV_spiralQuotient i (MVHom.id _)
      (spiralHullSurjHom i) (spiralHullSurjHom_surjective i))).1

/-- Retraction identity `k_i ∘ j_i = id`. -/
@[simp] theorem spiralHullSurjHom_comp_spiralHullEmbedHom (i : ℕ) :
    (spiralHullSurjHom i).comp (spiralHullEmbedHom i) =
      MVHom.id (freeQuotient (spiralDim i) (spiralSet i)) :=
  (Classical.indefiniteDescription _
    (isProjectiveMV_spiralQuotient i (MVHom.id _)
      (spiralHullSurjHom i) (spiralHullSurjHom_surjective i))).2

@[simp] theorem spiralHullSurjHom_spiralHullEmbedHom_apply (i : ℕ)
    (x : freeQuotient (spiralDim i) (spiralSet i)) :
    spiralHullSurjHom i (spiralHullEmbedHom i x) = x :=
  DFunLike.congr_fun (spiralHullSurjHom_comp_spiralHullEmbedHom i) x

/-- `spiralHullEmbedHom i` (`j_i`) is injective. -/
theorem spiralHullEmbedHom_injective (i : ℕ) :
    Function.Injective (spiralHullEmbedHom i) :=
  Function.LeftInverse.injective (spiralHullSurjHom_spiralHullEmbedHom_apply i)

/-- For every `i : ℕ`, both `\mathscr{P}_i` and `\overline{\mathscr{P}_i}` are `ℤ`-retracts of
`[0, 1]^{n_i}`, and `(j_i, k_i)` satisfies `Injective j_i`, `Surjective k_i`, and
`k_i ∘ j_i = id`. -/
theorem lemmaNullary1 (i : ℕ) :
    IsZRetract (spiralSet i) ∧
    IsZRetract (spiralHullSet i) ∧
    Function.Injective (spiralHullEmbedHom i) ∧
    Function.Surjective (spiralHullSurjHom i) ∧
    (spiralHullSurjHom i).comp (spiralHullEmbedHom i) =
      MVHom.id (freeQuotient (spiralDim i) (spiralSet i)) :=
  ⟨isZRetract_spiralSet i, isZRetract_spiralHullSet i, spiralHullEmbedHom_injective i,
    spiralHullSurjHom_surjective i, spiralHullSurjHom_comp_spiralHullEmbedHom i⟩

end CoherentSpiralClosures

section NullaryDiagramAndMainTheorem

universe u

/-- Composite homomorphism `j_i ∘ h_i : Free(2)/ℬ → Free(n_i)/\overline{\mathscr{P}_i}`. -/
noncomputable def spiralCoherentHom (i : ℕ) :
    MVHom (freeQuotient 2 borderSet) (freeQuotient (spiralDim i) (spiralHullSet i)) :=
  (spiralHullEmbedHom i).comp (spiralProjHom i)

/-- Definitional unfolding of `spiralCoherentHom`. -/
theorem spiralCoherentHom_def (i : ℕ) :
    spiralCoherentHom i = (spiralHullEmbedHom i).comp (spiralProjHom i) := by rfl

/-- Step factorization `j_i ∘ h_i = j_i ∘ p_{i+1} ∘ k_{i+1} ∘ j_{i+1} ∘ h_{i+1}` across adjacent
coherent spiral quotients. -/
theorem spiralCoherentHom_step_eq (i : ℕ) :
    (spiralHullEmbedHom i).comp (spiralProjHom i) =
      (((spiralHullEmbedHom i).comp (spiralTransitionHom i)).comp
        (spiralHullSurjHom (i + 1))).comp
          ((spiralHullEmbedHom (i + 1)).comp (spiralProjHom (i + 1))) := by
  have hassoc :
      (((spiralHullEmbedHom i).comp (spiralTransitionHom i)).comp
        (spiralHullSurjHom (i + 1))).comp
          ((spiralHullEmbedHom (i + 1)).comp (spiralProjHom (i + 1))) =
      ((spiralHullEmbedHom i).comp (spiralTransitionHom i)).comp
        (((spiralHullSurjHom (i + 1)).comp (spiralHullEmbedHom (i + 1))).comp
          (spiralProjHom (i + 1))) := by
    ext x; rfl
  rw [hassoc, spiralHullSurjHom_comp_spiralHullEmbedHom, MVHom.id_comp, MVHom.comp_assoc,
    spiralTransitionHom_comp_spiralProjHom]

/-- Strict upward obstruction (`j < i`): there is no homomorphism
`h : Free(n_j)/\overline{\mathscr{P}_j} → Free(n_i)/\overline{\mathscr{P}_i}` satisfying
`h ∘ j_j ∘ h_j = j_i ∘ h_i`. -/
theorem no_backward_hom_spiralHull {i j : ℕ} (hij : j < i) :
    ¬ ∃ h : MVHom (freeQuotient (spiralDim j) (spiralHullSet j))
        (freeQuotient (spiralDim i) (spiralHullSet i)),
      h.comp ((spiralHullEmbedHom j).comp (spiralProjHom j)) =
        (spiralHullEmbedHom i).comp (spiralProjHom i) := by
  rintro ⟨h, hh⟩
  let h' : MVHom (freeQuotient (spiralDim j) (spiralSet j))
      (freeQuotient (spiralDim i) (spiralSet i)) :=
    ((spiralHullSurjHom i).comp h).comp (spiralHullEmbedHom j)
  have hh' : h'.comp (spiralProjHom j) = spiralProjHom i := by
    have hassoc : h'.comp (spiralProjHom j) =
        (spiralHullSurjHom i).comp (h.comp ((spiralHullEmbedHom j).comp (spiralProjHom j))) := by
      ext x; rfl
    rw [hassoc, hh, ← MVHom.comp_assoc, spiralHullSurjHom_comp_spiralHullEmbedHom, MVHom.id_comp]
  exact no_backward_hom_spiral i j hij ⟨h', hh'⟩

/-- Every MV-homomorphism `h : Free(2)/ℬ → C` into a coherent MV-algebra `C` factors through
`j_{i₀} ∘ h_{i₀}` for some `i₀ : ℕ`. -/
theorem exists_factor_spiralHull_of_isCoherentMV {C : Type u} [MVAlgebra C]
    (hC : IsCoherentMV C) (h : MVHom (freeQuotient 2 borderSet) C) :
    ∃ (i₀ : ℕ) (h' : MVHom (freeQuotient (spiralDim i₀) (spiralHullSet i₀)) C),
      h = h'.comp ((spiralHullEmbedHom i₀).comp (spiralProjHom i₀)) := by
  obtain ⟨i₀, h'', hh''⟩ := exists_factor_of_isProjectiveMV (corProjProp hC).1 h
  refine ⟨i₀, h''.comp (spiralHullSurjHom i₀), ?_⟩
  have hassoc : (h''.comp (spiralHullSurjHom i₀)).comp
      ((spiralHullEmbedHom i₀).comp (spiralProjHom i₀)) =
      h''.comp (((spiralHullSurjHom i₀).comp (spiralHullEmbedHom i₀)).comp (spiralProjHom i₀)) := by
    ext x; rfl
  rw [hassoc, spiralHullSurjHom_comp_spiralHullEmbedHom, MVHom.id_comp, hh'']

/-- Coherent spiral diagram properties: step factorization, absence of reverse factorizations from
`i` to `i + 1`, and cofinality among homomorphisms into coherent MV-algebras. -/
theorem lemmaNullary2 :
    (∀ i : ℕ, (spiralHullEmbedHom i).comp (spiralProjHom i) =
      (((spiralHullEmbedHom i).comp (spiralTransitionHom i)).comp
        (spiralHullSurjHom (i + 1))).comp
          ((spiralHullEmbedHom (i + 1)).comp (spiralProjHom (i + 1)))) ∧
    (∀ i : ℕ, ¬ ∃ h : MVHom (freeQuotient (spiralDim i) (spiralHullSet i))
        (freeQuotient (spiralDim (i + 1)) (spiralHullSet (i + 1))),
      h.comp ((spiralHullEmbedHom i).comp (spiralProjHom i)) =
        (spiralHullEmbedHom (i + 1)).comp (spiralProjHom (i + 1))) ∧
    (∀ {C : Type u} [MVAlgebra C], IsCoherentMV C →
      ∀ h : MVHom (freeQuotient 2 borderSet) C,
        ∃ (i₀ : ℕ) (h' : MVHom (freeQuotient (spiralDim i₀) (spiralHullSet i₀)) C),
          h = h'.comp ((spiralHullEmbedHom i₀).comp (spiralProjHom i₀))) :=
  ⟨spiralCoherentHom_step_eq, fun i ↦ no_backward_hom_spiralHull (Nat.lt_succ_self i),
    fun hC h ↦ exists_factor_spiralHull_of_isCoherentMV hC h⟩

/-- The `i`-th algebraic probabilistic unifier `j_i ∘ h_i` (lifted to `Type u`) for
`algOfSymb borderSymbProblem`. -/
@[expose] noncomputable def spiralAlgUnifier (i : ℕ) :
    AlgProbUnifier.{u} (algOfSymb borderSymbProblem) where
  codomain := ULift.{u} (freeQuotient (spiralDim i) (spiralHullSet i))
  instMV := inferInstance
  coherent := (isCoherentMV_congr (mvEquivULift.{u} _)).mp (isCoherentMV_spiralHullQuotient i)
  hom := (mvEquivULift.{u} _).toMVHom.comp
    (((spiralHullEmbedHom i).comp (spiralProjHom i)).comp borderProblemEquiv.toMVHom)

/-- Nonemptiness of algebraic unifiers for `algOfSymb borderSymbProblem`. -/
instance instNonemptyAlgProbUnifierBorder :
    Nonempty (AlgProbUnifier.{u} (algOfSymb borderSymbProblem)) :=
  ⟨spiralAlgUnifier.{u} 0⟩

/-- Nonemptiness of symbolic unifiers for `borderSymbProblem`. -/
instance instNonemptySymbProbUnifierBorder :
    Nonempty (SymbProbUnifier borderSymbProblem) :=
  (nonempty_symbProbUnifier_iff_nonempty_algProbUnifier.{0} borderSymbProblem).mpr
    ⟨spiralAlgUnifier.{0} 0⟩

/-- Nonemptiness of the algebraic unifier poset `AlgUnifPoset (algOfSymb borderSymbProblem)`. -/
instance instNonemptyAlgUnifPosetBorder :
    Nonempty (AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) :=
  ⟨toAntisymmetrization (· ≤ ·) (spiralAlgUnifier.{u} 0)⟩

/-- Nonemptiness of the symbolic unifier poset `SymbUnifPoset borderSymbProblem`. -/
instance instNonemptySymbUnifPosetBorder :
    Nonempty (SymbUnifPoset borderSymbProblem) :=
  ⟨toAntisymmetrization (· ≤ ·) (Classical.choice instNonemptySymbProbUnifierBorder)⟩

/-- Adjacent step `spiralAlgUnifier i ≤ spiralAlgUnifier (i + 1)` in the generality preorder. -/
theorem spiralAlgUnifier_le_succ (i : ℕ) :
    spiralAlgUnifier.{u} i ≤ spiralAlgUnifier.{u} (i + 1) := by
  let step0 : MVHom (freeQuotient (spiralDim (i + 1)) (spiralHullSet (i + 1)))
      (freeQuotient (spiralDim i) (spiralHullSet i)) :=
    ((spiralHullEmbedHom i).comp (spiralTransitionHom i)).comp (spiralHullSurjHom (i + 1))
  let p : MVHom (ULift.{u} (freeQuotient (spiralDim (i + 1)) (spiralHullSet (i + 1))))
      (ULift.{u} (freeQuotient (spiralDim i) (spiralHullSet i))) :=
    (mvEquivULift.{u} _).toMVHom.comp (step0.comp (mvEquivULift.{u} _).symm.toMVHom)
  refine ⟨p, DFunLike.ext _ _ fun q ↦ ?_⟩
  change ULift.up (step0 (((spiralHullEmbedHom (i + 1)).comp (spiralProjHom (i + 1)))
    (borderProblemEquiv q))) =
    ULift.up (((spiralHullEmbedHom i).comp (spiralProjHom i)) (borderProblemEquiv q))
  exact congrArg ULift.up
    (DFunLike.congr_fun (spiralCoherentHom_step_eq i).symm (borderProblemEquiv q))

/-- Monotonicity `i ≤ j → spiralAlgUnifier i ≤ spiralAlgUnifier j`. -/
theorem spiralAlgUnifier_mono {i j : ℕ} (hij : i ≤ j) :
    spiralAlgUnifier.{u} i ≤ spiralAlgUnifier.{u} j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (spiralAlgUnifier_le_succ (i + d))

/-- Strict obstruction `j < i → ¬ (spiralAlgUnifier i ≤ spiralAlgUnifier j)`. -/
theorem not_spiralAlgUnifier_le_of_lt {i j : ℕ} (hij : j < i) :
    ¬ (spiralAlgUnifier.{u} i ≤ spiralAlgUnifier.{u} j) := by
  rintro ⟨p, hp⟩
  let p' : MVHom (ULift.{u} (freeQuotient (spiralDim j) (spiralHullSet j)))
      (ULift.{u} (freeQuotient (spiralDim i) (spiralHullSet i))) := p
  let h : MVHom (freeQuotient (spiralDim j) (spiralHullSet j))
      (freeQuotient (spiralDim i) (spiralHullSet i)) :=
    (mvEquivULift.{u} _).symm.toMVHom.comp (p'.comp (mvEquivULift.{u} _).toMVHom)
  refine no_backward_hom_spiralHull hij ⟨h, ?_⟩
  ext x
  have hpx := DFunLike.congr_fun hp (borderProblemEquiv.symm x)
  have hup := congrArg ULift.down hpx
  change h (((spiralHullEmbedHom j).comp (spiralProjHom j))
    (borderProblemEquiv (borderProblemEquiv.symm x))) =
    ((spiralHullEmbedHom i).comp (spiralProjHom i))
      (borderProblemEquiv (borderProblemEquiv.symm x)) at hup
  rwa [borderProblemEquiv.apply_symm_apply] at hup

/-- Exact order-characterization `spiralAlgUnifier i ≤ spiralAlgUnifier j ↔ i ≤ j`. -/
@[simp] theorem spiralAlgUnifier_le_iff {i j : ℕ} :
    spiralAlgUnifier.{u} i ≤ spiralAlgUnifier.{u} j ↔ i ≤ j :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_spiralAlgUnifier_le_of_lt hlt h, spiralAlgUnifier_mono⟩

/-- Order-embedding `ℕ ↪o AlgUnifPoset (algOfSymb borderSymbProblem)` exhibiting the strictly
ascending `ω`-chain `{[j_i ∘ h_i]}_{i : ℕ}`. -/
noncomputable def spiralChainOrderEmbedding :
    ℕ ↪o AlgUnifPoset.{u} (algOfSymb borderSymbProblem) :=
  OrderEmbedding.ofMapLEIff
    (fun i ↦ toAntisymmetrization (· ≤ ·) (spiralAlgUnifier.{u} i))
    fun {i j} ↦ by
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      exact spiralAlgUnifier_le_iff

/-- Cofinality of `spiralChainOrderEmbedding` in `AlgUnifPoset (algOfSymb borderSymbProblem)`. -/
theorem spiralChain_cofinal (u : AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) :
    ∃ i₀ : ℕ, u ≤ spiralChainOrderEmbedding.{u} i₀ := by
  induction u using Quotient.inductionOn with | _ v =>
  let _ := v.instMV
  let h : MVHom (freeQuotient 2 borderSet) v.codomain :=
    v.hom.comp borderProblemEquiv.symm.toMVHom
  obtain ⟨i₀, h', hh'⟩ := exists_factor_spiralHull_of_isCoherentMV v.coherent h
  refine ⟨i₀, toAntisymmetrization_le_toAntisymmetrization_iff.mpr ?_⟩
  let k' : MVHom (ULift.{u} (freeQuotient (spiralDim i₀) (spiralHullSet i₀))) v.codomain :=
    h'.comp (mvEquivULift.{u} _).symm.toMVHom
  refine ⟨k', DFunLike.ext _ _ fun q ↦ ?_⟩
  change h' (((spiralHullEmbedHom i₀).comp (spiralProjHom i₀)) (borderProblemEquiv q)) = v.hom q
  have hq := DFunLike.congr_fun hh' (borderProblemEquiv q)
  change v.hom (borderProblemEquiv.symm (borderProblemEquiv q)) = _ at hq
  rw [borderProblemEquiv.symm_apply_apply] at hq
  exact hq.symm

/-- `AlgUnifPoset (algOfSymb borderSymbProblem)` has no maximal elements. -/
theorem not_isMax_algUnifPoset_border
    (u : AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) : ¬ IsMax u := by
  intro hmax
  obtain ⟨i₀, hi₀⟩ := spiralChain_cofinal.{u} u
  have hlt : spiralChainOrderEmbedding.{u} i₀ < spiralChainOrderEmbedding.{u} (i₀ + 1) :=
    spiralChainOrderEmbedding.{u}.lt_iff_lt.mpr (Nat.lt_succ_self i₀)
  have hle : spiralChainOrderEmbedding.{u} (i₀ + 1) ≤ u := hmax (hi₀.trans hlt.le)
  exact not_le_of_gt hlt (hle.trans hi₀)

/-- `SymbUnifPoset borderSymbProblem` has no maximal elements. -/
theorem not_isMax_symbUnifPoset_border
    (u : SymbUnifPoset borderSymbProblem) : ¬ IsMax u := by
  intro hu
  let e := thmProbUnifGhilardi.{0} borderSymbProblem
  refine not_isMax_algUnifPoset_border.{0} (e u) fun b hb ↦ ?_
  have hb' : e u ≤ e (e.symm b) := by rwa [e.apply_symm_apply]
  have hle : e (e.symm b) ≤ e u := e.map_rel_iff.mpr (hu (e.map_rel_iff.mp hb'))
  rwa [e.apply_symm_apply] at hle

/-- `AlgUnifPoset (algOfSymb borderSymbProblem)` has nullary unification type. -/
theorem posetUnificationType_algBorder_eq_nullary :
    posetUnificationType (AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) = some .nullary := by
  refine posetUnificationType_eq_nullary_of_not_isCompleteMaxPoset fun hcomp ↦ ?_
  rw [isCompleteMaxPoset_def] at hcomp
  obtain ⟨m, hm, _⟩ := hcomp (spiralChainOrderEmbedding.{u} 0)
  exact not_isMax_algUnifPoset_border.{u} m hm

/-- `SymbUnifPoset borderSymbProblem` has nullary unification type. -/
theorem posetUnificationType_symbBorder_eq_nullary :
    posetUnificationType (SymbUnifPoset borderSymbProblem) = some .nullary :=
  (posetUnificationType_of_orderIso (thmProbUnifGhilardi.{0} borderSymbProblem)).trans
    posetUnificationType_algBorder_eq_nullary.{0}

/-- Genuine algebraic unifier-poset witness that `AlgUnifPoset (algOfSymb borderSymbProblem)` is
nonempty, has no greatest element, has an empty (hence finite) set of maximal elements, and has
nullary poset unification type. -/
theorem erratum_unificationType_border_poset :
    Nonempty (AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) ∧
    (¬ ∃ top : AlgUnifPoset.{u} (algOfSymb borderSymbProblem), ∀ u, u ≤ top) ∧
    {u : AlgUnifPoset.{u} (algOfSymb borderSymbProblem) | IsMax u} = ∅ ∧
    ({u : AlgUnifPoset.{u} (algOfSymb borderSymbProblem) | IsMax u}).Finite ∧
    posetUnificationType (AlgUnifPoset.{u} (algOfSymb borderSymbProblem)) = some .nullary := by
  have hempty : {u : AlgUnifPoset.{u} (algOfSymb borderSymbProblem) | IsMax u} = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu ↦ not_isMax_algUnifPoset_border.{u} u hu
  exact ⟨⟨spiralChainOrderEmbedding.{u} 0⟩,
    fun ⟨top, htop⟩ ↦ not_isMax_algUnifPoset_border.{u} top fun v _ ↦ htop v,
    hempty, hempty ▸ Set.finite_empty, posetUnificationType_algBorder_eq_nullary.{u}⟩

/-- Genuine symbolic unifier-poset witness that `SymbUnifPoset borderSymbProblem` is nonempty, has
no greatest element, has an empty (hence finite) set of maximal elements, and has nullary poset
unification type. -/
theorem erratum_unificationType_symbBorder_poset :
    Nonempty (SymbUnifPoset borderSymbProblem) ∧
    (¬ ∃ top : SymbUnifPoset borderSymbProblem, ∀ u, u ≤ top) ∧
    {u : SymbUnifPoset borderSymbProblem | IsMax u} = ∅ ∧
    ({u : SymbUnifPoset borderSymbProblem | IsMax u}).Finite ∧
    posetUnificationType (SymbUnifPoset borderSymbProblem) = some .nullary := by
  have hempty : {u : SymbUnifPoset borderSymbProblem | IsMax u} = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu ↦ not_isMax_symbUnifPoset_border u hu
  exact ⟨instNonemptySymbUnifPosetBorder,
    fun ⟨top, htop⟩ ↦ not_isMax_symbUnifPoset_border top fun v _ ↦ htop v,
    hempty, hempty ▸ Set.finite_empty, posetUnificationType_symbBorder_eq_nullary⟩

/-- The algebraic probabilistic unification type of `FP(Ł, Ł)` is `nullary`. -/
theorem algebraicUnificationType_eq_nullary :
    algebraicUnificationType.{u} = .nullary := by
  rw [algebraicUnificationType_def]
  exact worstUnificationType_eq_nullary_of_exists
    ⟨algOfSymb borderSymbProblem, posetUnificationType_algBorder_eq_nullary.{u}⟩

/-- The symbolic probabilistic unification type of `FP(Ł, Ł)` is `nullary`. -/
theorem symbolicUnificationType_eq_nullary :
    symbolicUnificationType = .nullary :=
  (thmUnificationType.{0}).trans algebraicUnificationType_eq_nullary.{0}

/-- Both the symbolic and algebraic probabilistic unification types of `FP(Ł, Ł)` are
`UnificationType.nullary`. -/
theorem thmProbUnifNullary :
    symbolicUnificationType = .nullary ∧ algebraicUnificationType.{u} = .nullary :=
  ⟨symbolicUnificationType_eq_nullary, algebraicUnificationType_eq_nullary.{u}⟩

end NullaryDiagramAndMainTheorem

end Papers.arxiv_2303_06963
