module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gollapudi, Sepideh Mahabadi,
   Varun Sivashankar, "Composable Coresets for Determinant Maximization: Greedy is Almost
   Optimal", arXiv:2309.15286, https://arxiv.org/abs/2309.15286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MinHeight
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Determinant Maximization and Composable Coresets

Core mathematical definitions and foundational API for the formalization of
Gollapudi, Mahabadi, and Sivashankar, *Composable Coresets for Determinant Maximization:
Greedy is Almost Optimal* (`arXiv:2309.15286`).

## Main definitions

- `finsetVol` and `finsetDet`: parallelotope volume and Gram determinant of a finite vector set,
  built on `InnerProductSpace.parallelepipedVol`.
- `maxVol` and `maxDet`: maximum `k`-subset volume and Gram determinant over a finite point set
  (Section 1, `\maxvol_k` and `\maxdet_k`).
- `finsetInsert`, `swapFinset`, `rangeFinset`, `prefixFinset`, `finsetBiUnion`: classical finite
  set operations requiring no computable `DecidableEq` instance in theorem signatures.
- `IsLocallyOptimal`: `(1 + ε)`-locally optimal `k`-subset (Definition 1, `main.tex:159-164`).
- `IsGreedySeq`, `IsStrictGreedySeq`, and `IsGreedyOutput`: greedy volume maximization
  (Algorithm 1, , `main.tex:210-226`).
- `LocalSearchStep`, `IsLocalSearchOutput`: local search with parameter `ε`
  (Algorithm 2, , `main.tex:230-247`).
- `prefixSpan`, `gramSchmidtVec`, `afterPrefixResidual`: Gram–Schmidt orthogonalization and
  subspace-projection residuals used in Section 2 (`main.tex:264-274`).

## Main results

- `finsetVol_finsetInsert`: base-times-height formula for inserting a point into a finite set.
- `exists_isGreedySeq` and `exists_isGreedyOutput`: existence of greedy sequences and outputs.
- `IsStrictGreedySeq.eq_of_isGreedySeq`: strict maximizers force unique greedy outputs.
- `finsetVol_pos_of_isGreedyOutput`: greedy preserves positive volume when `maxVol k P > 0`.
- `exists_isLocalSearchOutput`: termination of local search for every `ε ≥ 0`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_15286

section FinsetHelpers

variable {α : Type*}

/-- Classical insertion into a `Finset`, avoiding `[DecidableEq α]` in signatures. -/
noncomputable def finsetInsert (a : α) (S : Finset α) : Finset α :=
  let _ := Classical.decEq α
  insert a S

/-- Classical single-element swap `S - v + w` on a `Finset`, avoiding `[DecidableEq α]`. -/
noncomputable def swapFinset (S : Finset α) (v w : α) : Finset α :=
  let _ := Classical.decEq α
  insert w (S.erase v)

/-- Classical image of a `Fin k`-indexed family as a `Finset`. -/
noncomputable def rangeFinset {k : ℕ} (v : Fin k → α) : Finset α :=
  let _ := Classical.decEq α
  Finset.univ.image v

/-- Classical prefix image `{v j | j < i}` of a `Fin k`-indexed sequence. -/
noncomputable def prefixFinset {k : ℕ} (v : Fin k → α) (i : Fin k) : Finset α :=
  let _ := Classical.decEq α
  (Finset.univ.filter (· < i)).image v

/-- Classical finite union `⋃ i, P i` of an indexed family of `Finset`s. -/
noncomputable def finsetBiUnion {ι : Type*} [Fintype ι] (P : ι → Finset α) : Finset α :=
  let _ := Classical.decEq α
  Finset.univ.biUnion P

/-- Membership in `finsetInsert a S`. -/
@[simp]
theorem mem_finsetInsert {a x : α} {S : Finset α} :
    x ∈ finsetInsert a S ↔ x = a ∨ x ∈ S := by
  classical
  simp [finsetInsert]

/-- `finsetInsert` agrees with `insert` under any `DecidableEq` instance. -/
theorem finsetInsert_eq_insert [DecidableEq α] (a : α) (S : Finset α) :
    finsetInsert a S = insert a S := by
  ext x
  simp

/-- Membership in `swapFinset S v w`. -/
theorem mem_swapFinset_iff {S : Finset α} {v w x : α} :
    x ∈ swapFinset S v w ↔ x = w ∨ (x ≠ v ∧ x ∈ S) := by
  classical
  simp [swapFinset]

/-- `swapFinset` agrees with `insert w (S.erase v)` under any `DecidableEq` instance. -/
theorem swapFinset_eq_insert_erase [DecidableEq α] (S : Finset α) (v w : α) :
    swapFinset S v w = insert w (S.erase v) := by
  ext x
  simp [mem_swapFinset_iff]

/-- Membership in `rangeFinset v`. -/
theorem mem_rangeFinset_iff {k : ℕ} {v : Fin k → α} {x : α} :
    x ∈ rangeFinset v ↔ ∃ i : Fin k, v i = x := by
  classical
  simp [rangeFinset]

/-- `rangeFinset v` agrees with `Finset.univ.image v` under any `DecidableEq` instance. -/
theorem rangeFinset_eq_image [DecidableEq α] {k : ℕ} (v : Fin k → α) :
    rangeFinset v = Finset.univ.image v := by
  ext x
  simp [mem_rangeFinset_iff]

/-- Cardinality of `rangeFinset v` for an injective `v : Fin k → α`. -/
theorem card_rangeFinset_of_injective {k : ℕ} {v : Fin k → α} (hv : Function.Injective v) :
    (rangeFinset v).card = k := by
  classical
  rw [rangeFinset_eq_image, Finset.card_image_of_injective _ hv, Finset.card_fin]

/-- Membership in `prefixFinset v i`. -/
theorem mem_prefixFinset_iff {k : ℕ} {v : Fin k → α} {i : Fin k} {x : α} :
    x ∈ prefixFinset v i ↔ ∃ j : Fin k, j < i ∧ v j = x := by
  classical
  simp [prefixFinset]

/-- Membership in `finsetBiUnion P`. -/
theorem mem_finsetBiUnion_iff {ι : Type*} [Fintype ι] {P : ι → Finset α} {x : α} :
    x ∈ finsetBiUnion P ↔ ∃ i : ι, x ∈ P i := by
  classical
  simp [finsetBiUnion]

/-- Each `P i` is a subset of `finsetBiUnion P`. -/
theorem subset_finsetBiUnion {ι : Type*} [Fintype ι] (P : ι → Finset α) (i : ι) :
    P i ⊆ finsetBiUnion P := by
  intro x hx
  exact mem_finsetBiUnion_iff.mpr ⟨i, hx⟩

/-- Every element of `prefixFinset v i` lies in `P` when `∀ j, v j ∈ P`. -/
theorem prefixFinset_subset {k : ℕ} {P : Finset α} {v : Fin k → α} (hv : ∀ j, v j ∈ P)
    (i : Fin k) : prefixFinset v i ⊆ P := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_prefixFinset_iff.mp hx
  exact hv j

/-- For an injective sequence `v : Fin k → α`, `v i ∉ prefixFinset v i`. -/
theorem not_mem_prefixFinset {k : ℕ} {v : Fin k → α} (hinj : Function.Injective v) (i : Fin k) :
    v i ∉ prefixFinset v i := by
  intro h
  obtain ⟨j, hji, hv⟩ := mem_prefixFinset_iff.mp h
  exact (ne_of_lt hji) (hinj hv)

end FinsetHelpers

section VolumeAndDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Parallelotope volume of a finite set `S` of vectors in a real inner product space,
defined via `InnerProductSpace.parallelepipedVol` over an arbitrary enumeration of `S`. -/
noncomputable def finsetVol (S : Finset E) : ℝ :=
  InnerProductSpace.parallelepipedVol (fun i : Fin S.card ↦ (S.equivFin.symm i : E))

/-- Gram determinant (squared parallelotope volume) of a finite set `S` of vectors. -/
noncomputable def finsetDet (S : Finset E) : ℝ :=
  finsetVol S ^ 2

/-- Gram determinant equals the square of the parallelotope volume. -/
theorem finsetDet_eq_sq (S : Finset E) : finsetDet S = finsetVol S ^ 2 := by
  unfold finsetDet
  rfl

/-- Parallelotope volume of a finite set is always nonnegative. -/
theorem finsetVol_nonneg (S : Finset E) : 0 ≤ finsetVol S :=
  InnerProductSpace.parallelepipedVol_nonneg _

/-- Gram determinant of a finite set is always nonnegative. -/
theorem finsetDet_nonneg (S : Finset E) : 0 ≤ finsetDet S :=
  sq_nonneg _

/-- `finsetVol S` equals `parallelepipedVol` for any equivalence `Fin k ≃ S`. -/
theorem finsetVol_eq_parallelepipedVol {k : ℕ} {S : Finset E} (e : Fin k ≃ S) :
    finsetVol S = InnerProductSpace.parallelepipedVol (fun i ↦ (e i : E)) := by
  have hk : S.card = k := by
    simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
  subst hk
  let σ : Equiv.Perm (Fin S.card) := S.equivFin.symm.trans e.symm
  have hcomp : (fun i : Fin S.card ↦ (e i : E)) ∘ σ =
      (fun i : Fin S.card ↦ (S.equivFin.symm i : E)) := by
    funext i
    simp [σ]
  rw [finsetVol, ← hcomp, InnerProductSpace.parallelepipedVol_perm]

/-- `finsetDet S` equals the determinant of the Gram matrix for any equivalence `Fin k ≃ S`. -/
theorem finsetDet_eq_det_gram {k : ℕ} {S : Finset E} (e : Fin k ≃ S) :
    finsetDet S = (Matrix.gram ℝ (fun i ↦ (e i : E))).det := by
  rw [finsetDet, finsetVol_eq_parallelepipedVol e, InnerProductSpace.parallelepipedVol_sq]

/-- For an injective tuple `a : Fin k → E`, `finsetVol (rangeFinset a)` equals
`parallelepipedVol a`. -/
theorem finsetVol_rangeFinset_of_injective {k : ℕ} {a : Fin k → E} (ha : Function.Injective a) :
    finsetVol (rangeFinset a) = InnerProductSpace.parallelepipedVol a := by
  let e : Fin k ≃ rangeFinset a :=
    Equiv.ofBijective (fun i ↦ ⟨a i, mem_rangeFinset_iff.mpr ⟨i, rfl⟩⟩)
      ⟨fun i j h ↦ ha (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, rfl⟩ := mem_rangeFinset_iff.mp hy
        exact ⟨i, rfl⟩⟩
  exact finsetVol_eq_parallelepipedVol e

/-- For an injective tuple `a : Fin k → E`, `finsetDet (rangeFinset a)` equals
`(Matrix.gram ℝ a).det`. -/
theorem finsetDet_rangeFinset_of_injective {k : ℕ} {a : Fin k → E} (ha : Function.Injective a) :
    finsetDet (rangeFinset a) = (Matrix.gram ℝ a).det := by
  rw [finsetDet, finsetVol_rangeFinset_of_injective ha, InnerProductSpace.parallelepipedVol_sq]

/-- Volume of the empty set is `1`. -/
@[simp]
theorem finsetVol_empty : finsetVol (∅ : Finset E) = 1 := by
  have e : Fin 0 ≃ (∅ : Finset E) :=
    { toFun := fun i ↦ Fin.elim0 i
      invFun := fun x ↦ absurd x.2 (Finset.notMem_empty _)
      left_inv := fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ absurd x.2 (Finset.notMem_empty _) }
  rw [finsetVol_eq_parallelepipedVol e, InnerProductSpace.parallelepipedVol_fin_zero]

/-- Determinant of the empty set is `1`. -/
@[simp]
theorem finsetDet_empty : finsetDet (∅ : Finset E) = 1 := by
  simp [finsetDet]

/-- Volume of a singleton `{v}` equals `‖v‖`. -/
@[simp]
theorem finsetVol_singleton (v : E) : finsetVol ({v} : Finset E) = ‖v‖ := by
  let e : Fin 1 ≃ ({v} : Finset E) :=
    { toFun := fun _ ↦ ⟨v, Finset.mem_singleton_self v⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ (Fin.eq_zero i).symm
      right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
  rw [finsetVol_eq_parallelepipedVol e, InnerProductSpace.parallelepipedVol_fin_one]
  simp [e]

/-- Determinant of a singleton `{v}` equals `‖v‖ ^ 2`. -/
@[simp]
theorem finsetDet_singleton (v : E) : finsetDet ({v} : Finset E) = ‖v‖ ^ 2 := by
  simp [finsetDet]

/-- Positive volume of `S` is equivalent to linear independence of its elements. -/
theorem finsetVol_pos_iff_linearIndependent (S : Finset E) :
    0 < finsetVol S ↔ LinearIndependent ℝ (fun x : S ↦ (x : E)) := by
  rw [finsetVol, InnerProductSpace.parallelepipedVol_pos_iff_linearIndependent]
  exact linearIndependent_equiv' S.equivFin.symm rfl

/-- Base-times-height formula for inserting a new vector `v ∉ S` into `S`. -/
theorem finsetVol_finsetInsert (S : Finset E) {v : E} (hv : v ∉ S) :
    finsetVol (finsetInsert v S) =
      Metric.infDist v (Submodule.span ℝ (S : Set E) : Set E) * finsetVol S := by
  classical
  rw [finsetInsert_eq_insert]
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eIns : Fin (S.card + 1) ≃ ↥(insert v S) :=
    Equiv.ofBijective
      (Fin.cons ⟨v, Finset.mem_insert_self v S⟩
        (fun i ↦ ⟨(eS i : E), Finset.mem_insert_of_mem (eS i).2⟩))
      ⟨by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
          exfalso
          have hval : v = (eS j' : E) := by simpa using congrArg Subtype.val hij
          exact hv (hval ▸ (eS j').2)
        · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
          · exfalso
            have hval : (eS i' : E) = v := by simpa using congrArg Subtype.val hij
            exact hv (hval ▸ (eS i').2)
          · have hval : eS i' = eS j' := Subtype.ext (by simpa using congrArg Subtype.val hij)
            exact congrArg Fin.succ (eS.injective hval),
       by
        rintro ⟨y, hy⟩
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact ⟨0, by simp⟩
        · exact ⟨(eS.symm ⟨y, hyS⟩).succ, by simp⟩⟩
  rw [finsetVol_eq_parallelepipedVol eIns,
    InnerProductSpace.parallelepipedVol_eq_infDist_mul _ (0 : Fin (S.card + 1))]
  have h0 : (eIns 0 : E) = v := rfl
  have hcomp : (fun i : Fin S.card ↦ (eIns ((0 : Fin (S.card + 1)).succAbove i) : E)) =
      fun i : Fin S.card ↦ (eS i : E) := by
    funext i
    rfl
  have hrange : Set.range (fun i : Fin S.card ↦ (eS i : E)) = (S : Set E) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eS i).2
    · intro hx
      exact ⟨eS.symm ⟨x, hx⟩, by simp⟩
  rw [h0]
  change Metric.infDist v
      (Submodule.span ℝ (Set.range (fun i : Fin S.card ↦ (eIns (Fin.succAbove 0 i) : E))) :
        Set E) *
      InnerProductSpace.parallelepipedVol (fun i : Fin S.card ↦ (eIns (Fin.succAbove 0 i) : E)) =
    Metric.infDist v (Submodule.span ℝ (S : Set E) : Set E) * finsetVol S
  rw [hcomp, hrange, ← finsetVol_eq_parallelepipedVol eS]

/-- Base-times-height formula for `insert v S` when `[DecidableEq E]` is available. -/
theorem finsetVol_insert [DecidableEq E] (S : Finset E) {v : E} (hv : v ∉ S) :
    finsetVol (insert v S) =
      Metric.infDist v (Submodule.span ℝ (S : Set E) : Set E) * finsetVol S := by
  rw [← finsetInsert_eq_insert, finsetVol_finsetInsert S hv]

/-- If `v ∉ S` lies in `span(S)`, then `finsetVol (finsetInsert v S) = 0`. -/
theorem finsetVol_finsetInsert_eq_zero_of_mem_span (S : Finset E) {v : E} (hv : v ∉ S)
    (hspan : v ∈ Submodule.span ℝ (S : Set E)) : finsetVol (finsetInsert v S) = 0 := by
  rw [finsetVol_finsetInsert S hv, Metric.infDist_zero_of_mem hspan, zero_mul]

/-- Distance from `x` to a finite-dimensional submodule `W` equals `‖x - W.starProjection x‖`. -/
theorem infDist_submodule_eq_norm_sub_starProjection (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (x : E) : Metric.infDist x (W : Set E) = ‖x - W.starProjection x‖ := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [← W.dist_starProjection_eq_infDist x, dist_eq_norm]

/-- `finsetVol` is preserved by linear isometries. -/
theorem finsetVol_map_linearIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗᵢ[ℝ] F) (S : Finset E) :
    finsetVol (S.map ⟨T, T.injective⟩) = finsetVol S := by
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eT : Fin S.card ≃ S.map ⟨T, T.injective⟩ :=
    { toFun := fun i ↦ ⟨T (eS i), Finset.mem_map_of_mem ⟨T, T.injective⟩ (eS i).2⟩
      invFun := fun y ↦
        eS.symm ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun i ↦ by
        apply eS.injective
        apply Subtype.ext
        have hspec :=
          (Finset.mem_map.mp (Finset.mem_map_of_mem ⟨T, T.injective⟩ (eS i).2)).choose_spec.2
        exact T.injective (by simpa using hspec)
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hspec := (Finset.mem_map.mp y.2).choose_spec.2
        simpa using hspec }
  rw [finsetVol_eq_parallelepipedVol eT, finsetVol_eq_parallelepipedVol eS,
    InnerProductSpace.parallelepipedVol_def, InnerProductSpace.parallelepipedVol_def]
  congr 2
  ext i j
  simp [Matrix.gram_apply, eT, T.inner_map_map]

/-- Scaling every vector in a `k`-tuple `a` by `c ≥ 0` scales `parallelepipedVol a` by `c ^ k`. -/
theorem parallelepipedVol_smul {k : ℕ} (c : ℝ) (hc : 0 ≤ c) (a : Fin k → E) :
    InnerProductSpace.parallelepipedVol (fun i ↦ c • a i) =
      c ^ k * InnerProductSpace.parallelepipedVol a := by
  have hgram : Matrix.gram ℝ (fun i ↦ c • a i) = (c ^ 2) • Matrix.gram ℝ a := by
    ext i j
    simp [Matrix.gram_apply, inner_smul_left, inner_smul_right]
    ring
  rw [InnerProductSpace.parallelepipedVol_def, InnerProductSpace.parallelepipedVol_def, hgram,
    Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm 2 k, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc k)]

end VolumeAndDet

section MaxVolAndMaxDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum parallelotope volume over all `k`-element subsets of `P` (`\maxvol_k(P)`),
defaulting to `0` when `P.card < k`. -/
noncomputable def maxVol (k : ℕ) (P : Finset E) : ℝ :=
  if h : (P.powersetCard k).Nonempty then
    (P.powersetCard k).sup' h finsetVol
  else 0

/-- Maximum Gram determinant over all `k`-element subsets of `P` (`\maxdet_k(P)`),
satisfying `maxDet k P = maxVol k P ^ 2`. -/
noncomputable def maxDet (k : ℕ) (P : Finset E) : ℝ :=
  maxVol k P ^ 2

/-- Maximum Gram determinant equals the square of the maximum volume. -/
theorem maxDet_eq_sq (k : ℕ) (P : Finset E) : maxDet k P = maxVol k P ^ 2 := by
  unfold maxDet
  rfl

/-- `maxVol k P` is nonnegative. -/
theorem maxVol_nonneg (k : ℕ) (P : Finset E) : 0 ≤ maxVol k P := by
  unfold maxVol
  split_ifs with h
  · obtain ⟨S, hS⟩ := h
    exact le_trans (finsetVol_nonneg S) (Finset.le_sup' finsetVol hS)
  · exact le_rfl

/-- `maxDet k P` is nonnegative. -/
theorem maxDet_nonneg (k : ℕ) (P : Finset E) : 0 ≤ maxDet k P :=
  sq_nonneg _

/-- Any `k`-subset `S ⊆ P` has `finsetVol S ≤ maxVol k P`. -/
theorem finsetVol_le_maxVol {k : ℕ} {P S : Finset E} (hSP : S ⊆ P) (hcard : S.card = k) :
    finsetVol S ≤ maxVol k P := by
  have hmem : S ∈ P.powersetCard k := Finset.mem_powersetCard.mpr ⟨hSP, hcard⟩
  have hne : (P.powersetCard k).Nonempty := ⟨S, hmem⟩
  simp only [maxVol, hne, ↓reduceDIte]
  exact Finset.le_sup' finsetVol hmem

/-- Any `k`-subset `S ⊆ P` has `finsetDet S ≤ maxDet k P`. -/
theorem finsetDet_le_maxDet {k : ℕ} {P S : Finset E} (hSP : S ⊆ P) (hcard : S.card = k) :
    finsetDet S ≤ maxDet k P := by
  rw [finsetDet, maxDet]
  exact pow_le_pow_left₀ (finsetVol_nonneg S) (finsetVol_le_maxVol hSP hcard) 2

/-- Upper bound criterion for `maxVol k P`. -/
theorem maxVol_le_iff {k : ℕ} {P : Finset E} {r : ℝ} (hr : 0 ≤ r) :
    maxVol k P ≤ r ↔ ∀ S ⊆ P, S.card = k → finsetVol S ≤ r := by
  constructor
  · intro h S hSP hcard
    exact le_trans (finsetVol_le_maxVol hSP hcard) h
  · intro h
    unfold maxVol
    split_ifs with hne
    · rw [Finset.sup'_le_iff]
      intro S hS
      obtain ⟨hSP, hcard⟩ := Finset.mem_powersetCard.mp hS
      exact h S hSP hcard
    · exact hr

/-- Upper bound criterion for `maxDet k P`. -/
theorem maxDet_le_iff {k : ℕ} {P : Finset E} {r : ℝ} (hr : 0 ≤ r) :
    maxDet k P ≤ r ↔ ∀ S ⊆ P, S.card = k → finsetDet S ≤ r := by
  constructor
  · intro h S hSP hcard
    exact le_trans (finsetDet_le_maxDet hSP hcard) h
  · intro h
    have hvol : maxVol k P ≤ Real.sqrt r := by
      rw [maxVol_le_iff (Real.sqrt_nonneg r)]
      intro S hSP hcard
      have hdet := h S hSP hcard
      rw [finsetDet] at hdet
      exact (Real.le_sqrt (finsetVol_nonneg S) hr).mpr hdet
    rw [maxDet]
    calc maxVol k P ^ 2 ≤ Real.sqrt r ^ 2 :=
          pow_le_pow_left₀ (maxVol_nonneg k P) hvol 2
      _ = r := Real.sq_sqrt hr

/-- When `k ≤ P.card`, the maximum `maxVol k P` (and `maxDet k P`) is attained by some `k`-subset
`S ⊆ P`. -/
theorem exists_subset_finsetVol_eq_maxVol {k : ℕ} {P : Finset E} (hk : k ≤ P.card) :
    ∃ S ⊆ P, S.card = k ∧ finsetVol S = maxVol k P ∧ finsetDet S = maxDet k P := by
  have hne : (P.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup' hne finsetVol
  obtain ⟨hSP, hcard⟩ := Finset.mem_powersetCard.mp hS
  refine ⟨S, hSP, hcard, ?_, ?_⟩
  · simp only [maxVol, hne, ↓reduceDIte, ← hmax]
  · simp only [finsetDet, maxDet, maxVol, hne, ↓reduceDIte, ← hmax]

/-- Monotonicity of `maxVol` in the point set. -/
theorem maxVol_mono {k : ℕ} {P Q : Finset E} (hPQ : P ⊆ Q) : maxVol k P ≤ maxVol k Q := by
  rw [maxVol_le_iff (maxVol_nonneg k Q)]
  intro S hSP hcard
  exact finsetVol_le_maxVol (hSP.trans hPQ) hcard

/-- Monotonicity of `maxDet` in the point set. -/
theorem maxDet_mono {k : ℕ} {P Q : Finset E} (hPQ : P ⊆ Q) : maxDet k P ≤ maxDet k Q :=
  pow_le_pow_left₀ (maxVol_nonneg k P) (maxVol_mono hPQ) 2

end MaxVolAndMaxDet

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 1 (`main.tex:159-164`): `C ⊆ P` with `C.card = k` is a `(1 + ε)`-locally optimal
solution for volume maximization if for every `v ∈ C` and `w ∈ P` with `w ∉ C`,
`finsetVol (swapFinset C v w) ≤ (1 + ε) * finsetVol C`. -/
def IsLocallyOptimal (P C : Finset E) (k : ℕ) (ε : ℝ) : Prop :=
  C ⊆ P ∧ C.card = k ∧
    ∀ v ∈ C, ∀ w ∈ P, w ∉ C → finsetVol (swapFinset C v w) ≤ (1 + ε) * finsetVol C

/-- Characterization of `IsLocallyOptimal`. -/
theorem isLocallyOptimal_iff {P C : Finset E} {k : ℕ} {ε : ℝ} :
    IsLocallyOptimal P C k ε ↔
      C ⊆ P ∧ C.card = k ∧
        ∀ v ∈ C, ∀ w ∈ P, w ∉ C → finsetVol (swapFinset C v w) ≤ (1 + ε) * finsetVol C :=
  Iff.rfl

/-- Subset inclusion from `IsLocallyOptimal`. -/
theorem IsLocallyOptimal.subset {P C : Finset E} {k : ℕ} {ε : ℝ}
    (h : IsLocallyOptimal P C k ε) : C ⊆ P := h.1

/-- Cardinality from `IsLocallyOptimal`. -/
theorem IsLocallyOptimal.card_eq {P C : Finset E} {k : ℕ} {ε : ℝ}
    (h : IsLocallyOptimal P C k ε) : C.card = k := h.2.1

/-- Swap bound from `IsLocallyOptimal`. -/
theorem IsLocallyOptimal.swap_le {P C : Finset E} {k : ℕ} {ε : ℝ}
    (h : IsLocallyOptimal P C k ε) {v w : E} (hv : v ∈ C) (hwP : w ∈ P) (hwC : w ∉ C) :
    finsetVol (swapFinset C v w) ≤ (1 + ε) * finsetVol C :=
  h.2.2 v hv w hwP hwC

/-- Algorithm 1 (, `main.tex:210-226`): an ordered sequence `v : Fin k → E` is a
valid execution of the greedy algorithm on `P` if its elements are distinct points of `P` and at
each step `i`, `v i` maximizes `finsetVol (finsetInsert p (prefixFinset v i))` over
`p ∈ P` with `p ∉ prefixFinset v i`. -/
def IsGreedySeq (P : Finset E) {k : ℕ} (v : Fin k → E) : Prop :=
  (∀ i : Fin k, v i ∈ P) ∧ Function.Injective v ∧
    ∀ i : Fin k, ∀ p ∈ P, p ∉ prefixFinset v i →
      finsetVol (finsetInsert p (prefixFinset v i)) ≤
        finsetVol (finsetInsert (v i) (prefixFinset v i))

/-- Characterization of `IsGreedySeq`. -/
theorem isGreedySeq_iff {P : Finset E} {k : ℕ} {v : Fin k → E} :
    IsGreedySeq P v ↔
      (∀ i : Fin k, v i ∈ P) ∧ Function.Injective v ∧
        ∀ i : Fin k, ∀ p ∈ P, p ∉ prefixFinset v i →
          finsetVol (finsetInsert p (prefixFinset v i)) ≤
            finsetVol (finsetInsert (v i) (prefixFinset v i)) :=
  Iff.rfl

/-- A greedy sequence with a strict unique maximizer at every step (zero ties). -/
def IsStrictGreedySeq (P : Finset E) {k : ℕ} (v : Fin k → E) : Prop :=
  (∀ i : Fin k, v i ∈ P) ∧ Function.Injective v ∧
    ∀ i : Fin k, ∀ p ∈ P, p ∉ prefixFinset v i → p ≠ v i →
      finsetVol (finsetInsert p (prefixFinset v i)) <
        finsetVol (finsetInsert (v i) (prefixFinset v i))

/-- Characterization of `IsStrictGreedySeq`. -/
theorem isStrictGreedySeq_iff {P : Finset E} {k : ℕ} {v : Fin k → E} :
    IsStrictGreedySeq P v ↔
      (∀ i : Fin k, v i ∈ P) ∧ Function.Injective v ∧
        ∀ i : Fin k, ∀ p ∈ P, p ∉ prefixFinset v i → p ≠ v i →
          finsetVol (finsetInsert p (prefixFinset v i)) <
            finsetVol (finsetInsert (v i) (prefixFinset v i)) :=
  Iff.rfl

/-- Every strict greedy sequence is a greedy sequence. -/
theorem IsStrictGreedySeq.isGreedySeq {P : Finset E} {k : ℕ} {v : Fin k → E}
    (hv : IsStrictGreedySeq P v) : IsGreedySeq P v := by
  refine ⟨hv.1, hv.2.1, fun i p hpP hpnot ↦ ?_⟩
  by_cases hEq : p = v i
  · rw [hEq]
  · exact (hv.2.2 i p hpP hpnot hEq).le

/-- A strict greedy sequence is the unique greedy sequence on `P`. -/
theorem IsStrictGreedySeq.eq_of_isGreedySeq {P : Finset E} {k : ℕ} {v u : Fin k → E}
    (hv : IsStrictGreedySeq P v) (hu : IsGreedySeq P u) : u = v := by
  have hval : ∀ m : ℕ, ∀ (i : Fin k), i.val = m → u i = v i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      have hpref : prefixFinset u i = prefixFinset v i := by
        ext x
        simp only [mem_prefixFinset_iff]
        constructor
        · rintro ⟨j, hji, rfl⟩
          exact ⟨j, hji, (ih j.val (hi ▸ hji) j rfl).symm⟩
        · rintro ⟨j, hji, rfl⟩
          exact ⟨j, hji, ih j.val (hi ▸ hji) j rfl⟩
      by_contra hne
      have hui_not : u i ∉ prefixFinset v i := by
        rw [← hpref]
        exact not_mem_prefixFinset hu.2.1 i
      have hvi_not : v i ∉ prefixFinset u i := by
        rw [hpref]
        exact not_mem_prefixFinset hv.2.1 i
      have hlt := hv.2.2 i (u i) (hu.1 i) hui_not hne
      have hle := hu.2.2 i (v i) (hv.1 i) hvi_not
      rw [hpref] at hle
      exact not_lt_of_ge hle hlt
  funext i
  exact hval i.val i rfl

/-- A `k`-element subset `C ⊆ P` is an output of the greedy algorithm (Algorithm 1) if it is the
range of some valid greedy sequence `v : Fin k → E`. -/
def IsGreedyOutput (P C : Finset E) (k : ℕ) : Prop :=
  ∃ v : Fin k → E, IsGreedySeq P v ∧ C = rangeFinset v

/-- Characterization of `IsGreedyOutput`. -/
theorem isGreedyOutput_iff {P C : Finset E} {k : ℕ} :
    IsGreedyOutput P C k ↔ ∃ v : Fin k → E, IsGreedySeq P v ∧ C = rangeFinset v :=
  Iff.rfl

/-- Every greedy output is a `k`-element subset of `P`. -/
theorem IsGreedyOutput.subset_and_card {P C : Finset E} {k : ℕ} (h : IsGreedyOutput P C k) :
    C ⊆ P ∧ C.card = k := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨?_, card_rangeFinset_of_injective hv.2.1⟩
  intro x hx
  obtain ⟨i, rfl⟩ := mem_rangeFinset_iff.mp hx
  exact hv.1 i

/-- When `P` admits a strict greedy sequence `v`, `rangeFinset v` is the unique greedy output. -/
theorem IsStrictGreedySeq.eq_rangeFinset_of_isGreedyOutput {P C : Finset E} {k : ℕ}
    {v : Fin k → E} (hv : IsStrictGreedySeq P v) (hC : IsGreedyOutput P C k) :
    C = rangeFinset v := by
  obtain ⟨u, hu, rfl⟩ := hC
  rw [hv.eq_of_isGreedySeq hu]

/-- Existence of a greedy sequence on any finite set `P` with `k ≤ P.card`. -/
theorem exists_isGreedySeq (P : Finset E) {k : ℕ} (hk : k ≤ P.card) :
    ∃ v : Fin k → E, IsGreedySeq P v := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
    let C : Finset E := rangeFinset v
    have hCsub : C ⊆ P := by
      intro x hx
      obtain ⟨i, rfl⟩ := mem_rangeFinset_iff.mp hx
      exact hv.1 i
    have hCcard : C.card = m := card_rangeFinset_of_injective hv.2.1
    have hsdiff_ne : (P \ C).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hCsub, hCcard]
      omega
    obtain ⟨x, hx, hxmax⟩ :=
      Finset.exists_max_image (P \ C) (fun p ↦ finsetVol (finsetInsert p C)) hsdiff_ne
    have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
    have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
    let w : Fin (m + 1) → E := Fin.snoc v x
    have hwinj : Function.Injective w := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
        exfalso
        have hEq : x = v j' := by simpa [w] using hij
        exact hxC (hEq ▸ mem_rangeFinset_iff.mpr ⟨j', rfl⟩)
      · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
        · exfalso
          have hEq : v i' = x := by simpa [w] using hij
          exact hxC (hEq ▸ mem_rangeFinset_iff.mpr ⟨i', rfl⟩)
        · have hEq : v i' = v j' := by simpa [w] using hij
          exact congrArg Fin.castSucc (hv.2.1 hEq)
    refine ⟨w, ?_, hwinj, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [w] using hxP
      · simpa [w] using hv.1 i'
    · intro i p hpP hpnot
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i hpnot
      · intro hpnot'
        have hpref : prefixFinset w (Fin.last m) = C := by
          ext y
          simp only [mem_prefixFinset_iff, C, mem_rangeFinset_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j hj
            · intro hlt; exact absurd hlt (lt_irrefl _)
            · intro _; exact ⟨j', by simp [w]⟩
          · rintro ⟨j', rfl⟩
            exact ⟨j'.castSucc, Fin.castSucc_lt_last j', by simp [w]⟩
        rw [hpref] at hpnot' ⊢
        simpa [w] using hxmax p (Finset.mem_sdiff.mpr ⟨hpP, hpnot'⟩)
      · intro hpnot'
        have hpref : prefixFinset w i'.castSucc = prefixFinset v i' := by
          ext y
          simp only [mem_prefixFinset_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine Fin.lastCases ?_ (fun j' ↦ ?_) j hj
            · intro hlt; exact absurd hlt (not_lt.mpr (Fin.le_last _))
            · intro hlt; exact ⟨j', Fin.castSucc_lt_castSucc_iff.mp hlt, by simp [w]⟩
          · rintro ⟨j', hj', rfl⟩
            exact ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', by simp [w]⟩
        rw [hpref] at hpnot' ⊢
        simpa [w] using hv.2.2 i' p hpP hpnot'

/-- Existence of a greedy output on any finite set `P` with `k ≤ P.card`. -/
theorem exists_isGreedyOutput (P : Finset E) {k : ℕ} (hk : k ≤ P.card) :
    ∃ C, IsGreedyOutput P C k := by
  obtain ⟨v, hv⟩ := exists_isGreedySeq P hk
  exact ⟨rangeFinset v, v, hv, rfl⟩

/-- If `maxVol k P > 0`, then every greedy sequence on `P` produces a set with positive volume. -/
theorem finsetVol_pos_of_isGreedySeq {P : Finset E} {k : ℕ} {v : Fin k → E}
    (hv : IsGreedySeq P v) (hpos : 0 < maxVol k P) :
    0 < finsetVol (rangeFinset v) := by
  classical
  have hkP : k ≤ P.card := by
    by_contra hlt
    push Not at hlt
    have hempty : ¬ (P.powersetCard k).Nonempty := by
      rw [Finset.powersetCard_nonempty]
      exact not_le_of_gt hlt
    simp only [maxVol, hempty, ↓reduceDIte] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨S, hSP, hScard, hSvol, -⟩ := exists_subset_finsetVol_eq_maxVol hkP
  have hSli : LinearIndependent ℝ (fun x : S ↦ (x : E)) :=
    (finsetVol_pos_iff_linearIndependent S).mp (hSvol.symm ▸ hpos)
  have hpref_pos : ∀ m : ℕ, (hm : m ≤ k) →
      0 < finsetVol ((Finset.univ.filter (fun j : Fin k ↦ j.val < m)).image v) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : (Finset.univ.filter (fun j : Fin k ↦ j.val < 0)).image v = ∅ := by
        simp
      rw [hempty, finsetVol_empty]
      exact zero_lt_one
    | succ m ih =>
      intro hms
      let idx : Fin k := ⟨m, hms⟩
      let Cprev : Finset E := prefixFinset v idx
      have hCprev_eq : Cprev = (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).image v := by
        ext x
        simp [Cprev, mem_prefixFinset_iff, Fin.lt_def, idx]
      have hprev_pos : 0 < finsetVol Cprev := hCprev_eq ▸ ih (Nat.le_of_succ_le hms)
      have hnext_eq :
          (Finset.univ.filter (fun j : Fin k ↦ j.val < m + 1)).image v =
            finsetInsert (v idx) Cprev := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_finsetInsert, Cprev, mem_prefixFinset_iff, Fin.lt_def, idx]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl (congrArg v (Fin.ext heq))
        · rintro (rfl | ⟨j, hlt, rfl⟩)
          · exact ⟨idx, Nat.lt_succ_self m, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hlt, rfl⟩
      rw [hnext_eq]
      have hCprev_card : Cprev.card ≤ m := by
        rw [hCprev_eq]
        calc ((Finset.univ.filter (fun j : Fin k ↦ j.val < m)).image v).card
            ≤ (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).card := Finset.card_image_le
          _ = m := by
            have hbi : (Finset.univ.filter (fun j : Fin k ↦ j.val < m)).card =
                Fintype.card (Fin m) := by
              refine Finset.card_bij
                (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro b _
                exact ⟨⟨b.val, lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hms)⟩,
                  by simp [b.isLt], rfl⟩
            simpa using hbi
      have hex_not_span : ∃ s ∈ S, s ∉ Submodule.span ℝ (Cprev : Set E) := by
        by_contra hall
        push Not at hall
        let W : Submodule ℝ E := Submodule.span ℝ (Cprev : Set E)
        have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ Cprev.finite_toSet
        have hW_le : Module.finrank ℝ W ≤ Cprev.card := by
          simpa using (finrank_span_le_card (R := ℝ) (Cprev : Set E))
        have hS_sub : Submodule.span ℝ (S : Set E) ≤ W :=
          Submodule.span_le.mpr (fun x hx ↦ hall x hx)
        have hS_rank : Module.finrank ℝ (Submodule.span ℝ (S : Set E)) = k := by
          have h1 := finrank_span_eq_card hSli
          have hrange : Set.range (fun x : S ↦ (x : E)) = (S : Set E) :=
            Subtype.range_coe_subtype
          rw [hrange, Fintype.card_coe, hScard] at h1
          exact h1
        have hle := Submodule.finrank_mono hS_sub
        rw [hS_rank] at hle
        omega
      obtain ⟨s, hsS, hs_nspan⟩ := hex_not_span
      have hs_not_Cprev : s ∉ Cprev := fun h ↦ hs_nspan (Submodule.subset_span h)
      have hdist_pos : 0 < Metric.infDist s (Submodule.span ℝ (Cprev : Set E) : Set E) := by
        let W : Submodule ℝ E := Submodule.span ℝ (Cprev : Set E)
        have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ Cprev.finite_toSet
        rw [infDist_submodule_eq_norm_sub_starProjection W s, norm_pos_iff, sub_ne_zero]
        intro hEq
        exact hs_nspan (hEq ▸ W.starProjection_apply_mem s)
      have hvol_s : 0 < finsetVol (finsetInsert s Cprev) := by
        rw [finsetVol_finsetInsert Cprev hs_not_Cprev]
        exact mul_pos hdist_pos hprev_pos
      exact lt_of_lt_of_le hvol_s (hv.2.2 idx s (hSP hsS) hs_not_Cprev)
  have hall : (Finset.univ.filter (fun j : Fin k ↦ j.val < k)).image v = rangeFinset v := by
    ext x
    simp [mem_rangeFinset_iff]
  rw [← hall]
  exact hpref_pos k le_rfl

/-- If `maxVol k P > 0`, then every greedy output `C` has `0 < finsetVol C`. -/
theorem finsetVol_pos_of_isGreedyOutput {P C : Finset E} {k : ℕ}
    (hC : IsGreedyOutput P C k) (hpos : 0 < maxVol k P) : 0 < finsetVol C := by
  obtain ⟨v, hv, rfl⟩ := hC
  exact finsetVol_pos_of_isGreedySeq hv hpos

/-- One improving local-search swap (Algorithm 2, `main.tex:242-244`): replace `p ∈ C` with
`q ∈ P` (`q ∉ C`) when `(1 + ε) * finsetVol C < finsetVol (swapFinset C p q)`. -/
def LocalSearchStep (P : Finset E) (ε : ℝ) (C C' : Finset E) : Prop :=
  ∃ p ∈ C, ∃ q ∈ P, q ∉ C ∧
    C' = swapFinset C p q ∧ (1 + ε) * finsetVol C < finsetVol C'

/-- Algorithm 2 (, `main.tex:230-247`): `C` is a valid output of local search with
parameter `ε` if it is obtained from a greedy output `C₀` by finitely many improving swaps and
admits no further improving swap (hence is `(1 + ε)`-locally optimal). -/
def IsLocalSearchOutput (P C : Finset E) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ C₀, IsGreedyOutput P C₀ k ∧ Relation.ReflTransGen (LocalSearchStep P ε) C₀ C ∧
    IsLocallyOptimal P C k ε

/-- Characterization of `IsLocalSearchOutput`. -/
theorem isLocalSearchOutput_iff {P C : Finset E} {k : ℕ} {ε : ℝ} :
    IsLocalSearchOutput P C k ε ↔
      ∃ C₀, IsGreedyOutput P C₀ k ∧ Relation.ReflTransGen (LocalSearchStep P ε) C₀ C ∧
        IsLocallyOptimal P C k ε :=
  Iff.rfl

/-- Every local search output is `(1 + ε)`-locally optimal. -/
theorem IsLocalSearchOutput.isLocallyOptimal {P C : Finset E} {k : ℕ} {ε : ℝ}
    (h : IsLocalSearchOutput P C k ε) : IsLocallyOptimal P C k ε :=
  let ⟨_, _, _, hloc⟩ := h
  hloc

/-- Local search steps preserve `C ⊆ P`, `C.card = k`, and strictly increase volume when `0 ≤ ε`. -/
theorem LocalSearchStep.subset_card_lt {P C C' : Finset E} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsub : C ⊆ P) (hcard : C.card = k) (hstep : LocalSearchStep P ε C C') :
    C' ⊆ P ∧ C'.card = k ∧ finsetVol C < finsetVol C' := by
  classical
  obtain ⟨p, hpC, q, hqP, hqC, rfl, hlt⟩ := hstep
  rw [swapFinset_eq_insert_erase] at hlt ⊢
  have hsub' : insert q (C.erase p) ⊆ P :=
    Finset.insert_subset hqP ((Finset.erase_subset p C).trans hsub)
  have hqnot : q ∉ C.erase p := fun h ↦ hqC (Finset.mem_of_mem_erase h)
  have hcard' : (insert q (C.erase p)).card = k := by
    rw [Finset.card_insert_of_notMem hqnot, Finset.card_erase_of_mem hpC]
    have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨p, hpC⟩
    omega
  have hvol_le : finsetVol C ≤ (1 + ε) * finsetVol C := by
    have hnn := finsetVol_nonneg C
    nlinarith
  exact ⟨hsub', hcard', lt_of_le_of_lt hvol_le hlt⟩

/-- Termination of Algorithm 2 (Local Search) for every `ε ≥ 0` on any finite point set `P` with
`k ≤ P.card`: starting from any greedy output `C₀`, finitely many strict improving swaps reach a
`(1 + ε)`-locally optimal `k`-subset `C` with `finsetVol C₀ ≤ finsetVol C`. -/
theorem exists_isLocalSearchOutput (P : Finset E) {k : ℕ} {ε : ℝ}
    (hk : k ≤ P.card) (hε : 0 ≤ ε) :
    ∃ C, IsLocalSearchOutput P C k ε ∧ (0 < maxVol k P → 0 < finsetVol C) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_isGreedyOutput P hk
  have hterm : ∀ n : ℕ, ∀ C : Finset E, C ⊆ P → C.card = k →
      ((P.powersetCard k).filter (fun S ↦ finsetVol C < finsetVol S)).card ≤ n →
      ∃ C', Relation.ReflTransGen (LocalSearchStep P ε) C C' ∧
        IsLocallyOptimal P C' k ε ∧ finsetVol C ≤ finsetVol C' := by
    intro n
    induction n with
    | zero =>
      intro C hsub hcard hcount
      refine ⟨C, Relation.ReflTransGen.refl, ⟨hsub, hcard, ?_⟩, le_rfl⟩
      intro v hv w hwP hwC
      by_contra hlt
      push Not at hlt
      have hstep : LocalSearchStep P ε C (swapFinset C v w) := ⟨v, hv, w, hwP, hwC, rfl, hlt⟩
      obtain ⟨hsub', hcard', hvol_lt⟩ := hstep.subset_card_lt hε hsub hcard
      have hmem : swapFinset C v w ∈
          (P.powersetCard k).filter (fun S ↦ finsetVol C < finsetVol S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub', hcard'⟩, hvol_lt⟩
      have hpos : 0 < ((P.powersetCard k).filter (fun S ↦ finsetVol C < finsetVol S)).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    | succ m ih =>
      intro C hsub hcard hcount
      by_cases hloc : IsLocallyOptimal P C k ε
      · exact ⟨C, Relation.ReflTransGen.refl, hloc, le_rfl⟩
      · have hnot : ¬ ∀ v ∈ C, ∀ w ∈ P, w ∉ C →
            finsetVol (swapFinset C v w) ≤ (1 + ε) * finsetVol C := fun h ↦
          hloc ⟨hsub, hcard, h⟩
        push Not at hnot
        obtain ⟨v, hv, w, hwP, hwC, hlt⟩ := hnot
        let C₁ := swapFinset C v w
        have hstep : LocalSearchStep P ε C C₁ := ⟨v, hv, w, hwP, hwC, rfl, hlt⟩
        obtain ⟨hsub₁, hcard₁, hvol_lt⟩ := hstep.subset_card_lt hε hsub hcard
        have hssub :
            (P.powersetCard k).filter (fun S ↦ finsetVol C₁ < finsetVol S) ⊂
              (P.powersetCard k).filter (fun S ↦ finsetVol C < finsetVol S) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro S hS
            obtain ⟨hSp, hSlt⟩ := Finset.mem_filter.mp hS
            exact Finset.mem_filter.mpr ⟨hSp, lt_trans hvol_lt hSlt⟩
          · intro hEq
            have hmem : C₁ ∈ (P.powersetCard k).filter (fun S ↦ finsetVol C < finsetVol S) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub₁, hcard₁⟩, hvol_lt⟩
            rw [← hEq] at hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hcard_lt := Finset.card_lt_card hssub
        obtain ⟨C', hreach, hloc', hle⟩ := ih C₁ hsub₁ hcard₁ (by omega)
        exact ⟨C', Relation.ReflTransGen.head hstep hreach, hloc', le_trans hvol_lt.le hle⟩
  obtain ⟨hsub₀, hcard₀⟩ := hC₀.subset_and_card
  obtain ⟨C, hreach, hloc, hle⟩ := hterm (P.powersetCard k).card C₀ hsub₀ hcard₀
    (Finset.card_filter_le _ _)
  exact ⟨C, ⟨C₀, hC₀, hreach, hloc⟩, fun hpos ↦
    lt_of_lt_of_le (finsetVol_pos_of_isGreedyOutput hC₀ hpos) hle⟩

end Algorithms

section GramSchmidtNotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subspace spanned by the first `t` vectors of a sequence `v : Fin n → E`
(`\mathcal{G}_t = \mathrm{span}\{v_1, \dots, v_t\}` in `main.tex:264`). -/
def prefixSpan {n : ℕ} (v : Fin n → E) (t : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ
    (Set.range fun j : Fin (min t n) ↦ v ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩)

/-- Explicit span formula for `prefixSpan`. -/
theorem prefixSpan_eq_span {n : ℕ} (v : Fin n → E) (t : ℕ) :
    prefixSpan v t = Submodule.span ℝ
      (Set.range fun j : Fin (min t n) ↦ v ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right _ _)⟩) := by
  unfold prefixSpan
  rfl

/-- `prefixSpan v t` is always finite-dimensional. -/
instance instFiniteDimensionalPrefixSpan {n : ℕ} (v : Fin n → E) (t : ℕ) :
    FiniteDimensional ℝ (prefixSpan v t) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `prefixSpan v 0 = ⊥`. -/
@[simp]
theorem prefixSpan_zero {n : ℕ} (v : Fin n → E) : prefixSpan v 0 = ⊥ := by
  simp [prefixSpan]

/-- Orthogonal Gram–Schmidt vector `v_t' = v_t - Π(G_{t-1})(v_t)` (`main.tex:264`),
indexed 0-based so `gramSchmidtVec v t` projects orthogonal to `prefixSpan v t.val`. -/
noncomputable def gramSchmidtVec {n : ℕ} (v : Fin n → E) (t : Fin n) : E :=
  have : CompleteSpace (prefixSpan v t.val) := FiniteDimensional.completeSpace ℝ _
  v t - (prefixSpan v t.val).starProjection (v t)

/-- Projection formula for `gramSchmidtVec`. -/
theorem gramSchmidtVec_eq_sub_starProjection {n : ℕ} (v : Fin n → E) (t : Fin n) :
    have : CompleteSpace (prefixSpan v t.val) := FiniteDimensional.completeSpace ℝ _
    gramSchmidtVec v t = v t - (prefixSpan v t.val).starProjection (v t) := by
  unfold gramSchmidtVec
  rfl

/-- At index `0`, `gramSchmidtVec v 0 = v 0`. -/
@[simp]
theorem gramSchmidtVec_zero {n : ℕ} (v : Fin (n + 1) → E) :
    gramSchmidtVec v 0 = v 0 := by
  simp [gramSchmidtVec]

/-- Residual `w_j = v_j - Π(G_{i-1})(v_j)` from `main.tex:272`, indexed 0-based with `i : Fin k`
and `j : Fin (k + 1)`. -/
noncomputable def afterPrefixResidual {k : ℕ} (v : Fin (k + 1) → E) (i : Fin k) (j : Fin (k + 1)) :
    E :=
  have : CompleteSpace (prefixSpan v i.val) := FiniteDimensional.completeSpace ℝ _
  v j - (prefixSpan v i.val).starProjection (v j)

/-- Projection formula for `afterPrefixResidual`. -/
theorem afterPrefixResidual_eq_sub_starProjection {k : ℕ} (v : Fin (k + 1) → E)
    (i : Fin k) (j : Fin (k + 1)) :
    have : CompleteSpace (prefixSpan v i.val) := FiniteDimensional.completeSpace ℝ _
    afterPrefixResidual v i j = v j - (prefixSpan v i.val).starProjection (v j) := by
  unfold afterPrefixResidual
  rfl

/-- For `i = 0`, `afterPrefixResidual v 0 j = v j`. -/
@[simp]
theorem afterPrefixResidual_zero {k : ℕ} (v : Fin (k + 2) → E) (j : Fin (k + 2)) :
    afterPrefixResidual v 0 j = v j := by
  simp [afterPrefixResidual]

end GramSchmidtNotation

end Papers.arxiv_2309_15286
