module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.ToricTopology.PolyhedralJoin
public import Papers.arxiv_2303_11984.CWJoinPreliminaries
public import Papers.arxiv_2303_11984.SVertexDecomposable

import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Splitting Theorem for Polyhedral Joins over S-Vertex-Decomposable Complexes

Formalization of Section 4 (`L525-690`) of Kengo Okura, *On the Homotopy Type of the Polyhedral
Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.prop_4_2_subcomplex`, `Papers.arxiv_2303_11984.prop_4_2_union`,
  `Papers.arxiv_2303_11984.prop_4_2_inter`, `Papers.arxiv_2303_11984.prop_4_2_isPushout`:
  functorial subcomplex closure, union/intersection preservation, and CW pushout gluing for
  `polyhedralJoinEmptySubcomplex`.
- `Papers.arxiv_2303_11984.rem43Complex`,
  `Papers.arxiv_2303_11984.rem_4_3_polyhedralJoin_pathConnected`,
  `Papers.arxiv_2303_11984.rem_4_3_not_homotopyEquiv`:
  Okura's four-point counterexample demonstrating why Proposition 4.2 fails for `Z*(K; X, A)` when
  `A ≠ ∅` and each `L_i` is evaluated on its own active vertex set `V(L_i)`.
- `Papers.arxiv_2303_11984.prop_4_4_join_decomposition`,
  `Papers.arxiv_2303_11984.prop_4_4_join_decomposition_set`,
  `Papers.arxiv_2303_11984.polyhedralJoinEmptyClosedStarHomeomorph`,
  `Papers.arxiv_2303_11984.polyhedralJoinEmptySubcomplexClosedStarHomeomorph`:
  join decomposition `Z*(K * L; X) ≃ₜ Z*(K; X) * Z*(L; X)` and its specialization to a closed
  vertex star `Z*(st_K(v); X) ≃ₜ Z*(lk_K(v); X) * X_v`.
- `Papers.arxiv_2303_11984.theorem_4_5_splitting_at`,
  `Papers.arxiv_2303_11984.theorem_4_5_splitting`,
  `Papers.arxiv_2303_11984.theorem_4_5_pathFour_witness`:
  the main splitting theorem
  `Z*(K; X) ≃ₕ Σ Z*(lk_K(v); X) ∨ (Z*(lk_K(v); X) * X_v) ∨ Z*(dl_K(v); X)` whenever
  `lk_K(v) ≠ ⊥` and `dl_K(v) = st_K(w)`, together with a concrete witness on `I(L₄)`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 4):
  - Proposition 4.2 (`L551-600`): `prop_4_2_subcomplex`, `prop_4_2_union`,
    `prop_4_2_inter`, `prop_4_2_isPushout`.
  - Remark 4.3 (`L602-633`, Figure 2): `rem43Complex`,
    `rem_4_3_polyhedralJoin_pathConnected`, `rem_4_3_not_homotopyEquiv`.
  - Proposition 4.4 (`L635-651`): `prop_4_4_join_decomposition`,
    `prop_4_4_join_decomposition_set`, `polyhedralJoinEmptyClosedStarHomeomorph`,
    `polyhedralJoinEmptySubcomplexClosedStarHomeomorph`.
  - Theorem 4.5 (`L654-690`): `theorem_4_5_splitting_at`, `theorem_4_5_splitting`,
    `theorem_4_5_pathFour_witness`.

## Formalization notes

- Remark 4.3 (`L602-633`) implicitly restricts each `L_i` to its
  active vertex set `V(L_i)` (so `Z*_{L₁}(X, A) = X₁ = a ⊔ b` and `Z*_{L₂}(X, A) = X₂ = c ⊔ d`
  whose union over `∅` is `a ⊔ b ⊔ c ⊔ d`, whereas inside the ambient join `X₁ * X₂` one has
  `Z*_{L₁}(X, A) = X₁ * A₂` and `Z*_{L₂}(X, A) = A₁ * X₂` intersecting in `A₁ * A₂ = ac`); see
  `rem_4_3_polyhedralJoin_pathConnected` and `rem_4_3_not_homotopyEquiv`.
-/

public section

noncomputable section

open CategoryTheory PreAbstractSimplicialComplex IndexedTopJoin Set Topology
open Topology.RelCWComplex
open scoped ContinuousMap

namespace Papers.arxiv_2303_11984

universe u v w

/-! ### 1. Proposition 4.2: Subcomplexes and Unions of Empty-Pair Polyhedral Joins -/

section Proposition42

variable {ι : Type w} [Finite ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
  [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]

/-- Proposition 4.2 (1): if `L ≤ K`, then `Z*(L; X)` is a
subcomplex of `Z*(K; X)`. -/
theorem prop_4_2_subcomplex {L K : PreAbstractSimplicialComplex ι} (hLK : L ≤ K) :
    polyhedralJoinEmptySubcomplex L X ≤ polyhedralJoinEmptySubcomplex K X := by
  rw [← SetLike.coe_subset_coe, coe_polyhedralJoinEmptySubcomplex,
    coe_polyhedralJoinEmptySubcomplex]
  exact polyhedralJoinEmpty_mono hLK

/-- Proposition 4.2 (2) (`main.tex:556-559`, union): `Z*(L₁ ⊔ L₂; X)` equals the
subcomplex union `Z*(L₁; X) ⊔ Z*(L₂; X)`. -/
theorem prop_4_2_union (L₁ L₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmptySubcomplex (L₁ ⊔ L₂) X =
      polyhedralJoinEmptySubcomplex L₁ X ⊔ polyhedralJoinEmptySubcomplex L₂ X :=
  polyhedralJoinEmptySubcomplex_sup L₁ L₂

/-- Proposition 4.2 (2) (`main.tex:556-559`, intersection): `Z*(L₁ ⊓ L₂; X)` equals the
subcomplex intersection `Z*(L₁; X) ⊓ Z*(L₂; X)`. -/
theorem prop_4_2_inter (L₁ L₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmptySubcomplex (L₁ ⊓ L₂) X =
      polyhedralJoinEmptySubcomplex L₁ X ⊓ polyhedralJoinEmptySubcomplex L₂ X :=
  polyhedralJoinEmptySubcomplex_inf L₁ L₂

private lemma isPushout_subcomplex_of_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] {A B I U : Subcomplex C} (hI : I = A ⊓ B) (hU : U = A ⊔ B) :
    CategoryTheory.IsPushout
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (show I ≤ A from hI ▸ inf_le_left))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (show I ≤ B from hI ▸ inf_le_right))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (show A ≤ U from hU ▸ le_sup_left))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (show B ≤ U from hU ▸ le_sup_right)))) := by
  subst hI
  subst hU
  exact Topology.CWComplex.isPushout_subcomplex_sup A B

/-- CW pushout square realizing Proposition 4.2 (2) when `K = L₁ ⊔ L₂`:
`Z*(L₁ ⊓ L₂; X) ⟶ Z*(L₁; X)` and `Z*(L₁ ⊓ L₂; X) ⟶ Z*(L₂; X)` glue to `Z*(K; X)` in `TopCat`.
-/
theorem prop_4_2_isPushout {K L₁ L₂ : PreAbstractSimplicialComplex ι} (hK : K = L₁ ⊔ L₂) :
    CategoryTheory.IsPushout
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (prop_4_2_subcomplex (inf_le_left : L₁ ⊓ L₂ ≤ L₁) :
          polyhedralJoinEmptySubcomplex (L₁ ⊓ L₂) X ≤ polyhedralJoinEmptySubcomplex L₁ X))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (prop_4_2_subcomplex (inf_le_right : L₁ ⊓ L₂ ≤ L₂) :
          polyhedralJoinEmptySubcomplex (L₁ ⊓ L₂) X ≤ polyhedralJoinEmptySubcomplex L₂ X))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (prop_4_2_subcomplex (hK ▸ le_sup_left : L₁ ≤ K) :
          polyhedralJoinEmptySubcomplex L₁ X ≤ polyhedralJoinEmptySubcomplex K X))))
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2
        (prop_4_2_subcomplex (hK ▸ le_sup_right : L₂ ≤ K) :
          polyhedralJoinEmptySubcomplex L₂ X ≤ polyhedralJoinEmptySubcomplex K X)))) :=
  isPushout_subcomplex_of_eq (prop_4_2_inter L₁ L₂) (hK ▸ prop_4_2_union L₁ L₂)

end Proposition42

/-! ### 2. Remark 4.3: Non-Empty Pair Counterexample for Union Decomposition -/

section Remark43

/-- The two-vertex disconnected complex `K = ⟨{0}, {1}⟩` on `Fin 2` from Remark 4.3. -/
@[expose] def rem43Complex : PreAbstractSimplicialComplex (Fin 2) :=
  simplex ({0} : Finset (Fin 2)) ⊔ simplex ({1} : Finset (Fin 2))

/-- Definitional formula for `rem43Complex`. -/
theorem rem43Complex_def :
    rem43Complex = simplex ({0} : Finset (Fin 2)) ⊔ simplex ({1} : Finset (Fin 2)) := rfl

/-- Membership characterization for `rem43Complex`. -/
@[simp, grind =] theorem mem_rem43Complex {σ : Finset (Fin 2)} :
    σ ∈ rem43Complex ↔ σ = {0} ∨ σ = {1} := by
  rw [rem43Complex_def, mem_sup, mem_simplex, mem_simplex]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hne, hsub⟩ | ⟨hne, hsub⟩
    · exact Or.inl (hne.subset_singleton_iff.mp hsub)
    · exact Or.inr (hne.subset_singleton_iff.mp hsub)
  · rcases h with rfl | rfl
    · exact Or.inl ⟨Finset.singleton_nonempty 0, Subset.rfl⟩
    · exact Or.inr ⟨Finset.singleton_nonempty 1, Subset.rfl⟩

/-- Subspace family `A₀ = A₁ = {true} ⊆ Bool` used in Remark 4.3. -/
@[expose] def rem43Subjoin (_ : Fin 2) : Set Bool := {true}

/-- Definitional evaluation of `rem43Subjoin`. -/
@[simp] theorem rem43Subjoin_apply (i : Fin 2) : rem43Subjoin i = {true} := rfl

private lemma outsideSupport_inl {ι : Type*} {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (A : ∀ i, Set (Y i)) (i : ι) (x : Y i) :
    outsideSupport A (inl i x) = @ite _ (x ∈ A i) (Classical.propDecidable _) ∅ {i} := by
  classical
  ext j
  rw [mem_outsideSupport_iff]
  by_cases hj : j = i
  · subst hj
    by_cases hx : x ∈ A j <;> simp [hx, coord_inl_self]
  · simp [weight_inl_of_ne hj]
    split_ifs <;> simp [hj]

private def rem43SegMap (x₀ x₁ : Bool) (t : unitInterval) :
    IndexedTopJoin (fun _ : Fin 2 ↦ Bool) :=
  let s : {s : Finset (Fin 2) // s.Nonempty} := ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
  let w : Convexity.StdSimplex ℝ s.1 :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ if i.1 = 0 then 1 - (t : ℝ) else (t : ℝ)
      nonneg := fun i ↦ by
        rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs
        · exact sub_nonneg.2 t.2.2
        · exact t.2.1
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.univ_eq_attach]
        rw [Finset.sum_attach ({0, 1} : Finset (Fin 2))
          (fun j ↦ if j = 0 then 1 - (t : ℝ) else (t : ℝ)),
          Finset.sum_pair Fin.zero_ne_one]
        simp }
  mk s w (fun i ↦ if i.1 = 0 then x₀ else x₁)

private lemma rem43SegMap_continuous (x₀ x₁ : Bool) :
    Continuous (rem43SegMap x₀ x₁) := by
  refine (continuous_mk (X := fun _ : Fin 2 ↦ Bool)
    ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩).comp (Continuous.prodMk ?_ continuous_const)
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ
    ({0, 1} : Finset (Fin 2))).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous fun t : unitInterval ↦
    if i.1 = 0 then 1 - (t : ℝ) else (t : ℝ)
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]; exact continuous_const.sub continuous_subtype_val
  · simp only [hi, ↓reduceIte]; exact continuous_subtype_val

private lemma fin2_eq_zero_or_eq_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma rem43SegMap_zero (x₀ x₁ : Bool) : rem43SegMap x₀ x₁ 0 = inl 0 x₀ := by
  refine ext_weight_coordOption (fun i ↦ Subtype.ext ?_) (fun i ↦ ?_)
  · fin_cases i
    · simp [rem43SegMap, weight_mk_of_mem]
    · simp [rem43SegMap, weight_mk_of_mem]
  · rcases fin2_eq_zero_or_eq_one i with rfl | rfl
    · have hw : weight 0 (rem43SegMap x₀ x₁ 0) ≠ 0 := by
        intro h
        have h1 := congrArg Subtype.val h
        simp [rem43SegMap, weight_mk_of_mem] at h1
      dsimp only [rem43SegMap] at hw ⊢
      rw [coordOption_eq_some_coord hw, coordOption_inl_self,
        coord_mk (by simp) hw]
      simp
    · have hw : weight 1 (rem43SegMap x₀ x₁ 0) = 0 := by
        ext; simp [rem43SegMap, weight_mk_of_mem]
      rw [coordOption_eq_none_iff.2 hw, coordOption_inl_of_ne Fin.zero_ne_one.symm]

private lemma rem43SegMap_one (x₀ x₁ : Bool) : rem43SegMap x₀ x₁ 1 = inl 1 x₁ := by
  refine ext_weight_coordOption (fun i ↦ Subtype.ext ?_) (fun i ↦ ?_)
  · fin_cases i
    · simp [rem43SegMap, weight_mk_of_mem]
    · simp [rem43SegMap, weight_mk_of_mem]
  · rcases fin2_eq_zero_or_eq_one i with rfl | rfl
    · have hw : weight 0 (rem43SegMap x₀ x₁ 1) = 0 := by
        ext; simp [rem43SegMap, weight_mk_of_mem]
      rw [coordOption_eq_none_iff.2 hw, coordOption_inl_of_ne Fin.zero_ne_one]
    · have hw : weight 1 (rem43SegMap x₀ x₁ 1) ≠ 0 := by
        intro h
        have h1 := congrArg Subtype.val h
        simp [rem43SegMap, weight_mk_of_mem] at h1
      dsimp only [rem43SegMap] at hw ⊢
      rw [coordOption_eq_some_coord hw, coordOption_inl_self,
        coord_mk (by simp) hw]
      simp

private lemma rem43SegMap_mem (x₀ x₁ : Bool) (hx : x₀ = true ∨ x₁ = true)
    (t : unitInterval) :
    rem43SegMap x₀ x₁ t ∈ polyhedralJoin rem43Complex rem43Subjoin := by
  rw [IndexedTopJoin.mem_polyhedralJoin_iff]
  rcases hx with rfl | rfl
  · by_cases h0 : outsideSupport rem43Subjoin (rem43SegMap true x₁ t) = ∅
    · exact Or.inl h0
    · refine Or.inr (mem_rem43Complex.2 (Or.inr ?_))
      ext i
      rw [mem_outsideSupport_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hw, hn⟩ ↦ ?_, fun hi ↦ ?_⟩
      · rcases fin2_eq_zero_or_eq_one i with rfl | rfl
        · exfalso; apply hn
          dsimp only [rem43SegMap] at hw ⊢
          rw [coord_mk (by simp) hw]; simp [rem43Subjoin]
        · rfl
      · subst hi
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h0
        rw [mem_outsideSupport_iff] at hj
        rcases fin2_eq_zero_or_eq_one j with rfl | rfl
        · exfalso; apply hj.2
          dsimp only [rem43SegMap]
          rw [coord_mk (by simp) hj.1]; simp [rem43Subjoin]
        · exact hj
  · by_cases h0 : outsideSupport rem43Subjoin (rem43SegMap x₀ true t) = ∅
    · exact Or.inl h0
    · refine Or.inr (mem_rem43Complex.2 (Or.inl ?_))
      ext i
      rw [mem_outsideSupport_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hw, hn⟩ ↦ ?_, fun hi ↦ ?_⟩
      · rcases fin2_eq_zero_or_eq_one i with rfl | rfl
        · rfl
        · exfalso; apply hn
          dsimp only [rem43SegMap] at hw ⊢
          rw [coord_mk (by simp) hw]; simp [rem43Subjoin]
      · subst hi
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h0
        rw [mem_outsideSupport_iff] at hj
        rcases fin2_eq_zero_or_eq_one j with rfl | rfl
        · exact hj
        · exfalso; apply hj.2
          dsimp only [rem43SegMap]
          rw [coord_mk (by simp) hj.1]; simp [rem43Subjoin]

/-- Remark 4.3: the polyhedral join `Z*(K; Bool, {true})`
over `K = ⟨{0}, {1}⟩` is path-connected (in fact equal to `(X₁ * A₂) ∪ (A₁ * X₂)`, with three
segments connecting all four vertices `a, b, c, d`). -/
theorem rem_4_3_polyhedralJoin_pathConnected :
    PathConnectedSpace ↥(polyhedralJoin rem43Complex rem43Subjoin) := by
  let _ : DiscreteTopology Bool := inferInstance
  let pt11 : ↥(polyhedralJoin rem43Complex rem43Subjoin) :=
    ⟨inl 1 true, by
      rw [IndexedTopJoin.mem_polyhedralJoin_iff, outsideSupport_inl]; simp [rem43Subjoin]⟩
  have hjoined : ∀ z : ↥(polyhedralJoin rem43Complex rem43Subjoin), Joined z pt11 := by
    rintro ⟨z, hz⟩
    have hseg (x₀ x₁ : Bool) (hx : x₀ = true ∨ x₁ = true) :
        Joined
          (⟨inl 0 x₀, rem43SegMap_zero x₀ x₁ ▸ rem43SegMap_mem x₀ x₁ hx 0⟩ :
            ↥(polyhedralJoin rem43Complex rem43Subjoin))
          (⟨inl 1 x₁, rem43SegMap_one x₀ x₁ ▸ rem43SegMap_mem x₀ x₁ hx 1⟩ :
            ↥(polyhedralJoin rem43Complex rem43Subjoin)) :=
      ⟨{
        toContinuousMap := ⟨fun t ↦ ⟨rem43SegMap x₀ x₁ t, rem43SegMap_mem x₀ x₁ hx t⟩,
          (rem43SegMap_continuous x₀ x₁).subtype_mk _⟩
        source' := Subtype.ext (rem43SegMap_zero x₀ x₁)
        target' := Subtype.ext (rem43SegMap_one x₀ x₁) }⟩
    have h0f_1t := hseg false true (Or.inr rfl)
    have h0t_1t := hseg true true (Or.inl rfl)
    have h0t_1f := hseg true false (Or.inl rfl)
    have h1f_1t : Joined
        (⟨inl 1 false, rem43SegMap_one true false ▸ rem43SegMap_mem true false (Or.inl rfl) 1⟩ :
          ↥(polyhedralJoin rem43Complex rem43Subjoin)) pt11 :=
      h0t_1f.symm.trans h0t_1t
    have hjoin_end : ∀ (i : Fin 2) (x : Bool)
        (hx : (inl i x : IndexedTopJoin (fun _ : Fin 2 ↦ Bool)) ∈
          polyhedralJoin rem43Complex rem43Subjoin),
        Joined ⟨inl i x, hx⟩ pt11 := by
      intro i x hx
      fin_cases i <;> cases x
      · exact h0f_1t
      · exact h0t_1t
      · exact h1f_1t
      · exact Joined.refl pt11
    have hpath (w₀ w₁ : Bool) (hw : w₀ = true ∨ w₁ = true) (t₀ : unitInterval)
        (hz_eq : z = rem43SegMap w₀ w₁ t₀) : Joined ⟨z, hz⟩ pt11 := by
      subst hz_eq
      let γ : Path
          (⟨rem43SegMap w₀ w₁ t₀, rem43SegMap_mem w₀ w₁ hw t₀⟩ :
            ↥(polyhedralJoin rem43Complex rem43Subjoin))
          (⟨inl 1 w₁, rem43SegMap_one w₀ w₁ ▸ rem43SegMap_mem w₀ w₁ hw 1⟩ :
            ↥(polyhedralJoin rem43Complex rem43Subjoin)) :=
        { toContinuousMap :=
            { toFun := fun s ↦ ⟨rem43SegMap w₀ w₁ ⟨(1 - (s : ℝ)) * t₀ + s,
                add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) t₀.2.1) s.2.1,
                by nlinarith [s.2.1, s.2.2, t₀.2.1, t₀.2.2]⟩,
                rem43SegMap_mem w₀ w₁ hw _⟩
              continuous_toFun := by
                refine ((rem43SegMap_continuous w₀ w₁).comp ?_).subtype_mk _
                refine Continuous.subtype_mk ?_ _
                exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                  continuous_subtype_val }
          source' := Subtype.ext (congrArg (rem43SegMap w₀ w₁) (Subtype.ext (by simp)))
          target' := Subtype.ext ((congrArg (rem43SegMap w₀ w₁)
            (Subtype.ext (by simp))).trans (rem43SegMap_one w₀ w₁)) }
      exact Joined.trans ⟨γ⟩ (hjoin_end 1 w₁ _)
    have hw_sum : (weight 0 z : ℝ) + (weight 1 z : ℝ) = 1 := by
      have htot := sum_weight z
      simpa [Fin.sum_univ_two] using htot
    let t0 : unitInterval := ⟨weight 1 z, (weight 1 z).2.1, (weight 1 z).2.2⟩
    by_cases hw0 : weight 0 z = 0
    · have hw1 : weight 1 z = 1 := Subtype.ext (by
        have h0 : (weight 0 z : ℝ) = 0 := congrArg Subtype.val hw0
        change (weight 1 z : ℝ) = 1
        linarith)
      have hw1_ne : weight 1 z ≠ 0 := by simp [hw1]
      have hz_inl : z = inl 1 (coord z 1 hw1_ne) := by
        refine ext_weight_coordOption (fun i ↦ ?_) (fun i ↦ ?_)
        · fin_cases i <;> simp [hw0, hw1]
        · fin_cases i
          · simp [coordOption_eq_none_iff.2 hw0]
          · simp [coordOption_eq_some_coord hw1_ne]
      exact (Subtype.ext hz_inl.symm :
        (⟨inl 1 (coord z 1 hw1_ne), hz_inl ▸ hz⟩ :
          ↥(polyhedralJoin rem43Complex rem43Subjoin)) = ⟨z, hz⟩) ▸
        hjoin_end 1 (coord z 1 hw1_ne) (hz_inl ▸ hz)
    · by_cases hw1 : weight 1 z = 0
      · have hw0_one : weight 0 z = 1 := Subtype.ext (by
          have h1 : (weight 1 z : ℝ) = 0 := congrArg Subtype.val hw1
          change (weight 0 z : ℝ) = 1
          linarith)
        have hz_inl : z = inl 0 (coord z 0 hw0) := by
          refine ext_weight_coordOption (fun i ↦ ?_) (fun i ↦ ?_)
          · fin_cases i <;> simp [hw0_one, hw1]
          · fin_cases i
            · simp [coordOption_eq_some_coord hw0]
            · simp [coordOption_eq_none_iff.2 hw1]
        exact (Subtype.ext hz_inl.symm :
          (⟨inl 0 (coord z 0 hw0), hz_inl ▸ hz⟩ :
            ↥(polyhedralJoin rem43Complex rem43Subjoin)) = ⟨z, hz⟩) ▸
          hjoin_end 0 (coord z 0 hw0) (hz_inl ▸ hz)
      · have htrue : coord z 0 hw0 = true ∨ coord z 1 hw1 = true := by
          by_contra hboth
          push Not at hboth
          have h0_eq : coord z 0 hw0 = false := Bool.eq_false_iff.2 hboth.1
          have h1_eq : coord z 1 hw1 = false := Bool.eq_false_iff.2 hboth.2
          have hos : outsideSupport rem43Subjoin z = {0, 1} := by
            ext i; rw [mem_outsideSupport_iff]
            rcases fin2_eq_zero_or_eq_one i with rfl | rfl
            · simp [hw0, h0_eq, rem43Subjoin]
            · simp [hw1, h1_eq, rem43Subjoin]
          rw [IndexedTopJoin.mem_polyhedralJoin_iff, hos] at hz
          rcases hz with h0 | hmem
          · simp at h0
          · rw [mem_rem43Complex] at hmem
            rcases hmem with h | h
            · exact absurd ((Finset.ext_iff.1 h 1).1 (by simp)) (by decide)
            · exact absurd ((Finset.ext_iff.1 h 0).1 (by simp)) (by decide)
        have hz_seg : z = rem43SegMap (coord z 0 hw0) (coord z 1 hw1) t0 := by
          refine ext_weight_coordOption (fun i ↦ Subtype.ext ?_) (fun i ↦ ?_)
          · fin_cases i
            · simp [rem43SegMap, weight_mk_of_mem, t0]; linarith
            · simp [rem43SegMap, weight_mk_of_mem, t0]
          · rcases fin2_eq_zero_or_eq_one i with rfl | rfl
            · dsimp only [rem43SegMap]
              rw [coordOption_eq_some_coord hw0,
                coordOption_mk_of_mem_of_ne_zero (by simp) (by
                  intro h; apply hw0; apply Subtype.ext
                  change (weight 0 z : ℝ) = 0
                  simp [t0] at h; linarith)]
              simp
            · dsimp only [rem43SegMap]
              rw [coordOption_eq_some_coord hw1,
                coordOption_mk_of_mem_of_ne_zero (by simp) (by
                  intro h; apply hw1; apply Subtype.ext
                  change (weight 1 z : ℝ) = 0
                  simpa [t0] using h)]
              simp
        exact hpath (coord z 0 hw0) (coord z 1 hw1) htrue t0 hz_seg
  exact pathConnectedSpace_iff_univ.2
    ⟨pt11, mem_univ pt11, fun z _ ↦ joinedIn_univ.2 (hjoined z).symm⟩

/-- Remark 4.3: evaluating `Z*_{L₁}(X₁, A₁) ∪ Z*_{L₂}(X₂, A₂)`
on the active vertex sets of `L₁ = ⟨{0}⟩` and `L₂ = ⟨{1}⟩` yields the disconnected 4-point space
`Bool ⊕ Bool`, which is therefore not homotopy equivalent to the connected space
`Z*(K; Bool, {true})`. -/
theorem rem_4_3_not_homotopyEquiv :
    IsEmpty (↥(polyhedralJoin rem43Complex rem43Subjoin) ≃ₕ (Bool ⊕ Bool)) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : PathConnectedSpace ↥(polyhedralJoin rem43Complex rem43Subjoin) :=
    rem_4_3_polyhedralJoin_pathConnected
  have _ : PathConnectedSpace (Bool ⊕ Bool) := e.pathConnectedSpace
  have _ : ConnectedSpace (Bool ⊕ Bool) := PathConnectedSpace.connectedSpace
  rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl : Bool → Bool ⊕ Bool)))
    with h | h
  · exact absurd ((Set.ext_iff.1 h (Sum.inl true)).1 ⟨true, rfl⟩) id
  · exact absurd ((Set.ext_iff.1 h (Sum.inr true)).2 (mem_univ _))
      (by rintro ⟨b, hb⟩; cases hb)

end Remark43

/-! ### 3. Proposition 4.4 and Closed-Star Homeomorphism -/

section Proposition44

/-- Proposition 4.4 (CW subcomplex form):
`Z*(M₁ * M₂; X) ≃ₜ Z*(M₁; X|_{ι₁}) * Z*(M₂; X|_{ι₂})`. -/
def prop44JoinDecompositionHomeomorph {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂] [∀ k, T2Space (X k)]
    [hCW : ∀ k, CWComplex (univ : Set (X k))]
    [hFin : ∀ k, RelCWComplex.Finite (univ : Set (X k))]
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    TopJoin ↥(polyhedralJoinEmptySubcomplex M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmptySubcomplex M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmptySubcomplex (M₁.join M₂) X) :=
  polyhedralJoinEmptySubcomplexJoinHomeomorph M₁ M₂

/-- Proposition 4.4 (CW subcomplex existence form):
`Z*(M₁ * M₂; X) ≃ₜ Z*(M₁; X|_{ι₁}) * Z*(M₂; X|_{ι₂})`. -/
theorem prop_4_4_join_decomposition {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂] [∀ k, T2Space (X k)]
    [hCW : ∀ k, CWComplex (univ : Set (X k))]
    [hFin : ∀ k, RelCWComplex.Finite (univ : Set (X k))]
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    Nonempty (TopJoin ↥(polyhedralJoinEmptySubcomplex M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmptySubcomplex M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmptySubcomplex (M₁.join M₂) X)) :=
  ⟨prop44JoinDecompositionHomeomorph M₁ M₂⟩

/-- Proposition 4.4 (subset form):
`Z*(M₁; X|_{ι₁}) * Z*(M₂; X|_{ι₂}) ≃ₜ Z*(M₁ * M₂; X)`. -/
def prop44JoinDecompositionSetHomeomorph {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂]
    [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    TopJoin ↥(polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmpty (M₁.join M₂) X) :=
  polyhedralJoinEmptyJoinHomeomorph M₁ M₂

/-- Proposition 4.4 (subset existence form):
`Z*(M₁; X|_{ι₁}) * Z*(M₂; X|_{ι₂}) ≃ₜ Z*(M₁ * M₂; X)`. -/
theorem prop_4_4_join_decomposition_set {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂]
    [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    Nonempty (TopJoin ↥(polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmpty (M₁.join M₂) X)) :=
  ⟨prop44JoinDecompositionSetHomeomorph M₁ M₂⟩

private abbrev splitNeEqv {ι : Type w} [DecidableEq ι] (v : ι) :
    {i : ι // i ≠ v} ⊕ PUnit.{w + 1} ≃ ι where
  toFun := Sum.elim Subtype.val (fun _ ↦ v)
  invFun i := if h : i = v then Sum.inr PUnit.unit else Sum.inl ⟨i, h⟩
  left_inv k := by rcases k with ⟨_, hi⟩ | ⟨⟩ <;> simp [*]
  right_inv i := by by_cases hi : i = v <;> simp [hi]

private def splitNeHomeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) :
    TopJoin (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) (ULift.{w} (X v)) ≃ₜ
      IndexedTopJoin X :=
  let hL : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) ≃ₜ
      IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X (splitNeEqv v (.inl i))) :=
    Homeomorph.refl _
  let hR : IndexedTopJoin (fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit))) ≃ₜ
      ULift.{w} (X v) :=
    uniqueHomeomorph.trans Homeomorph.ulift.symm
  (TopJoin.congrHomeomorph hL hR.symm).trans
    ((topJoinSumHomeomorph (X := fun k ↦ X (splitNeEqv v k))).trans
      (equivHomeomorph (splitNeEqv v)))

private lemma splitNeHomeomorph_inl_inl {ι : Type w} [Finite ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) (i : {i : ι // i ≠ v}) (x : X i.1) :
    splitNeHomeomorph X v (TopJoin.inl (inl i x)) = inl i.1 x := by
  let hL : IndexedTopJoin (fun j : {j : ι // j ≠ v} ↦ X j.1) ≃ₜ
      IndexedTopJoin (fun j : {j : ι // j ≠ v} ↦ X (splitNeEqv v (.inl j))) :=
    Homeomorph.refl _
  let hR : IndexedTopJoin (fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit))) ≃ₜ
      ULift.{w} (X v) :=
    uniqueHomeomorph.trans Homeomorph.ulift.symm
  change equivHomeomorph (splitNeEqv v) (topJoinSumHomeomorph
    (TopJoin.congrHomeomorph hL hR.symm (TopJoin.inl (inl i x)))) = inl i.1 x
  rw [TopJoin.congrHomeomorph_inl]
  let x' : X (splitNeEqv v (.inl i)) := x
  change equivHomeomorph (splitNeEqv v)
    (topJoinSumHomeomorph (X := fun k ↦ X (splitNeEqv v k)) (TopJoin.inl (inl i x'))) = inl i.1 x
  rw [topJoinSumHomeomorph_inl_inl, equivHomeomorph_inl]
  rfl

private lemma splitNeHomeomorph_inr {ι : Type w} [Finite ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) (x : ULift.{w} (X v)) :
    splitNeHomeomorph X v (TopJoin.inr x) = inl v x.down := by
  let hL : IndexedTopJoin (fun j : {j : ι // j ≠ v} ↦ X j.1) ≃ₜ
      IndexedTopJoin (fun j : {j : ι // j ≠ v} ↦ X (splitNeEqv v (.inl j))) :=
    Homeomorph.refl _
  let hR : IndexedTopJoin (fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit))) ≃ₜ
      ULift.{w} (X v) :=
    uniqueHomeomorph.trans Homeomorph.ulift.symm
  change equivHomeomorph (splitNeEqv v) (topJoinSumHomeomorph
    (TopJoin.congrHomeomorph hL hR.symm (TopJoin.inr x))) = inl v x.down
  rw [TopJoin.congrHomeomorph_inr]
  let x' : X (splitNeEqv v (.inr PUnit.unit)) := x.down
  have hx : hR.symm x = inl (X := fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit)))
      PUnit.unit x' := by
    change (uniqueHomeomorph
      (X := fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit)))).symm x' = _
    rw [uniqueHomeomorph_symm_apply]
  rw [hx, topJoinSumHomeomorph_inr_inl, equivHomeomorph_inl]
  rfl

private lemma topJoin_congrHomeomorph_mem_subjoin_iff {A B A' B' : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B']
    (e₁ : A ≃ₜ A') (e₂ : B ≃ₜ B') (S : Set A') (T : Set B') (w : TopJoin A B) :
    TopJoin.congrHomeomorph e₁ e₂ w ∈ TopJoin.subjoin S T ↔
      w ∈ TopJoin.subjoin (e₁ ⁻¹' S) (e₂ ⁻¹' T) := by
  induction w using TopJoin.ind with
  | hinl x => simp [TopJoin.congrHomeomorph_inl]
  | hinr y => simp [TopJoin.congrHomeomorph_inr]
  | hseg t x y =>
    by_cases h0 : t = 0
    · subst h0; simp [TopJoin.congrHomeomorph_inl]
    by_cases h1 : t = 1
    · subst h1; simp [TopJoin.congrHomeomorph_inr]
    simp [TopJoin.congrHomeomorph_seg, TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one
      (lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.2 h0).symm)
      (lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.2 h1))]

private lemma support_subset_iff_mem_subjoin {ι : Type w} {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] (S : Set ι) (z : IndexedTopJoin X) :
    (z.support : Set ι) ⊆ S ↔
      z ∈ subjoin (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) univ ∅) := by
  rw [mem_subjoin_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have his : i ∈ S := h (Finset.mem_coe.2 (mem_support_iff.2 hi))
    simp [his]
  · have hzi := h i (mem_support_iff.1 (Finset.mem_coe.1 hi))
    by_contra hns
    simp [hns] at hzi

private lemma splitNeHomeomorph_support_subset_iff {ι : Type w} [Finite ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) (S : Set ι)
    (w : TopJoin (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) (ULift.{w} (X v))) :
    ((splitNeHomeomorph X v w).support : Set ι) ⊆ S ↔
      w ∈ TopJoin.subjoin
        {u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) |
          (u.support : Set {i : ι // i ≠ v}) ⊆ Subtype.val ⁻¹' S}
        {_x : ULift.{w} (X v) | v ∈ S} := by
  classical
  let A : ∀ i, Set (X i) := fun i ↦ if i ∈ S then univ else ∅
  let hL : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) ≃ₜ
      IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X (splitNeEqv v (.inl i))) :=
    Homeomorph.refl _
  let hR : IndexedTopJoin (fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit))) ≃ₜ
      ULift.{w} (X v) :=
    uniqueHomeomorph.trans Homeomorph.ulift.symm
  rw [support_subset_iff_mem_subjoin S (splitNeHomeomorph X v w)]
  change equivHomeomorph (splitNeEqv v)
      (topJoinSumHomeomorph (TopJoin.congrHomeomorph hL hR.symm w)) ∈ subjoin A ↔ _
  rw [equivHomeomorph_mem_subjoin_iff (splitNeEqv v) A _]
  rw [topJoinSumHomeomorph_mem_subjoin_iff (X := fun k ↦ X (splitNeEqv v k))
    (fun k ↦ A (splitNeEqv v k)) _]
  rw [topJoin_congrHomeomorph_mem_subjoin_iff]
  have hL_set :
      hL ⁻¹' subjoin (fun i ↦ A (splitNeEqv v (.inl i))) =
        {u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) |
          (u.support : Set {i : ι // i ≠ v}) ⊆ Subtype.val ⁻¹' S} := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, hL]
    exact (support_subset_iff_mem_subjoin (Subtype.val ⁻¹' S) u).symm
  have hR_set :
      hR.symm ⁻¹' subjoin (fun _ : PUnit.{w + 1} ↦ A (splitNeEqv v (.inr PUnit.unit))) =
        {_x : ULift.{w} (X v) | v ∈ S} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq]
    let x' : X (splitNeEqv v (.inr PUnit.unit)) := x.down
    have hx : hR.symm x = inl (X := fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit)))
        PUnit.unit x' := by
      change (uniqueHomeomorph
        (X := fun _ : PUnit.{w + 1} ↦ X (splitNeEqv v (.inr PUnit.unit)))).symm x' = _
      rw [uniqueHomeomorph_symm_apply]
    rw [hx, inl_mem_subjoin_iff]
    dsimp only [A, splitNeEqv, Equiv.coe_fn_mk, Sum.elim_inr]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, iff_true]; exact Set.mem_univ _
    · simp only [hv, ↓reduceIte, iff_false]; exact Set.notMem_empty _
  rw [hL_set, hR_set]

private lemma splitNeHomeomorph_support_inl {ι : Type w} [Finite ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι)
    (u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) :
    (splitNeHomeomorph X v (TopJoin.inl u)).support =
      u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  refine Finset.Subset.antisymm ?_ ?_
  · rw [← Finset.coe_subset, splitNeHomeomorph_support_subset_iff]
    rw [TopJoin.inl_mem_subjoin_iff]
    intro i hi
    simp only [mem_preimage, Finset.coe_map, Set.mem_image, Finset.mem_coe, Subtype.exists]
    exact ⟨i.1, i.2, Finset.mem_coe.1 hi, rfl⟩
  · have hsub := (splitNeHomeomorph_support_subset_iff (X := X) v
      ((splitNeHomeomorph X v (TopJoin.inl u)).support : Set ι) (TopJoin.inl u)).1 Subset.rfl
    rw [TopJoin.inl_mem_subjoin_iff] at hsub
    intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hsub (Finset.mem_coe.2 hj)

private lemma splitNeHomeomorph_sdiff_support {ι : Type w} [Finite ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) (s : unitInterval)
    (u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) (x : ULift.{w} (X v))
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    (splitNeHomeomorph X v (TopJoin.seg s u x)).support \ {v} =
      u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro i hi
    have hisupp : i ∈ (splitNeHomeomorph X v (TopJoin.seg s u x)).support :=
      (Finset.mem_sdiff.1 hi).1
    have hiv : i ≠ v := by simpa using (Finset.mem_sdiff.1 hi).2
    have hsub : ((splitNeHomeomorph X v (TopJoin.seg s u x)).support : Set ι) ⊆
        insert v ((u.support.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset ι) : Set ι) := by
      rw [splitNeHomeomorph_support_subset_iff,
        TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hs0 hs1]
      refine ⟨fun j hj ↦ ?_, Set.mem_insert v _⟩
      exact Set.mem_insert_of_mem v (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hj))
    exact Finset.mem_coe.1 ((hsub hisupp).resolve_left hiv)
  · have hsub := (splitNeHomeomorph_support_subset_iff (X := X) v
      ((splitNeHomeomorph X v (TopJoin.seg s u x)).support : Set ι)
      (TopJoin.seg s u x)).1 Subset.rfl
    rw [TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hs0 hs1] at hsub
    intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact Finset.mem_sdiff.2 ⟨hsub.1 (Finset.mem_coe.2 hj), Finset.notMem_singleton.2 j.2⟩

private lemma splitNeHomeomorph_mem_closedStar_iff {ι : Type w} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} (hv : v ∈ K.vertices)
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)]
    (w : TopJoin (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) (ULift.{w} (X v))) :
    splitNeHomeomorph X v w ∈ polyhedralJoinEmpty (K.closedStar {v}) X ↔
      w ∈ TopJoin.subjoin
        {u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) |
          u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}
        (univ : Set (ULift.{w} (X v))) := by
  rw [mem_polyhedralJoinEmpty_iff, mem_closedStar_iff_sdiff (mem_vertices.mp hv)]
  induction w using TopJoin.ind with
  | hinl u =>
    have hsupp := splitNeHomeomorph_support_inl (X := X) v u
    have hnv : v ∉ u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, not_exists, not_and]
      intro j _ hj; exact j.2 hj
    have hsdiff : (splitNeHomeomorph X v (TopJoin.inl u)).support \ {v} =
        u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      rw [hsupp, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnv]
    rw [hsdiff, TopJoin.inl_mem_subjoin_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨(splitNeHomeomorph X v (TopJoin.inl u)).support_nonempty,
      Or.inr h⟩⟩
    rcases h with he | hlk
    · exact absurd he (Finset.map_nonempty.2 u.support_nonempty).ne_empty
    · exact hlk
  | hinr x =>
    have hs : (splitNeHomeomorph X v (TopJoin.inr x)).support = {v} := by
      rw [splitNeHomeomorph_inr]
      ext j; simp only [mem_support_iff, Finset.mem_singleton]
      exact ⟨fun hj ↦ by_contra fun hne ↦ by simp [weight_inl_of_ne hne] at hj,
        fun hj ↦ by subst hj; simp⟩
    simp [hs, TopJoin.inr_mem_subjoin_iff]
  | hseg s u x =>
    by_cases hs0 : s = 0
    · subst hs0
      have hsupp := splitNeHomeomorph_support_inl (X := X) v u
      have hnv : v ∉ u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro j _ hj; exact j.2 hj
      have hsdiff : (splitNeHomeomorph X v (TopJoin.inl u)).support \ {v} =
          u.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [hsupp, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnv]
      simp only [TopJoin.seg_zero, hsdiff, TopJoin.inl_mem_subjoin_iff]
      refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦
        ⟨(splitNeHomeomorph X v (TopJoin.inl u)).support_nonempty, Or.inr h⟩⟩
      rcases h with he | hlk
      · exact absurd he (Finset.map_nonempty.2 u.support_nonempty).ne_empty
      · exact hlk
    by_cases hs1 : s = 1
    · subst hs1
      have hs : (splitNeHomeomorph X v (TopJoin.inr x)).support = {v} := by
        rw [splitNeHomeomorph_inr]
        ext j; simp only [mem_support_iff, Finset.mem_singleton]
        exact ⟨fun hj ↦ by_contra fun hne ↦ by simp [weight_inl_of_ne hne] at hj,
          fun hj ↦ by subst hj; simp⟩
      simp [TopJoin.seg_one, hs, TopJoin.inr_mem_subjoin_iff]
    have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Subtype.coe_ne_coe.2 hs0).symm
    have hq : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (Subtype.coe_ne_coe.2 hs1)
    rw [splitNeHomeomorph_sdiff_support v s u x hp hq,
      TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hp hq]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, trivial⟩, fun ⟨h, _⟩ ↦
      ⟨(splitNeHomeomorph X v (TopJoin.seg s u x)).support_nonempty, Or.inr h⟩⟩
    rcases h with he | hlk
    · exact absurd he (Finset.map_nonempty.2 u.support_nonempty).ne_empty
    · exact hlk

private def linkSubtypeHomeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (v : ι) (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)] :
    ↥({u : IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1) |
      u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}) ≃ₜ
      ↥(polyhedralJoinEmpty (K.link {v}) X) := by
  let S_lk : Set (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) :=
    {u | u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}
  have hS_eq : S_lk =
      polyhedralJoinEmpty ((K.link {v}).comap Subtype.val)
        (fun i : {i : ι // i ≠ v} ↦ X i.1) := by
    ext u
    simp [S_lk, PreAbstractSimplicialComplex.mem_comap, Finset.map_eq_image]
  have hclosed : IsClosed S_lk := by
    rw [hS_eq]; exact isClosed_polyhedralJoinEmpty _
  have _ : CompactSpace ↥S_lk := isCompact_iff_compactSpace.1 hclosed.isCompact
  let toFun : ↥S_lk → ↥(polyhedralJoinEmpty (K.link {v}) X) := fun u ↦
    ⟨splitNeHomeomorph X v (TopJoin.inl u.1), by
      rw [mem_polyhedralJoinEmpty_iff, splitNeHomeomorph_support_inl]; exact u.2⟩
  have hcont : Continuous toFun :=
    ((splitNeHomeomorph X v).continuous.comp
      (TopJoin.continuous_inl.comp continuous_subtype_val)).subtype_mk _
  have hinj : Function.Injective toFun := fun a b hab ↦ Subtype.ext <|
    TopJoin.inl_injective ((splitNeHomeomorph X v).injective (congrArg Subtype.val hab))
  have hsurj : Function.Surjective toFun := by
    intro ⟨z, hz⟩
    have hnotv : v ∉ z.support := fun hvz ↦ by
      rw [mem_polyhedralJoinEmpty_iff, mem_link] at hz
      exact (Finset.disjoint_singleton_right.1 hz.2.1) hvz
    have hsub : (z.support : Set ι) ⊆ ({v}ᶜ : Set ι) := fun i hi ↦
      fun hiv ↦ hnotv (hiv ▸ Finset.mem_coe.1 hi)
    let w := (splitNeHomeomorph X v).symm z
    have hw := (splitNeHomeomorph_support_subset_iff (X := X) v ({v}ᶜ : Set ι) w).1
      (by simpa [w] using hsub)
    have hemp : {x : ULift.{w} (X v) | v ∈ ({v}ᶜ : Set ι)} = ∅ := by ext x; simp
    rw [hemp, TopJoin.subjoin_empty_right] at hw
    obtain ⟨u, _, hu_eq⟩ := hw
    have hz_eq : splitNeHomeomorph X v (TopJoin.inl u) = z := by
      have := congrArg (splitNeHomeomorph X v) hu_eq
      simpa [w] using this
    have hu_mem : u ∈ S_lk := by
      change u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}
      rw [← splitNeHomeomorph_support_inl (X := X) v u, hz_eq]
      exact mem_polyhedralJoinEmpty_iff.1 hz
    exact ⟨⟨u, hu_mem⟩, Subtype.ext hz_eq⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

/-- Vertex closed-star join decomposition for `polyhedralJoinEmpty`:
`Z*(lk_K(v); X) * ULift (X_v) ≃ₜ Z*(st_K(v); X)` whenever `v ∈ K.vertices`. -/
def polyhedralJoinEmptyClosedStarHomeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {v : ι} (hv : v ∈ K.vertices)
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] :
    TopJoin ↥(polyhedralJoinEmpty (K.link {v}) X) (ULift.{w} (X v)) ≃ₜ
      ↥(polyhedralJoinEmpty (K.closedStar {v}) X) := by
  let S_lk : Set (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) :=
    {u | u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}
  have hS_eq : S_lk =
      polyhedralJoinEmpty ((K.link {v}).comap Subtype.val)
        (fun i : {i : ι // i ≠ v} ↦ X i.1) := by
    ext u
    simp [S_lk, PreAbstractSimplicialComplex.mem_comap, Finset.map_eq_image]
  have _ : CompactSpace ↥S_lk :=
    isCompact_iff_compactSpace.1 (hS_eq ▸ isClosed_polyhedralJoinEmpty _).isCompact
  have _ : CompactSpace (univ : Set (ULift.{w} (X v))) :=
    isCompact_iff_compactSpace.1 isCompact_univ
  let e_lk := linkSubtypeHomeomorph K v X
  let e1 : TopJoin ↥(polyhedralJoinEmpty (K.link {v}) X) (ULift.{w} (X v)) ≃ₜ
      TopJoin ↥S_lk ↥(univ : Set (ULift.{w} (X v))) :=
    TopJoin.congrHomeomorph e_lk.symm (Homeomorph.Set.univ (ULift.{w} (X v))).symm
  let e2 : TopJoin ↥S_lk ↥(univ : Set (ULift.{w} (X v))) ≃ₜ
      ↥(TopJoin.subjoin S_lk (univ : Set (ULift.{w} (X v)))) :=
    TopJoin.subjoinHomeomorph S_lk univ
  let e3 : ↥(TopJoin.subjoin S_lk (univ : Set (ULift.{w} (X v)))) ≃ₜ
      ↥(polyhedralJoinEmpty (K.closedStar {v}) X) :=
    { toFun := fun w ↦ ⟨splitNeHomeomorph X v w.1,
        (splitNeHomeomorph_mem_closedStar_iff hv w.1).2 w.2⟩
      invFun := fun z ↦ ⟨(splitNeHomeomorph X v).symm z.1,
        (splitNeHomeomorph_mem_closedStar_iff hv ((splitNeHomeomorph X v).symm z.1)).1
          (by simpa only [Homeomorph.apply_symm_apply] using z.2)⟩
      left_inv := fun w ↦ Subtype.ext ((splitNeHomeomorph X v).symm_apply_apply w.1)
      right_inv := fun z ↦ Subtype.ext ((splitNeHomeomorph X v).apply_symm_apply z.1)
      continuous_toFun :=
        ((splitNeHomeomorph X v).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((splitNeHomeomorph X v).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact e1.trans (e2.trans e3)

/-- Left-endpoint evaluation of `polyhedralJoinEmptyClosedStarHomeomorph`. -/
@[simp] theorem polyhedralJoinEmpty_closedStar_homeomorph_inl {ι : Type w} [Finite ι]
    [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) {v : ι} (hv : v ∈ K.vertices)
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (y : ↥(polyhedralJoinEmpty (K.link {v}) X)) :
    ((polyhedralJoinEmptyClosedStarHomeomorph K hv X (TopJoin.inl y) :
        ↥(polyhedralJoinEmpty (K.closedStar {v}) X)) : IndexedTopJoin X) =
      (y : IndexedTopJoin X) := by
  let S_lk : Set (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) :=
    {u | u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}
  have hS_eq : S_lk =
      polyhedralJoinEmpty ((K.link {v}).comap Subtype.val)
        (fun i : {i : ι // i ≠ v} ↦ X i.1) := by
    ext u
    simp [S_lk, PreAbstractSimplicialComplex.mem_comap, Finset.map_eq_image]
  have _ : CompactSpace ↥S_lk :=
    isCompact_iff_compactSpace.1 (hS_eq ▸ isClosed_polyhedralJoinEmpty _).isCompact
  have _ : CompactSpace (univ : Set (ULift.{w} (X v))) :=
    isCompact_iff_compactSpace.1 isCompact_univ
  dsimp only [polyhedralJoinEmptyClosedStarHomeomorph, Homeomorph.trans_apply]
  rw [TopJoin.congrHomeomorph_inl]
  change splitNeHomeomorph X v
    ((TopJoin.subjoinHomeomorph S_lk univ (TopJoin.inl ((linkSubtypeHomeomorph K v X).symm y))).1) =
    y.1
  rw [TopJoin.coe_subjoinHomeomorph_apply, TopJoin.map_inl]
  exact congrArg Subtype.val ((linkSubtypeHomeomorph K v X).apply_symm_apply y)

/-- Right-endpoint evaluation of `polyhedralJoinEmptyClosedStarHomeomorph`. -/
@[simp] theorem polyhedralJoinEmpty_closedStar_homeomorph_inr {ι : Type w} [Finite ι]
    [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) {v : ι} (hv : v ∈ K.vertices)
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (x : ULift.{w} (X v)) :
    ((polyhedralJoinEmptyClosedStarHomeomorph K hv X (TopJoin.inr x) :
        ↥(polyhedralJoinEmpty (K.closedStar {v}) X)) : IndexedTopJoin X) =
      inl v x.down := by
  let S_lk : Set (IndexedTopJoin (fun i : {i : ι // i ≠ v} ↦ X i.1)) :=
    {u | u.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.link {v}}
  have hS_eq : S_lk =
      polyhedralJoinEmpty ((K.link {v}).comap Subtype.val)
        (fun i : {i : ι // i ≠ v} ↦ X i.1) := by
    ext u
    simp [S_lk, PreAbstractSimplicialComplex.mem_comap, Finset.map_eq_image]
  have _ : CompactSpace ↥S_lk :=
    isCompact_iff_compactSpace.1 (hS_eq ▸ isClosed_polyhedralJoinEmpty _).isCompact
  have _ : CompactSpace (univ : Set (ULift.{w} (X v))) :=
    isCompact_iff_compactSpace.1 isCompact_univ
  dsimp only [polyhedralJoinEmptyClosedStarHomeomorph, Homeomorph.trans_apply]
  rw [TopJoin.congrHomeomorph_inr]
  change splitNeHomeomorph X v
    ((TopJoin.subjoinHomeomorph S_lk univ
      (TopJoin.inr ((Homeomorph.Set.univ (ULift.{w} (X v))).symm x))).1) = inl v x.down
  rw [TopJoin.coe_subjoinHomeomorph_apply, TopJoin.map_inr]
  exact splitNeHomeomorph_inr v x

/-- Vertex closed-star join decomposition for finite CW subcomplexes:
`Z*(lk_K(v); X) * ULift (X_v) ≃ₜ Z*(st_K(v); X)`. -/
def polyhedralJoinEmptySubcomplexClosedStarHomeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {v : ι} (hv : v ∈ K.vertices)
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    TopJoin ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X) (ULift.{w} (X v)) ≃ₜ
      ↥(polyhedralJoinEmptySubcomplex (K.closedStar {v}) X) :=
  have _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  (TopJoin.congrHomeomorph
    (Homeomorph.setCongr (coe_polyhedralJoinEmptySubcomplex (K.link {v})))
    (Homeomorph.refl (ULift.{w} (X v)))).trans
    ((polyhedralJoinEmptyClosedStarHomeomorph K hv X).trans
      (Homeomorph.setCongr (coe_polyhedralJoinEmptySubcomplex (K.closedStar {v})).symm))

/-- Left-endpoint evaluation of `polyhedralJoinEmptySubcomplexClosedStarHomeomorph`. -/
@[simp] theorem polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inl {ι : Type w}
    [Finite ι] [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) {v : ι}
    (hv : v ∈ K.vertices) (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    (y : ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X)) :
    ((polyhedralJoinEmptySubcomplexClosedStarHomeomorph K hv X (TopJoin.inl y) :
        ↥(polyhedralJoinEmptySubcomplex (K.closedStar {v}) X)) : IndexedTopJoin X) =
      (y : IndexedTopJoin X) := by
  have _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  dsimp only [polyhedralJoinEmptySubcomplexClosedStarHomeomorph, Homeomorph.trans_apply]
  rw [TopJoin.congrHomeomorph_inl]
  exact polyhedralJoinEmpty_closedStar_homeomorph_inl K hv X _

/-- Right-endpoint evaluation of `polyhedralJoinEmptySubcomplexClosedStarHomeomorph`. -/
@[simp] theorem polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inr {ι : Type w}
    [Finite ι] [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) {v : ι}
    (hv : v ∈ K.vertices) (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    (x : ULift.{w} (X v)) :
    ((polyhedralJoinEmptySubcomplexClosedStarHomeomorph K hv X (TopJoin.inr x) :
        ↥(polyhedralJoinEmptySubcomplex (K.closedStar {v}) X)) : IndexedTopJoin X) =
      inl v x.down := by
  have _ : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X i))))
  dsimp only [polyhedralJoinEmptySubcomplexClosedStarHomeomorph, Homeomorph.trans_apply]
  rw [TopJoin.congrHomeomorph_inr]
  exact polyhedralJoinEmpty_closedStar_homeomorph_inr K hv X x

end Proposition44

/-! ### 4. Theorem 4.5: Splitting Theorem for Polyhedral Joins -/

section Theorem45

private lemma pathConnectedSpace_of_homeomorph_splitting {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] (e : A ≃ₜ B) : PathConnectedSpace B :=
  pathConnectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using
      (pathConnectedSpace_iff_univ.1 inferInstance).image' e.continuous.continuousOn

private lemma connectedSpace_of_homeomorph_splitting {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [ConnectedSpace A] (e : A ≃ₜ B) : ConnectedSpace B :=
  connectedSpace_iff_univ.2 <| by
    simpa [e.surjective.range_eq] using isConnected_univ.image e e.continuous.continuousOn

private lemma nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot {ι : Type w} [Finite ι]
    {L : PreAbstractSimplicialComplex ι} (hL : L ≠ ⊥) {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] :
    Nonempty ↥(polyhedralJoinEmptySubcomplex L X) := by
  have hne : L.faces.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hL (SetLike.ext fun τ ↦ ⟨fun hτ ↦ False.elim (by
      change τ ∈ L.faces at hτ; rw [h] at hτ; exact hτ),
      fun hτ ↦ False.elim (Set.notMem_empty τ hτ)⟩)
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨i, hi⟩ := (L.isRelLowerSet_faces hσ).1
  refine ⟨⟨inl i (Classical.arbitrary (X i)), ?_⟩⟩
  rw [← SetLike.mem_coe, coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff]
  have hsupp : (inl i (Classical.arbitrary (X i)) : IndexedTopJoin X).support = {i} := by
    ext j; simp only [mem_support_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hne ↦ by simp [weight_inl_of_ne hne] at hj,
      fun hj ↦ by subst hj; simp⟩
  rw [hsupp]
  exact (L.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hi)
    (Finset.singleton_nonempty i)

private def splittingFin3Perm : Fin 3 ≃ Fin 3 where
  toFun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  invFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit-basepoint form of Theorem 4.5:
if `v, w ∈ K.vertices`, `K.link {v} ≠ ⊥`, and `K.deletion {v} = K.closedStar {w}`, then
`Z*(K; X)` is homotopy equivalent to
`Σ Z*(lk_K(v); X) ∨ (Z*(lk_K(v); X) * X_v) ∨ Z*(dl_K(v); X)`
for any basepoints whose singletons are closed and have the homotopy extension property. -/
theorem theorem_4_5_splitting_at {ι : Type w} [Finite ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {v w : ι} (hv : v ∈ K.vertices) (hw : w ∈ K.vertices)
    (hlk : K.link {v} ≠ ⊥) (heq : K.deletion {v} = K.closedStar {w})
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)]
    (s₀ : TauCeti.UnreducedSuspension ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X))
    (a₁ : TopJoin ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X) (ULift.{w} (X v)))
    (a₂ : ↥(polyhedralJoinEmptySubcomplex (K.deletion {v}) X))
    (hs₀_cl : IsClosed ({s₀} : Set _))
    (hs₀_hep : TauCeti.HasHomotopyExtensionProperty ({s₀} : Set _))
    (ha₁_cl : IsClosed ({a₁} : Set _))
    (ha₁_hep : TauCeti.HasHomotopyExtensionProperty ({a₁} : Set _))
    (ha₂_cl : IsClosed ({a₂} : Set _))
    (ha₂_hep : TauCeti.HasHomotopyExtensionProperty ({a₂} : Set _)) :
    Nonempty (↥(polyhedralJoinEmptySubcomplex K X) ≃ₕ
      TauCeti.WedgeSum (wedgeThreePt s₀ a₁ a₂)) := by
  let Kall := polyhedralJoinEmptySubcomplex K X
  let K₁ := polyhedralJoinEmptySubcomplex (K.closedStar {v}) X
  let K₂ := polyhedralJoinEmptySubcomplex (K.deletion {v}) X
  let Klk := polyhedralJoinEmptySubcomplex (K.link {v}) X
  let Klkw := polyhedralJoinEmptySubcomplex (K.link {w}) X
  have hle₁ : K₁ ≤ Kall := prop_4_2_subcomplex closedStar_le
  have hle₂ : K₂ ≤ Kall := prop_4_2_subcomplex deletion_le
  let X₁ : Subcomplex (Kall : Set (IndexedTopJoin X)) := Subcomplex.ofLE hle₁
  let X₂ : Subcomplex (Kall : Set (IndexedTopJoin X)) := Subcomplex.ofLE hle₂
  have hX₁_coe : (X₁ : Set (IndexedTopJoin X)) = K₁ := Subcomplex.coe_ofLE hle₁
  have hX₂_coe : (X₂ : Set (IndexedTopJoin X)) = K₂ := Subcomplex.coe_ofLE hle₂
  have hsup : X₁ ⊔ X₂ = ⊤ := SetLike.coe_injective <| by
    rw [Subcomplex.coe_sup, hX₁_coe, hX₂_coe, Subcomplex.coe_top]
    have hKsup : K₁ ⊔ K₂ = Kall := by
      rw [← prop_4_2_union, closedStar_sup_deletion_singleton]
    exact congrArg SetLike.coe hKsup
  have hinf_coe :
      ((X₁ ⊓ X₂ : Subcomplex (Kall : Set (IndexedTopJoin X))) : Set (IndexedTopJoin X)) = Klk := by
    rw [Subcomplex.coe_inf, hX₁_coe, hX₂_coe]
    have hKinf : K₁ ⊓ K₂ = Klk := by
      rw [← prop_4_2_inter, closedStar_inf_deletion_singleton]
    exact congrArg SetLike.coe hKinf
  let e₁ : TopJoin ↥Klk (ULift.{w} (X v)) ≃ₜ ↥X₁ :=
    (polyhedralJoinEmptySubcomplexClosedStarHomeomorph K hv X).trans
      (Homeomorph.setCongr hX₁_coe.symm)
  have hlk_le_w : K.link {v} ≤ K.link {w} :=
    link_le_link_of_deletion_eq_closedStar hv hw heq
  have hlkw_ne : K.link {w} ≠ ⊥ := fun hbot ↦ hlk (le_bot_iff.1 (hbot ▸ hlk_le_w))
  let e₂ : TopJoin ↥Klkw (ULift.{w} (X w)) ≃ₜ ↥X₂ :=
    (polyhedralJoinEmptySubcomplexClosedStarHomeomorph K hw X).trans
      (Homeomorph.setCongr (by rw [hX₂_coe]; exact congrArg SetLike.coe (by simp [K₂, heq])))
  let eInf : ↥(X₁ ⊓ X₂) ≃ₜ ↥Klk := Homeomorph.setCongr hinf_coe
  have _ : Nonempty ↥Klk := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot hlk
  have _ : Nonempty ↥Klkw := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot hlkw_ne
  have _ : Nonempty ↥(X₁ ⊓ X₂) := ⟨eInf.symm (Classical.arbitrary ↥Klk)⟩
  have _ : PathConnectedSpace (TopJoin ↥Klk (ULift.{w} (X v))) := TopJoin.instPathConnectedSpace
  have _ : PathConnectedSpace (TopJoin ↥Klkw (ULift.{w} (X w))) := TopJoin.instPathConnectedSpace
  have _ : PathConnectedSpace ↥X₁ := pathConnectedSpace_of_homeomorph_splitting e₁
  have _ : PathConnectedSpace ↥X₂ := pathConnectedSpace_of_homeomorph_splitting e₂
  have _ : ConnectedSpace X₁ := inferInstance
  have _ : ConnectedSpace X₂ := inferInstance
  let x_v : ULift.{w} (X v) := ULift.up (Classical.arbitrary (X v))
  let y_w : ULift.{w} (X w) := ULift.up (Classical.arbitrary (X w))
  have hi₁ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_left : X₁ ⊓ X₂ ≤ X₁))).Nullhomotopic := by
    refine ⟨e₁ (TopJoin.inr x_v), ⟨{
      toFun := fun p ↦ e₁ (TopJoin.seg p.1 (eInf p.2) x_v)
      continuous_toFun := e₁.continuous.comp <| TopJoin.continuous_seg.comp <|
        continuous_fst.prodMk ((eInf.continuous.comp continuous_snd).prodMk continuous_const)
      map_zero_left := fun z ↦ Subtype.ext <| by
        change ((e₁ (TopJoin.seg 0 (eInf z) x_v) : ↥X₁) : IndexedTopJoin X) =
          (z : IndexedTopJoin X)
        rw [TopJoin.seg_zero]
        exact (polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inl K hv X (eInf z)).trans rfl
      map_one_left := fun z ↦ by simp [TopJoin.seg_one] }⟩⟩
  have hi₂ : (ContinuousMap.inclusion
      (SetLike.coe_subset_coe.2 (inf_le_right : X₁ ⊓ X₂ ≤ X₂))).Nullhomotopic := by
    let mapLk : C(↥(X₁ ⊓ X₂), ↥Klkw) :=
      ⟨fun z ↦ ⟨z.1, prop_4_2_subcomplex hlk_le_w (by
          change z.1 ∈ (Klk : Set (IndexedTopJoin X))
          rw [← hinf_coe]; exact z.2)⟩,
        continuous_subtype_val.subtype_mk _⟩
    refine ⟨e₂ (TopJoin.inr y_w), ⟨{
      toFun := fun p ↦ e₂ (TopJoin.seg p.1 (mapLk p.2) y_w)
      continuous_toFun := e₂.continuous.comp <| TopJoin.continuous_seg.comp <|
        continuous_fst.prodMk ((mapLk.continuous.comp continuous_snd).prodMk continuous_const)
      map_zero_left := fun z ↦ Subtype.ext <| by
        change ((e₂ (TopJoin.seg 0 (mapLk z) y_w) : ↥X₂) : IndexedTopJoin X) =
          (z : IndexedTopJoin X)
        rw [TopJoin.seg_zero]
        exact (polyhedralJoinEmptySubcomplex_closedStar_homeomorph_inl K hw X (mapLk z)).trans rfl
      map_one_left := fun z ↦ by simp [TopJoin.seg_one] }⟩⟩
  obtain ⟨u₀p, hu₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (X₁ : Set (IndexedTopJoin X)))
    ⟨(e₁ (TopJoin.inr x_v)).1, (e₁ (TopJoin.inr x_v)).2⟩
  obtain ⟨v₀p, hv₀_skel⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (X₂ : Set (IndexedTopJoin X)))
    ⟨(e₂ (TopJoin.inr y_w)).1, (e₂ (TopJoin.inr y_w)).2⟩
  let u₀ : ↥X₁ := ⟨u₀p, (skeletonLT (X₁ : Set (IndexedTopJoin X)) 1).subset_complex hu₀_skel⟩
  let v₀ : ↥X₂ := ⟨v₀p, (skeletonLT (X₂ : Set (IndexedTopJoin X)) 1).subset_complex hv₀_skel⟩
  let eGlue := lemma22Part2At (C := (Kall : Set (IndexedTopJoin X))) hsup hi₁ hi₂
    (u₀ := u₀) (v₀ := v₀) hu₀_skel hv₀_skel
  let _ : T2Space ↥(X₁ ⊓ X₂) := inferInstance
  let _ : T2Space ↥Klk := inferInstance
  let _ : T2Space ↥X₁ := inferInstance
  let _ : T2Space ↥X₂ := inferInstance
  let ptSrc := Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(X₁ ⊓ X₂)) u₀ v₀
  let famMid := wedgeThreeFamily
    (TopJoin ↥Klk (ULift.{w} (X v))) ↥K₂ (TauCeti.UnreducedSuspension ↥Klk)
  let ptMid := wedgeThreePt a₁ a₂ s₀
  let e22 : ↥X₂ ≃ₜ ↥K₂ := Homeomorph.setCongr hX₂_coe
  let eSusp : TauCeti.UnreducedSuspension ↥(X₁ ⊓ X₂) ≃ₜ TauCeti.UnreducedSuspension ↥Klk :=
    eInf.unreducedSuspensionCongr
  let f : ∀ j : Fin 3,
      Topology.Homotopy.TwoPointGluing.wedgeFamily (↥X₁) (↥X₂) ↥(X₁ ⊓ X₂) j ≃ₕ famMid j
    | ⟨0, _⟩ => e₁.symm.toHomotopyEquiv
    | ⟨1, _⟩ => e22.toHomotopyEquiv
    | ⟨2, _⟩ => eSusp.toHomotopyEquiv
  let _ : ∀ j : Fin 3, PathConnectedSpace (famMid j)
    | ⟨0, _⟩ => TopJoin.instPathConnectedSpace
    | ⟨1, _⟩ => pathConnectedSpace_of_homeomorph_splitting (e₂.trans e22)
    | ⟨2, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace
  have hu₀_hep : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set ↥X₁) :=
    Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (X₁ : Set (IndexedTopJoin X))) (x := u₀) hu₀_skel
  have hv₀_hep : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set ↥X₂) :=
    Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (X₂ : Set (IndexedTopJoin X))) (x := v₀) hv₀_skel
  have hsrc_cl : ∀ j : Fin 3, IsClosed ({ptSrc j} : Set _)
    | ⟨0, _⟩ => @isClosed_singleton ↥X₁ _ (@T2Space.t1Space _ _ inferInstance) _
    | ⟨1, _⟩ => @isClosed_singleton ↥X₂ _ (@T2Space.t1Space _ _ inferInstance) _
    | ⟨2, _⟩ => @isClosed_singleton _ _
        (@T2Space.t1Space _ _ TauCeti.UnreducedSuspension.instT2Space) _
  have hsrc_hep : ∀ j : Fin 3, TauCeti.HasHomotopyExtensionProperty ({ptSrc j} : Set _)
    | ⟨0, _⟩ => hu₀_hep
    | ⟨1, _⟩ => hv₀_hep
    | ⟨2, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _
  have hmid_cl : ∀ j : Fin 3, IsClosed ({ptMid j} : Set (famMid j))
    | ⟨0, _⟩ => ha₁_cl
    | ⟨1, _⟩ => ha₂_cl
    | ⟨2, _⟩ => hs₀_cl
  have hmid_hep : ∀ j : Fin 3, TauCeti.HasHomotopyExtensionProperty ({ptMid j} : Set (famMid j))
    | ⟨0, _⟩ => ha₁_hep
    | ⟨1, _⟩ => ha₂_hep
    | ⟨2, _⟩ => hs₀_hep
  obtain ⟨eWedge⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    hsrc_cl hsrc_hep hmid_cl hmid_hep f
  let perm : Fin 3 ≃ Fin 3 := splittingFin3Perm.symm
  let gPerm : ∀ j : Fin 3, famMid j ≃ₜ
      wedgeThreeFamily (TauCeti.UnreducedSuspension ↥Klk)
        (TopJoin ↥Klk (ULift.{w} (X v))) ↥K₂ (perm j)
    | ⟨0, _⟩ => Homeomorph.refl _
    | ⟨1, _⟩ => Homeomorph.refl _
    | ⟨2, _⟩ => Homeomorph.refl _
  have hgPerm : ∀ j : Fin 3,
      gPerm j (ptMid j) = wedgeThreePt s₀ a₁ a₂ (perm j) := by
    intro j
    fin_cases j <;> rfl
  let ePerm := (TauCeti.WedgeSum.congrHomeomorph gPerm hgPerm).trans
    (TauCeti.WedgeSum.equivHomeomorph (wedgeThreePt s₀ a₁ a₂) perm)
  exact ⟨(eGlue.trans eWedge).trans ePerm.toHomotopyEquiv⟩

/-- Canonical form of Theorem 4.5:
if `v, w ∈ K.vertices`, `K.link {v} ≠ ⊥`, and `K.deletion {v} = K.closedStar {w}`, then
`Z*(K; X) ≃ₕ Σ Z*(lk_K(v); X) ∨ (Z*(lk_K(v); X) * ULift (X_v)) ∨ Z*(dl_K(v); X)` for
`0`-cell basepoints `x_v ∈ X_v` and `y_dl ∈ Z*(dl_K(v); X)`. -/
theorem theorem_4_5_splitting {ι : Type w} [Finite ι] [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {v w : ι} (hv : v ∈ K.vertices) (hw : w ∈ K.vertices)
    (hlk : K.link {v} ≠ ⊥) (heq : K.deletion {v} = K.closedStar {w})
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] [∀ i, Nonempty (X i)] :
    ∃ (x_v : X v) (y_dl : ↥(polyhedralJoinEmptySubcomplex (K.deletion {v}) X)),
      x_v ∈ skeletonLT (univ : Set (X v)) 1 ∧
      (y_dl : IndexedTopJoin X) ∈
        skeletonLT (polyhedralJoinEmptySubcomplex (K.deletion {v}) X : Set (IndexedTopJoin X)) 1 ∧
      Nonempty (↥(polyhedralJoinEmptySubcomplex K X) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt
          (TauCeti.UnreducedSuspension.north :
            TauCeti.UnreducedSuspension ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X))
          (TopJoin.inr (ULift.up x_v) :
            TopJoin ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X) (ULift.{w} (X v)))
          y_dl)) := by
  obtain ⟨x_v, hx_v⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (univ : Set (X v))) ⟨Classical.arbitrary (X v), mem_univ _⟩
  let K₂ := polyhedralJoinEmptySubcomplex (K.deletion {v}) X
  let Klkw := polyhedralJoinEmptySubcomplex (K.link {w}) X
  have hlk_le_w : K.link {v} ≤ K.link {w} :=
    link_le_link_of_deletion_eq_closedStar hv hw heq
  have hlkw_ne : K.link {w} ≠ ⊥ := fun hbot ↦ hlk (le_bot_iff.1 (hbot ▸ hlk_le_w))
  have _ : Nonempty ↥Klkw := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot hlkw_ne
  let e_dl : TopJoin ↥Klkw (ULift.{w} (X w)) ≃ₜ ↥K₂ :=
    (polyhedralJoinEmptySubcomplexClosedStarHomeomorph K hw X).trans
      (Homeomorph.setCongr (congrArg SetLike.coe (by simp [K₂, heq])))
  obtain ⟨y_dlp, hy_dl⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (K₂ : Set (IndexedTopJoin X)))
    ⟨(e_dl (TopJoin.inr (ULift.up (Classical.arbitrary (X w))))).1,
      (e_dl (TopJoin.inr (ULift.up (Classical.arbitrary (X w))))).2⟩
  let y_dl : ↥K₂ := ⟨y_dlp, (skeletonLT (K₂ : Set (IndexedTopJoin X)) 1).subset_complex hy_dl⟩
  have _ : T2Space ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X) := inferInstance
  have hux_hep : TauCeti.HasHomotopyExtensionProperty
      ({ULift.up.{w} x_v} : Set (ULift.{w} (X v))) :=
    (hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx_v).of_homeomorph_singleton
      isClosed_singleton Homeomorph.ulift.symm
  have hx_hep : TauCeti.HasHomotopyExtensionProperty
      ({(TopJoin.inr (ULift.up x_v) :
        TopJoin ↥(polyhedralJoinEmptySubcomplex (K.link {v}) X) (ULift.{w} (X v)))} : Set _) :=
    TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton hux_hep
  have hy_hep : TauCeti.HasHomotopyExtensionProperty ({y_dl} : Set ↥K₂) :=
    Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
      (C := (K₂ : Set (IndexedTopJoin X))) (x := y_dl) hy_dl
  refine ⟨x_v, y_dl, hx_v, hy_dl, theorem_4_5_splitting_at K hv hw hlk heq X
    TauCeti.UnreducedSuspension.north (TopJoin.inr (ULift.up x_v)) y_dl
    (@isClosed_singleton _ _ (@T2Space.t1Space _ _ TauCeti.UnreducedSuspension.instT2Space) _)
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (@isClosed_singleton _ _ (@T2Space.t1Space _ _ TopJoin.instT2Space) _)
    hx_hep isClosed_singleton hy_hep⟩

private theorem theorem_4_5_pathFour_witness_aux
    (S1 : Type) [TopologicalSpace S1] [T2Space S1]
    [hCW : CWComplex (univ : Set S1)] [hFin : RelCWComplex.Finite (univ : Set S1)] [Nonempty S1] :
    let K := (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
    (2 : Fin 4) ∈ K.vertices ∧ (3 : Fin 4) ∈ K.vertices ∧
      K.link {(2 : Fin 4)} ≠ ⊥ ∧ K.deletion {(2 : Fin 4)} = K.closedStar {(3 : Fin 4)} ∧
      ∃ (x_v : S1) (y_dl : ↥(polyhedralJoinEmptySubcomplex (K.deletion {2})
          (fun _ : Fin 4 ↦ S1))),
        Nonempty (↥(polyhedralJoinEmptySubcomplex K (fun _ : Fin 4 ↦ S1)) ≃ₕ
          TauCeti.WedgeSum (wedgeThreePt
            (TauCeti.UnreducedSuspension.north :
              TauCeti.UnreducedSuspension
                ↥(polyhedralJoinEmptySubcomplex (K.link {2}) (fun _ : Fin 4 ↦ S1)))
            (TopJoin.inr (ULift.up x_v) : TopJoin
              ↥(polyhedralJoinEmptySubcomplex (K.link {2}) (fun _ : Fin 4 ↦ S1)) (ULift.{0} S1))
            y_dl)) := by
  intro K
  have hv2 : (2 : Fin 4) ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact (SimpleGraph.pathGraph 4).indepComplex.singleton_mem 2
  have hv3 : (3 : Fin 4) ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact (SimpleGraph.pathGraph 4).indepComplex.singleton_mem 3
  have hlk : K.link {(2 : Fin 4)} ≠ ⊥ := by
    intro hbot
    have hmem : ({0} : Finset (Fin 4)) ∈ K.link {2} := by
      rw [mem_indepComplex_link_singleton]
      refine ⟨Finset.singleton_nonempty 0, fun x hx y hy hne _ ↦ ?_, fun x hx hmem ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
      · rw [Finset.mem_coe, Finset.mem_singleton] at hx
        subst hx
        rw [mem_closedNeighborSet, SimpleGraph.pathGraph_adj] at hmem
        rcases hmem with h | h | h
        · revert h; decide
        · revert h; decide
        · revert h; decide
    rw [hbot] at hmem
    exact hmem
  have hdel : K.deletion {(2 : Fin 4)} = K.closedStar {(3 : Fin 4)} := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_indepComplex_deletion_singleton, mem_indepComplex_closedStar_singleton]
    have hset : ({(2 : Fin 4)}ᶜ : Set (Fin 4)) = ((SimpleGraph.pathGraph 4).neighborSet 3)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.pathGraph_adj]
      have hdec : ∀ x : Fin 4, ¬x = 2 ↔ ¬((3 : Fin 4).val + 1 = x.val ∨ x.val + 1 = 3) := by
        decide
      exact hdec x
    rw [hset]
  obtain ⟨x_v, y_dl, _, _, hne⟩ :=
    theorem_4_5_splitting K hv2 hv3 hlk hdel (fun _ : Fin 4 ↦ S1)
  exact ⟨hv2, hv3, hlk, hdel, x_v, y_dl, hne⟩

/-- Non-vacuity witness for Theorem 4.5 on `I(L₄)` with `X _ = S¹`:
vertex `2` is an s-shedding vertex paired with leaf `3` (`dl(2) = st(3)` and `lk(2) ≠ ⊥`), and
Theorem 4.5 produces an explicit homotopy equivalence splitting `Z*(I(L₄); S¹)`. -/
theorem theorem_4_5_pathFour_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.sphereCWComplex h2
    have _ : RelCWComplex.Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.finite_sphereCWComplex h2
    let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let _ : TopologicalSpace S1 := inferInstance
    let _ : CWComplex (univ : Set S1) := CWComplex.univOfSubtype S1
    have _ : RelCWComplex.Finite (univ : Set S1) := CWComplex.finite_univOfSubtype S1
    let K := (SimpleGraph.pathGraph 4).indepComplex.toPreAbstractSimplicialComplex
    (2 : Fin 4) ∈ K.vertices ∧ (3 : Fin 4) ∈ K.vertices ∧
      K.link {(2 : Fin 4)} ≠ ⊥ ∧ K.deletion {(2 : Fin 4)} = K.closedStar {(3 : Fin 4)} ∧
      ∃ (x_v : S1) (y_dl : ↥(polyhedralJoinEmptySubcomplex (K.deletion {2})
          (fun _ : Fin 4 ↦ S1))),
        Nonempty (↥(polyhedralJoinEmptySubcomplex K (fun _ : Fin 4 ↦ S1)) ≃ₕ
          TauCeti.WedgeSum (wedgeThreePt
            (TauCeti.UnreducedSuspension.north :
              TauCeti.UnreducedSuspension
                ↥(polyhedralJoinEmptySubcomplex (K.link {2}) (fun _ : Fin 4 ↦ S1)))
            (TopJoin.inr (ULift.up x_v) : TopJoin
              ↥(polyhedralJoinEmptySubcomplex (K.link {2}) (fun _ : Fin 4 ↦ S1)) (ULift.{0} S1))
            y_dl)) := by
  intro h2 _ _ S1 _ _ _ _
  have _ : Nonempty S1 := ⟨⟨TauCeti.spherePole h2, TauCeti.spherePole_mem_sphere h2⟩⟩
  exact theorem_4_5_pathFour_witness_aux S1

end Theorem45

end Papers.arxiv_2303_11984

end
