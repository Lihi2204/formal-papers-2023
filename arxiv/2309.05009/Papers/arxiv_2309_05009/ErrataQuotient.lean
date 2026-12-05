module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.ErrataSection2

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies in Section 2.2 (`arXiv:2309.05009v1`, Proposition 2.8 & Corollary 2.7)

Formalizes standard-Lean-axioms-only counterexamples for the compiled Section 2.2 quotient
discrepancies of Zhou Mai (`arXiv:2309.05009v1`):

3. **Proposition 2.8** (`main.tex`:1438): `I_i ∩ J' = ∅` holds for every `i`, duplicating
   blocks whenever `i* ∈ J_j` and violating pairwise disjointness
   (`erratum_prop_2_8_not_pairwiseDisjoint`).
4. **Corollary 2.7** (`main.tex`:1566–1573): `K = I ∪ (J ∩ [m])` merges blocks across edges,
   refuted on `K_5` (`3 ≠ 2` vertices, `erratum_cor_2_7_k5`) and `K_4` (`2 ≠ 1` raw / `2 ≠ 0`
   active vertices, `erratum_cor_2_7_k4`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### 3. Proposition 2.8 (`main.tex`:1438): vacuous `I_i ∩ J' = ∅` duplicates blocks -/

/-- Literal block family `{K_k}` constructed by Proposition 2.8 (`main.tex`:1436–1445) using
the printed guard `I_i ∩ J' = ∅` (`Disjoint B J'`) on blocks of `P`. -/
def prop28LitBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))) : Finset (Finset V) :=
  let J' : Finset V := R.support.biUnion fun
    | Sum.inl _ => ∅
    | Sum.inr x => {x.1}
  (P.parts.filter fun B ↦ Disjoint B J') ∪
    ((R.parts.filter fun J ↦ ∀ B : P.parts, Sum.inl B ∉ J).image
      fun J ↦ J.biUnion (blockFiber P)) ∪
    ((R.parts.filter fun J ↦ ∃ B : P.parts, Sum.inl B ∈ J).image
      fun J ↦ J.biUnion (blockFiber P))

private lemma prop28LitBlocks_disjoint_always {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))) :
    let J' : Finset V := R.support.biUnion fun
      | Sum.inl _ => ∅
      | Sum.inr x => {x.1}
    ∀ B ∈ P.parts, Disjoint B J' := by
  intro J' B hBP
  rw [Finset.disjoint_left]
  intro v hvB hvJ'
  rw [Finset.mem_biUnion] at hvJ'
  obtain ⟨z, _, hzv⟩ := hvJ'
  cases z with
  | inl _ => simp at hzv
  | inr x =>
    have hEq : v = x.1 := Finset.mem_singleton.mp hzv
    subst hEq
    exact x.2 (P.mem_support_iff.mpr ⟨B, hBP, hvB⟩)

/-- Erratum 3 (Proposition 2.8, `main.tex`:1438): because `I_i ⊆ I` and `J' ⊆ [m] \ I`, the
condition `I_i ∩ J' = ∅` holds for every block `I_i ∈ P.parts`, so on connected `P₃` with
`P = {{0, 1}}` and `R = {{{0, 1}*, 2}}`, both `{0, 1}` and `{0, 1, 2}` enter the literal
block collection, violating pairwise disjointness. -/
theorem erratum_prop_2_8_not_pairwiseDisjoint :
    let P : PartialPartition (Finset.univ : Finset (Fin 3)) :=
      SymMat.singletonPartialPartition ({0, 1} : Finset (Fin 3)) (by simp)
    let B₀ : P.parts := ⟨{0, 1}, by simp [P]⟩
    let J₀ : Finset (BlockQuotVert P) :=
      {Sum.inl B₀, Sum.inr ⟨2, by simp [P, PartialPartition.mem_support_iff]⟩}
    let R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)) :=
      SymMat.singletonPartialPartition J₀ (by simp [J₀])
    adjP3.IsConn ∧ adjP3.IsAdm P ∧ (adjP3.contractBlocks P).IsAdm R ∧
      (∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B}) ∧
      ({0, 1} : Finset (Fin 3)) ∈ prop28LitBlocks P R ∧
      ({0, 1, 2} : Finset (Fin 3)) ∈ prop28LitBlocks P R ∧
      ¬ ((prop28LitBlocks P R : Set (Finset (Fin 3))).PairwiseDisjoint id) := by
  intro P B₀ J₀ R
  have hP01 : (adjP3.submat ({0, 1} : Finset (Fin 3))).IsConn := by
    rw [SymMat.isConn_iff]
    have hnt : Nontrivial ({0, 1} : Finset (Fin 3)) :=
      ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, by intro h; simp at h⟩⟩
    have hadj : (adjP3.submat {0, 1}).supportGraph.Adj ⟨0, by simp⟩ ⟨1, by simp⟩ :=
      (SymMat.supportGraph_adj _ _ _).mpr (by simp only [SymMat.submat_mat, adjP3_mat]; decide)
    refine ⟨hnt, ⟨fun u v ↦ ?_⟩⟩
    rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .rfl
    · exact hadj.reachable
    · exact hadj.reachable.symm
    · exact .rfl
  have hPAdm : adjP3.IsAdm P := by
    rw [SymMat.isAdm_iff]; intro B hB
    rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB
    subst hB; exact hP01
  have hRConn : ((adjP3.contractBlocks P).submat J₀).IsConn := by
    rw [SymMat.isConn_iff]
    let z₁ : BlockQuotVert P := Sum.inl B₀
    let z₂ : BlockQuotVert P :=
      Sum.inr ⟨2, by simp [P, PartialPartition.mem_support_iff]⟩
    have hz12 : z₁ ≠ z₂ := Sum.inl_ne_inr
    have hnt : Nontrivial J₀ := ⟨⟨⟨z₁, by simp [J₀, z₁]⟩, ⟨z₂, by simp [J₀, z₂]⟩,
      fun h ↦ hz12 (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < (adjP3.contractBlocks P).mat z₁ z₂ := by
      rw [SymMat.contractBlocks_mat_ne adjP3 P hz12]
      dsimp only [z₁, z₂, B₀]
      rw [blockFiber_inl, blockFiber_inr, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [adjP3_mat]; decide
    have hadj : ((adjP3.contractBlocks P).submat J₀).supportGraph.Adj
        ⟨z₁, by simp [J₀, z₁]⟩ ⟨z₂, by simp [J₀, z₂]⟩ :=
      (SymMat.supportGraph_adj _ _ _).mpr hpos
    refine ⟨hnt, ⟨fun a b ↦ ?_⟩⟩
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    simp only [J₀, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .rfl
    · exact hadj.reachable
    · exact hadj.reachable.symm
    · exact .rfl
  have hRAdm : (adjP3.contractBlocks P).IsAdm R := by
    rw [SymMat.isAdm_iff]; intro J hJ
    rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hJ
    subst hJ; exact hRConn
  have hnoSing : ∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B} := by
    intro J hJ B hEq
    rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hJ
    have hmem : Sum.inr ⟨2, by simp [P, PartialPartition.mem_support_iff]⟩ ∈
        ({Sum.inl B} : Finset (BlockQuotVert P)) := by
      rw [← hEq, hJ]; simp [J₀]
    rw [Finset.mem_singleton] at hmem
    exact Sum.inl_ne_inr hmem.symm
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ prop28LitBlocks P R := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_filter.mpr
      ⟨by simp [P], prop28LitBlocks_disjoint_always P R {0, 1} (by simp [P])⟩
  have h012_eq : J₀.biUnion (blockFiber P) = ({0, 1, 2} : Finset (Fin 3)) := by
    ext x
    simp only [J₀, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, blockFiber_inl, blockFiber_inr, B₀]
    tauto
  have h012_mem : ({0, 1, 2} : Finset (Fin 3)) ∈ prop28LitBlocks P R := by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨J₀, ?_, h012_eq⟩)
    exact Finset.mem_filter.mpr ⟨by simp [R], ⟨B₀, by simp [J₀]⟩⟩
  refine ⟨adjP3_isConn, hPAdm, hRAdm, hnoSing, h01_mem, h012_mem, fun hdisj ↦ ?_⟩
  have hne : ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} := by
    intro h
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by rw [h]; simp
    simp at h2
  have hd := hdisj h01_mem h012_mem hne
  change Disjoint ({0, 1} : Finset (Fin 3)) {0, 1, 2} at hd
  exact Finset.disjoint_left.mp hd (Finset.mem_insert_self (0 : Fin 3) {1})
    (Finset.mem_insert_self 0 {1, 2})

/-! ### 4. Corollary 2.7 (`main.tex`:1566–1573): `K = I ∪ (J ∩ [m])` merges blocks -/

private lemma submat_isConn_of_complete {V : Type*} [DecidableEq V] {M : SymMat V}
    (hM : ∀ i j : V, M.mat i j = if i ≠ j then 1 else 0)
    {S : Finset V} (hS : 2 ≤ S.card) : (M.submat S).IsConn := by
  rw [SymMat.isConn_iff]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  have hnt : Nontrivial S := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  refine ⟨hnt, ⟨fun x y ↦ ?_⟩⟩
  by_cases hxy : x = y
  · subst hxy; exact .rfl
  · exact ((SymMat.supportGraph_adj (M.submat S) x y).mpr (by simp [hM, hxy])).reachable

private def submatPairIsoAdjK2 {V : Type*} [DecidableEq V] (M : SymMat V) {a b : V}
    (hab : a ≠ b) (h1 : M.mat a b = 1) : MatrixIso (M.submat ({a, b} : Finset V)) adjK2 where
  toEquiv :=
    { toFun := fun x ↦ if x.1 = a then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hab.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm] }
  map_mat x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · simp [hab.symm, h1]
    · simp only [SymMat.submat_mat]; rw [M.mat_symm]; simp [hab.symm, h1]
    · simp [hab.symm]

private def submatIsoAdjK4 {V : Type*} [LinearOrder V] {M : SymMat V}
    (hM : ∀ i j : V, M.mat i j = if i ≠ j then 1 else 0)
    {K : Finset V} (hK : K.card = 4) : MatrixIso (M.submat K) adjK4 where
  toEquiv := (K.orderIsoOfFin hK).symm.toEquiv
  map_mat x y := by
    by_cases h : x = y
    · subst h; simp
    · have hx : x.1 ≠ y.1 := fun he ↦ h (Subtype.ext he)
      have he : (K.orderIsoOfFin hK).symm x ≠ (K.orderIsoOfFin hK).symm y :=
        (K.orderIsoOfFin hK).symm.injective.ne h
      simp [hM, hx, he]

private lemma card_blockQuotVert_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (hI : I.Nonempty) :
    Fintype.card (BlockQuotVert (SymMat.singletonPartialPartition I hI)) =
      1 + (Fintype.card V - I.card) := by
  let P := SymMat.singletonPartialPartition I hI
  have hs : P.support = I := by ext x; simp [P, PartialPartition.mem_support_iff]
  rw [Fintype.card_sum, Fintype.card_coe, SymMat.singletonPartialPartition_parts,
    Finset.card_singleton, Fintype.card_subtype_compl, Fintype.card_coe, hs]

private lemma order_forgetExt_contractAdmClass {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    (ExtAdjClass.forgetExtMonoidHom (E.contractAdmClass P)).order =
      Fintype.card (E.mat.activeVerts P) := by
  rw [ExtSymMat.contractAdmClass_def, ExtAdjClass.forgetExtMonoidHom_ofExtSymMat,
    AdjClass.order_ofSymMat]

private lemma card_activeVerts_contractAdm_pullback {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hRAdm : (M.contractBlocks P).IsAdm R) :
    let R₀ := (admActiveEquiv M P).symm ⟨R, hRAdm⟩
    Fintype.card ((M.contractAdm P).activeVerts R₀.1) =
      Fintype.card ((M.contractBlocks P).activeVerts R) := by
  intro R₀
  let E := M.toZeroExt
  let R₁ : (E.contractAdm P).mat.admFinset :=
    ⟨R₀.1, by simpa [ExtSymMat.contractAdm_mat] using R₀.2⟩
  have heq := congrArg (AdjClass.order ∘ ExtAdjClass.forgetExtMonoidHom)
    (extContractAdm_contractAdmClass_eq E P R₁)
  dsimp only [Function.comp_apply] at heq
  rw [order_forgetExt_contractAdmClass, order_forgetExt_contractAdmClass] at heq
  have hR_eq : (admActiveEquiv M P R₀).1 = R :=
    congrArg Subtype.val ((admActiveEquiv M P).apply_symm_apply ⟨R, hRAdm⟩)
  have hL : Fintype.card ((E.contractAdm P).mat.activeVerts R₁.1) =
      Fintype.card ((M.contractAdm P).activeVerts R₀.1) := by
    have hact : ∀ {A B : SymMat (M.activeVerts P)} (h : A = B)
        (S : PartialPartition (Finset.univ : Finset (M.activeVerts P))),
        Fintype.card (A.activeVerts S) = Fintype.card (B.activeVerts S) := by
      rintro A B rfl S; rfl
    exact hact (ExtSymMat.contractAdm_mat E P) R₀.1
  have hR' : Fintype.card ((E.contractBlocks P).mat.activeVerts (admActiveEquiv E.mat P R₀).1) =
      Fintype.card ((M.contractBlocks P).activeVerts R) := by
    have hact : ∀ {A B : SymMat (BlockQuotVert P)} (h : A = B)
        {S T : PartialPartition (Finset.univ : Finset (BlockQuotVert P))} (hST : S = T),
        Fintype.card (A.activeVerts S) = Fintype.card (B.activeVerts T) := by
      rintro A B rfl S T rfl; rfl
    exact hact (ExtSymMat.contractBlocks_mat E P) hR_eq
  exact hL.symm.trans (heq.trans hR')

private lemma cor27_complete_setup {n : ℕ} (hn : 4 ≤ n) (M : AdjMatrix n)
    (hM : ∀ i j : Fin n, M.mat i j = if i ≠ j then 1 else 0) (hMconn : M.IsConn) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let I : Finset (Fin n) := {i0, i1}
    let P : PartialPartition (Finset.univ : Finset (Fin n)) :=
      SymMat.singletonPartialPartition I (by simp [I])
    let J' : Finset (Fin n) := {i2, i3}
    let h2 : i2 ∉ P.support := by
      simp [P, I, i0, i1, i2, PartialPartition.mem_support_iff, Fin.ext_iff]
    let h3 : i3 ∉ P.support := by
      simp [P, I, i0, i1, i3, PartialPartition.mem_support_iff, Fin.ext_iff]
    let J : Finset (BlockQuotVert P) := {Sum.inr ⟨i2, h2⟩, Sum.inr ⟨i3, h3⟩}
    let R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)) :=
      SymMat.singletonPartialPartition J (by simp [J])
    let K : Finset (Fin n) := I ∪ J'
    let Q_comp : PartialPartition (Finset.univ : Finset (Fin n)) :=
      SymMat.singletonPartialPartition K (by simp [K, I])
    M.IsAdm P ∧ (M.contractBlocks P).IsAdm R ∧ (M.submat K).IsConn ∧
      IsEmpty (MatrixIso (M.submat K) ((M.submat I).sum (M.submat J'))) ∧
      IsEmpty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractBlocks Q_comp)) ∧
      (∃ R₀ : PartialPartition (Finset.univ : Finset (M.activeVerts P)),
        (M.contractAdm P).IsAdm R₀ ∧ admToBlocksPart M P R₀ = R ∧
        Fintype.card ((M.contractAdm P).activeVerts R₀) = n - 2) ∧
      IsEmpty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractSingle K)) ∧
      Fintype.card (BlockQuotVert Q_comp) = n - 3 := by
  intro i0 i1 i2 i3 I P J' h2 h3 J R K Q_comp
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  have hI2 : I.card = 2 := Finset.card_pair h01
  have hJ2' : J'.card = 2 := Finset.card_pair h23
  have hDisj : Disjoint I J' := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [I, J', Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy <;>
      simp [i0, i1, i2, i3, Fin.ext_iff] at hy
  have hK4 : K.card = 4 := by rw [Finset.card_union_of_disjoint hDisj, hI2, hJ2']
  have hIconn : (M.submat I).IsConn := submat_isConn_of_complete hM (by omega)
  have hPAdm : M.IsAdm P := (SymMat.isAdm_iff M P).mpr fun B hB ↦ by
    rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hIconn
  have hRconn : ((M.contractBlocks P).submat J).IsConn := by
    rw [SymMat.isConn_iff]
    have hne : (Sum.inr ⟨i2, h2⟩ : BlockQuotVert P) ≠ Sum.inr ⟨i3, h3⟩ := fun h ↦
      h23 (congrArg Subtype.val (Sum.inr.inj h))
    have hnt : Nontrivial J := ⟨⟨⟨Sum.inr ⟨i2, h2⟩, by simp [J]⟩,
      ⟨Sum.inr ⟨i3, h3⟩, by simp [J]⟩, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    have hadj : ((M.contractBlocks P).submat J).supportGraph.Adj
        ⟨Sum.inr ⟨i2, h2⟩, by simp [J]⟩ ⟨Sum.inr ⟨i3, h3⟩, by simp [J]⟩ := by
      rw [SymMat.supportGraph_adj]
      change 0 < (M.contractBlocks P).mat (Sum.inr ⟨i2, h2⟩) (Sum.inr ⟨i3, h3⟩)
      rw [SymMat.contractBlocks_mat_inr_inr, hM]; simp [h23]
    refine ⟨hnt, ⟨fun a b ↦ ?_⟩⟩
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [.rfl, hadj.reachable, hadj.reachable.symm, .rfl]
  have hRAdm : (M.contractBlocks P).IsAdm R := (SymMat.isAdm_iff _ R).mpr fun B hB ↦ by
    rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hRconn
  have hKconn : (M.submat K).IsConn := submat_isConn_of_complete hM (by omega)
  have hcardP : Fintype.card (BlockQuotVert P) = n - 1 := by
    rw [card_blockQuotVert_singleton I (by simp [I]), Fintype.card_fin, hI2]; omega
  have hJ2 : J.card = 2 := Finset.card_pair fun h ↦ h23 (congrArg Subtype.val (Sum.inr.inj h))
  have hcardR : Fintype.card (BlockQuotVert R) = n - 2 := by
    rw [card_blockQuotVert_singleton J (by simp [J]), hcardP, hJ2]; omega
  have hcardQ : Fintype.card (BlockQuotVert Q_comp) = n - 3 := by
    rw [card_blockQuotVert_singleton K (by simp [K, I]), Fintype.card_fin, hK4]; omega
  let R₀ := (admActiveEquiv M P).symm ⟨R, hRAdm⟩
  have hPBConn : (M.contractBlocks P).IsConn :=
    (prop_2_5_contractBlocks_isConn_iff M P ((SymMat.isAdm_iff _ _).mp hPAdm)
      (Fintype.one_lt_card_iff_nontrivial.mp (by omega))).mpr hMconn
  have hRne : R.parts ≠ {Finset.univ} := fun h ↦ by
    rw [SymMat.singletonPartialPartition_parts] at h
    have hJc : J.card = n - 1 := by rw [Finset.singleton_injective h]; simp [hcardP]
    omega
  have hactR : (M.contractBlocks P).activeVerts R = Finset.univ :=
    SymMat.activeVerts_eq_univ_of_isConn hPBConn R hRAdm hRne
  have hcardActR₀ : Fintype.card ((M.contractAdm P).activeVerts R₀.1) = n - 2 := by
    rw [card_activeVerts_contractAdm_pullback M P R hRAdm, hactR, Fintype.card_coe,
      Finset.card_univ, hcardR]
  refine ⟨hPAdm, hRAdm, hKconn, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩,
    ⟨R₀.1, SymMat.mem_admFinset_iff.mp R₀.2, ?_, hcardActR₀⟩, ⟨fun e ↦ ?_⟩, hcardQ⟩
  · have hdeg := e.degree_eq
    have hKdeg : (M.submat K).degree = 6 :=
      (submatIsoAdjK4 hM hK4).degree_eq.trans adjK4_degree
    have hIdeg : (M.submat I).degree = 1 :=
      (submatPairIsoAdjK2 M h01 (by simp [hM, h01])).degree_eq.trans adjK2_degree
    have hJdeg : (M.submat J').degree = 1 :=
      (submatPairIsoAdjK2 M h23 (by simp [hM, h23])).degree_eq.trans adjK2_degree
    rw [SymMat.degree_sum, hKdeg, hIdeg, hJdeg] at hdeg; omega
  · have hc := e.card_eq; rw [hcardR, hcardQ] at hc; omega
  · exact (admActiveEquiv_val M P R₀).symm.trans
      (congrArg Subtype.val ((admActiveEquiv M P).apply_symm_apply ⟨R, hRAdm⟩))
  · have hc := (e.trans (M.contractSingleIsoBlocks K (by simp [K, I]))).card_eq
    rw [hcardR, hcardQ] at hc; omega

/-- Erratum 4a (Corollary 2.7, `main.tex`:1566–1573, `K₅` counterexample): with connected
`M = K₅`, `I = {0, 1}`, and `J = {2, 3}`, taking `K = I ∪ (J ∩ [5]) = {0, 1, 2, 3}` yields
connected `M_K = K₄` (`6 ≠ 2` edges vs `K₂ ⊕ K₂`), and `(M / M_I) / (M / M_I)_J` has `3`
vertices whereas `M / M_K` has `2` vertices (`3 ≠ 2`). -/
theorem erratum_cor_2_7_k5 :
    let I : Finset (Fin 5) := {0, 1}
    let P : PartialPartition (Finset.univ : Finset (Fin 5)) :=
      SymMat.singletonPartialPartition I (by simp [I])
    let J' : Finset (Fin 5) := {2, 3}
    let h2 : (2 : Fin 5) ∉ P.support := by simp [P, I, PartialPartition.mem_support_iff]
    let h3 : (3 : Fin 5) ∉ P.support := by simp [P, I, PartialPartition.mem_support_iff]
    let J : Finset (BlockQuotVert P) := {Sum.inr ⟨2, h2⟩, Sum.inr ⟨3, h3⟩}
    let R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)) :=
      SymMat.singletonPartialPartition J (by simp [J])
    let K : Finset (Fin 5) := I ∪ J'
    let Q_comp : PartialPartition (Finset.univ : Finset (Fin 5)) :=
      SymMat.singletonPartialPartition K (by simp [K, I])
    adjK5.IsConn ∧ adjK5.IsAdm P ∧ (adjK5.contractBlocks P).IsAdm R ∧
      (adjK5.submat K).IsConn ∧
      IsEmpty (MatrixIso (adjK5.submat K) ((adjK5.submat I).sum (adjK5.submat J'))) ∧
      IsEmpty (MatrixIso ((adjK5.contractBlocks P).contractBlocks R)
        (adjK5.contractBlocks Q_comp)) ∧
      (∃ R₀ : PartialPartition (Finset.univ : Finset (adjK5.activeVerts P)),
        (adjK5.contractAdm P).IsAdm R₀ ∧ admToBlocksPart adjK5 P R₀ = R ∧
        IsEmpty (MatrixIso ((adjK5.contractAdm P).contractAdm R₀)
          (adjK5.contractAdm Q_comp))) ∧
      IsEmpty (MatrixIso ((adjK5.contractBlocks P).contractBlocks R)
        (adjK5.contractSingle K)) := by
  have hs := cor27_complete_setup (by omega) adjK5 (fun _ _ ↦ adjK5_mat _ _) adjK5_isConn
  obtain ⟨hP, hR, hK, hSub, hBlk, ⟨R₀, hR₀, hR₀eq, hActR₀⟩, hSng, hcardQ⟩ := hs
  refine ⟨adjK5_isConn, hP, hR, hK, hSub, hBlk, ⟨R₀, hR₀, hR₀eq, ⟨fun e ↦ ?_⟩⟩, hSng⟩
  have hActR₀' : Fintype.card ((adjK5.contractAdm
      (SymMat.singletonPartialPartition ({0, 1} : Finset (Fin 5)) (by simp))).activeVerts R₀) =
      5 - 2 := hActR₀
  have hQne : (SymMat.singletonPartialPartition ({0, 1} ∪ {2, 3} : Finset (Fin 5))
      (by simp)).parts ≠ {Finset.univ} := fun h ↦ by
    rw [SymMat.singletonPartialPartition_parts] at h
    have hc : ({0, 1} ∪ {2, 3} : Finset (Fin 5)).card = 5 := by
      rw [Finset.singleton_injective h]; simp
    have h4 : ({0, 1} ∪ {2, 3} : Finset (Fin 5)).card = 4 := by decide
    omega
  have hactQ := SymMat.activeVerts_eq_univ_of_isConn adjK5_isConn _
    ((SymMat.isAdm_iff _ _).mpr fun B hB ↦ by
      rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hK)
    hQne
  have hcardQ' : Fintype.card (BlockQuotVert
      (SymMat.singletonPartialPartition ({0, 1} ∪ {2, 3} : Finset (Fin 5)) (by simp))) =
      5 - 3 := hcardQ
  have hc := e.card_eq
  rw [hActR₀', hactQ, Fintype.card_coe, Finset.card_univ, hcardQ'] at hc
  omega

/-- Erratum 4b (Corollary 2.7, `main.tex`:1566–1573, `K₄` counterexample): with connected
`M = K₄`, `I = {0, 1}`, and `J = {2, 3}`, taking `K = I ∪ (J ∩ [4]) = [4]` yields `M_K = K₄`
(`6 ≠ 2` edges vs `K₂ ⊕ K₂`), while `(M / M_I) / (M / M_I)_J` has `2` vertices whereas `M / M_K`
has `1` raw vertex (`2 ≠ 1`) and `0` active vertices (`2 ≠ 0`). -/
theorem erratum_cor_2_7_k4 :
    let I : Finset (Fin 4) := {0, 1}
    let P : PartialPartition (Finset.univ : Finset (Fin 4)) :=
      SymMat.singletonPartialPartition I (by simp [I])
    let J' : Finset (Fin 4) := {2, 3}
    let h2 : (2 : Fin 4) ∉ P.support := by simp [P, I, PartialPartition.mem_support_iff]
    let h3 : (3 : Fin 4) ∉ P.support := by simp [P, I, PartialPartition.mem_support_iff]
    let J : Finset (BlockQuotVert P) := {Sum.inr ⟨2, h2⟩, Sum.inr ⟨3, h3⟩}
    let R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)) :=
      SymMat.singletonPartialPartition J (by simp [J])
    let K : Finset (Fin 4) := I ∪ J'
    let Q_comp : PartialPartition (Finset.univ : Finset (Fin 4)) :=
      SymMat.singletonPartialPartition K (by simp [K, I])
    adjK4.IsConn ∧ adjK4.IsAdm P ∧ (adjK4.contractBlocks P).IsAdm R ∧
      (adjK4.submat K).IsConn ∧
      IsEmpty (MatrixIso (adjK4.submat K) ((adjK4.submat I).sum (adjK4.submat J'))) ∧
      IsEmpty (MatrixIso ((adjK4.contractBlocks P).contractBlocks R)
        (adjK4.contractBlocks Q_comp)) ∧
      (∃ R₀ : PartialPartition (Finset.univ : Finset (adjK4.activeVerts P)),
        (adjK4.contractAdm P).IsAdm R₀ ∧ admToBlocksPart adjK4 P R₀ = R ∧
        IsEmpty (MatrixIso ((adjK4.contractAdm P).contractAdm R₀)
          (adjK4.contractAdm Q_comp))) ∧
      IsEmpty (MatrixIso ((adjK4.contractBlocks P).contractBlocks R)
        (adjK4.contractSingle K)) := by
  have hs := cor27_complete_setup (by omega) adjK4 (fun _ _ ↦ adjK4_mat _ _) adjK4_isConn
  obtain ⟨hP, hR, hK, hSub, hBlk, ⟨R₀, hR₀, hR₀eq, hActR₀⟩, hSng, _⟩ := hs
  refine ⟨adjK4_isConn, hP, hR, hK, hSub, hBlk, ⟨R₀, hR₀, hR₀eq, ⟨fun e ↦ ?_⟩⟩, hSng⟩
  have hActR₀' : Fintype.card ((adjK4.contractAdm
      (SymMat.singletonPartialPartition ({0, 1} : Finset (Fin 4)) (by simp))).activeVerts R₀) =
      4 - 2 := hActR₀
  have hactQ := SymMat.activeVerts_eq_empty_of_parts_univ adjK4
    (SymMat.singletonPartialPartition ({0, 1} ∪ {2, 3} : Finset (Fin 4)) (by simp))
    (by rw [SymMat.singletonPartialPartition_parts,
      show ({0, 1} ∪ {2, 3} : Finset (Fin 4)) = Finset.univ by decide])
  have hc := e.card_eq
  rw [hActR₀', hactQ, Fintype.card_coe, Finset.card_empty] at hc
  omega

end Papers.arxiv_2309_05009
