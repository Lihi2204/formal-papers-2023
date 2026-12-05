module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v1),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2307_00029/README.md. -/

public import Papers.arxiv_2307_00029.TreeEvolution
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Word-Coding, Matrix Linearised Flow, and Non-Planar Binary Trees

Formalizes level word-coding, lexicographic tree order, word-code magma algebra, infinite-matrix
linearised flow, Grassmannian coordinate-patch normalization, and non-planar binary tree
equivalence, symmetry orbit cardinality, and truncated expansions from Sections 3, 4, and 5(i) of
Simon J. A. Malham, *"Coagulation, non-associative algebras and binary trees"*,
`arXiv:2307.00029v1`, under standard Lean axioms.

## Source correspondence & errata

* Section 3 Remark `rmk:nonplanartrees` (`coagtrees.tex:917-959`), Section 4 Procedure
  `proc:treeorder`, Example `ex:wordordering`, Prescription `prescription:Grassmannian`, Table
  `table:nonplanartrees`, word-code Remark, Equations `eq:approx`, `eq:approxnp`, `eq:order3`
  (`coagtrees.tex:1057-1309`, `1405-1410`), and Section 5(i) (`coagtrees.tex:1518-1542`).
* Errata (`arXiv:2307.00029v1`): (1) `coagtrees.tex:1201-1203` states `B_m` attaches tree grade
  before `B̂_m`, giving `0 ≠ 1` at `∨` (`deriv_solExpVec_vee_ne_preScaled`); post-multiplying by
  output grade (`branchMatrixOp`) satisfies `∂_t f̂ = B_m f̂` (`hasDerivAt_solExpVec`).
  (2) Equation `eq:order3` (`coagtrees.tex:1407-1410`) omits `2^{σ(12)} = 2` on `(dt)^2 ξ(12)`
  (`planarTruncatedSol_three_eq`, `planarTruncatedSol_three_ne_printedOrder3Approx`). -/

@[expose] public section

namespace Papers.arxiv_2307_00029
open scoped BinaryTree

/-! ### Level word-coding, lexicographic tree order, and algebra of word-codes -/

/-- Grafting operation on integer words shifting both subwords by `1` and inserting `[1]`. -/
def wordGraft (u v : List ℕ) : List ℕ := u.map (· + 1) ++ [1] ++ v.map (· + 1)

/-- Level word-coding of a planar binary tree via in-order vertex depths starting at `1`. -/
def levelWord : BinaryTree Unit → List ℕ
  | .nil => []
  | .node () l r => wordGraft (levelWord l) (levelWord r)

@[simp] theorem levelWord_nil : levelWord .nil = [] := rfl
@[simp] theorem levelWord_bullet : levelWord bullet = [] := by rw [bullet_def]; rfl
@[simp] theorem levelWord_node (l r : BinaryTree Unit) :
    levelWord (l △ r) = wordGraft (levelWord l) (levelWord r) := rfl
@[simp] theorem levelWord_vee : levelWord vee = [1] := by rw [vee_def, bullet_def]; rfl

/-- The length of `levelWord τ` equals the tree grade `|τ|`. -/
@[simp] theorem length_levelWord (τ : BinaryTree Unit) : (levelWord τ).length = τ.numNodes := by
  induction τ using BinaryTree.unitRecOn with
  | base => rfl | ind l r ihl ihr => simp [levelWord, wordGraft, ihl, ihr]; omega

/-- Every entry of `(levelWord τ).map (· + 1)` is at least `2`. -/
theorem two_le_of_mem_map_succ_levelWord (τ : BinaryTree Unit) {x : ℕ}
    (hx : x ∈ (levelWord τ).map (· + 1)) : 2 ≤ x := by
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases τ using BinaryTree.unitRecOn with
  | base => simp at hy
  | ind l r =>
    simp only [levelWord_node, wordGraft, List.mem_append, List.mem_map, List.mem_singleton] at hy
    rcases hy with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> omega

/-- A planar binary tree has `1` in its level word if and only if `τ ≠ .nil`. -/
theorem one_mem_levelWord_iff (τ : BinaryTree Unit) : 1 ∈ levelWord τ ↔ τ ≠ .nil := by
  cases τ using BinaryTree.unitRecOn <;> simp [wordGraft]

private theorem append_one_inj {u₁ v₁ u₂ v₂ : List ℕ} (h₁ : 1 ∉ u₁) (h₂ : 1 ∉ u₂)
    (h : u₁ ++ [1] ++ v₁ = u₂ ++ [1] ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil => cases u₂ with
    | nil => simpa using h
    | cons _ _ => injection h with h0 _; exact absurd (h0 ▸ List.mem_cons_self) h₂
  | cons _ _ ih => cases u₂ with
    | nil => injection h with h0 _; exact absurd (h0.symm ▸ List.mem_cons_self) h₁
    | cons _ _ =>
      injection h with h0 ht
      obtain ⟨rfl, rfl⟩ := ih (h₁ ∘ List.mem_cons_of_mem _) (h₂ ∘ List.mem_cons_of_mem _) ht
      exact ⟨congrArg (· :: _) h0, rfl⟩

/-- Level word-coding is injective on rooted planar binary trees. -/
theorem levelWord_injective : Function.Injective levelWord := by
  have hnot (τ) : 1 ∉ (levelWord τ).map (· + 1) := fun hx ↦
    Nat.not_le_of_gt Nat.one_lt_two (two_le_of_mem_map_succ_levelWord τ hx)
  intro τ₁ τ₂ h; induction τ₁ using BinaryTree.unitRecOn generalizing τ₂ with
  | base => cases τ₂ using BinaryTree.unitRecOn with
    | base => rfl
    | ind l r => exact absurd (h ▸ (one_mem_levelWord_iff (l △ r)).mpr (by simp)) (by simp)
  | ind l₁ r₁ ihl ihr => cases τ₂ using BinaryTree.unitRecOn with
    | base => exact absurd (h.symm ▸ (one_mem_levelWord_iff (l₁ △ r₁)).mpr (by simp)) (by simp)
    | ind l₂ r₂ =>
      obtain ⟨hl, hr⟩ := append_one_inj (hnot l₁) (hnot l₂) h
      rw [ihl (List.map_injective_iff.mpr Nat.succ_injective hl),
        ihr (List.map_injective_iff.mpr Nat.succ_injective hr)]

/-- Explicit level words for grades `1` to `3` and higher-grade illustrative trees. -/
theorem levelWord_examples :
    levelWord vee = [1] ∧ levelWord (bullet △ vee) = [1, 2] ∧ levelWord (vee △ bullet) = [2, 1] ∧
      levelWord (bullet △ (bullet △ vee)) = [1, 2, 3] ∧
      levelWord (bullet △ (vee △ bullet)) = [1, 3, 2] ∧ levelWord (vee △ vee) = [2, 1, 2] ∧
      levelWord ((bullet △ vee) △ bullet) = [2, 3, 1] ∧
      levelWord ((vee △ bullet) △ bullet) = [3, 2, 1] ∧
      levelWord (vee △ (vee △ vee)) = [2, 1, 3, 2, 3] ∧
      levelWord ((vee △ (vee △ (bullet △ vee))) △ vee) = [3, 2, 4, 3, 4, 5, 1, 2] := by
  rw [vee_def, bullet_def]; decide

/-- Low-grade evaluations of the word-grafting product `wordGraft`. -/
theorem wordGraft_examples :
    wordGraft [] [] = [1] ∧ wordGraft [] [1] = [1, 2] ∧ wordGraft [1] [] = [2, 1] ∧
      wordGraft [] [1, 2] = [1, 2, 3] ∧ wordGraft [] [2, 1] = [1, 3, 2] ∧
      wordGraft [1] [1] = [2, 1, 2] := by decide

/-- Subtype of valid level word-codes of rooted planar binary trees. -/
def WordCode : Type := { w : List ℕ // ∃ τ : BinaryTree Unit, levelWord τ = w }
instance : Mul WordCode where
  mul w₁ w₂ := ⟨wordGraft w₁.1 w₂.1, by
    rcases w₁ with ⟨_, τ₁, rfl⟩; rcases w₂ with ⟨_, τ₂, rfl⟩; exact ⟨τ₁ △ τ₂, rfl⟩⟩
/-- Canonical bijection between `BinaryTree Unit` and `WordCode`. -/
noncomputable def treeWordCodeEquiv : BinaryTree Unit ≃ WordCode :=
  ⟨fun τ ↦ ⟨levelWord τ, τ, rfl⟩, fun w ↦ w.2.choose,
    fun τ ↦ levelWord_injective ((⟨levelWord τ, τ, rfl⟩ : WordCode).2.choose_spec),
    fun w ↦ Subtype.ext w.2.choose_spec⟩
/-- Magma isomorphism between `WordCode` under `wordGraft` and `FreeMagma Unit`. -/
noncomputable def wordCodeFreeMagmaMulEquiv : WordCode ≃* FreeMagma Unit where
  __ := treeWordCodeEquiv.symm.trans treeFreeMagmaEquiv
  map_mul' w₁ w₂ := by
    obtain ⟨τ₁, rfl⟩ : ∃ τ, treeWordCodeEquiv τ = w₁ := ⟨treeWordCodeEquiv.symm w₁, by simp⟩
    obtain ⟨τ₂, rfl⟩ : ∃ τ, treeWordCodeEquiv τ = w₂ := ⟨treeWordCodeEquiv.symm w₂, by simp⟩
    have hmul : treeWordCodeEquiv τ₁ * treeWordCodeEquiv τ₂ = treeWordCodeEquiv (τ₁ △ τ₂) := rfl
    simp [Equiv.trans_apply, hmul]

/-- Non-unital `ℝ`-algebra homomorphism from `MonoidAlgebra ℝ WordCode` to the free algebra. -/
noncomputable def wordCodeToFreeAlgebra :
    MonoidAlgebra ℝ WordCode →ₙₐ[ℝ] FreeNonUnitalNonAssocAlgebra ℝ Unit :=
  MonoidAlgebra.mapDomainNonUnitalAlgHom ℝ ℝ wordCodeFreeMagmaMulEquiv.toMulHom
/-- Inverse non-unital `ℝ`-algebra map from the free algebra to `MonoidAlgebra ℝ WordCode`. -/
noncomputable def freeAlgebraToWordCode :
    FreeNonUnitalNonAssocAlgebra ℝ Unit →ₙₐ[ℝ] MonoidAlgebra ℝ WordCode :=
  MonoidAlgebra.mapDomainNonUnitalAlgHom ℝ ℝ wordCodeFreeMagmaMulEquiv.symm.toMulHom
/-- `wordCodeToFreeAlgebra` and `freeAlgebraToWordCode` are mutually inverse algebra maps. -/
theorem wordCodeToFreeAlgebra_inverse :
    freeAlgebraToWordCode.comp wordCodeToFreeAlgebra = NonUnitalAlgHom.id ℝ _ ∧
      wordCodeToFreeAlgebra.comp freeAlgebraToWordCode = NonUnitalAlgHom.id ℝ _ := by
  constructor <;> apply MonoidAlgebra.nonUnitalAlgHom_ext ℝ <;> intro x <;>
    simp [wordCodeToFreeAlgebra, freeAlgebraToWordCode]
/-- Ring isomorphism between `MonoidAlgebra ℝ WordCode` and the free non-associative algebra. -/
noncomputable def wordCodeAlgebraRingEquiv :
    MonoidAlgebra ℝ WordCode ≃+* FreeNonUnitalNonAssocAlgebra ℝ Unit :=
  ⟨⟨wordCodeToFreeAlgebra, freeAlgebraToWordCode,
    fun x ↦ DFunLike.congr_fun wordCodeToFreeAlgebra_inverse.1 x,
    fun x ↦ DFunLike.congr_fun wordCodeToFreeAlgebra_inverse.2 x⟩,
    map_mul wordCodeToFreeAlgebra, map_add wordCodeToFreeAlgebra⟩

/-- Lexicographic order key `(τ.numNodes, levelWord τ)` in `ℕ ×ₗ List ℕ`. -/
def treeOrderKey (τ : BinaryTree Unit) : ℕ ×ₗ List ℕ := toLex (τ.numNodes, levelWord τ)
/-- `treeOrderKey` is injective on rooted planar binary trees. -/
theorem treeOrderKey_injective : Function.Injective treeOrderKey :=
  fun _ _ h ↦ levelWord_injective (congrArg (Prod.snd ∘ ofLex) h)
/-- Strict tree order comparing grade first and level words lexicographically within a grade. -/
def TreeLt (τ₁ τ₂ : BinaryTree Unit) : Prop :=
  τ₁.numNodes < τ₂.numNodes ∨
    (τ₁.numNodes = τ₂.numNodes ∧ List.Lex (· < ·) (levelWord τ₁) (levelWord τ₂))
private theorem treeLt_iff_key (τ₁ τ₂ : BinaryTree Unit) :
    TreeLt τ₁ τ₂ ↔ treeOrderKey τ₁ < treeOrderKey τ₂ := by
  simp [TreeLt, treeOrderKey, Prod.Lex.toLex_lt_toLex]
instance : DecidableRel TreeLt :=
  fun τ₁ τ₂ ↦ inferInstanceAs (Decidable (τ₁.numNodes < τ₂.numNodes ∨ _))

/-- Wrapper equipping `BinaryTree Unit` with its linear order by grade and level word. -/
@[ext] structure OrderedTree where
  /-- The underlying rooted planar binary tree. -/
  tree : BinaryTree Unit
  deriving DecidableEq
instance : LinearOrder OrderedTree := LinearOrder.lift' (treeOrderKey ∘ OrderedTree.tree)
  (treeOrderKey_injective.comp fun _ _ h ↦ OrderedTree.ext h)
/-- Strict tree order `TreeLt` is irreflexive, transitive, and trichotomous. -/
theorem treeLt_strictTotalOrder :
    (∀ τ, ¬ TreeLt τ τ) ∧ (∀ {τ₁ τ₂ τ₃}, TreeLt τ₁ τ₂ → TreeLt τ₂ τ₃ → TreeLt τ₁ τ₃) ∧
      (∀ τ₁ τ₂, TreeLt τ₁ τ₂ ∨ τ₁ = τ₂ ∨ TreeLt τ₂ τ₁) := by
  refine ⟨fun τ h ↦ lt_irrefl _ ((treeLt_iff_key τ τ).mp h),
    fun h₁₂ h₂₃ ↦ (treeLt_iff_key _ _).mpr
      (lt_trans ((treeLt_iff_key _ _).mp h₁₂) ((treeLt_iff_key _ _).mp h₂₃)), fun τ₁ τ₂ ↦ ?_⟩
  rcases lt_trichotomy (treeOrderKey τ₁) (treeOrderKey τ₂) with h | h | h
  · exact .inl ((treeLt_iff_key τ₁ τ₂).mpr h)
  · exact .inr (.inl (treeOrderKey_injective h))
  · exact .inr (.inr ((treeLt_iff_key τ₂ τ₁).mpr h))

/-- Every nonempty finite set of planar binary trees possesses a unique `TreeLt`-minimum. -/
theorem existsUnique_treeLt_min {s : Finset (BinaryTree Unit)} (hs : s.Nonempty) :
    ∃! m, m ∈ s ∧ ∀ τ ∈ s, ¬ TreeLt τ m := by
  let emb : BinaryTree Unit ↪ OrderedTree := ⟨OrderedTree.mk, fun _ _ h ↦ congrArg (·.tree) h⟩
  let m := ((s.map emb).min' hs.map).tree
  rcases Finset.mem_map.mp (Finset.min'_mem (s.map emb) hs.map) with ⟨a, ha, ha_eq⟩
  have hm_eq : m = a := congrArg OrderedTree.tree ha_eq.symm
  have hm_mem : m ∈ s := by rw [hm_eq]; exact ha
  have hm_min : ∀ τ ∈ s, ¬ TreeLt τ m := fun τ hτ hlt ↦
    not_lt_of_ge (Finset.min'_le (s.map emb) ⟨τ⟩ (Finset.mem_map_of_mem emb hτ))
      ((treeLt_iff_key τ m).mp hlt)
  refine ⟨m, ⟨hm_mem, hm_min⟩, fun m' ⟨hm'_mem, hm'_min⟩ ↦ ?_⟩
  rcases treeLt_strictTotalOrder.2.2 m' m with h | rfl | h
  · exact absurd h (hm_min m' hm'_mem)
  · rfl
  · exact absurd h (hm'_min m hm_mem)

/-! ### Infinite matrix operators, linearised flow, and Grassmannian patch -/

/-- Exponential-series coordinate vector space representing `∑_τ (h_τ / |τ|!) τ`. -/
abbrev ExpCoeffVec : Type := BinaryTree Unit → ℝ
/-- Linear isomorphism between `ExpCoeffVec` and `TreeSeries ℝ` scaling `τ` by `1 / |τ|!`. -/
noncomputable def fromExpCoord : ExpCoeffVec ≃ₗ[ℝ] TreeSeries ℝ where
  toFun h := ⟨fun τ ↦ h τ / (τ.numNodes.factorial : ℝ)⟩
  invFun f τ := (τ.numNodes.factorial : ℝ) * f.coeff τ
  left_inv _ := by ext τ; (have : (τ.numNodes.factorial : ℝ) ≠ 0 := by positivity); field_simp
  right_inv _ := by ext τ; (have : (τ.numNodes.factorial : ℝ) ≠ 0 := by positivity); field_simp
  map_add' _ _ := by ext τ; simp [add_div]
  map_smul' _ _ := by ext τ; simp [mul_div_assoc]
@[simp] theorem coeff_fromExpCoord (h : ExpCoeffVec) (τ : BinaryTree Unit) :
    (fromExpCoord h).coeff τ = h τ / (τ.numNodes.factorial : ℝ) := rfl
@[simp] theorem fromExpCoord_symm_apply (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    fromExpCoord.symm f τ = (τ.numNodes.factorial : ℝ) * f.coeff τ := rfl
/-- `fromExpCoord` sends weighted coordinates `τ ↦ ω(τ) f̂_τ` to `expTreeSeries fHat`. -/
theorem fromExpCoord_weightChar_mul (fHat : BinaryTree Unit → ℝ) :
    fromExpCoord (fun τ ↦ (weightChar τ : ℝ) * fHat τ) = expTreeSeries fHat := by
  ext τ; simp [coeff_expTreeSeries]; ring

/-- Infinite matrix kernel `B̂_m(τ, σ)` of the graded branching operator on `ExpCoeffVec`. -/
noncomputable def gradedBranchMatrix (τ σ : BinaryTree Unit) : ℝ :=
  if τ.numNodes = σ.numNodes + 1 then (attachToTree ℝ vee σ).coeff τ else 0
private theorem gradedBranchMatrix_eq_coeff (τ σ : BinaryTree Unit) :
    gradedBranchMatrix τ σ = (attachToTree ℝ vee σ).coeff τ := by
  unfold gradedBranchMatrix; split_ifs with h
  · rfl
  · exact (coeff_attachToTree_eq_zero_of_numNodes_ne ℝ (by rw [numNodes_vee]; exact h)).symm
/-- `gradedBranchMatrix` is strictly lower-triangular with respect to `TreeLt`. -/
theorem treeLt_of_gradedBranchMatrix_ne_zero {τ σ : BinaryTree Unit}
    (h : gradedBranchMatrix τ σ ≠ 0) : TreeLt σ τ := by
  by_cases hg : τ.numNodes = σ.numNodes + 1
  · exact Or.inl (by omega)
  · rw [gradedBranchMatrix, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hg] at h; exact absurd rfl h

/-- Linear operator `B̂_m : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec` acting via `gradedBranchMatrix`. -/
noncomputable def gradedBranchMatrixOp : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec where
  toFun h τ := if τ = .nil then 0
    else ∑ σ ∈ BinaryTree.treesOfNumNodesEq (τ.numNodes - 1), gradedBranchMatrix τ σ * h σ
  map_add' _ _ := by ext τ; dsimp; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext τ; dsimp; split_ifs
    · simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem gradedBranchMatrixOp_apply (h : ExpCoeffVec) (τ : BinaryTree Unit) :
    gradedBranchMatrixOp h τ = if τ = .nil then 0 else
      ∑ σ ∈ BinaryTree.treesOfNumNodesEq (τ.numNodes - 1), gradedBranchMatrix τ σ * h σ := rfl
/-- `fromExpCoord` intertwines `gradedBranchMatrixOp` with `gradedBranchOp`. -/
theorem fromExpCoord_gradedBranchMatrixOp (h : ExpCoeffVec) :
    fromExpCoord (gradedBranchMatrixOp h) = gradedBranchOp (fromExpCoord h) := by
  ext τ; cases τ using BinaryTree.unitRecOn with
  | base => simp [gradedBranchMatrixOp_apply]
  | ind l r =>
    have hpos : 0 < (l △ r).numNodes := by simp
    rw [coeff_fromExpCoord, gradedBranchMatrixOp_apply, ite_eq_right_iff.mpr (by simp),
      coeff_gradedBranchOp_of_pos _ hpos, branchOp_def, coeff_treeAttachOp,
      ite_eq_left_iff.mpr fun hle ↦ absurd (by simp at hle) id, numNodes_vee,
      Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσn := BinaryTree.mem_treesOfNumNodesEq.mp hσ
    have hsucc : (l △ r).numNodes = σ.numNodes + 1 := by omega
    rw [gradedBranchMatrix_eq_coeff, coeff_fromExpCoord, hsucc, Nat.factorial_succ]
    (have : ((σ.numNodes + 1 : ℕ) : ℝ) ≠ 0 := by positivity)
    (have : (σ.numNodes.factorial : ℝ) ≠ 0 := by positivity); push_cast; field_simp
private theorem fromExpCoord_iterate_gradedBranchMatrixOp (n : ℕ) (h : ExpCoeffVec) :
    fromExpCoord ((gradedBranchMatrixOp^[n]) h) = (gradedBranchOp^[n]) (fromExpCoord h) := by
  induction n with
  | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      fromExpCoord_gradedBranchMatrixOp, ih]

/-- Initial exponential coordinate unit vector `(1; 0; 0, ...)` supported on `bullet`. -/
def pHat : ExpCoeffVec := fun τ ↦ if τ = bullet then 1 else 0
@[simp] theorem fromExpCoord_pHat : fromExpCoord pHat = basisTree ℝ bullet := by
  ext τ; rw [coeff_fromExpCoord, pHat, coeff_basisTree]; split_ifs with hτ <;> simp [hτ]
/-- The `n`-th iterate of `gradedBranchMatrixOp` on `pHat` evaluates to `ω(τ)` at grade `n`. -/
theorem iterate_gradedBranchMatrixOp_pHat (n : ℕ) (τ : BinaryTree Unit) :
    ((gradedBranchMatrixOp^[n]) pHat) τ = if τ.numNodes = n then (weightChar τ : ℝ) else 0 := by
  have h := congrArg (fun f ↦ fromExpCoord.symm f τ)
    (fromExpCoord_iterate_gradedBranchMatrixOp n pHat)
  rw [LinearEquiv.symm_apply_apply, fromExpCoord_pHat, gradedBranchOp_iterate_bullet,
    branchOp_iterate_bullet, fromExpCoord_symm_apply, TreeSeries.coeff_smul,
    coeff_weightedGradeSum, smul_eq_mul] at h; rw [h]; split_ifs with hn
  · subst hn; (have : (τ.numNodes.factorial : ℝ) ≠ 0 := by positivity); field_simp
  · simp
/-- Successive iterates of `gradedBranchMatrixOp` on `pHat` at grades `1`, `2`, and `3`. -/
theorem iterate_gradedBranchMatrixOp_pHat_examples :
    ((gradedBranchMatrixOp^[1]) pHat) vee = 1 ∧
      ((gradedBranchMatrixOp^[2]) pHat) (bullet △ vee) = 1 ∧
      ((gradedBranchMatrixOp^[2]) pHat) (vee △ bullet) = 1 ∧
      ((gradedBranchMatrixOp^[3]) pHat) (bullet △ (bullet △ vee)) = 1 ∧
      ((gradedBranchMatrixOp^[3]) pHat) (bullet △ (vee △ bullet)) = 1 ∧
      ((gradedBranchMatrixOp^[3]) pHat) (vee △ vee) = 2 ∧
      ((gradedBranchMatrixOp^[3]) pHat) ((bullet △ vee) △ bullet) = 1 ∧
      ((gradedBranchMatrixOp^[3]) pHat) ((vee △ bullet) △ bullet) = 1 := by
  simp only [iterate_gradedBranchMatrixOp_pHat]; rw [vee_def, bullet_def]; simp

/-- Linear equivalence `id - t • gradedBranchMatrixOp` on `ExpCoeffVec`. -/
noncomputable def oneSubGradedBranchMatrixEquiv (t : ℝ) : ExpCoeffVec ≃ₗ[ℝ] ExpCoeffVec :=
  fromExpCoord.trans ((oneSubGradedBranchEquiv t).trans fromExpCoord.symm)
@[simp] theorem oneSubGradedBranchMatrixEquiv_apply (t : ℝ) (h : ExpCoeffVec) :
    oneSubGradedBranchMatrixEquiv t h = h - t • gradedBranchMatrixOp h := by
  change fromExpCoord.symm (oneSubGradedBranchEquiv t (fromExpCoord h)) = _
  rw [oneSubGradedBranchEquiv_apply, oneSubGradedBranch_apply,
    ← fromExpCoord_gradedBranchMatrixOp, map_sub, map_smul, fromExpCoord.symm_apply_apply,
    fromExpCoord.symm_apply_apply]

/-- Operator linearised flow system on `ExpCoeffVec`: `P(0) = Q(0) = id`, `∂_t P = 0`,
`∂_t Q = -B̂_m ∘ P`, and `P = G ∘ Q`. -/
structure SatisfiesMatrixLinearisedFlow
    (P Q G : ℝ → (ExpCoeffVec →ₗ[ℝ] ExpCoeffVec)) : Prop where
  /-- Initial condition `P(0) = id`. -/
  init_P : P 0 = LinearMap.id
  /-- Initial condition `Q(0) = id`. -/
  init_Q : Q 0 = LinearMap.id
  /-- Entrywise time derivative `∂_t P = 0`. -/
  deriv_P : ∀ (t : ℝ) (h : ExpCoeffVec) (τ : BinaryTree Unit), HasDerivAt (fun s ↦ P s h τ) 0 t
  /-- Entrywise time derivative `∂_t Q = -B̂_m ∘ P`. -/
  deriv_Q : ∀ (t : ℝ) (h : ExpCoeffVec) (τ : BinaryTree Unit),
    HasDerivAt (fun s ↦ Q s h τ) (-((gradedBranchMatrixOp.comp (P t)) h τ)) t
  /-- Linearised flow compatibility `P = G ∘ Q`. -/
  compat : ∀ t : ℝ, P t = (G t).comp (Q t)
private theorem hasDerivAt_oneSubGradedBranchMatrix (t : ℝ) (h : ExpCoeffVec)
    (τ : BinaryTree Unit) :
    HasDerivAt (fun s ↦ oneSubGradedBranchMatrixEquiv s h τ) (-gradedBranchMatrixOp h τ) t := by
  rw [show (fun s ↦ oneSubGradedBranchMatrixEquiv s h τ) =
      fun s ↦ h τ - s * gradedBranchMatrixOp h τ by funext s; simp]
  have hd := (hasDerivAt_const t (h τ)).sub
    ((hasDerivAt_id' t).mul_const (gradedBranchMatrixOp h τ)); rwa [one_mul, zero_sub] at hd

/-- Matrix linearised flow equivalence: `P = id`, `Q = id - t B̂_m`, `G = (id - t B̂_m)⁻¹`. -/
theorem satisfiesMatrixLinearisedFlow_iff (P Q G : ℝ → (ExpCoeffVec →ₗ[ℝ] ExpCoeffVec)) :
    SatisfiesMatrixLinearisedFlow P Q G ↔
      (∀ t, P t = LinearMap.id) ∧ (∀ t, Q t = (oneSubGradedBranchMatrixEquiv t).toLinearMap) ∧
        (∀ t, G t = (oneSubGradedBranchMatrixEquiv t).symm.toLinearMap) := by
  constructor
  · rintro ⟨hP0, hQ0, hdP, hdQ, hPQ⟩
    have hP (t : ℝ) : P t = LinearMap.id := by
      ext h τ; rw [is_const_of_deriv_eq_zero (fun s ↦ (hdP s h τ).differentiableAt)
        (fun s ↦ (hdP s h τ).deriv) t 0, hP0]
    have hQ (t : ℝ) : Q t = (oneSubGradedBranchMatrixEquiv t).toLinearMap := by
      ext h τ; let d (s : ℝ) : ℝ := Q s h τ - oneSubGradedBranchMatrixEquiv s h τ
      have hd (s : ℝ) : HasDerivAt d 0 s := by
        have hQs := hdQ s h τ; rw [hP s, LinearMap.comp_id] at hQs
        have hsub := hQs.sub (hasDerivAt_oneSubGradedBranchMatrix s h τ); rwa [sub_self] at hsub
      exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) t 0).trans (by simp [d, hQ0]))
    refine ⟨hP, hQ, fun t ↦ ?_⟩; ext v τ
    have hcomp := congrArg (fun L : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec ↦
      L ((oneSubGradedBranchMatrixEquiv t).symm v) τ) (hPQ t)
    simpa [hP t, hQ t] using hcomp.symm
  · rintro ⟨hP, hQ, hG⟩
    refine ⟨hP 0, by ext h τ; simp [hQ 0],
      fun t h τ ↦ by simp only [hP, LinearMap.id_apply]; exact hasDerivAt_const t (h τ),
      fun t h τ ↦ ?_, fun t ↦ by ext v τ; simp [hP t, hQ t, hG t]⟩
    simp only [hP, hQ, LinearEquiv.coe_coe, LinearMap.comp_id]
    exact hasDerivAt_oneSubGradedBranchMatrix t h τ

/-- Evaluating `G(t)` on `pHat` reproduces `expTreeSeries (fun τ ↦ t ^ τ.numNodes)`. -/
theorem fromExpCoord_matrixFlow_pHat {P Q G : ℝ → (ExpCoeffVec →ₗ[ℝ] ExpCoeffVec)}
    (hflow : SatisfiesMatrixLinearisedFlow P Q G) (t : ℝ) :
    fromExpCoord (G t pHat) = expTreeSeries (fun τ ↦ t ^ τ.numNodes) := by
  obtain ⟨_, _, hG⟩ := (satisfiesMatrixLinearisedFlow_iff P Q G).mp hflow; rw [hG t]
  change fromExpCoord (fromExpCoord.symm
    ((oneSubGradedBranchEquiv t).symm (fromExpCoord pHat))) = _
  rw [fromExpCoord.apply_symm_apply, fromExpCoord_pHat, ← smoluchowskiTreeSol_eq_resolvent]; rfl

/-- Subspace of `V × V` parameterized by `(Q, P)` as `{(Q v, P v) | v : V}`. -/
def grassmannSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q P : V →ₗ[ℝ] V) : Submodule ℝ (V × V) := LinearMap.range (LinearMap.prod Q P)
/-- Coordinate-patch normalization: when `Q` is invertible, `(Q, P)` spans `(id, P ∘ Q⁻¹)`. -/
theorem grassmannSubspace_normalize {V : Type*} [AddCommGroup V] [Module ℝ V]
    (eQ : V ≃ₗ[ℝ] V) (P G₁ G₂ : V →ₗ[ℝ] V) :
    grassmannSubspace eQ.toLinearMap P =
        grassmannSubspace LinearMap.id (P.comp eQ.symm.toLinearMap) ∧
      (grassmannSubspace LinearMap.id G₁ = grassmannSubspace LinearMap.id G₂ ↔ G₁ = G₂) := by
  refine ⟨?_, ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩⟩
  · ext ⟨x, y⟩; constructor <;> rintro ⟨v, hv⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    · exact ⟨eQ v, Prod.ext rfl (by simp)⟩
    · exact ⟨eQ.symm v, Prod.ext (by simp) rfl⟩
  · ext x; rcases (hEq ▸ ⟨x, rfl⟩ : (x, G₁ x) ∈ grassmannSubspace LinearMap.id G₂) with ⟨v, hv⟩
    obtain ⟨rfl, hG⟩ := Prod.mk.inj hv; exact hG.symm

/-- Exponential coordinate solution vector `f̂_τ(t) = ω(τ) t^{|τ|}`. -/
noncomputable def solExpVec (t : ℝ) : ExpCoeffVec := fun τ ↦ (weightChar τ : ℝ) * t ^ τ.numNodes
/-- Diagonal tree-grade multiplication `(gradeDiagOp h)_τ = |τ| * h_τ` on `ExpCoeffVec`. -/
def gradeDiagOp : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec where
  toFun h τ := (τ.numNodes : ℝ) * h τ
  map_add' _ _ := by ext τ; simp [mul_add]
  map_smul' _ _ := by ext τ; simp; ring
@[simp] theorem gradeDiagOp_apply (h : ExpCoeffVec) (τ : BinaryTree Unit) :
    gradeDiagOp h τ = (τ.numNodes : ℝ) * h τ := rfl
/-- Ungraded matrix branching operator `B_m := gradeDiagOp ∘ B̂_m` multiplying by output grade. -/
noncomputable def branchMatrixOp : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec :=
  gradeDiagOp.comp gradedBranchMatrixOp
/-- Pre-scaled matrix operator `B̂_m ∘ gradeDiagOp` multiplying by input grade prior to `B̂_m`. -/
noncomputable def preScaledBranchMatrixOp : ExpCoeffVec →ₗ[ℝ] ExpCoeffVec :=
  gradedBranchMatrixOp.comp gradeDiagOp

/-- `fromExpCoord` intertwines `branchMatrixOp` with `branchOp`. -/
theorem fromExpCoord_branchMatrixOp (h : ExpCoeffVec) :
    fromExpCoord (branchMatrixOp h) = branchOp (fromExpCoord h) := by
  ext τ; cases τ using BinaryTree.unitRecOn with
  | base => simp [branchMatrixOp]
  | ind l r =>
    have hpos : 0 < (l △ r).numNodes := by simp
    have hne : ((l △ r).numNodes : ℝ) ≠ 0 := by positivity
    have hint := congrArg (·.coeff (l △ r)) (fromExpCoord_gradedBranchMatrixOp h)
    rw [coeff_fromExpCoord, coeff_gradedBranchOp_of_pos _ hpos] at hint
    change ((l △ r).numNodes : ℝ) * gradedBranchMatrixOp h (l △ r) /
        ((l △ r).numNodes.factorial : ℝ) = (branchOp (fromExpCoord h)).coeff (l △ r)
    rw [mul_div_assoc, hint, mul_inv_cancel_left₀ hne]

/-- `solExpVec` satisfies `∂_t (solExpVec t τ) = (branchMatrixOp (solExpVec t)) τ`. -/
theorem hasDerivAt_solExpVec (t : ℝ) (τ : BinaryTree Unit) :
    HasDerivAt (fun s ↦ solExpVec s τ) ((branchMatrixOp (solExpVec t)) τ) t := by
  have hsol (s : ℝ) : fromExpCoord (solExpVec s) = smoluchowskiTreeSol s :=
    fromExpCoord_weightChar_mul _
  have hfun : (fun s ↦ solExpVec s τ) =
      fun s ↦ (τ.numNodes.factorial : ℝ) * (smoluchowskiTreeSol s).coeff τ := by
    funext s; rw [← fromExpCoord.symm_apply_apply (solExpVec s), hsol s, fromExpCoord_symm_apply]
  have hb := congrArg (fun f ↦ fromExpCoord.symm f τ) (fromExpCoord_branchMatrixOp (solExpVec t))
  rw [fromExpCoord.symm_apply_apply, hsol t, fromExpCoord_symm_apply] at hb
  rw [hfun, hb]; exact (hasTreeSeriesDerivAt_smoluchowskiTreeSol_branchOp t τ).const_mul _

/-- Pre-multiplying by grade before `B̂_m` fails to match `∂_t (solExpVec t vee)` for all `t`. -/
theorem deriv_solExpVec_vee_ne_preScaled (t : ℝ) :
    deriv (fun s ↦ solExpVec s vee) t = 1 ∧ preScaledBranchMatrixOp (solExpVec t) vee = 0 ∧
      deriv (fun s ↦ solExpVec s vee) t ≠ preScaledBranchMatrixOp (solExpVec t) vee := by
  have hd : deriv (fun s ↦ solExpVec s vee) t = 1 := by
    rw [show (fun s ↦ solExpVec s vee) = fun s : ℝ ↦ s by ext s; simp [solExpVec], deriv_id'']
  have hpre : preScaledBranchMatrixOp (solExpVec t) vee = 0 := by
    rw [preScaledBranchMatrixOp, LinearMap.comp_apply, gradedBranchMatrixOp_apply,
      ite_eq_right_iff.mpr (by rw [vee_def]; simp), numNodes_vee, Nat.sub_self,
      BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton]; simp
  exact ⟨hd, hpre, by rw [hd, hpre]; exact one_ne_zero⟩

/-! ### Non-planar binary trees, vertex-twisting symmetry, and truncated series -/

/-- Non-planar equivalence on rooted planar binary trees via recursive subtree swapping. -/
inductive NonPlanarEquiv : BinaryTree Unit → BinaryTree Unit → Prop
  | nil : NonPlanarEquiv .nil .nil
  | node_same {l₁ r₁ l₂ r₂ : BinaryTree Unit} :
      NonPlanarEquiv l₁ l₂ → NonPlanarEquiv r₁ r₂ → NonPlanarEquiv (l₁ △ r₁) (l₂ △ r₂)
  | node_swap {l₁ r₁ l₂ r₂ : BinaryTree Unit} :
      NonPlanarEquiv l₁ r₂ → NonPlanarEquiv r₁ l₂ → NonPlanarEquiv (l₁ △ r₁) (l₂ △ r₂)
private theorem nonPlanarEquiv_nil_iff {τ : BinaryTree Unit} : NonPlanarEquiv .nil τ ↔ τ = .nil :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩
private theorem nonPlanarEquiv_iff_nil {τ : BinaryTree Unit} : NonPlanarEquiv τ .nil ↔ τ = .nil :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩
private theorem nonPlanarEquiv_node_iff {l₁ r₁ l₂ r₂ : BinaryTree Unit} :
    NonPlanarEquiv (l₁ △ r₁) (l₂ △ r₂) ↔
      (NonPlanarEquiv l₁ l₂ ∧ NonPlanarEquiv r₁ r₂) ∨
        (NonPlanarEquiv l₁ r₂ ∧ NonPlanarEquiv r₁ l₂) :=
  ⟨fun h ↦ by
    cases h with | node_same a b => exact .inl ⟨a, b⟩ | node_swap a b => exact .inr ⟨a, b⟩,
    fun h ↦ h.elim (fun ⟨a, b⟩ ↦ .node_same a b) (fun ⟨a, b⟩ ↦ .node_swap a b)⟩

namespace NonPlanarEquiv
/-- Reflexivity of `NonPlanarEquiv`. -/
theorem refl (τ : BinaryTree Unit) : NonPlanarEquiv τ τ := by
  induction τ using BinaryTree.unitRecOn with
  | base => exact .nil | ind _ _ ihl ihr => exact .node_same ihl ihr
/-- Symmetry of `NonPlanarEquiv`. -/
theorem symm {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) : NonPlanarEquiv τ₂ τ₁ := by
  induction h with
  | nil => exact .nil | node_same _ _ a b => exact .node_same a b
  | node_swap _ _ a b => exact .node_swap b a
/-- Transitivity of `NonPlanarEquiv`. -/
theorem trans {τ₁ τ₂ τ₃ : BinaryTree Unit} (h₁₂ : NonPlanarEquiv τ₁ τ₂)
    (h₂₃ : NonPlanarEquiv τ₂ τ₃) : NonPlanarEquiv τ₁ τ₃ := by
  induction h₁₂ generalizing τ₃ with
  | nil => cases h₂₃; exact .nil
  | node_same _ _ ihl ihr => cases h₂₃ with
    | node_same a b => exact .node_same (ihl a) (ihr b)
    | node_swap a b => exact .node_swap (ihl a) (ihr b)
  | node_swap _ _ ihl ihr => cases h₂₃ with
    | node_same a b => exact .node_swap (ihl b) (ihr a)
    | node_swap a b => exact .node_same (ihl b) (ihr a)
/-- Non-planar equivalence preserves tree grade. -/
theorem numNodes_eq {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) :
    τ₁.numNodes = τ₂.numNodes := by
  induction h with
  | nil => rfl | node_same _ _ a b => simp [BinaryTree.numNodes, a, b]
  | node_swap _ _ a b => simp [BinaryTree.numNodes, a, b]; omega
/-- Non-planar equivalence preserves `weightChar`. -/
theorem weightChar_eq {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) :
    weightChar τ₁ = weightChar τ₂ := by
  induction h with
  | nil => rfl
  | node_same hl hr ihl ihr => simp [weightChar_node, hl.numNodes_eq, hr.numNodes_eq, ihl, ihr]
  | @node_swap _ _ l₂ r₂ hl hr ihl ihr =>
    simp only [weightChar_node, hl.numNodes_eq, hr.numNodes_eq, ihl, ihr]
    rw [Nat.add_comm r₂.numNodes l₂.numNodes, Nat.choose_symm_add]; ring
/-- For any commutative magma product `mul`, `evalTree mul ξ` is `NonPlanarEquiv`-invariant. -/
theorem evalTree_eq {A : Type*} {mul : A → A → A} (hcomm : ∀ x y, mul x y = mul y x) (ξ : A)
    {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) :
    evalTree mul ξ τ₁ = evalTree mul ξ τ₂ := by
  induction h with
  | nil => rfl | node_same _ _ a b => simp [evalTree_node, a, b]
  | node_swap _ _ a b => simp [evalTree_node, a, b, hcomm]
end NonPlanarEquiv

/-- Setoid of rooted planar binary trees up to `NonPlanarEquiv`. -/
def nonPlanarSetoid : Setoid (BinaryTree Unit) :=
  ⟨NonPlanarEquiv, NonPlanarEquiv.refl, NonPlanarEquiv.symm, NonPlanarEquiv.trans⟩
/-- Rooted non-planar binary trees as equivalence classes of `BinaryTree Unit`. -/
def NonPlanarTree : Type := Quotient nonPlanarSetoid
/-- Boolean decision procedure for `NonPlanarEquiv`. -/
def nonPlanarEquivBool : BinaryTree Unit → BinaryTree Unit → Bool
  | .nil, .nil => true
  | .node () l₁ r₁, .node () l₂ r₂ =>
    (nonPlanarEquivBool l₁ l₂ && nonPlanarEquivBool r₁ r₂) ||
      (nonPlanarEquivBool l₁ r₂ && nonPlanarEquivBool r₁ l₂)
  | _, _ => false
/-- `nonPlanarEquivBool` decides `NonPlanarEquiv`. -/
theorem nonPlanarEquivBool_eq_true_iff (τ₁ τ₂ : BinaryTree Unit) :
    nonPlanarEquivBool τ₁ τ₂ = true ↔ NonPlanarEquiv τ₁ τ₂ := by
  induction τ₁ using BinaryTree.unitRecOn generalizing τ₂ with
  | base =>
    cases τ₂ using BinaryTree.unitRecOn <;> simp [nonPlanarEquivBool, nonPlanarEquiv_nil_iff]
  | ind l₁ r₁ ihl ihr => cases τ₂ using BinaryTree.unitRecOn with
    | base => simp [nonPlanarEquivBool, nonPlanarEquiv_iff_nil]
    | ind l₂ r₂ => simp [nonPlanarEquivBool, ihl, ihr, nonPlanarEquiv_node_iff]
instance : DecidableRel NonPlanarEquiv :=
  fun τ₁ τ₂ ↦ decidable_of_iff _ (nonPlanarEquivBool_eq_true_iff τ₁ τ₂)

/-- Vertex-twisting symmetry exponent `σ(τ)` counting asymmetric internal vertices of `τ`. -/
def treeSymmetry : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () l r => treeSymmetry l + treeSymmetry r + if NonPlanarEquiv l r then 0 else 1
@[simp] theorem treeSymmetry_nil : treeSymmetry .nil = 0 := rfl
@[simp] theorem treeSymmetry_node (l r : BinaryTree Unit) : treeSymmetry (l △ r) =
    treeSymmetry l + treeSymmetry r + if NonPlanarEquiv l r then 0 else 1 := rfl
/-- `treeSymmetry` is invariant under `NonPlanarEquiv`. -/
theorem NonPlanarEquiv.treeSymmetry_eq {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) :
    treeSymmetry τ₁ = treeSymmetry τ₂ := by
  induction h with
  | nil => rfl
  | node_same hl hr ihl ihr =>
    have hiff : NonPlanarEquiv _ _ ↔ NonPlanarEquiv _ _ :=
      ⟨fun hlr ↦ hl.symm.trans (hlr.trans hr), fun hlr ↦ hl.trans (hlr.trans hr.symm)⟩
    simp only [treeSymmetry_node, ihl, ihr, hiff]
  | node_swap hl hr ihl ihr =>
    have hiff : NonPlanarEquiv _ _ ↔ NonPlanarEquiv _ _ :=
      ⟨fun hlr ↦ hr.symm.trans (hlr.symm.trans hl), fun hlr ↦ hl.trans (hlr.symm.trans hr.symm)⟩
    simp only [treeSymmetry_node, ihl, ihr, hiff]; omega

/-- Finite equivalence class of planar binary trees non-planarly equivalent to `τ`. -/
def nonPlanarOrbit : BinaryTree Unit → Finset (BinaryTree Unit)
  | .nil => {.nil}
  | .node () l r =>
    if NonPlanarEquiv l r then BinaryTree.pairwiseNode (nonPlanarOrbit l) (nonPlanarOrbit r)
    else BinaryTree.pairwiseNode (nonPlanarOrbit l) (nonPlanarOrbit r) ∪
      BinaryTree.pairwiseNode (nonPlanarOrbit r) (nonPlanarOrbit l)
/-- Membership in `nonPlanarOrbit τ` coincides with `NonPlanarEquiv τ`. -/
theorem mem_nonPlanarOrbit {τ σ : BinaryTree Unit} :
    σ ∈ nonPlanarOrbit τ ↔ NonPlanarEquiv τ σ := by
  induction τ using BinaryTree.unitRecOn generalizing σ with
  | base => simp [nonPlanarOrbit, nonPlanarEquiv_nil_iff]
  | ind l r ihl ihr => cases σ using BinaryTree.unitRecOn with
    | base =>
      by_cases hlr : NonPlanarEquiv l r <;> simp [nonPlanarOrbit, hlr, nonPlanarEquiv_iff_nil]
    | ind a b =>
      by_cases hlr : NonPlanarEquiv l r
      · simp only [nonPlanarOrbit, ite_eq_left_iff.mpr fun h ↦ absurd hlr h,
          BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product, Prod.exists,
          ihl, ihr, nonPlanarEquiv_node_iff]
        exact ⟨fun ⟨_, _, hab, hEq⟩ ↦ by cases hEq; exact .inl hab,
          fun h ↦ ⟨a, b, h.elim id fun ⟨h1, h2⟩ ↦ ⟨hlr.trans h2, hlr.symm.trans h1⟩, rfl⟩⟩
      · simp only [nonPlanarOrbit, ite_eq_right_iff.mpr fun h ↦ absurd h hlr, Finset.mem_union,
          BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product, Prod.exists,
          ihl, ihr, nonPlanarEquiv_node_iff]
        exact ⟨fun h ↦ h.imp (fun ⟨_, _, hab, hEq⟩ ↦ by cases hEq; exact hab)
          (fun ⟨_, _, hab, hEq⟩ ↦ by cases hEq; exact hab.symm),
          fun h ↦ h.imp (fun hab ↦ ⟨a, b, hab, rfl⟩) (fun hab ↦ ⟨a, b, hab.symm, rfl⟩)⟩
private theorem filter_nonPlanarEquiv_eq_orbit (τ : BinaryTree Unit) :
    (BinaryTree.treesOfNumNodesEq τ.numNodes).filter (NonPlanarEquiv τ) = nonPlanarOrbit τ := by
  ext σ; simp only [Finset.mem_filter, BinaryTree.mem_treesOfNumNodesEq, mem_nonPlanarOrbit]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm.numNodes_eq, h⟩⟩

/-- The number of planar binary trees non-planarly equivalent to `τ` is `2 ^ treeSymmetry τ`. -/
theorem card_nonPlanarClass (τ : BinaryTree Unit) :
    ((BinaryTree.treesOfNumNodesEq τ.numNodes).filter (NonPlanarEquiv τ)).card =
      2 ^ treeSymmetry τ := by
  rw [filter_nonPlanarEquiv_eq_orbit]; induction τ using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    simp only [nonPlanarOrbit, treeSymmetry_node]; split_ifs with hlr
    · rw [Finset.card_map, Finset.card_product, ihl, ihr, Nat.add_zero, pow_add]
    · have hdisj : Disjoint (BinaryTree.pairwiseNode (nonPlanarOrbit l) (nonPlanarOrbit r))
          (BinaryTree.pairwiseNode (nonPlanarOrbit r) (nonPlanarOrbit l)) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
            mem_nonPlanarOrbit] at h₁ h₂
          rcases h₁ with ⟨⟨a, b⟩, hab₁, rfl⟩; rcases h₂ with ⟨⟨_, _⟩, hab₂, hEq⟩; cases hEq
          exact hlr (hab₁.1.trans hab₂.1.symm)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_product, Finset.card_product, ihl, ihr, pow_add, pow_add, pow_one]; ring

/-- Predicate selecting the `TreeLt`-minimal representative in each `NonPlanarEquiv` class. -/
def isNonPlanarRep (τ : BinaryTree Unit) : Prop := ∀ σ ∈ nonPlanarOrbit τ, ¬ TreeLt σ τ
instance : DecidablePred isNonPlanarRep :=
  fun τ ↦ inferInstanceAs (Decidable (∀ σ ∈ nonPlanarOrbit τ, ¬ TreeLt σ τ))
/-- Canonical `TreeLt`-minimal non-planar binary tree representatives of grade `n`. -/
def nonPlanarRepsOfGrade (n : ℕ) : Finset (BinaryTree Unit) :=
  (BinaryTree.treesOfNumNodesEq n).filter isNonPlanarRep
/-- Canonical non-planar binary tree representatives of grade at most `N`. -/
def nonPlanarRepsUpTo (N : ℕ) : Finset (BinaryTree Unit) :=
  (Finset.range (N + 1)).biUnion nonPlanarRepsOfGrade

private theorem nonPlanarOrbit_eq_of_equiv {τ₁ τ₂ : BinaryTree Unit} (h : NonPlanarEquiv τ₁ τ₂) :
    nonPlanarOrbit τ₁ = nonPlanarOrbit τ₂ := by
  ext σ; simp only [mem_nonPlanarOrbit]; exact ⟨h.symm.trans, h.trans⟩
private theorem treesOfNumNodesEq_eq_biUnion_nonPlanarOrbit (n : ℕ) :
    BinaryTree.treesOfNumNodesEq n = (nonPlanarRepsOfGrade n).biUnion nonPlanarOrbit ∧
      (nonPlanarRepsOfGrade n : Set (BinaryTree Unit)).PairwiseDisjoint nonPlanarOrbit := by
  constructor
  · ext σ; simp only [Finset.mem_biUnion, nonPlanarRepsOfGrade, Finset.mem_filter,
      BinaryTree.mem_treesOfNumNodesEq, mem_nonPlanarOrbit]
    refine ⟨fun hσ ↦ ?_, fun ⟨τ, ⟨hτn, _⟩, hτσ⟩ ↦ hτσ.symm.numNodes_eq.trans hτn⟩
    obtain ⟨τ, ⟨hτ_mem, hτ_min⟩, _⟩ := existsUnique_treeLt_min
      ⟨σ, mem_nonPlanarOrbit.mpr (NonPlanarEquiv.refl σ)⟩
    have hστ := mem_nonPlanarOrbit.mp hτ_mem
    exact ⟨τ, ⟨hστ.symm.numNodes_eq.trans hσ, fun ρ hρ ↦
      hτ_min ρ (nonPlanarOrbit_eq_of_equiv hστ ▸ hρ)⟩, hστ.symm⟩
  · intro τ₁ h₁ τ₂ h₂ hne
    rw [Finset.mem_coe, nonPlanarRepsOfGrade, Finset.mem_filter] at h₁ h₂
    refine Finset.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ ?_
    have heqv := (mem_nonPlanarOrbit.mp hσ₁).trans (mem_nonPlanarOrbit.mp hσ₂).symm
    rcases treeLt_strictTotalOrder.2.2 τ₁ τ₂ with h | h | h
    · exact h₂.2 τ₁ (nonPlanarOrbit_eq_of_equiv heqv ▸
        mem_nonPlanarOrbit.mpr (NonPlanarEquiv.refl τ₁)) h
    · exact hne h
    · exact h₁.2 τ₂ (mem_nonPlanarOrbit.mpr heqv) h

private theorem nonPlanarRepsOfGrade_eq_toFinset (n : ℕ) (L : List (BinaryTree Unit))
    (h : L.Nodup ∧ (L.all fun τ ↦ decide (τ.numNodes = n ∧ isNonPlanarRep τ)) = true ∧
      (n + 1) * (L.map fun τ ↦ 2 ^ treeSymmetry τ).sum = (2 * n).choose n) :
    nonPlanarRepsOfGrade n = L.toFinset ∧ (nonPlanarRepsOfGrade n).card = L.length := by
  obtain ⟨hnodup, hall, hsum⟩ := h
  have hcat := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    (hsum.trans (succ_mul_catalan_eq_centralBinom n).symm)
  have hsub : L.toFinset ⊆ nonPlanarRepsOfGrade n := fun τ hτ ↦ by
    have hL := of_decide_eq_true (List.all_eq_true.mp hall τ (List.mem_toFinset.mp hτ))
    exact Finset.mem_filter.mpr ⟨BinaryTree.mem_treesOfNumNodesEq.mpr hL.1, hL.2⟩
  obtain ⟨hbi, hdisj⟩ := treesOfNumNodesEq_eq_biUnion_nonPlanarOrbit n
  have htot : ∑ τ ∈ nonPlanarRepsOfGrade n, 2 ^ treeSymmetry τ = catalan n := by
    rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan n, hbi, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [← filter_nonPlanarEquiv_eq_orbit, card_nonPlanarClass]
  have heq : nonPlanarRepsOfGrade n = L.toFinset := by
    refine Finset.Subset.antisymm (fun ρ hρ ↦ ?_) hsub; by_contra hnot
    have hle := Finset.sum_le_sum_of_subset (f := fun τ ↦ 2 ^ treeSymmetry τ)
      (Finset.insert_subset hρ hsub)
    rw [Finset.sum_insert hnot, List.sum_toFinset _ hnodup, hcat, htot] at hle
    (have : 0 < 2 ^ treeSymmetry ρ := by positivity); omega
  exact ⟨heq, by rw [heq, List.toFinset_card_of_nodup hnodup]⟩

/-- Triple `(levelWord τ, weightChar τ, treeSymmetry τ)` attached to a binary tree `τ`. -/
def nonPlanarTriple (τ : BinaryTree Unit) : List ℕ × ℕ × ℕ :=
  (levelWord τ, weightChar τ, treeSymmetry τ)
/-- Counts and `(levelWord, weightChar, treeSymmetry)` triples for grades `0` through `4`. -/
theorem nonPlanarReps_counts_and_triples :
    nonPlanarRepsOfGrade 0 = {bullet} ∧ nonPlanarRepsOfGrade 1 = {vee} ∧
      nonPlanarRepsOfGrade 2 = {bullet △ vee} ∧
      nonPlanarRepsOfGrade 3 = {bullet △ (bullet △ vee), vee △ vee} ∧
      (nonPlanarRepsOfGrade 2).card = 1 ∧ (nonPlanarRepsOfGrade 3).card = 2 ∧
      (nonPlanarRepsOfGrade 4).card = 3 ∧ nonPlanarTriple (bullet △ vee) = ([1, 2], 1, 1) ∧
      nonPlanarTriple (bullet △ (bullet △ vee)) = ([1, 2, 3], 1, 2) ∧
      nonPlanarTriple (vee △ vee) = ([2, 1, 2], 2, 0) ∧
      nonPlanarTriple (bullet △ (bullet △ (bullet △ vee))) = ([1, 2, 3, 4], 1, 3) ∧
      nonPlanarTriple (bullet △ (vee △ vee)) = ([1, 3, 2, 3], 2, 1) ∧
      nonPlanarTriple (vee △ (bullet △ vee)) = ([2, 1, 2, 3], 3, 2) := by
  let chk := nonPlanarRepsOfGrade_eq_toFinset
  have h2 := chk 2 [bullet △ vee] (by rw [vee_def, bullet_def]; decide)
  have h3 := chk 3 [bullet △ (bullet △ vee), vee △ vee] (by rw [vee_def, bullet_def]; decide)
  refine ⟨by simpa using (chk 0 [bullet] (by rw [bullet_def]; decide)).1,
    by simpa using (chk 1 [vee] (by rw [vee_def, bullet_def]; decide)).1,
    by simpa using h2.1, by simpa using h3.1, h2.2, h3.2, (chk 4
      [bullet △ (bullet △ (bullet △ vee)), bullet △ (vee △ vee), vee △ (bullet △ vee)]
      (by rw [vee_def, bullet_def]; decide)).2, ?_⟩
  simp only [nonPlanarTriple]; rw [vee_def, bullet_def]; decide

/-- Planar truncated tree series up to grade `N` in a real module `A` with product `mul`. -/
noncomputable def planarTruncatedSol {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (mul : A → A → A) (ξ : A) (N : ℕ) (t : ℝ) : A :=
  ∑ τ ∈ (Finset.range (N + 1)).biUnion BinaryTree.treesOfNumNodesEq,
    (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) * (weightChar τ : ℝ)) • evalTree mul ξ τ
private theorem pairwiseDisjoint_treesOfNumNodesEq (M : ℕ) :
    (Finset.range M : Set ℕ).PairwiseDisjoint BinaryTree.treesOfNumNodesEq :=
  fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hij ((BinaryTree.mem_treesOfNumNodesEq.mp h₁).symm.trans
      (BinaryTree.mem_treesOfNumNodesEq.mp h₂))
private theorem pairwiseDisjoint_nonPlanarRepsOfGrade (M : ℕ) :
    (Finset.range M : Set ℕ).PairwiseDisjoint nonPlanarRepsOfGrade :=
  fun _ hi _ hj hij ↦ (pairwiseDisjoint_treesOfNumNodesEq M hi hj hij).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
/-- For commutative `mul`, `planarTruncatedSol` equals the `2 ^ treeSymmetry`-weighted sum. -/
theorem planarTruncatedSol_eq_nonPlanar {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {mul : A → A → A} (hcomm : ∀ x y, mul x y = mul y x) (ξ : A) (N : ℕ) (t : ℝ) :
    planarTruncatedSol mul ξ N t =
      ∑ τ ∈ nonPlanarRepsUpTo N, (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) *
        (weightChar τ : ℝ) * (2 ^ treeSymmetry τ : ℝ)) • evalTree mul ξ τ := by
  rw [planarTruncatedSol, nonPlanarRepsUpTo,
    Finset.sum_biUnion (pairwiseDisjoint_treesOfNumNodesEq (N + 1)),
    Finset.sum_biUnion (pairwiseDisjoint_nonPlanarRepsOfGrade (N + 1))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  obtain ⟨hbi, hdisj⟩ := treesOfNumNodesEq_eq_biUnion_nonPlanarOrbit n
  rw [hbi, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hconst : ∀ σ ∈ nonPlanarOrbit τ,
      (t ^ σ.numNodes / (σ.numNodes.factorial : ℝ) * (weightChar σ : ℝ)) • evalTree mul ξ σ =
        (t ^ τ.numNodes / (τ.numNodes.factorial : ℝ) * (weightChar τ : ℝ)) • evalTree mul ξ τ :=
    fun σ hσ ↦ by
      have heqv := mem_nonPlanarOrbit.mp hσ
      rw [heqv.numNodes_eq, heqv.weightChar_eq, heqv.evalTree_eq hcomm ξ]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← filter_nonPlanarEquiv_eq_orbit,
    card_nonPlanarClass, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; push_cast; ring_nf

/-- Explicit third-order (`N = 3`) non-planar truncated expansion for commutative `mul`. -/
theorem planarTruncatedSol_three_eq {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {mul : A → A → A} (hcomm : ∀ x y, mul x y = mul y x) (ξ : A) (dt : ℝ) :
    planarTruncatedSol mul ξ 3 dt =
      ξ + dt • evalTree mul ξ vee + dt ^ 2 • evalTree mul ξ (bullet △ vee) +
        (dt ^ 3 / 6) • ((4 : ℝ) • evalTree mul ξ (bullet △ (bullet △ vee)) +
          (2 : ℝ) • evalTree mul ξ (vee △ vee)) := by
  obtain ⟨h0, h1, h2, h3, _, _, _, ht2, ht3a, ht3b, _⟩ := nonPlanarReps_counts_and_triples
  simp only [nonPlanarTriple, Prod.mk.injEq] at ht2 ht3a ht3b
  have hne3 : bullet △ (bullet △ vee) ≠ vee △ vee := by rw [vee_def, bullet_def]; decide
  have hsym : treeSymmetry bullet = 0 ∧ treeSymmetry vee = 0 := by
    rw [vee_def, bullet_def]; decide
  rw [planarTruncatedSol_eq_nonPlanar hcomm ξ 3 dt, nonPlanarRepsUpTo,
    Finset.sum_biUnion (pairwiseDisjoint_nonPlanarRepsOfGrade 4), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair hne3]
  simp only [numNodes_bullet, numNodes_vee, BinaryTree.numNodes, weightChar_bullet,
    weightChar_vee, hsym.1, hsym.2, ht2.2.1, ht2.2.2, ht3a.2.1, ht3a.2.2, ht3b.2.1, ht3b.2.2,
    evalTree_bullet, Nat.factorial]; norm_num [smul_add, smul_smul, add_assoc]

/-- Constant-kernel Bernstein transform product `x ⋆ y = -(1 / 2) * x * y`. -/
noncomputable def constBernsteinMul (x y : ℝ) : ℝ := -(1 / 2 : ℝ) * x * y
/-- Third-order formula omitting the grade-`2` symmetry factor `2 ^ σ(12) = 2`. -/
noncomputable def printedOrder3Approx {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (mul : A → A → A) (ξ : A) (dt : ℝ) : A :=
  ξ + dt • evalTree mul ξ vee + (dt ^ 2 / 2) • evalTree mul ξ (bullet △ vee) +
    (dt ^ 3 / 6) • ((4 : ℝ) • evalTree mul ξ (bullet △ (bullet △ vee)) +
      (2 : ℝ) • evalTree mul ξ (vee △ vee))
/-- On the constant-kernel Bernstein transform algebra with exponential-monomer datum `ξ = 1 / 2`
and step `dt = 1`, `planarTruncatedSol` gives `51 / 128` vs `49 / 128`. -/
theorem planarTruncatedSol_three_ne_printedOrder3Approx :
    (∀ x y, constBernsteinMul x y = constBernsteinMul y x) ∧
      planarTruncatedSol constBernsteinMul (1 / 2 : ℝ) 3 1 = 51 / 128 ∧
      printedOrder3Approx constBernsteinMul (1 / 2 : ℝ) 1 = 49 / 128 ∧
      planarTruncatedSol constBernsteinMul (1 / 2 : ℝ) 3 1 ≠
        printedOrder3Approx constBernsteinMul (1 / 2 : ℝ) 1 := by
  have hcomm : ∀ x y, constBernsteinMul x y = constBernsteinMul y x :=
    fun _ _ ↦ by simp [constBernsteinMul]; ring
  have hsol : planarTruncatedSol constBernsteinMul (1 / 2 : ℝ) 3 1 = 51 / 128 := by
    rw [planarTruncatedSol_three_eq hcomm]; simp [constBernsteinMul, vee_def]; norm_num
  have hprt : printedOrder3Approx constBernsteinMul (1 / 2 : ℝ) 1 = 49 / 128 := by
    simp [printedOrder3Approx, constBernsteinMul, vee_def]; norm_num
  exact ⟨hcomm, hsol, hprt, by rw [hsol, hprt]; norm_num⟩

end Papers.arxiv_2307_00029
