module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.VerbalConciseness.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Group

/-!
# Preliminaries on Outer Commutator Words, Marginal Subgroups, and Schur–Baer Varieties

Group-theoretic and varietal preliminaries for Z. Araghi Rostami, M. Parvizi, and P. Niroomand,
*Subgroup Theorems for the $\tilde{B_0}$-invariant of groups* (`arXiv:2303.05765`), proved under
standard Lean axioms: paper commutator/conjugation conventions (`commElem`, `conjElem`,
`leftNormedComm`), word value sets (`wordValueSet`), word composition (`compWord`), polynilpotent
and outer commutator words (`polynilpotentWord`, `IsOuterCommWordOn`, `IsOuterCommWord`,
`centerByCenterWord`), Hall's marginal subgroups (`marginalSubgroup`) with both outer-commutator
master theorems (`normal_le_marginalSubgroup_of_disjoint_wordValueSet`,
`evalWord_mul_of_normal_inf_wordValues_eq_bot`), and Schur–Baer varieties (`IsSchurBaerVariety`,
Schur's theorem, and Baer's theorem `isSchurBaerVariety_of_finite_outerComm`).

## Main declarations

* `Papers.«arxiv-2303.05765».commElem`, `Papers.«arxiv-2303.05765».conjElem`,
  `Papers.«arxiv-2303.05765».wordValueSet`, `Papers.«arxiv-2303.05765».compWord`,
  `Papers.«arxiv-2303.05765».IsOuterCommWordOn`, `Papers.«arxiv-2303.05765».centerByCenterWord`
* `Papers.«arxiv-2303.05765».marginalSubgroup`,
  `Papers.«arxiv-2303.05765».normal_le_marginalSubgroup_of_disjoint_wordValueSet`,
  `Papers.«arxiv-2303.05765».evalWord_mul_of_normal_inf_wordValues_eq_bot`
* `Papers.«arxiv-2303.05765».IsSchurBaerVariety`,
  `Papers.«arxiv-2303.05765».baer_commutator_finite_and_card_dvd`,
  `Papers.«arxiv-2303.05765».isSchurBaerVariety_of_finite_outerComm`

## Source correspondence

* `main.tex` lines 45–66, 98–103 (`\label{d2.3}`), 143.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

/-! ### 1. Commutator, Conjugation, and Subgroup Commutator Bridges -/

section CommutatorBridges
variable {G H : Type*} [Group G] [Group H]
/-- The group commutator `[x, y] = x⁻¹ * y⁻¹ * x * y` following the source paper's convention. -/
def commElem (x y : G) : G := x⁻¹ * y⁻¹ * x * y
/-- Definitional unfolding of `commElem`. -/
theorem commElem_def (x y : G) : commElem x y = x⁻¹ * y⁻¹ * x * y := by rfl
/-- `commElem 1 y = 1`. -/
@[simp, grind =] theorem commElem_one_left (y : G) : commElem (1 : G) y = 1 := by simp [commElem]
/-- `commElem x 1 = 1`. -/
@[simp, grind =] theorem commElem_one_right (x : G) : commElem x (1 : G) = 1 := by simp [commElem]
/-- `commElem x x = 1`. -/
@[simp, grind =] theorem commElem_self (x : G) : commElem x x = 1 := by rw [commElem_def]; group
/-- Inverting `commElem x y` swaps its arguments. -/
theorem inv_commElem (x y : G) : (commElem x y)⁻¹ = commElem y x := by
  rw [commElem_def, commElem_def]; group
/-- Group homomorphisms preserve `commElem`. -/
theorem map_commElem (φ : G →* H) (x y : G) : φ (commElem x y) = commElem (φ x) (φ y) := by
  simp [commElem]
/-- Word evaluation distributes over `commElem`. -/
@[simp, grind =] theorem evalWord_commElem {α : Type*} (u v : FreeGroup α) (g : α → G) :
    FreeGroup.evalWord (commElem u v) g = commElem (FreeGroup.evalWord u g) (FreeGroup.evalWord v
    g) := map_commElem (FreeGroup.lift g) u v
/-- Expresses `commElem x y` as the Mathlib commutator `⁅x⁻¹, y⁻¹⁆`. -/
theorem commElem_eq_commutatorElement_inv (x y : G) : commElem x y = ⁅x⁻¹, y⁻¹⁆ := by
  simp [commElem, commutatorElement_def]
/-- Expresses the Mathlib commutator `⁅x, y⁆` as `commElem x⁻¹ y⁻¹`. -/
theorem commutatorElement_eq_commElem_inv (x y : G) : ⁅x, y⁆ = commElem x⁻¹ y⁻¹ := by
  simp [commElem, commutatorElement_def]
/-- `commElem x y = 1` if and only if `x * y = y * x`. -/
theorem commElem_eq_one_iff_mul_comm {x y : G} : commElem x y = 1 ↔ x * y = y * x := by
  have heq : commElem x y = (y * x)⁻¹ * (x * y) := by rw [commElem_def]; group
  rw [heq, inv_mul_eq_one, eq_comm]
/-- `commElem x y = 1` if and only if `Commute x y`. -/
theorem commElem_eq_one_iff_commute {x y : G} : commElem x y = 1 ↔ Commute x y :=
  commElem_eq_one_iff_mul_comm
/-- For `m ∈ M` and `n ∈ N`, `commElem m n` lies in `⁅M, N⁆`. -/
theorem commElem_mem_commutator {M N : Subgroup G} {m n : G} (hm : m ∈ M) (hn : n ∈ N) : commElem m
    n ∈ ⁅M, N⁆ := by
  rw [commElem_eq_commutatorElement_inv]
  exact Subgroup.commutator_mem_commutator (M.inv_mem hm) (N.inv_mem hn)
private theorem commElem_mem_normal_left {N : Subgroup G} [N.Normal] {x : G} (hx : x ∈ N) (y : G) :
    commElem x y ∈ N :=
  Subgroup.commutator_le_left N ⊤ (commElem_mem_commutator hx (Subgroup.mem_top y))
private theorem commElem_mem_normal_right {N : Subgroup G} [N.Normal] (x : G) {y : G} (hy : y ∈ N)
    : commElem x y ∈ N :=
  Subgroup.commutator_le_right ⊤ N (commElem_mem_commutator (Subgroup.mem_top x) hy)
/-- Right conjugation `x ^ y = y⁻¹ * x * y` following the source paper's convention. -/
def conjElem (x y : G) : G := y⁻¹ * x * y
/-- Definitional unfolding of `conjElem`. -/
theorem conjElem_def (x y : G) : conjElem x y = y⁻¹ * x * y := by rfl
/-- Conjugating `1` by `y` gives `1`. -/
@[simp, grind =] theorem conjElem_one_left (y : G) : conjElem (1 : G) y = 1 := by simp [conjElem]
/-- Conjugating `x` by `1` gives `x`. -/
@[simp, grind =] theorem conjElem_one_right (x : G) : conjElem x (1 : G) = x := by simp [conjElem]
/-- Right conjugation is multiplicative in the conjugated element. -/
@[simp, grind =] theorem conjElem_mul_left (x₁ x₂ y : G) : conjElem (x₁ * x₂) y = conjElem x₁ y *
    conjElem x₂ y := by simp only [conjElem_def]; group
/-- Right conjugation commutes with inversion in the conjugated element. -/
@[simp, grind =] theorem conjElem_inv_left (x y : G) : conjElem x⁻¹ y = (conjElem x y)⁻¹ := by
  simp only [conjElem_def]; group
/-- Iterated right conjugation composes via multiplication in the conjugating element. -/
@[simp, grind =] theorem conjElem_conjElem (x y z : G) : conjElem (conjElem x y) z = conjElem x (y
    * z) := by simp only [conjElem_def]; group
/-- Group homomorphisms preserve `conjElem`. -/
theorem map_conjElem (φ : G →* H) (x y : G) : φ (conjElem x y) = conjElem (φ x) (φ y) := by
  simp [conjElem]
/-- Right conjugation distributes over `commElem`. -/
theorem conjElem_commElem (x y z : G) : conjElem (commElem x y) z = commElem (conjElem x z)
    (conjElem y z) := by simp only [conjElem_def, commElem_def]; group
/-- Expresses `(commElem x y)⁻¹` as `conjElem (commElem x⁻¹ y) x`. -/
theorem inv_commElem_eq_conjElem (x y : G) : (commElem x y)⁻¹ = conjElem (commElem x⁻¹ y) x := by
  simp only [conjElem_def, commElem_def]; group
/-- Left product expansion identity `[x * y, z] = [x, z]^y * [y, z]`. -/
theorem commElem_mul_left (x y z : G) : commElem (x * y) z = conjElem (commElem x z) y * commElem y
    z := by simp only [commElem_def, conjElem_def]; group
/-- Right product expansion identity `[x, y * z] = [x, z] * [x, y]^z`. -/
theorem commElem_mul_right (x y z : G) : commElem x (y * z) = commElem x z * conjElem (commElem x
    y) z := by simp only [commElem_def, conjElem_def]; group
private theorem conjElem_eq_self_of_commute {x y : G} (h : Commute x y) : conjElem x y = x := by
  rw [conjElem_def, mul_assoc, h.eq, inv_mul_cancel_left]
/-- Normal subgroups are closed under `conjElem`. -/
theorem conjElem_mem_of_normal {N : Subgroup G} [hN : N.Normal] {x : G} (hx : x ∈ N) (y : G) :
    conjElem x y ∈ N := by simpa [conjElem_def] using hN.conj_mem x hx y⁻¹
/-- The subgroup generated by all `commElem m n` (`m ∈ M`, `n ∈ N`) coincides with `⁅M, N⁆`. -/
theorem closure_commElem_eq_commutator (M N : Subgroup G) : Subgroup.closure {z : G | ∃ m ∈ M, ∃ n
    ∈ N, commElem m n = z} = ⁅M, N⁆ := by
  rw [Subgroup.commutator_def]; congr 1; ext z
  exact ⟨fun ⟨m, hm, n, hn, h⟩ ↦
      ⟨m⁻¹, M.inv_mem hm, n⁻¹, N.inv_mem hn, (commElem_eq_commutatorElement_inv m n).symm.trans h⟩,
    fun ⟨m, hm, n, hn, h⟩ ↦
      ⟨m⁻¹, M.inv_mem hm, n⁻¹, N.inv_mem hn, (commutatorElement_eq_commElem_inv m n).symm.trans h⟩⟩
/-- Left-normed commutator `[x₀, x₁, ..., xₙ]` of `(n + 1)` elements in `G`. -/
def leftNormedComm : (n : ℕ) → (Fin (n + 1) → G) → G
  | 0, x => x 0
  | n + 1, x => commElem (leftNormedComm n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1)))
/-- Base case of `leftNormedComm` at `n = 0`. -/
@[simp, grind =] theorem leftNormedComm_zero (x : Fin 1 → G) : leftNormedComm 0 x = x 0 := by rfl
/-- Recursive step of `leftNormedComm` at `n + 1`. -/
theorem leftNormedComm_succ (n : ℕ) (x : Fin (n + 2) → G) : leftNormedComm (n + 1) x = commElem
    (leftNormedComm n (x ∘ Fin.castSucc)) (x (Fin.last (n + 1))) := by rfl
/-- Group homomorphisms preserve `leftNormedComm`. -/
theorem map_leftNormedComm (φ : G →* H) :
    ∀ (n : ℕ) (x : Fin (n + 1) → G), φ (leftNormedComm n x) = leftNormedComm n (φ ∘ x)
  | 0, _ => rfl
  | n + 1, x => by
    rw [leftNormedComm_succ, map_commElem, map_leftNormedComm φ n (x ∘ Fin.castSucc),
      leftNormedComm_succ]; rfl
end CommutatorBridges

/-! ### 2. Word Value Sets, Composition, Polynilpotent and Outer Commutator Words -/

section WordsAndOuterCommutators
/-- The set $T(G)$ of values in `G` of words in `V : Set (FreeGroup ℕ)`, including `1`. -/
def wordValueSet (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) : Set G :=
  insert 1 (⋃ v ∈ V, Group.wordValues G v)
/-- Definitional unfolding of `wordValueSet`. -/
theorem wordValueSet_def (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) : wordValueSet G V = insert
    1 (⋃ v ∈ V, Group.wordValues G v) := by rfl
/-- Membership characterization for `wordValueSet`. -/
@[simp, grind =] theorem mem_wordValueSet_iff {G : Type*} [Group G] {V : Set (FreeGroup ℕ)} {x : G}
    : x ∈ wordValueSet G V ↔ x = 1 ∨ ∃ v ∈ V, x ∈ Group.wordValues G v := by simp [wordValueSet]
/-- The identity `1` belongs to `wordValueSet G V`. -/
theorem one_mem_wordValueSet (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) : (1 : G) ∈
    wordValueSet G V := Set.mem_insert 1 _
/-- When `V` is nonempty, `wordValueSet G V` equals `⋃ v ∈ V, Group.wordValues G v`. -/
theorem wordValueSet_eq_biUnion (G : Type*) [Group G] {V : Set (FreeGroup ℕ)} (hV : V.Nonempty) :
    wordValueSet G V = ⋃ v ∈ V, Group.wordValues G v :=
  let ⟨v, hv⟩ := hV; Set.insert_eq_of_mem (Set.mem_biUnion hv (Group.one_mem_wordValues G v))
/-- `wordValueSet G V` is closed under conjugation `c * x * c⁻¹`. -/
theorem conj_mem_wordValueSet {G : Type*} [Group G] {V : Set (FreeGroup ℕ)} {x : G} (hx : x ∈
    wordValueSet G V) (c : G) : c * x * c⁻¹ ∈ wordValueSet G V := by
  rcases hx with rfl | hx
  · simp
  · rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, hxv⟩
    exact Set.mem_insert_of_mem 1 (Set.mem_biUnion hv (Group.conj_mem_wordValues hxv c))
/-- Group homomorphisms map `wordValueSet G V` into `wordValueSet H V`. -/
theorem image_wordValueSet_subset {G H : Type*} [Group G] [Group H] (φ : G →* H) (V : Set
    (FreeGroup ℕ)) : φ '' wordValueSet G V ⊆ wordValueSet H V := by
  rintro _ ⟨x, hx, rfl⟩; rcases mem_wordValueSet_iff.mp hx with rfl | ⟨v, hv, hxv⟩
  · simp
  · exact Set.mem_insert_of_mem 1 (Set.mem_biUnion hv (Group.map_wordValues_le φ v ⟨x, hxv, rfl⟩))
/-- Surjective group homomorphisms map `wordValueSet G V` onto `wordValueSet H V`. -/
theorem image_wordValueSet_of_surjective {G H : Type*} [Group G] [Group H] (φ : G →* H) (hφ :
    Function.Surjective φ) (V : Set (FreeGroup ℕ)) : φ '' wordValueSet G V = wordValueSet H V := by
  refine Set.Subset.antisymm (image_wordValueSet_subset φ V) fun y hy ↦ ?_
  rcases mem_wordValueSet_iff.mp hy with rfl | ⟨v, hv, hyv⟩
  · exact ⟨1, one_mem_wordValueSet G V, map_one φ⟩
  · rw [← Group.map_wordValues_of_surjective φ hφ v] at hyv
    rcases hyv with ⟨x, hxv, rfl⟩
    exact ⟨x, Set.mem_insert_of_mem 1 (Set.mem_biUnion hv hxv), rfl⟩
/-- The subgroup generated by `wordValueSet G V` coincides with `Group.verbalSubgroup G V`. -/
theorem closure_wordValueSet_eq_verbalSubgroup (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) :
    Subgroup.closure (wordValueSet G V) = Group.verbalSubgroup G V := by
  rw [wordValueSet_def, Subgroup.closure_insert_one, Group.verbalSubgroup_eq_closure]; rfl
/-- For normal `R`, the normal closure of `wordValueSet F V ∩ R` equals its plain closure. -/
theorem normalClosure_wordValueSet_inter_eq_closure {F : Type*} [Group F] (V : Set (FreeGroup ℕ))
    (R : Subgroup F) [hR : R.Normal] : Subgroup.normalClosure (wordValueSet F V ∩ (R : Set F)) =
    Subgroup.closure (wordValueSet F V ∩ (R : Set F)) := by
  rw [Subgroup.normalClosure]; congr 1
  refine Set.Subset.antisymm (fun y hy ↦ ?_) Group.subset_conjugatesOfSet
  rcases Group.mem_conjugatesOfSet_iff.mp hy with ⟨x, ⟨hxV, hxR⟩, hconj⟩
  rcases isConj_iff.mp hconj with ⟨c, rfl⟩
  exact ⟨conj_mem_wordValueSet hxV c, hR.conj_mem x hxR c⟩
/-- For normal `R`, `Subgroup.closure (wordValueSet F V ∩ R)` is normal in `F`. -/
instance instNormalClosureWordValueSetInter {F : Type*} [Group F] (V : Set (FreeGroup ℕ)) (R :
    Subgroup F) [R.Normal] : (Subgroup.closure (wordValueSet F V ∩ (R : Set F))).Normal := by
  rw [← normalClosure_wordValueSet_inter_eq_closure]; infer_instance
/-- Composition $u \circ v$ of words in `FreeGroup ℕ` with inner block arity `t`. -/
def compWord (t : ℕ) (u v : FreeGroup ℕ) : FreeGroup ℕ :=
  FreeGroup.lift (fun i ↦ FreeGroup.lift (fun j ↦ FreeGroup.of (i * t + j)) v) u
/-- Definitional unfolding of `compWord`. -/
theorem compWord_def (t : ℕ) (u v : FreeGroup ℕ) : compWord t u v = FreeGroup.lift (fun i ↦
    FreeGroup.lift (fun j ↦ FreeGroup.of (i * t + j)) v) u := by rfl
/-- Evaluates `compWord t u v` on `g : ℕ → G` via block evaluations of `v`. -/
@[simp, grind =] theorem evalWord_compWord {G : Type*} [Group G] (t : ℕ) (u v : FreeGroup ℕ) (g : ℕ
    → G) : FreeGroup.evalWord (compWord t u v) g = FreeGroup.evalWord u (fun i ↦ FreeGroup.evalWord
    v (fun j ↦ g (i * t + j))) := by
  have houter : (FreeGroup.lift g).comp
      (FreeGroup.lift (fun i ↦ FreeGroup.lift (fun j ↦ FreeGroup.of (i * t + j)) v)) =
      FreeGroup.lift (fun i ↦ FreeGroup.evalWord v (fun j ↦ g (i * t + j))) := by
    ext i; simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact DFunLike.congr_fun (by ext j; simp :
      (FreeGroup.lift g).comp (FreeGroup.lift (fun j ↦ FreeGroup.of (i * t + j))) =
        FreeGroup.lift (fun j ↦ g (i * t + j))) v
  exact DFunLike.congr_fun houter u
/-- The 2-variable commutator word `[x₀, x₁]` in `FreeGroup ℕ` defining the abelian variety. -/
def abelianWord : FreeGroup ℕ := commElem (FreeGroup.of 0) (FreeGroup.of 1)
/-- Definitional unfolding of `abelianWord`. -/
theorem abelianWord_def : abelianWord = commElem (FreeGroup.of 0) (FreeGroup.of 1) := by rfl
/-- Evaluates `abelianWord` on `g : ℕ → G` as `commElem (g 0) (g 1)`. -/
@[simp, grind =] theorem evalWord_abelianWord {G : Type*} [Group G] (g : ℕ → G) :
    FreeGroup.evalWord abelianWord g = commElem (g 0) (g 1) := by simp [abelianWord]
/-- The verbal subgroup generated by `abelianWord` in `G` equals `_root_.commutator G`. -/
theorem verbalSubgroup_singleton_abelianWord (G : Type*) [Group G] : Group.verbalSubgroup G
    {abelianWord} = _root_.commutator G := by
  rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, commutator_eq_closure]; congr 1
  ext z; simp only [Group.mem_wordValues_iff, evalWord_abelianWord, mem_commutatorSet_iff]
  exact ⟨fun ⟨g, h⟩ ↦ ⟨(g 0)⁻¹, (g 1)⁻¹, (commElem_eq_commutatorElement_inv _ _).symm.trans h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨fun i ↦ if i = 0 then x⁻¹ else y⁻¹,
      by simpa using (commutatorElement_eq_commElem_inv x y).symm.trans h⟩⟩
/-- The `(c + 1)`-variable left-normed commutator word defining nilpotency of class at most `c`. -/
def nilpotentWordNat : ℕ → FreeGroup ℕ
  | 0 => FreeGroup.of 0
  | c + 1 => commElem (nilpotentWordNat c) (FreeGroup.of (c + 1))
/-- Base case of `nilpotentWordNat` at `0`. -/
@[simp, grind =] theorem nilpotentWordNat_zero : nilpotentWordNat 0 = FreeGroup.of 0 := by rfl
/-- Recursive step of `nilpotentWordNat` at `c + 1`. -/
theorem nilpotentWordNat_succ (c : ℕ) : nilpotentWordNat (c + 1) = commElem (nilpotentWordNat c)
    (FreeGroup.of (c + 1)) := by rfl
/-- Evaluates `nilpotentWordNat (c + 1)` as `commElem` of `nilpotentWordNat c` and `g (c + 1)`. -/
@[simp, grind =] theorem evalWord_nilpotentWordNat_succ {G : Type*} [Group G] (c : ℕ) (g : ℕ → G) :
    FreeGroup.evalWord (nilpotentWordNat (c + 1)) g = commElem (FreeGroup.evalWord
    (nilpotentWordNat c) g) (g (c + 1)) := by simp [nilpotentWordNat]
private theorem evalWord_nilpotentWordNat_congr_lt {G : Type*} [Group G] :
    ∀ (c : ℕ) {g₁ g₂ : ℕ → G}, (∀ i < c + 1, g₁ i = g₂ i) →
      FreeGroup.evalWord (nilpotentWordNat c) g₁ = FreeGroup.evalWord (nilpotentWordNat c) g₂
  | 0, _, _, h => by simpa using h 0 Nat.one_pos
  | c + 1, _, _, h => by
    rw [evalWord_nilpotentWordNat_succ, evalWord_nilpotentWordNat_succ,
      evalWord_nilpotentWordNat_congr_lt c (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h (c + 1) (Nat.lt_succ_self (c + 1))]
/-- The verbal subgroup generated by `nilpotentWordNat c` equals `(⊤ : Subgroup
G).lowerCentralSeries c`. -/
theorem verbalSubgroup_singleton_nilpotentWordNat (G : Type*) [Group G] (c : ℕ) :
    Group.verbalSubgroup G {nilpotentWordNat c} = (⊤ : Subgroup G).lowerCentralSeries c := by
  induction c generalizing G with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, eq_top_iff]; intro x _
    simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (nilpotentWordNat 0))
      (fun _ ↦ x)
  | succ c ih =>
    refine le_antisymm ?_ ?_
    · rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩; rw [evalWord_nilpotentWordNat_succ, Subgroup.lowerCentralSeries_succ, ← ih]
      exact commElem_mem_commutator
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton _) g) (Subgroup.mem_top _)
    · let N := Group.verbalSubgroup G {nilpotentWordNat (c + 1)}; let Q := G ⧸ N
      have hQsat : Group.SatisfiesIdentity Q (nilpotentWordNat (c + 1)) :=
        Group.satisfiesIdentitySet_quotient_verbalSubgroup G {nilpotentWordNat (c + 1)} _
          (Set.mem_singleton _)
      have hcenter : Group.verbalSubgroup Q {nilpotentWordNat c} ≤ Subgroup.center Q := by
        rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_center_iff]; intro y
        have hg' := hQsat (Function.update g (c + 1) y)
        have hcongr : FreeGroup.evalWord (nilpotentWordNat c) (Function.update g (c + 1) y) =
            FreeGroup.evalWord (nilpotentWordNat c) g :=
          evalWord_nilpotentWordNat_congr_lt c fun i hi ↦ by simp [Nat.ne_of_lt hi]
        rw [evalWord_nilpotentWordNat_succ, hcongr, Function.update_self,
          commElem_eq_one_iff_mul_comm] at hg'
        exact hg'.symm
      rw [ih Q] at hcenter
      have hmap : ((⊤ : Subgroup G).lowerCentralSeries (c + 1)).map (QuotientGroup.mk' N) = ⊥ := by
        rw [Subgroup.map_lowerCentralSeries,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
          (⊤ : Subgroup Q).lowerCentralSeries_succ_eq_bot hcenter]
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
/-- Total variable arity `(c₁ + 1) * ⋯ * (cₜ + 1)` of `polynilpotentWord cs`. -/
def polynilpotentArity : List ℕ → ℕ
  | [] => 1
  | c :: cs => (c + 1) * polynilpotentArity cs
/-- Iterated composite `nilpotentWordNat c₁ ∘ ⋯ ∘ nilpotentWordNat cₜ` in distinct variables. -/
def polynilpotentWord : List ℕ → FreeGroup ℕ
  | [] => FreeGroup.of 0
  | c :: cs => compWord (polynilpotentArity cs) (nilpotentWordNat c) (polynilpotentWord cs)
/-- Base case of `polynilpotentWord` on `[]`. -/
@[simp, grind =] theorem polynilpotentWord_nil : polynilpotentWord [] = FreeGroup.of 0 := by rfl
/-- Recursive step of `polynilpotentWord` on `c :: cs`. -/
theorem polynilpotentWord_cons (c : ℕ) (cs : List ℕ) : polynilpotentWord (c :: cs) = compWord
    (polynilpotentArity cs) (nilpotentWordNat c) (polynilpotentWord cs) := by rfl
/-- Inductive derivation witnessing that `w : FreeGroup ℕ` is an outer commutator word with exact
variable support `S : Finset ℕ`. -/
inductive IsOuterCommWordOn : Finset ℕ → FreeGroup ℕ → Prop where
  | of (i : ℕ) : IsOuterCommWordOn {i} (FreeGroup.of i)
  | comm {S₁ S₂ : Finset ℕ} {u v : FreeGroup ℕ}
      (hdisj : Disjoint S₁ S₂) (hu : IsOuterCommWordOn S₁ u) (hv : IsOuterCommWordOn S₂ v) :
      IsOuterCommWordOn (S₁ ∪ S₂) (commElem u v)
/-- Predicate stating that `w : FreeGroup ℕ` is an outer commutator word. -/
def IsOuterCommWord (w : FreeGroup ℕ) : Prop := ∃ S : Finset ℕ, IsOuterCommWordOn S w
/-- Definitional unfolding of `IsOuterCommWord`. -/
theorem isOuterCommWord_def (w : FreeGroup ℕ) : IsOuterCommWord w = ∃ S : Finset ℕ,
    IsOuterCommWordOn S w := by rfl
/-- Predicate stating that `w` is an outer commutator word supported on indices `< r`. -/
def IsOuterCommWordIn (r : ℕ) (w : FreeGroup ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, i < r) ∧ IsOuterCommWordOn S w
/-- Definitional unfolding of `IsOuterCommWordIn`. -/
theorem isOuterCommWordIn_def (r : ℕ) (w : FreeGroup ℕ) : IsOuterCommWordIn r w = ∃ S : Finset ℕ,
    (∀ i ∈ S, i < r) ∧ IsOuterCommWordOn S w := by rfl
/-- Predicate stating that every word in `V` is an outer commutator word. -/
def IsOuterCommWordSet (V : Set (FreeGroup ℕ)) : Prop := ∀ v ∈ V, IsOuterCommWord v
/-- Definitional unfolding of `IsOuterCommWordSet`. -/
theorem isOuterCommWordSet_def (V : Set (FreeGroup ℕ)) : IsOuterCommWordSet V = ∀ v ∈ V,
    IsOuterCommWord v := by rfl
/-- The support of any outer commutator word is nonempty. -/
theorem IsOuterCommWordOn.nonempty {S : Finset ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordOn S w) :
    S.Nonempty := by
  induction hw with
  | of i => exact Finset.singleton_nonempty i
  | comm _ _ _ ihu _ => exact ihu.mono Finset.subset_union_left
/-- Evaluating `w` with `IsOuterCommWordOn S w` depends only on `i ∈ S`. -/
theorem IsOuterCommWordOn.evalWord_congr {G : Type*} [Group G] {S : Finset ℕ} {w : FreeGroup ℕ} (hw
    : IsOuterCommWordOn S w) {g₁ g₂ : ℕ → G} (h : ∀ i ∈ S, g₁ i = g₂ i) : FreeGroup.evalWord w g₁ =
    FreeGroup.evalWord w g₂ := by
  induction hw with
  | of i => simpa using h i (Finset.mem_singleton_self i)
  | comm _ _ _ ihu ihv =>
    simp only [evalWord_commElem]
    rw [ihu (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ihv (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
/-- Evaluating `w` with `IsOuterCommWordIn r w` depends only on `i < r`. -/
theorem IsOuterCommWordIn.evalWord_congr_lt {G : Type*} [Group G] {r : ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordIn r w) {g₁ g₂ : ℕ → G} (h : ∀ i < r, g₁ i = g₂ i) : FreeGroup.evalWord w g₁ =
    FreeGroup.evalWord w g₂ :=
  let ⟨_, hSr, hSw⟩ := hw; hSw.evalWord_congr fun i hi ↦ h i (hSr i hi)
/-- Every `IsOuterCommWordIn r w` is an `IsOuterCommWord w`. -/
theorem IsOuterCommWordIn.isOuterCommWord {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) :
    IsOuterCommWord w := let ⟨S, _, hSw⟩ := hw; ⟨S, hSw⟩
/-- If every variable in `S` takes values in a normal subgroup `N`, then `evalWord w g ∈ N`. -/
theorem IsOuterCommWordOn.evalWord_mem_normal {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {S
    : Finset ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordOn S w) {g : ℕ → G} (hg : ∀ i ∈ S, g i ∈ N)
    : FreeGroup.evalWord w g ∈ N := by
  induction hw with
  | of i => simpa using hg i (Finset.mem_singleton_self i)
  | comm _ _ _ ihu _ =>
    rw [evalWord_commElem]
    exact commElem_mem_normal_left (ihu fun i hi ↦ hg i (Finset.mem_union_left _ hi)) _
/-- For disjoint outer commutator words `u` and `v`, `commElem x y` of a `u`-value and a `v`-value
is a value of `commElem u v`. -/
theorem IsOuterCommWordOn.commElem_mem_wordValues {G : Type*} [Group G] {S₁ S₂ : Finset ℕ} {u v :
    FreeGroup ℕ} (hdisj : Disjoint S₁ S₂) (hu : IsOuterCommWordOn S₁ u) (hv : IsOuterCommWordOn S₂
    v) {x y : G} (hx : x ∈ Group.wordValues G u) (hy : y ∈ Group.wordValues G v) : commElem x y ∈
    Group.wordValues G (commElem u v) := by
  rcases hx with ⟨g₁, rfl⟩; rcases hy with ⟨g₂, rfl⟩
  let g : ℕ → G := fun i ↦ if i ∈ S₁ then g₁ i else g₂ i
  have hu_eq : FreeGroup.evalWord u g = FreeGroup.evalWord u g₁ :=
    hu.evalWord_congr fun i hi ↦ by simp [g, hi]
  have hv_eq : FreeGroup.evalWord v g = FreeGroup.evalWord v g₂ :=
    hv.evalWord_congr fun i hi ↦ by simp [g, Finset.disjoint_left.mp hdisj.symm hi]
  exact ⟨g, by rw [evalWord_commElem, hu_eq, hv_eq]⟩
/-- For any outer commutator word `w` with support `S`, `Group.wordValues G w` is closed under
inversion. -/
theorem IsOuterCommWordOn.inv_mem_wordValues {G : Type*} [Group G] {S : Finset ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordOn S w) {x : G} (hx : x ∈ Group.wordValues G w) : x⁻¹ ∈ Group.wordValues G
    w := by
  induction hw generalizing x with
  | of _ => exact ⟨fun _ ↦ x⁻¹, by simp⟩
  | @comm S₁ S₂ u v hdisj hu hv ihu _ =>
    rcases hx with ⟨g, rfl⟩; rw [evalWord_commElem, inv_commElem_eq_conjElem]
    have hcomm := IsOuterCommWordOn.commElem_mem_wordValues hdisj hu hv (ihu ⟨g, rfl⟩) ⟨g, rfl⟩
    simpa [conjElem_def] using Group.conj_mem_wordValues hcomm (FreeGroup.evalWord u g)⁻¹
/-- For any outer commutator word `w`, `Group.wordValues G w` is closed under inversion. -/
theorem IsOuterCommWord.inv_mem_wordValues {G : Type*} [Group G] {w : FreeGroup ℕ} (hw :
    IsOuterCommWord w) {x : G} (hx : x ∈ Group.wordValues G w) : x⁻¹ ∈ Group.wordValues G w :=
  let ⟨_, hSw⟩ := hw; hSw.inv_mem_wordValues hx
/-- For disjoint outer commutator words `u` and `v`, `verbalSubgroup G {commElem u v}` equals
`⁅Group.verbalSubgroup G {u}, Group.verbalSubgroup G {v}⁆`. -/
theorem IsOuterCommWordOn.verbalSubgroup_commElem {G : Type*} [Group G] {S₁ S₂ : Finset ℕ} {u v :
    FreeGroup ℕ} (hdisj : Disjoint S₁ S₂) (hu : IsOuterCommWordOn S₁ u) (hv : IsOuterCommWordOn S₂
    v) : Group.verbalSubgroup G {commElem u v} = ⁅Group.verbalSubgroup G {u}, Group.verbalSubgroup
    G {v}⁆ := by
  refine le_antisymm ?_ ?_
  · rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩; rw [evalWord_commElem]
    exact commElem_mem_commutator (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u) g)
      (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton v) g)
  · let N := Group.verbalSubgroup G {commElem u v}; let π := QuotientGroup.mk' N
    have hsat : Group.SatisfiesIdentity (G ⧸ N) (commElem u v) :=
      Group.satisfiesIdentitySet_quotient_verbalSubgroup G {commElem u v} _ (Set.mem_singleton _)
    have hbot : ⁅Group.verbalSubgroup (G ⧸ N) {u}, Group.verbalSubgroup (G ⧸ N) {v}⁆ = ⊥ := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer,
        Group.verbalSubgroup_singleton_eq_closure_wordValues (G ⧸ N) v,
        Subgroup.centralizer_closure,
        Group.verbalSubgroup_singleton_eq_closure_wordValues (G ⧸ N) u, Subgroup.closure_le]
      rintro _ ⟨g₁, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; rintro _ ⟨g₂, rfl⟩
      rcases IsOuterCommWordOn.commElem_mem_wordValues hdisj hu hv ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ with ⟨g, hg⟩
      exact (commElem_eq_one_iff_mul_comm.mp (hg ▸ hsat g)).symm
    have hmap : ⁅Group.verbalSubgroup G {u}, Group.verbalSubgroup G {v}⁆.map π = ⊥ := by
      rw [Subgroup.map_commutator,
        Group.map_verbalSubgroup_of_surjective π (QuotientGroup.mk'_surjective N),
        Group.map_verbalSubgroup_of_surjective π (QuotientGroup.mk'_surjective N), hbot]
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
private theorem IsOuterCommWordOn.map_of_injOn {S : Finset ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordOn S w) {f : ℕ → ℕ} (hf : Set.InjOn f S) : IsOuterCommWordOn (S.image f)
    (FreeGroup.lift (FreeGroup.of ∘ f) w) := by
  induction hw with
  | of i => simpa using IsOuterCommWordOn.of (f i)
  | @comm S₁ S₂ _ _ hdisj _ _ ihu ihv =>
    rw [Finset.image_union, map_commElem]
    refine .comm (Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_)
      (ihu (hf.mono Finset.subset_union_left)) (ihv (hf.mono Finset.subset_union_right))
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, hfx⟩
    exact Finset.disjoint_left.mp hdisj hx₁
      (hf (Finset.mem_union_left _ hx₁) (Finset.mem_union_right _ hx₂) hfx.symm ▸ hx₂)
/-- `abelianWord` is an outer commutator word. -/
theorem IsOuterCommWord.isOuterCommWord_abelianWord : IsOuterCommWord abelianWord :=
  ⟨{0} ∪ {1}, .comm (by simp) (.of 0) (.of 1)⟩
/-- `nilpotentWordNat c` is an outer commutator word supported in `< c + 1`. -/
theorem isOuterCommWordIn_nilpotentWordNat (c : ℕ) : IsOuterCommWordIn (c + 1) (nilpotentWordNat c)
    := by
  induction c with
  | zero => exact ⟨{0}, by simp, .of 0⟩
  | succ c ih =>
    obtain ⟨S, hSc, hSw⟩ := ih
    refine ⟨S ∪ {c + 1}, fun i hi ↦ ?_,
      .comm (Finset.disjoint_singleton_right.mpr fun h ↦ (hSc _ h).ne rfl) hSw (.of (c + 1))⟩
    rcases Finset.mem_union.mp hi with hiS | hi1
    · exact Nat.lt_succ_of_lt (hSc i hiS)
    · exact Finset.mem_singleton.mp hi1 ▸ Nat.lt_succ_self (c + 1)
/-- `nilpotentWordNat c` is an outer commutator word for every `c : ℕ`. -/
theorem isOuterCommWord_nilpotentWordNat (c : ℕ) : IsOuterCommWord (nilpotentWordNat c) :=
  (isOuterCommWordIn_nilpotentWordNat c).isOuterCommWord
/-- Composition of outer commutator words in `< s` and `< t` lies in `< s * t`. -/
theorem isOuterCommWordIn_compWord {s t : ℕ} {u v : FreeGroup ℕ} (hu : IsOuterCommWordIn s u) (hv :
    IsOuterCommWordIn t v) : IsOuterCommWordIn (s * t) (compWord t u v) := by
  obtain ⟨S₁, hS₁, huOn⟩ := hu; obtain ⟨S₂, hS₂, hvOn⟩ := hv; obtain ⟨j₀, hj₀⟩ := hvOn.nonempty
  have ht_pos : 0 < t := Nat.zero_lt_of_lt (hS₂ j₀ hj₀)
  have hcomp_on : ∀ {A : Finset ℕ} {w : FreeGroup ℕ}, IsOuterCommWordOn A w →
      IsOuterCommWordOn (A.biUnion fun i ↦ S₂.image (fun j ↦ i * t + j)) (compWord t w v) := by
    intro A w hw; induction hw with
    | of i =>
      rw [Finset.singleton_biUnion, compWord_def, FreeGroup.lift_apply_of]
      exact hvOn.map_of_injOn fun _ _ _ _ h ↦ Nat.add_left_cancel h
    | @comm A₁ A₂ _ _ hdisj _ _ ih₁ ih₂ =>
      rw [Finset.union_biUnion, compWord_def, map_commElem, ← compWord_def, ← compWord_def]
      refine .comm (Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_) ih₁ ih₂
      rcases Finset.mem_biUnion.mp hk₁ with ⟨i₁, hi₁, hk₁'⟩
      rcases Finset.mem_image.mp hk₁' with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_biUnion.mp hk₂ with ⟨i₂, hi₂, hk₂'⟩
      rcases Finset.mem_image.mp hk₂' with ⟨j₂, hj₂, heq⟩
      have hd₁ : (i₁ * t + j₁) / t = i₁ := by
        rw [mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt (hS₂ j₁ hj₁), add_zero]
      have hd₂ : (i₂ * t + j₂) / t = i₂ := by
        rw [mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt (hS₂ j₂ hj₂), add_zero]
      exact Finset.disjoint_left.mp hdisj hi₁ ((hd₁.symm.trans (heq ▸ hd₂)) ▸ hi₂)
  refine ⟨S₁.biUnion fun i ↦ S₂.image (fun j ↦ i * t + j), fun k hk ↦ ?_, hcomp_on huOn⟩
  rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hk'⟩
  rcases Finset.mem_image.mp hk' with ⟨j, hj, rfl⟩
  calc
    i * t + j < i * t + t := Nat.add_lt_add_left (hS₂ j hj) (i * t)
    _ = (i + 1) * t := (Nat.succ_mul i t).symm
    _ ≤ s * t := Nat.mul_le_mul_right t (hS₁ i hi)
/-- Composition of an outer commutator word `u` with `IsOuterCommWordIn t v` is an outer commutator
word. -/
theorem isOuterCommWord_compWord {t : ℕ} {u v : FreeGroup ℕ} (hu : IsOuterCommWord u) (hv :
    IsOuterCommWordIn t v) : IsOuterCommWord (compWord t u v) :=
  let ⟨S, hSu⟩ := hu
  (isOuterCommWordIn_compWord
    ⟨S, fun _ hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hSu⟩ hv).isOuterCommWord
/-- `polynilpotentWord cs` is an outer commutator word for every `cs : List ℕ`. -/
theorem isOuterCommWord_polynilpotentWord (cs : List ℕ) : IsOuterCommWord (polynilpotentWord cs) :=
    by
  suffices h : IsOuterCommWordIn (polynilpotentArity cs) (polynilpotentWord cs) from
    h.isOuterCommWord
  induction cs with
  | nil => exact ⟨{0}, by simp [polynilpotentArity], .of 0⟩
  | cons c cs ih => exact isOuterCommWordIn_compWord (isOuterCommWordIn_nilpotentWordNat c) ih
/-- Every outer commutator word with `2 ≤ S.card` vanishes identically on any `CommGroup`. -/
theorem IsOuterCommWordOn.satisfiesIdentity_of_card_ge_two {S : Finset ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordOn S w) (hcard : 2 ≤ S.card) (G : Type*) [CommGroup G] : Group.SatisfiesIdentity
    G w := by
  cases hw with
  | of _ => simp at hcard
  | comm _ _ _ =>
    intro g; rw [evalWord_commElem, commElem_eq_one_iff_commute]; exact Commute.all _ _
/-- The center-by-center-by-$w$ word `[[w, x_r], x_{r+1}]` in `FreeGroup ℕ`. -/
def centerByCenterWord (r : ℕ) (w : FreeGroup ℕ) : FreeGroup ℕ :=
  commElem (commElem w (FreeGroup.of r)) (FreeGroup.of (r + 1))
/-- Definitional unfolding of `centerByCenterWord`. -/
theorem centerByCenterWord_def (r : ℕ) (w : FreeGroup ℕ) : centerByCenterWord r w = commElem
    (commElem w (FreeGroup.of r)) (FreeGroup.of (r + 1)) := by rfl
/-- Evaluates `centerByCenterWord r w` on `g : ℕ → G`. -/
@[simp, grind =] theorem evalWord_centerByCenterWord {G : Type*} [Group G] (r : ℕ) (w : FreeGroup
    ℕ) (g : ℕ → G) : FreeGroup.evalWord (centerByCenterWord r w) g = commElem (commElem
    (FreeGroup.evalWord w g) (g r)) (g (r + 1)) := by simp [centerByCenterWord]
/-- If `IsOuterCommWordIn r w`, then `centerByCenterWord r w` is an outer commutator word on a
support `T` with `2 ≤ T.card` and `∀ i ∈ T, i < r + 2`. -/
theorem IsOuterCommWordIn.card_ge_two_centerByCenterWord {r : ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordIn r w) : ∃ T : Finset ℕ, 2 ≤ T.card ∧ (∀ i ∈ T, i < r + 2) ∧ IsOuterCommWordOn
    T (centerByCenterWord r w) := by
  obtain ⟨S, hSr, hSw⟩ := hw
  have hd₁ : Disjoint S {r} := Finset.disjoint_singleton_right.mpr fun h ↦ (hSr r h).ne rfl
  have hd₂ : Disjoint (S ∪ {r}) {r + 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton]
    rintro (h | h); · exact ((hSr (r + 1) h).trans (Nat.lt_succ_self r)).ne rfl
    · omega
  refine ⟨(S ∪ {r}) ∪ {r + 1}, ?_, ?_, .comm hd₂ (.comm hd₁ hSw (.of r)) (.of (r + 1))⟩
  · have hsub : ({r, r + 1} : Finset ℕ) ⊆ (S ∪ {r}) ∪ {r + 1} := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · rw [Finset.mem_singleton.mp hx']; simp
    exact Finset.card_pair (by omega : r ≠ r + 1) ▸ Finset.card_le_card hsub
  · intro i hi; simp only [Finset.mem_union, Finset.mem_singleton] at hi
    rcases hi with (hiS | rfl) | rfl
    · have := hSr i hiS; omega
    · omega
    · omega
/-- If `IsOuterCommWordIn r w`, then `IsOuterCommWord (centerByCenterWord r w)`. -/
theorem IsOuterCommWordIn.isOuterCommWord_centerByCenterWord {r : ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordIn r w) : IsOuterCommWord (centerByCenterWord r w) :=
  let ⟨T, _, _, hTw⟩ := hw.card_ge_two_centerByCenterWord; ⟨T, hTw⟩
/-- Every commutative group satisfies `centerByCenterWord r w`. -/
theorem satisfiesIdentity_centerByCenterWord_of_commGroup (G : Type*) [CommGroup G] (r : ℕ) (w :
    FreeGroup ℕ) : Group.SatisfiesIdentity G (centerByCenterWord r w) := by
  intro g; rw [evalWord_centerByCenterWord, commElem_eq_one_iff_commute]; exact Commute.all _ _
/-- Whenever `w` depends only on variables `< r` in `G`, `verbalSubgroup G {centerByCenterWord r
w}` equals `⁅⁅Group.verbalSubgroup G {w}, ⊤⁆, ⊤⁆`. -/
theorem verbalSubgroup_centerByCenterWord (G : Type*) [Group G] (r : ℕ) (w : FreeGroup ℕ) (hw : ∀
    g₁ g₂ : ℕ → G, (∀ i < r, g₁ i = g₂ i) → FreeGroup.evalWord w g₁ = FreeGroup.evalWord w g₂) :
    Group.verbalSubgroup G {centerByCenterWord r w} = ⁅⁅Group.verbalSubgroup G {w}, (⊤ : Subgroup
    G)⁆, (⊤ : Subgroup G)⁆ := by
  refine le_antisymm ?_ ?_
  · rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩; rw [evalWord_centerByCenterWord]
    exact commElem_mem_commutator (commElem_mem_commutator
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) g) (Subgroup.mem_top _))
      (Subgroup.mem_top _)
  · let N := Group.verbalSubgroup G {centerByCenterWord r w}
    let Q₁ := G ⧸ N; let π₁ := QuotientGroup.mk' N
    let Z₁ := Subgroup.center Q₁; let Q₂ := Q₁ ⧸ Z₁; let π₂ := QuotientGroup.mk' Z₁
    have hmemN : ∀ (g : ℕ → G) (x y : G),
        commElem (commElem (FreeGroup.evalWord w g) x) y ∈ N := fun g x y ↦ by
      let g' := Function.update (Function.update g r x) (r + 1) y
      have hwg : FreeGroup.evalWord w g' = FreeGroup.evalWord w g := hw g' g fun i hi ↦ by
        simp [g', show i ≠ r + 1 by omega, show i ≠ r by omega]
      have hval : FreeGroup.evalWord (centerByCenterWord r w) g' =
          commElem (commElem (FreeGroup.evalWord w g) x) y := by simp [g', hwg]
      exact hval ▸ Group.evalWord_mem_verbalSubgroup (Set.mem_singleton _) g'
    have hZ₁ : ∀ (g : ℕ → G) (x : G),
        commElem (π₁ (FreeGroup.evalWord w g)) (π₁ x) ∈ Z₁ := fun g x ↦ by
      rw [Subgroup.mem_center_iff]; intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N q
      have h1 : π₁ (commElem (commElem (FreeGroup.evalWord w g) x) y) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hmemN g x y)
      rw [map_commElem, map_commElem, commElem_eq_one_iff_mul_comm] at h1; exact h1.symm
    have hZ₂ : ((Group.verbalSubgroup G {w}).map π₁).map π₂ ≤ Subgroup.center Q₂ := by
      rw [Subgroup.map_map, Group.verbalSubgroup_singleton_eq_closure_wordValues G w,
        MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_center_iff]; intro q₂
      obtain ⟨q₁, rfl⟩ := QuotientGroup.mk'_surjective Z₁ q₂
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q₁
      have h2 : π₂ (commElem (π₁ (FreeGroup.evalWord w g)) (π₁ x)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hZ₁ g x)
      rw [map_commElem, commElem_eq_one_iff_mul_comm] at h2; exact h2.symm
    have hmap₂ : ⁅(Group.verbalSubgroup G {w}).map π₁, (⊤ : Subgroup Q₁)⁆.map π₂ = ⊥ := by
      rw [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Z₁),
        Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hZ₂]
    have hleZ₁ : ⁅(Group.verbalSubgroup G {w}).map π₁, (⊤ : Subgroup Q₁)⁆ ≤ Z₁ := by
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap₂
    have hmap₁ : ⁅⁅Group.verbalSubgroup G {w}, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆.map π₁ = ⊥ := by
      rw [Subgroup.map_commutator, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
        Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hleZ₁]
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap₁
/-- Specialization of `verbalSubgroup_centerByCenterWord` to `IsOuterCommWordIn r w`. -/
theorem IsOuterCommWordIn.verbalSubgroup_centerByCenterWord {r : ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordIn r w) (G : Type*) [Group G] : Group.verbalSubgroup G {centerByCenterWord r w}
    = ⁅⁅Group.verbalSubgroup G {w}, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ :=
  Papers.arxiv_2303_05765.verbalSubgroup_centerByCenterWord G r w fun _ _ h ↦
    hw.evalWord_congr_lt h
end WordsAndOuterCommutators

/-! ### 3. Marginal Subgroups and Outer-Commutator Master Theorems -/

section MarginalSubgroups
/-- P. Hall's marginal subgroup $V^*(G)$ associated to a set of words `V : Set (FreeGroup ℕ)`. -/
def marginalSubgroup (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) : Subgroup G where
  carrier := {x : G | ∀ v ∈ V, ∀ (i : ℕ) (g : ℕ → G),
    FreeGroup.evalWord v (Function.update g i (g i * x)) = FreeGroup.evalWord v g}
  one_mem' := by intro v _ i g; simp
  mul_mem' := by
    intro x y hx hy v hv i g; have h1 := hy v hv i (Function.update g i (g i * x))
    simp only [Function.update_self, Function.update_idem, mul_assoc] at h1
    exact h1.trans (hx v hv i g)
  inv_mem' := by
    intro x hx v hv i g; have h1 := hx v hv i (Function.update g i (g i * x⁻¹))
    have hupd : Function.update (Function.update g i (g i * x⁻¹)) i
        (Function.update g i (g i * x⁻¹) i * x) = g := by ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd] at h1; exact h1.symm
/-- Definitional carrier characterization of `marginalSubgroup`. -/
theorem marginalSubgroup_def (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) : (marginalSubgroup G V
    : Set G) = {x : G | ∀ v ∈ V, ∀ (i : ℕ) (g : ℕ → G), FreeGroup.evalWord v (Function.update g i
    (g i * x)) = FreeGroup.evalWord v g} := by rfl
/-- Membership characterization for `marginalSubgroup G V`. -/
@[simp, grind =] theorem mem_marginalSubgroup_iff {G : Type*} [Group G] {V : Set (FreeGroup ℕ)} {x
    : G} : x ∈ marginalSubgroup G V ↔ ∀ v ∈ V, ∀ (i : ℕ) (g : ℕ → G), FreeGroup.evalWord v
    (Function.update g i (g i * x)) = FreeGroup.evalWord v g := Iff.rfl
/-- Every marginal subgroup `marginalSubgroup G V` is normal in `G`. -/
instance instNormalMarginalSubgroup (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) :
    (marginalSubgroup G V).Normal := by
  refine ⟨fun x hx c ↦ mem_marginalSubgroup_iff.mpr fun v hv i g ↦ ?_⟩
  let φ : G →* G := (MulAut.conj c⁻¹).toMonoidHom; apply (MulAut.conj c⁻¹).injective
  change φ (FreeGroup.evalWord v (Function.update g i (g i * (c * x * c⁻¹)))) =
    φ (FreeGroup.evalWord v g)
  rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hcomp : φ ∘ Function.update g i (g i * (c * x * c⁻¹)) =
      Function.update (φ ∘ g) i ((φ ∘ g) i * x) := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.comp_apply, Function.update_self, φ, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]; group
    · simp [hj]
  rw [hcomp]; exact hx v hv i (φ ∘ g)
private theorem exists_finset_evalWord_congr (w : FreeGroup ℕ) : ∃ S : Finset ℕ, ∀ {H : Type*}
    [Group H] (g₁ g₂ : ℕ → H), (∀ i ∈ S, g₁ i = g₂ i) → FreeGroup.evalWord w g₁ =
    FreeGroup.evalWord w g₂ := by
  induction w with
  | one => exact ⟨∅, fun _ _ _ ↦ by simp⟩
  | of i => exact ⟨{i}, fun _ _ h ↦ by simpa using h i (Finset.mem_singleton_self i)⟩
  | inv_of _ ih => obtain ⟨S, hS⟩ := ih; exact ⟨S, fun g₁ g₂ h ↦ by simp [hS g₁ g₂ h]⟩
  | mul _ _ ihu ihv =>
    obtain ⟨S₁, hS₁⟩ := ihu; obtain ⟨S₂, hS₂⟩ := ihv
    exact ⟨S₁ ∪ S₂, fun g₁ g₂ h ↦ by
      simp only [FreeGroup.evalWord_mul]
      rw [hS₁ g₁ g₂ fun i hi ↦ h i (Finset.mem_union_left _ hi),
        hS₂ g₁ g₂ fun i hi ↦ h i (Finset.mem_union_right _ hi)]⟩
/-- Evaluating any `v ∈ V` is invariant under coordinatewise perturbations modulo `marginalSubgroup
G V`. -/
theorem evalWord_congr_mod_marginalSubgroup {G : Type*} [Group G] {V : Set (FreeGroup ℕ)} {v :
    FreeGroup ℕ} (hv : v ∈ V) {g₁ g₂ : ℕ → G} (hmod : ∀ i : ℕ, (g₁ i)⁻¹ * g₂ i ∈ marginalSubgroup G
    V) : FreeGroup.evalWord v g₁ = FreeGroup.evalWord v g₂ := by
  obtain ⟨S, hS⟩ := exists_finset_evalWord_congr v
  have hstep : ∀ T : Finset ℕ,
      FreeGroup.evalWord v (fun j ↦ if j ∈ T then g₂ j else g₁ j) = FreeGroup.evalWord v g₁ := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      let hT : ℕ → G := fun j ↦ if j ∈ T then g₂ j else g₁ j
      have hupd : (fun j ↦ if j ∈ insert a T then g₂ j else g₁ j) =
          Function.update hT a (hT a * ((g₁ a)⁻¹ * g₂ a)) := by
        ext j; by_cases hja : j = a
        · subst hja; simp [hT, ha]
        · simp [hT, hja]
      rw [hupd, (hmod a) v hv a hT, ih]
  exact (hstep S).symm.trans (hS _ _ fun j hj ↦ by simp [hj])
/-- `marginalSubgroup G V` is antitone in `V`. -/
theorem marginalSubgroup_anti {G : Type*} [Group G] {V₁ V₂ : Set (FreeGroup ℕ)} (h : V₁ ⊆ V₂) :
    marginalSubgroup G V₂ ≤ marginalSubgroup G V₁ := fun _ hx v hv i g ↦ hx v (h hv) i g
/-- The marginal subgroup of `insert w V` equals `marginalSubgroup G {w} ⊓ marginalSubgroup G V`. -/
theorem marginalSubgroup_insert (G : Type*) [Group G] (w : FreeGroup ℕ) (V : Set (FreeGroup ℕ)) :
    marginalSubgroup G (insert w V) = marginalSubgroup G {w} ⊓ marginalSubgroup G V := by
  ext x; simp [forall_eq_or_imp]
/-- The verbal subgroup of `insert w V` equals `Group.verbalSubgroup G {w} ⊔ Group.verbalSubgroup G
V`. -/
theorem verbalSubgroup_insert (G : Type*) [Group G] (w : FreeGroup ℕ) (V : Set (FreeGroup ℕ)) :
    Group.verbalSubgroup G (insert w V) = Group.verbalSubgroup G {w} ⊔ Group.verbalSubgroup G V :=
    by
  rw [← Set.singleton_union, Group.verbalSubgroup_eq_closure, Group.verbalSubgroup_eq_closure,
    Group.verbalSubgroup_eq_closure, Set.biUnion_union, Subgroup.closure_union]
/-- Surjective homomorphisms map `marginalSubgroup G V` into `marginalSubgroup H V`. -/
theorem map_marginalSubgroup_le_of_surjective {G H : Type*} [Group G] [Group H] (φ : G →* H) (hφ :
    Function.Surjective φ) (V : Set (FreeGroup ℕ)) : (marginalSubgroup G V).map φ ≤
    marginalSubgroup H V := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_marginalSubgroup_iff]; intro v hv i q
  choose g hg using fun k ↦ hφ (q k)
  have hcomp : φ ∘ g = q := funext hg
  have hupd : Function.update q i (q i * φ x) = φ ∘ Function.update g i (g i * x) := by
    ext j; by_cases hj : j = i <;> simp [hj, hg]
  rw [hupd, ← FreeGroup.map_evalWord, hx v hv i g, FreeGroup.map_evalWord, hcomp]
/-- When `N` is normal and `N ≤ marginalSubgroup G V`, the preimage in `G` of `(marginalSubgroup G
V).map (QuotientGroup.mk' N)` equals `marginalSubgroup G V`. -/
theorem comap_mk'_map_marginalSubgroup_eq {G : Type*} [Group G] {V : Set (FreeGroup ℕ)} {N :
    Subgroup G} [N.Normal] (hN : N ≤ marginalSubgroup G V) : ((marginalSubgroup G V).map
    (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = marginalSubgroup G V := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hN]
/-- If `φ : G →* H` is surjective and `φ.ker ⊓ Group.verbalSubgroup G V = ⊥`, then
`(marginalSubgroup H V).comap φ = marginalSubgroup G V`. -/
theorem comap_marginalSubgroup_of_surjective_of_ker_inf_verbalSubgroup_eq_bot {G H : Type*} [Group
    G] [Group H] (φ : G →* H) (hφ : Function.Surjective φ) (V : Set (FreeGroup ℕ)) (hker : φ.ker ⊓
    Group.verbalSubgroup G V = ⊥) : (marginalSubgroup H V).comap φ = marginalSubgroup G V := by
  refine le_antisymm (fun x hx ↦ mem_marginalSubgroup_iff.mpr fun v hv i g ↦ ?_)
    (Subgroup.map_le_iff_le_comap.mp (map_marginalSubgroup_le_of_surjective φ hφ V))
  let u₁ := FreeGroup.evalWord v (Function.update g i (g i * x)); let u₂ := FreeGroup.evalWord v g
  have hφeq : φ u₁ = φ u₂ := by
    dsimp only [u₁, u₂]; rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    have hupd : φ ∘ Function.update g i (g i * x) =
        Function.update (φ ∘ g) i ((φ ∘ g) i * φ x) := by ext j; by_cases hj : j = i <;> simp [hj]
    rw [hupd]; exact hx v hv i (φ ∘ g)
  have hmem_ker : u₂⁻¹ * u₁ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hφeq, inv_mul_cancel]
  have hmem_verb : u₂⁻¹ * u₁ ∈ Group.verbalSubgroup G V := (Group.verbalSubgroup G V).mul_mem
      ((Group.verbalSubgroup G V).inv_mem (Group.evalWord_mem_verbalSubgroup hv g))
      (Group.evalWord_mem_verbalSubgroup hv _)
  exact (inv_mul_eq_one.mp
    (Subgroup.mem_bot.mp (hker ▸ Subgroup.mem_inf.mpr ⟨hmem_ker, hmem_verb⟩))).symm
/-- Subgroup inheritance: `(marginalSubgroup G V).subgroupOf B ≤ marginalSubgroup B V` for every
subgroup `B ≤ G`. -/
theorem subgroupOf_marginalSubgroup_le (G : Type*) [Group G] (V : Set (FreeGroup ℕ)) (B : Subgroup
    G) : (marginalSubgroup G V).subgroupOf B ≤ marginalSubgroup B V := by
  intro x hx; rw [mem_marginalSubgroup_iff]; intro v hv i g
  apply B.subtype_injective; rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hupd : B.subtype ∘ Function.update g i (g i * x) =
      Function.update (B.subtype ∘ g) i ((B.subtype ∘ g) i * (x : G)) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hupd]; exact hx v hv i (B.subtype ∘ g)
/-- **Mutual Centralization of Verbal and Marginal Subgroups**: `⁅Group.verbalSubgroup G V,
marginalSubgroup G V⁆ = ⊥`. -/
theorem commutator_verbalSubgroup_marginalSubgroup_eq_bot (G : Type*) [Group G] (V : Set (FreeGroup
    ℕ)) : ⁅Group.verbalSubgroup G V, marginalSubgroup G V⁆ = ⊥ := by
  rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer,
    ← closure_wordValueSet_eq_verbalSubgroup, Subgroup.centralizer_closure]
  intro a ha; rw [Subgroup.mem_centralizer_iff]; intro w hw
  rcases mem_wordValueSet_iff.mp hw with rfl | ⟨v, hv, g, rfl⟩
  · simp
  · let φ : G →* G := (MulAut.conj a).toMonoidHom
    have hconj : a * FreeGroup.evalWord v g * a⁻¹ = FreeGroup.evalWord v g := by
      change φ (FreeGroup.evalWord v g) = FreeGroup.evalWord v g; rw [FreeGroup.map_evalWord]
      refine (evalWord_congr_mod_marginalSubgroup hv fun i ↦ ?_).symm
      change (g i)⁻¹ * (a * g i * a⁻¹) ∈ marginalSubgroup G V
      have heq : (g i)⁻¹ * (a * g i * a⁻¹) = ((g i)⁻¹ * a * ((g i)⁻¹)⁻¹) * a⁻¹ := by group
      rw [heq]; exact (marginalSubgroup G V).mul_mem
        ((instNormalMarginalSubgroup G V).conj_mem a ha (g i)⁻¹)
        ((marginalSubgroup G V).inv_mem ha)
    calc
      FreeGroup.evalWord v g * a = (a * FreeGroup.evalWord v g * a⁻¹) * a := by rw [hconj]
      _ = a * FreeGroup.evalWord v g := by group
/-- The marginal subgroup of `{abelianWord}` in `G` equals `Subgroup.center G`. -/
theorem marginalSubgroup_singleton_abelianWord (G : Type*) [Group G] : marginalSubgroup G
    {abelianWord} = Subgroup.center G := by
  ext x; simp only [mem_marginalSubgroup_iff, Set.forall_mem_singleton, Subgroup.mem_center_iff]
  refine ⟨fun hx y ↦ ?_, fun hx i g ↦ ?_⟩
  · have h := hx 0 (fun j ↦ if j = 0 then 1 else y)
    simp only [evalWord_abelianWord, Function.update_self, one_mul,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), ite_true, commElem_one_left] at h
    simpa using (commElem_eq_one_iff_mul_comm.mp h).symm
  · simp only [evalWord_abelianWord]
    by_cases hi0 : i = 0
    · subst hi0; simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      rw [commElem_mul_left, commElem_eq_one_iff_mul_comm.mpr (hx (g 1)).symm, mul_one,
        conjElem_eq_self_of_commute (hx _)]
    · by_cases hi1 : i = 1
      · subst hi1; simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        rw [commElem_mul_right, commElem_eq_one_iff_mul_comm.mpr (hx (g 0)), one_mul,
          conjElem_eq_self_of_commute (hx _)]
      · simp [Function.update_of_ne (Ne.symm hi0), Function.update_of_ne (Ne.symm hi1)]
private theorem normal_centralizer_of_normal {G : Type*} [Group G] (K : Subgroup G) [hK : K.Normal]
    : (Subgroup.centralizer (K : Set G)).Normal := by
  refine ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun k hk ↦ ?_⟩
  have hgk : g⁻¹ * k * g ∈ K := by simpa using hK.conj_mem k hk g⁻¹
  have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * k * g) hgk
  calc
    k * (g * c * g⁻¹) = g * ((g⁻¹ * k * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * k * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * c * g⁻¹) * k := by group
private theorem inv_mul_mem_of_mk'_eq {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {x y : G}
    (h : QuotientGroup.mk' N x = QuotientGroup.mk' N y) : x⁻¹ * y ∈ N := by
  rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' N (x⁻¹ * y) = 1
  rw [map_mul, map_inv, h, inv_mul_cancel]
private theorem commElem_mul_right_centralizer {G : Type*} [Group G] {K : Subgroup G} [K.Normal] (y
    : G) {c z : G} (hc : c ∈ Subgroup.centralizer (K : Set G)) (hz : z ∈ K) : commElem (y * c) z =
    commElem y z := by
  have hyz_mem : commElem y z ∈ K := commElem_mem_normal_right y hz
  have hcz : commElem c z = 1 :=
    commElem_eq_one_iff_mul_comm.mpr (Subgroup.mem_centralizer_iff.mp hc z hz).symm
  rw [commElem_mul_left, hcz, mul_one,
    conjElem_eq_self_of_commute (Subgroup.mem_centralizer_iff.mp hc _ hyz_mem)]
private theorem commElem_mul_left_centralizer {G : Type*} [Group G] {K : Subgroup G} [K.Normal] {x
    : G} (hx : x ∈ K) (y : G) {c : G} (hc : c ∈ Subgroup.centralizer (K : Set G)) : commElem x (y *
    c) = commElem x y :=
  inv_injective <| by rw [inv_commElem, inv_commElem]; exact commElem_mul_right_centralizer y hc hx
private theorem quotient_centralizer_wordValues_disjoint {E : Type*} [Group E] {S₁ S₂ : Finset ℕ}
    {u₁ u₂ : FreeGroup ℕ} (hS : Disjoint S₁ S₂) (hu₁ : IsOuterCommWordOn S₁ u₁) (hu₂ :
    IsOuterCommWordOn S₂ u₂) (N₁ N₂ : Subgroup E) [N₁.Normal] [N₂.Normal] (hdisj : ∀ x ∈ N₁ ⊓ N₂, x
    ∈ Group.wordValues E (commElem u₁ u₂) → x = 1) :
    let C₂ := Subgroup.centralizer (Group.verbalSubgroup E {u₂} : Set E)
    have : C₂.Normal := normal_centralizer_of_normal (Group.verbalSubgroup E {u₂})
    let π := QuotientGroup.mk' C₂
    ∀ q ∈ N₁.map π ⊓ N₂.map π, q ∈ Group.wordValues (E ⧸ C₂) u₁ → q = 1 := by
  intro C₂ _ π q ⟨⟨n₁, hn₁, hπ₁⟩, ⟨n₂, hn₂, hπ₂⟩⟩ hqu₁
  rw [← Group.map_wordValues_of_surjective π (QuotientGroup.mk'_surjective C₂) u₁] at hqu₁
  rcases hqu₁ with ⟨y₁, hy₁, hyπ⟩
  have hc₁ : y₁⁻¹ * n₁ ∈ C₂ := inv_mul_mem_of_mk'_eq (hyπ.trans hπ₁.symm)
  have hc₂ : n₂⁻¹ * n₁ ∈ C₂ := inv_mul_mem_of_mk'_eq (hπ₂.trans hπ₁.symm)
  have hn₁C₂ : n₁ ∈ C₂ := by
    change n₁ ∈ Subgroup.centralizer (Group.verbalSubgroup E {u₂} : Set E)
    rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.centralizer_closure,
      Subgroup.mem_centralizer_iff]
    rintro _ ⟨gz₂, rfl⟩; let z := FreeGroup.evalWord u₂ gz₂
    have hz_verb := Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₂) gz₂
    have hmem₂ : commElem n₁ z ∈ N₂ := by
      have heq : commElem n₁ z = commElem n₂ z := by
        conv_lhs => rw [← mul_inv_cancel_left n₂ n₁]
        exact commElem_mul_right_centralizer n₂ hc₂ hz_verb
      exact heq ▸ commElem_mem_normal_left hn₂ z
    have hval : commElem n₁ z ∈ Group.wordValues E (commElem u₁ u₂) := by
      have heq : commElem n₁ z = commElem y₁ z := by
        conv_lhs => rw [← mul_inv_cancel_left y₁ n₁]
        exact commElem_mul_right_centralizer y₁ hc₁ hz_verb
      exact heq ▸ IsOuterCommWordOn.commElem_mem_wordValues hS hu₁ hu₂ hy₁ ⟨gz₂, rfl⟩
    exact (commElem_eq_one_iff_mul_comm.mp
      (hdisj _ ⟨commElem_mem_normal_left hn₁ z, hmem₂⟩ hval)).symm
  exact hπ₁ ▸ (QuotientGroup.eq_one_iff n₁).mpr hn₁C₂
private theorem comm_marginal_step_left.{v} {H : Type v} [Group H] {S₁ S₂ : Finset ℕ} {u₁ u₂ :
    FreeGroup ℕ} (hdisj : Disjoint S₁ S₂) (hu₁ : IsOuterCommWordOn S₁ u₁) (hu₂ : IsOuterCommWordOn
    S₂ u₂) (ihu₁ : ∀ {Q : Type v} [Group Q] (B : Subgroup Q) [B.Normal], (∀ x ∈ B, x ∈
    Group.wordValues Q u₁ → x = 1) → B ≤ marginalSubgroup Q {u₁}) (A : Subgroup H) [A.Normal] (hA :
    ∀ x ∈ A, x ∈ Group.wordValues H (commElem u₁ u₂) → x = 1) {a : H} (ha : a ∈ A) {i : ℕ} (hi : i
    ∈ S₁) (g : ℕ → H) : FreeGroup.evalWord (commElem u₁ u₂) (Function.update g i (g i * a)) =
    FreeGroup.evalWord (commElem u₁ u₂) g := by
  let C₂ := Subgroup.centralizer (Group.verbalSubgroup H {u₂} : Set H)
  have _ : C₂.Normal := normal_centralizer_of_normal (Group.verbalSubgroup H {u₂})
  let π := QuotientGroup.mk' C₂
  have hAbar : ∀ q ∈ A.map π, q ∈ Group.wordValues (H ⧸ C₂) u₁ → q = 1 := fun q hq ↦
    quotient_centralizer_wordValues_disjoint hdisj hu₁ hu₂ A A (fun x hx ↦ hA x hx.1) q ⟨hq, hq⟩
  have hπa : π a ∈ marginalSubgroup (H ⧸ C₂) {u₁} :=
    ihu₁ (A.map π) hAbar (Subgroup.mem_map_of_mem π ha)
  let g' := Function.update g i (g i * a)
  have hπeq : π (FreeGroup.evalWord u₁ g') = π (FreeGroup.evalWord u₁ g) := by
    rw [FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    have hupd : π ∘ g' = Function.update (π ∘ g) i ((π ∘ g) i * π a) := by
      ext j; by_cases hj : j = i <;> simp [g', hj]
    rw [hupd]; exact hπa u₁ (Set.mem_singleton u₁) i (π ∘ g)
  have hu₂_eq : FreeGroup.evalWord u₂ g' = FreeGroup.evalWord u₂ g :=
    hu₂.evalWord_congr fun j hj ↦
      Function.update_of_ne (fun (hji : j = i) ↦ Finset.disjoint_left.mp hdisj hi (hji ▸ hj)) _ g
  rw [evalWord_commElem, evalWord_commElem, hu₂_eq,
    ← mul_inv_cancel_left (FreeGroup.evalWord u₁ g) (FreeGroup.evalWord u₁ g')]
  exact commElem_mul_right_centralizer _ (inv_mul_mem_of_mk'_eq hπeq.symm)
    (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₂) g)
/-- **Outer-Commutator Marginality Theorem (Single Word)**: if `A` is normal in `H` and meets
`Group.wordValues H v` only at `1`, then `A ≤ marginalSubgroup H {v}`. -/
theorem IsOuterCommWordOn.normal_le_marginalSubgroup_singleton {H : Type*} [Group H] {S : Finset ℕ}
    {v : FreeGroup ℕ} (hv : IsOuterCommWordOn S v) (A : Subgroup H) [A.Normal] (hdisj : ∀ x ∈ A, x
    ∈ Group.wordValues H v → x = 1) : A ≤ marginalSubgroup H {v} := by
  induction hv generalizing H with
  | of j =>
    intro a ha
    exact (hdisj a ha ⟨fun _ ↦ a, by simp⟩) ▸ (marginalSubgroup H {FreeGroup.of j}).one_mem
  | @comm S₁ S₂ u₁ u₂ hS hu₁ hu₂ ihu₁ ihu₂ =>
    intro a ha; rw [mem_marginalSubgroup_iff]; intro w hw i g; rw [Set.mem_singleton_iff.mp hw]
    by_cases hi₁ : i ∈ S₁
    · exact comm_marginal_step_left hS hu₁ hu₂ (@ihu₁) A hdisj ha hi₁ g
    · by_cases hi₂ : i ∈ S₂
      · have hdisj_rev : ∀ x ∈ A, x ∈ Group.wordValues H (commElem u₂ u₁) → x = 1 := by
          rintro x hxA ⟨h, rfl⟩
          exact inv_eq_one.mp (hdisj _ (A.inv_mem hxA)
            ⟨h, by rw [evalWord_commElem, evalWord_commElem, inv_commElem]⟩)
        apply inv_injective
        simpa only [evalWord_commElem, inv_commElem] using
          comm_marginal_step_left hS.symm hu₂ hu₁ (@ihu₂) A hdisj_rev ha hi₂ g
      · refine (IsOuterCommWordOn.comm hS hu₁ hu₂).evalWord_congr fun j hj ↦ ?_
        rcases Finset.mem_union.mp hj with hj₁ | hj₂
        · exact Function.update_of_ne (fun (hji : j = i) ↦ hi₁ (hji ▸ hj₁)) _ g
        · exact Function.update_of_ne (fun (hji : j = i) ↦ hi₂ (hji ▸ hj₂)) _ g
/-- **Master Theorem 1 (Outer-Commutator Marginality Criterion)**: for any set `V` of outer
commutator words and normal subgroup `A` of `H`, if `A ∩ wordValueSet H V = {1}`, then `A ≤
marginalSubgroup H V`. -/
theorem normal_le_marginalSubgroup_of_disjoint_wordValueSet {H : Type*} [Group H] {V : Set
    (FreeGroup ℕ)} (hV : IsOuterCommWordSet V) (A : Subgroup H) [A.Normal] (hdisj : ∀ x ∈ A, x ∈
    wordValueSet H V → x = 1) : A ≤ marginalSubgroup H V := by
  intro a ha; rw [mem_marginalSubgroup_iff]; intro v hv i g; obtain ⟨_, hSv⟩ := hV v hv
  exact (hSv.normal_le_marginalSubgroup_singleton A fun x hxA hxv ↦
    hdisj x hxA (Set.mem_insert_of_mem 1 (Set.mem_biUnion hv hxv))) ha v (Set.mem_singleton v) i g
private theorem mul_evalWord_and_swap_mod_centralizer.{v} {E : Type v} [Group E] {S₁ S₂ : Finset ℕ}
    {u₁ u₂ : FreeGroup ℕ} (hS : Disjoint S₁ S₂) (hu₁ : IsOuterCommWordOn S₁ u₁) (hu₂ :
    IsOuterCommWordOn S₂ u₂) (ihu₁ : ∀ {Q : Type v} [Group Q] (M₁ M₂ : Subgroup Q) [M₁.Normal]
    [M₂.Normal], (∀ x ∈ M₁ ⊓ M₂, x ∈ Group.wordValues Q u₁ → x = 1) → ∀ {c d : ℕ → Q}, (∀ i, c i ∈
    M₁) → (∀ i, d i ∈ M₂) → FreeGroup.evalWord u₁ (fun i ↦ c i * d i) = FreeGroup.evalWord u₁ c *
    FreeGroup.evalWord u₁ d) (N₁ N₂ : Subgroup E) [N₁.Normal] [N₂.Normal] (hdisj : ∀ x ∈ N₁ ⊓ N₂, x
    ∈ Group.wordValues E (commElem u₁ u₂) → x = 1) {a b : ℕ → E} (ha : ∀ i, a i ∈ N₁) (hb : ∀ i, b
    i ∈ N₂) :
    let C₂ := Subgroup.centralizer (Group.verbalSubgroup E {u₂} : Set E)
    have : C₂.Normal := normal_centralizer_of_normal (Group.verbalSubgroup E {u₂})
    let π := QuotientGroup.mk' C₂
    π (FreeGroup.evalWord u₁ (fun i ↦ a i * b i)) =
      π (FreeGroup.evalWord u₁ a * FreeGroup.evalWord u₁ b) ∧
      π (FreeGroup.evalWord u₁ a * FreeGroup.evalWord u₁ b) =
        π (FreeGroup.evalWord u₁ b * FreeGroup.evalWord u₁ a) := by
  intro C₂ _ π; have hQ₂ := quotient_centralizer_wordValues_disjoint hS hu₁ hu₂ N₁ N₂ hdisj
  have hab : π (FreeGroup.evalWord u₁ (fun i ↦ a i * b i)) =
      π (FreeGroup.evalWord u₁ a * FreeGroup.evalWord u₁ b) := by
    rw [FreeGroup.map_evalWord, map_mul, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    exact ihu₁ (N₁.map π) (N₂.map π) hQ₂ (fun i ↦ Subgroup.mem_map_of_mem π (ha i))
      (fun i ↦ Subgroup.mem_map_of_mem π (hb i))
  have hba : π (FreeGroup.evalWord u₁ (fun i ↦ b i * a i)) =
      π (FreeGroup.evalWord u₁ b * FreeGroup.evalWord u₁ a) := by
    rw [FreeGroup.map_evalWord, map_mul, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    exact ihu₁ (N₂.map π) (N₁.map π) (fun q hq ↦ hQ₂ q ⟨hq.2, hq.1⟩)
      (fun i ↦ Subgroup.mem_map_of_mem π (hb i)) (fun i ↦ Subgroup.mem_map_of_mem π (ha i))
  have hmarg := hu₁.normal_le_marginalSubgroup_singleton (N₁.map π ⊓ N₂.map π) hQ₂
  refine ⟨hab, ?_⟩
  rw [← hab, ← hba, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  refine (evalWord_congr_mod_marginalSubgroup (Set.mem_singleton u₁) fun i ↦ hmarg ?_).symm
  change (π (b i * a i))⁻¹ * π (a i * b i) ∈ N₁.map π ⊓ N₂.map π; rw [← map_inv, ← map_mul]
  have heq : (b i * a i)⁻¹ * (a i * b i) = commElem (a i) (b i) := by rw [commElem_def]; group
  rw [heq]; exact ⟨Subgroup.mem_map_of_mem π (commElem_mem_normal_left (ha i) _),
    Subgroup.mem_map_of_mem π (commElem_mem_normal_right _ (hb i))⟩
/-- **Master Theorem 2 (Multiplicativity of Outer Commutator Words Across Normal Subgroups)**: if
`N₁` and `N₂` are normal subgroups of `E` whose intersection meets `Group.wordValues E w` only at
`1`, then `evalWord w (a * b) = evalWord w a * evalWord w b` for all `a : ℕ → N₁` and `b : ℕ → N₂`.
-/
theorem IsOuterCommWordOn.evalWord_mul_of_normal_inf_wordValues_eq_bot {E : Type*} [Group E] {S :
    Finset ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordOn S w) (N₁ N₂ : Subgroup E) [N₁.Normal]
    [N₂.Normal] (hdisj : ∀ x ∈ N₁ ⊓ N₂, x ∈ Group.wordValues E w → x = 1) {a b : ℕ → E} (ha : ∀ i,
    a i ∈ N₁) (hb : ∀ i, b i ∈ N₂) : FreeGroup.evalWord w (fun i ↦ a i * b i) = FreeGroup.evalWord
    w a * FreeGroup.evalWord w b := by
  induction hw generalizing E with
  | of _ => simp
  | @comm S₁ S₂ u₁ u₂ hS hu₁ hu₂ ihu₁ ihu₂ =>
    let K₁ := Group.verbalSubgroup E {u₁}; let K₂ := Group.verbalSubgroup E {u₂}
    let C₁ := Subgroup.centralizer (K₁ : Set E); let C₂ := Subgroup.centralizer (K₂ : Set E)
    have _ : C₁.Normal := normal_centralizer_of_normal K₁
    have _ : C₂.Normal := normal_centralizer_of_normal K₂; let π₁ := QuotientGroup.mk' C₁
    have hdisj_rev : ∀ x ∈ N₁ ⊓ N₂, x ∈ Group.wordValues E (commElem u₂ u₁) → x = 1 := by
      rintro x hx ⟨g, rfl⟩
      exact inv_eq_one.mp (hdisj _ ((N₁ ⊓ N₂).inv_mem hx)
        ⟨g, by rw [evalWord_commElem, evalWord_commElem, inv_commElem]⟩)
    obtain ⟨hπ₂_ab, hπ₂_swap⟩ :=
      mul_evalWord_and_swap_mod_centralizer hS hu₁ hu₂ (@ihu₁) N₁ N₂ hdisj ha hb
    obtain ⟨hπ₁_ab, hπ₁_swap⟩ :=
      mul_evalWord_and_swap_mod_centralizer hS.symm hu₂ hu₁ (@ihu₂) N₁ N₂ hdisj_rev ha hb
    let x₁ := FreeGroup.evalWord u₁ a; let x₂ := FreeGroup.evalWord u₁ b
    let y₁ := FreeGroup.evalWord u₂ a; let y₂ := FreeGroup.evalWord u₂ b
    have hcross₁₂ : commElem x₁ y₂ = 1 := hdisj _
      ⟨commElem_mem_normal_left (hu₁.evalWord_mem_normal fun i _ ↦ ha i) y₂,
        commElem_mem_normal_right x₁ (hu₂.evalWord_mem_normal fun i _ ↦ hb i)⟩
      (IsOuterCommWordOn.commElem_mem_wordValues hS hu₁ hu₂ ⟨a, rfl⟩ ⟨b, rfl⟩)
    have hcross₂₁ : commElem x₂ y₁ = 1 := hdisj _
      ⟨commElem_mem_normal_right x₂ (hu₂.evalWord_mem_normal fun i _ ↦ ha i),
        commElem_mem_normal_left (hu₁.evalWord_mem_normal fun i _ ↦ hb i) y₁⟩
      (IsOuterCommWordOn.commElem_mem_wordValues hS hu₁ hu₂ ⟨b, rfl⟩ ⟨a, rfl⟩)
    have hx₁₂K₁ : x₁ * x₂ ∈ K₁ :=
      K₁.mul_mem (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₁) a)
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₁) b)
    have hstepA : commElem (FreeGroup.evalWord u₁ (fun i ↦ a i * b i))
        (FreeGroup.evalWord u₂ (fun i ↦ a i * b i)) =
        commElem (x₁ * x₂) (FreeGroup.evalWord u₂ (fun i ↦ a i * b i)) := by
      conv_lhs => rw [← mul_inv_cancel_left (x₁ * x₂) (FreeGroup.evalWord u₁ (fun i ↦ a i * b i))]
      exact commElem_mul_right_centralizer (x₁ * x₂) (inv_mul_mem_of_mk'_eq hπ₂_ab.symm)
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₂) _)
    have hstepB : commElem (x₁ * x₂) (FreeGroup.evalWord u₂ (fun i ↦ a i * b i)) =
        commElem (x₁ * x₂) (y₂ * y₁) := by
      conv_lhs => rw [← mul_inv_cancel_left (y₂ * y₁) (FreeGroup.evalWord u₂ (fun i ↦ a i * b i))]
      exact commElem_mul_left_centralizer hx₁₂K₁ (y₂ * y₁)
        (inv_mul_mem_of_mk'_eq (hπ₁_swap.symm.trans hπ₁_ab.symm))
    have hterm₁ : commElem (x₁ * x₂) y₁ = commElem x₁ y₁ := by
      calc
        commElem (x₁ * x₂) y₁ = commElem ((x₂ * x₁) * ((x₂ * x₁)⁻¹ * (x₁ * x₂))) y₁ := by
          rw [mul_inv_cancel_left]
        _ = commElem (x₂ * x₁) y₁ := commElem_mul_right_centralizer (x₂ * x₁)
            (inv_mul_mem_of_mk'_eq hπ₂_swap.symm)
            (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₂) a)
        _ = commElem x₁ y₁ := by rw [commElem_mul_left, hcross₂₁, conjElem_one_left, one_mul]
    have hy_conjC₁ : y₂⁻¹ * conjElem y₂ y₁ ∈ C₁ := inv_mul_mem_of_mk'_eq <| by
      rw [conjElem_def, map_mul, map_mul, map_inv]
      calc
        π₁ y₂ = (π₁ y₁)⁻¹ * π₁ (y₁ * y₂) := by simp
        _ = (π₁ y₁)⁻¹ * π₁ (y₂ * y₁) := by rw [hπ₁_swap]
        _ = (π₁ y₁)⁻¹ * π₁ y₂ * π₁ y₁ := by simp [mul_assoc]
    have hterm₂ : conjElem (commElem (x₁ * x₂) y₂) y₁ = commElem x₂ y₂ := by
      rw [commElem_mul_left x₁ x₂ y₂, hcross₁₂, conjElem_one_left, one_mul, conjElem_commElem,
        conjElem_eq_self_of_commute (commElem_eq_one_iff_commute.mp hcross₂₁),
        ← mul_inv_cancel_left y₂ (conjElem y₂ y₁)]
      exact commElem_mul_left_centralizer
        (Group.evalWord_mem_verbalSubgroup (Set.mem_singleton u₁) b) y₂ hy_conjC₁
    simp only [evalWord_commElem]; rw [hstepA, hstepB, commElem_mul_right, hterm₁, hterm₂]
/-- Wrapper for `IsOuterCommWordOn.evalWord_mul_of_normal_inf_wordValues_eq_bot` on
`IsOuterCommWord w`. -/
theorem evalWord_mul_of_normal_inf_wordValues_eq_bot {E : Type*} [Group E] {w : FreeGroup ℕ} (hw :
    IsOuterCommWord w) (N₁ N₂ : Subgroup E) [N₁.Normal] [N₂.Normal] (hdisj : ∀ x ∈ N₁ ⊓ N₂, x ∈
    Group.wordValues E w → x = 1) {a b : ℕ → E} (ha : ∀ i, a i ∈ N₁) (hb : ∀ i, b i ∈ N₂) :
    FreeGroup.evalWord w (fun i ↦ a i * b i) = FreeGroup.evalWord w a * FreeGroup.evalWord w b :=
  let ⟨_, hSw⟩ := hw; hSw.evalWord_mul_of_normal_inf_wordValues_eq_bot N₁ N₂ hdisj ha hb
end MarginalSubgroups

/-! ### 4. Schur–Baer Varieties, Schur's Theorem, and Baer's Theorem -/

section SchurBaer
universe u
/-- A variety defined by `V : Set (FreeGroup ℕ)` has the *Schur–Baer property* (at universe `u`) if
finiteness of `G ⧸ marginalSubgroup G V` implies finiteness of `Group.verbalSubgroup G V` with
order dividing a power of `Nat.card (G ⧸ marginalSubgroup G V)`. -/
def IsSchurBaerVariety (V : Set (FreeGroup ℕ)) : Prop :=
  ∀ (G : Type u) [Group G], Finite (G ⧸ marginalSubgroup G V) → Finite (Group.verbalSubgroup G V) ∧
      ∃ k : ℕ, Nat.card (Group.verbalSubgroup G V) ∣ Nat.card (G ⧸ marginalSubgroup G V) ^ k
/-- Definitional unfolding of `IsSchurBaerVariety`. -/
theorem isSchurBaerVariety_def (V : Set (FreeGroup ℕ)) : IsSchurBaerVariety.{u} V = (∀ (G : Type u)
    [Group G], Finite (G ⧸ marginalSubgroup G V) → Finite (Group.verbalSubgroup G V) ∧ ∃ k : ℕ,
    Nat.card (Group.verbalSubgroup G V) ∣ Nat.card (G ⧸ marginalSubgroup G V) ^ k) := by rfl
/-- **Schur's Theorem**: if `G ⧸ Subgroup.center G` is finite, then `_root_.commutator G` is finite
of cardinality dividing a power of `Nat.card (G ⧸ Subgroup.center G)`. -/
theorem schur_commutator_finite_and_card_dvd {G : Type u} [Group G] (hfin : Finite (G ⧸
    Subgroup.center G)) : Finite ↥(_root_.commutator G) ∧ ∃ k : ℕ, Nat.card ↥(_root_.commutator G)
    ∣ Nat.card (G ⧸ Subgroup.center G) ^ k := by
  refine ⟨inferInstance, ⟨(Subgroup.center G).index ^ 3 + 1, ?_⟩⟩
  rw [← Subgroup.index_eq_card]; exact Subgroup.card_commutator_dvd_index_center_pow_cube_add_one
/-- **Schur's Theorem (Varietal Form)**: `{abelianWord}` defines a Schur–Baer variety. -/
theorem isSchurBaerVariety_abelianWord : IsSchurBaerVariety.{u} {abelianWord} := by
  intro G _ hfin
  let eQ : G ⧸ marginalSubgroup G {abelianWord} ≃* G ⧸ Subgroup.center G :=
    QuotientGroup.quotientMulEquivOfEq (marginalSubgroup_singleton_abelianWord G)
  obtain ⟨hfinC, k, hk⟩ := schur_commutator_finite_and_card_dvd (Finite.of_equiv _ eQ.toEquiv)
  have heqV := verbalSubgroup_singleton_abelianWord G
  refine ⟨heqV ▸ hfinC, k, ?_⟩; rw [heqV, Nat.card_congr eQ.toEquiv]; exact hk
private theorem finite_and_card_dvd_of_normal_quotient {M : Type*} [Group M] (N : Subgroup M)
    (hN : Finite N) (hQ : Finite (M ⧸ N)) : Finite M ∧ Nat.card M = Nat.card N *
    Nat.card (M ⧸ N) :=
  have hfi : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  ⟨(Subgroup.finite_iff_finite_and_finiteIndex N).mpr ⟨hN, hfi⟩,
    by rw [← Subgroup.index_eq_card, N.card_mul_index]⟩
private theorem pow_card_quotient_mem_normal {M : Type*} [Group M] (N : Subgroup M) [N.Normal]
    [Finite (M ⧸ N)] (x : M) : x ^ Nat.card (M ⧸ N) ∈ N := by
  cases nonempty_fintype (M ⧸ N)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← Fintype.card_eq_nat_card]
  exact pow_card_eq_one
private theorem finite_and_card_dvd_of_ker_le {A B C : Type*} [Group A] [Group B] [Group C] [Finite
    B] (f : A →* B) (g : A →* C) (hg : Function.Surjective g) (hle : f.ker ≤ g.ker) : Finite C ∧
    Nat.card C ∣ Nat.card B := by
  let liftHom : A ⧸ f.ker →* C := QuotientGroup.lift f.ker g hle
  have hsurj : Function.Surjective liftHom := fun c ↦
    let ⟨a, ha⟩ := hg c; ⟨QuotientGroup.mk a, ha⟩
  have _ : Finite (A ⧸ f.ker) :=
    Finite.of_equiv f.range (QuotientGroup.quotientKerEquivRange f).symm.toEquiv
  refine ⟨Finite.of_surjective liftHom hsurj, (Subgroup.card_dvd_of_surjective hsurj).trans ?_⟩
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  exact Subgroup.card_subgroup_dvd_card f.range
/-- **Baer's Mutual Commutator Theorem**: if `H₁` and `H₂` are normal subgroups of `G` with finite
centralizer quotients `H₁ ⧸ (C_G(H₂) ⊓ H₁)` of order `m₁` and `H₂ ⧸ (C_G(H₁) ⊓ H₂)` of order `m₂`,
then `⁅H₁, H₂⁆` is finite of order dividing a power of `m₁ * m₂`. -/
theorem baer_commutator_finite_and_card_dvd {G : Type u} [Group G] (H₁ H₂ : Subgroup G) [H₁.Normal]
    [H₂.Normal] (h₁ : Finite (H₁ ⧸ (Subgroup.centralizer (H₂ : Set G)).subgroupOf H₁)) (h₂ : Finite
    (H₂ ⧸ (Subgroup.centralizer (H₁ : Set G)).subgroupOf H₂)) : Finite ↥⁅H₁, H₂⁆ ∧ ∃ k : ℕ,
    Nat.card ↥⁅H₁, H₂⁆ ∣ (Nat.card (H₁ ⧸ (Subgroup.centralizer (H₂ : Set G)).subgroupOf H₁) *
    Nat.card (H₂ ⧸ (Subgroup.centralizer (H₁ : Set G)).subgroupOf H₂)) ^ k := by
  let C₁ := Subgroup.centralizer (H₁ : Set G); let C₂ := Subgroup.centralizer (H₂ : Set G)
  have _ : C₁.Normal := normal_centralizer_of_normal H₁
  have _ : C₂.Normal := normal_centralizer_of_normal H₂
  let Q₁ := H₁ ⧸ C₂.subgroupOf H₁; let Q₂ := H₂ ⧸ C₁.subgroupOf H₂
  let m₁ := Nat.card Q₁; let m₂ := Nat.card Q₂
  have hm₁_pos : 0 < m₁ := Nat.card_pos; have hm₂_pos : 0 < m₂ := Nat.card_pos
  have hm_pos : 0 < m₁ * m₂ := Nat.mul_pos hm₁_pos hm₂_pos; let D := ⁅H₁, H₂⁆
  have hDH₁ : D ≤ H₁ := Subgroup.commutator_le_left H₁ H₂
  have hDH₂ : D ≤ H₂ := Subgroup.commutator_le_right H₁ H₂
  let pairMap : Q₁ × Q₂ → G := fun p ↦
    Quotient.liftOn₂' p.1 p.2 (fun (a : H₁) (b : H₂) ↦ ⁅(a : G), (b : G)⁆)
      fun a₁ b₁ a₂ b₂ ha hb ↦ by
        have hc₂ : (a₁ : G)⁻¹ * (a₂ : G) ∈ C₂ :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp ha)
        have hc₁ : (b₁ : G)⁻¹ * (b₂ : G) ∈ C₁ :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hb)
        have hstep₁ : ⁅(a₂ : G), (b₂ : G)⁆ = ⁅(a₂ : G), (b₁ : G)⁆ := by
          conv_lhs => rw [← mul_inv_cancel_left (b₁ : G) (b₂ : G)]
          have hc := Subgroup.mem_centralizer_iff.mp hc₁ (a₂ : G)⁻¹ (H₁.inv_mem a₂.2)
          calc
            ⁅(a₂ : G), (b₁ : G) * ((b₁ : G)⁻¹ * (b₂ : G))⁆
              = (a₂ : G) * (b₁ : G) * (((b₁ : G)⁻¹ * (b₂ : G)) * (a₂ : G)⁻¹) *
                  ((b₁ : G)⁻¹ * (b₂ : G))⁻¹ * (b₁ : G)⁻¹ := by rw [commutatorElement_def]; group
            _ = ⁅(a₂ : G), (b₁ : G)⁆ := by rw [← hc, commutatorElement_def]; group
        have hstep₂ : ⁅(a₂ : G), (b₁ : G)⁆ = ⁅(a₁ : G), (b₁ : G)⁆ := by
          conv_lhs => rw [← mul_inv_cancel_left (a₁ : G) (a₂ : G)]
          have hc := Subgroup.mem_centralizer_iff.mp hc₂ (b₁ : G) b₁.2
          calc
            ⁅(a₁ : G) * ((a₁ : G)⁻¹ * (a₂ : G)), (b₁ : G)⁆
              = (a₁ : G) * (((a₁ : G)⁻¹ * (a₂ : G)) * (b₁ : G)) *
                  ((a₁ : G)⁻¹ * (a₂ : G))⁻¹ * (a₁ : G)⁻¹ * (b₁ : G)⁻¹ := by
                  rw [commutatorElement_def]; group
            _ = ⁅(a₁ : G), (b₁ : G)⁆ := by rw [← hc, commutatorElement_def]; group
        exact (hstep₁.trans hstep₂).symm
  have hS_eq : {g : G | ∃ g₁ ∈ H₁, ∃ g₂ ∈ H₂, ⁅g₁, g₂⁆ = g} = Set.range pairMap := by
    ext g; refine ⟨fun ⟨g₁, hg₁, g₂, hg₂, h⟩ ↦ ⟨(QuotientGroup.mk ⟨g₁, hg₁⟩,
      QuotientGroup.mk ⟨g₂, hg₂⟩), h⟩, fun ⟨⟨q₁, q₂⟩, h⟩ ↦ ?_⟩
    obtain ⟨⟨g₁, hg₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨⟨g₂, hg₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂; exact ⟨g₁, hg₁, g₂, hg₂, h⟩
  have hD_fg : Group.FG ↥D := by
    change Group.FG ↥⁅H₁, H₂⁆; rw [Subgroup.commutator_def, hS_eq]
    classical
    cases nonempty_fintype (Q₁ × Q₂)
    let K := Subgroup.closure (Set.range pairMap)
    let S : Finset ↥K :=
      Finset.univ.image (fun p : Q₁ × Q₂ ↦ ⟨pairMap p, Subgroup.subset_closure ⟨p, rfl⟩⟩)
    have htop : Subgroup.closure (S : Set ↥K) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hle : K ≤ (Subgroup.closure (S : Set ↥K)).map K.subtype := by
        rw [Subgroup.closure_le]
        rintro _ ⟨p, rfl⟩
        refine ⟨⟨pairMap p, Subgroup.subset_closure ⟨p, rfl⟩⟩, Subgroup.subset_closure ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      rcases hle hx with ⟨⟨y, hy⟩, hyS, rfl⟩
      exact hyS
    exact Group.fg_iff.mpr ⟨(S : Set ↥K), htop, S.finite_toSet⟩
  let φ₁ : D →* Q₁ := (QuotientGroup.mk' (C₂.subgroupOf H₁)).comp (Subgroup.inclusion hDH₁)
  obtain ⟨hZD_fin, hZD_dvd⟩ := finite_and_card_dvd_of_ker_le φ₁
    (QuotientGroup.mk' (Subgroup.center D)) (QuotientGroup.mk'_surjective _) fun d hd ↦ by
      rw [QuotientGroup.ker_mk', Subgroup.mem_center_iff]
      have hdC₂ : (d : G) ∈ C₂ :=
        (QuotientGroup.eq_one_iff (Subgroup.inclusion hDH₁ d)).mp (by exact hd)
      exact fun u ↦ Subtype.ext (Subgroup.mem_centralizer_iff.mp hdC₂ u.1 (hDH₂ u.2))
  obtain ⟨_, k₁, hk₁⟩ := schur_commutator_finite_and_card_dvd hZD_fin
  let D' : Subgroup G := ⁅D, D⁆
  let eD' : _root_.commutator D ≃* D' :=
    (Subgroup.equivMapOfInjective (_root_.commutator D) D.subtype D.subtype_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator D))
  have _ : Finite D' := Finite.of_equiv _ eD'.toEquiv
  have hD'_dvd : Nat.card D' ∣ (m₁ * m₂) ^ k₁ := by
    rw [← Nat.card_congr eD'.toEquiv]
    exact hk₁.trans (pow_dvd_pow_of_dvd (hZD_dvd.trans (dvd_mul_right m₁ m₂)) k₁)
  let Q := G ⧸ D'; let π := QuotientGroup.mk' D'
  let Hbar₁ := H₁.map π; let Hbar₂ := H₂.map π; let Dbar := D.map π
  have hDbar_eq : Dbar = ⁅Hbar₁, Hbar₂⁆ := Subgroup.map_commutator H₁ H₂ π
  have _ : IsMulCommutative Dbar := Subgroup.commutator_self_eq_bot_iff.mp <| by
    change ⁅D.map π, D.map π⁆ = ⊥
    rw [← Subgroup.map_commutator, show ⁅D, D⁆ = D' from rfl, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  let commGroupDbar : CommGroup Dbar := { (inferInstance : Group Dbar) with mul_comm := mul_comm' }
  let fD : D →* Dbar := (π.comp D.subtype).codRestrict Dbar fun d ↦ Subgroup.mem_map_of_mem π d.2
  have hfD_surj : Function.Surjective fD := fun ⟨_, ⟨d, hd, h⟩⟩ ↦ ⟨⟨d, hd⟩, Subtype.ext h⟩
  have hDbar_fg : Group.FG Dbar := Group.fg_of_surjective hfD_surj
  have hgen_pow : ∀ a ∈ Hbar₁, ∀ b ∈ Hbar₂, ⁅a, b⁆ ^ ((m₁ * m₂) ^ 2) = 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; let a : Q := π x; let b : Q := π y
    let K : Subgroup Q := Subgroup.closure ({a, b} ∪ (Dbar : Set Q))
    have haK : a ∈ K := Subgroup.subset_closure (Or.inl (Set.mem_insert a {b}))
    have hbK : b ∈ K := Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem a rfl))
    have hDbarK : Dbar ≤ K := fun _ hu ↦ Subgroup.subset_closure (Or.inr hu)
    let ZK := Subgroup.center K; let qK := QuotientGroup.mk' ZK
    have mem_ZK_of_comm : ∀ (k : K), a * k.1 = k.1 * a → b * k.1 = k.1 * b →
        (∀ u ∈ Dbar, u * k.1 = k.1 * u) → k ∈ ZK := fun k ha_c hb_c hD_c ↦ by
      have hcent : K ≤ Subgroup.centralizer {k.1} := by
        rw [Subgroup.closure_le]; intro u hu
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]; rcases hu with huab | huD
        · rcases Set.mem_insert_iff.mp huab with rfl | hb_eq
          · exact ha_c
          · exact Set.mem_singleton_iff.mp hb_eq ▸ hb_c
        · exact hD_c u huD
      exact Subgroup.mem_center_iff.mpr fun u ↦
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hcent u.2))
    let DK := Dbar.subgroupOf K; have _ : DK.Normal := Subgroup.normal_subgroupOf
    let ND := DK.map qK
    let Φ : D →* Q₁ × Q₂ :=
      MonoidHom.prod φ₁ ((QuotientGroup.mk' (C₁.subgroupOf H₂)).comp (Subgroup.inclusion hDH₂))
    let toK : D →* K := (π.comp D.subtype).codRestrict K fun d ↦
      hDbarK (Subgroup.mem_map_of_mem π d.2)
    let toND : D →* ND := (qK.comp toK).codRestrict ND fun d ↦
      Subgroup.mem_map_of_mem qK (Subgroup.mem_map_of_mem π d.2 : toK d ∈ DK)
    have htoND_surj : Function.Surjective toND := by
      rintro ⟨_, ⟨⟨u, huK⟩, ⟨d, hd, hu_eq⟩, rfl⟩⟩
      exact ⟨⟨d, hd⟩, Subtype.ext (congrArg qK (Subtype.ext hu_eq))⟩
    obtain ⟨hND_fin, hND_dvd0⟩ := finite_and_card_dvd_of_ker_le Φ toND htoND_surj fun d hd ↦ by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change QuotientGroup.mk (toK d) = 1; rw [QuotientGroup.eq_one_iff]
      have hd₁ : (d : G) ∈ C₂ := (QuotientGroup.eq_one_iff (Subgroup.inclusion hDH₁ d)).mp
        (by exact congrArg Prod.fst (MonoidHom.mem_ker.mp hd))
      have hd₂ : (d : G) ∈ C₁ := (QuotientGroup.eq_one_iff (Subgroup.inclusion hDH₂ d)).mp
        (by exact congrArg Prod.snd (MonoidHom.mem_ker.mp hd))
      refine mem_ZK_of_comm (toK d) ?_ ?_ fun u huD ↦ ?_
      · exact (map_mul π x (d : G)).symm.trans ((congrArg π
          (Subgroup.mem_centralizer_iff.mp hd₂ x hx)).trans (map_mul π (d : G) x))
      · exact (map_mul π y (d : G)).symm.trans ((congrArg π
          (Subgroup.mem_centralizer_iff.mp hd₁ y hy)).trans (map_mul π (d : G) y))
      · exact congrArg Subtype.val
          (mul_comm' (⟨u, huD⟩ : Dbar) ⟨π d, Subgroup.mem_map_of_mem π d.2⟩)
    have hND_dvd : Nat.card ND ∣ m₁ * m₂ := by rwa [Nat.card_prod Q₁ Q₂] at hND_dvd0
    let R := (K ⧸ ZK) ⧸ ND; let ρ : K →* R := (QuotientGroup.mk' ND).comp qK
    have hρ_surj : Function.Surjective ρ :=
      (QuotientGroup.mk'_surjective ND).comp (QuotientGroup.mk'_surjective ZK)
    let aK : K := ⟨a, haK⟩; let bK : K := ⟨b, hbK⟩; let ar : R := ρ aK; let br : R := ρ bK
    have hxm₁ : x ^ m₁ ∈ C₂ := pow_card_quotient_mem_normal (C₂.subgroupOf H₁) (⟨x, hx⟩ : H₁)
    have hym₂ : y ^ m₂ ∈ C₁ := pow_card_quotient_mem_normal (C₁.subgroupOf H₂) (⟨y, hy⟩ : H₂)
    have haK_pow : aK ^ m₁ ∈ ZK := mem_ZK_of_comm (aK ^ m₁) (Commute.pow_right (Commute.refl a) m₁)
      (by change π y * π x ^ m₁ = π x ^ m₁ * π y; rw [← map_pow, ← map_mul, ← map_mul]
          exact congrArg π (Subgroup.mem_centralizer_iff.mp hxm₁ y hy))
      (by rintro _ ⟨d, hd, rfl⟩; change π d * π x ^ m₁ = π x ^ m₁ * π d
          rw [← map_pow, ← map_mul, ← map_mul]
          exact congrArg π (Subgroup.mem_centralizer_iff.mp hxm₁ d (hDH₂ hd)))
    have hbK_pow : bK ^ m₂ ∈ ZK := mem_ZK_of_comm (bK ^ m₂)
      (by change π x * π y ^ m₂ = π y ^ m₂ * π x; rw [← map_pow, ← map_mul, ← map_mul]
          exact congrArg π (Subgroup.mem_centralizer_iff.mp hym₂ x hx))
      (Commute.pow_right (Commute.refl b) m₂)
      (by rintro _ ⟨d, hd, rfl⟩; change π d * π y ^ m₂ = π y ^ m₂ * π d
          rw [← map_pow, ← map_mul, ← map_mul]
          exact congrArg π (Subgroup.mem_centralizer_iff.mp hym₂ d (hDH₁ hd)))
    have har_pow : ar ^ m₁ = 1 := by
      have hq1 : qK (aK ^ m₁) = 1 := (QuotientGroup.eq_one_iff _).mpr haK_pow
      change QuotientGroup.mk' ND (qK (aK ^ m₁)) = 1; rw [hq1, map_one]
    have hbr_pow : br ^ m₂ = 1 := by
      have hq2 : qK (bK ^ m₂) = 1 := (QuotientGroup.eq_one_iff _).mpr hbK_pow
      change QuotientGroup.mk' ND (qK (bK ^ m₂)) = 1; rw [hq2, map_one]
    have hcomm_ar_br : Commute ar br := by
      rw [← commutatorElement_eq_one_iff_commute]
      have hmemDK : ⁅aK, bK⁆ ∈ DK := by
        rw [Subgroup.mem_subgroupOf, hDbar_eq]
        exact Subgroup.commutator_mem_commutator
          (Subgroup.mem_map_of_mem π hx) (Subgroup.mem_map_of_mem π hy)
      exact (map_commutatorElement ρ aK bK).symm.trans
        ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem qK hmemDK))
    let θ : Subgroup.zpowers ar × Subgroup.zpowers br →* R :=
      { toFun := fun p ↦ p.1.1 * p.2.1
        map_one' := mul_one 1
        map_mul' := fun p₁ p₂ ↦ by
          obtain ⟨i₁, hi₁⟩ := Subgroup.mem_zpowers_iff.mp p₁.2.2
          obtain ⟨j₂, hj₂⟩ := Subgroup.mem_zpowers_iff.mp p₂.1.2
          have hmid : p₂.1.1 * p₁.2.1 = p₁.2.1 * p₂.1.1 := by
            rw [← hi₁, ← hj₂]; exact (hcomm_ar_br.zpow_zpow j₂ i₁).eq
          calc
            (p₁.1.1 * p₂.1.1) * (p₁.2.1 * p₂.2.1) = p₁.1.1 * (p₂.1.1 * p₁.2.1) * p₂.2.1 := by group
            _ = p₁.1.1 * (p₁.2.1 * p₂.1.1) * p₂.2.1 := by rw [hmid]
            _ = (p₁.1.1 * p₁.2.1) * (p₂.1.1 * p₂.2.1) := by group }
    have hθ_surj : Function.Surjective θ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff]
      have hK_le : K ≤ (θ.range.comap ρ).map K.subtype := by
        rw [Subgroup.closure_le]; intro u hu; rcases hu with huab | huD
        · rcases Set.mem_insert_iff.mp huab with rfl | hb_eq
          · exact ⟨aK, ⟨(⟨ar, Subgroup.mem_zpowers ar⟩, 1), by simp [θ, ar]⟩, rfl⟩
          · rw [Set.mem_singleton_iff.mp hb_eq]
            exact ⟨bK, ⟨(1, ⟨br, Subgroup.mem_zpowers br⟩), by simp [θ, br]⟩, rfl⟩
        · refine ⟨⟨u, hDbarK huD⟩, ?_, rfl⟩; have hρ1 : ρ ⟨u, hDbarK huD⟩ = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem qK (huD : ⟨u, _⟩ ∈ DK))
          change ρ ⟨u, hDbarK huD⟩ ∈ θ.range; rw [hρ1]; exact θ.range.one_mem
      intro r_el _; obtain ⟨k_el, rfl⟩ := hρ_surj r_el
      rcases hK_le k_el.2 with ⟨k', hk', hk'_eq⟩; exact Subtype.ext hk'_eq ▸ hk'
    have har_ord : orderOf ar ∣ m₁ := orderOf_dvd_of_pow_eq_one har_pow
    have hbr_ord : orderOf br ∣ m₂ := orderOf_dvd_of_pow_eq_one hbr_pow
    have _ : Finite (Subgroup.zpowers ar) := Nat.finite_of_card_ne_zero <| by
      rw [Nat.card_zpowers]; exact ne_zero_of_dvd_ne_zero hm₁_pos.ne' har_ord
    have _ : Finite (Subgroup.zpowers br) := Nat.finite_of_card_ne_zero <| by
      rw [Nat.card_zpowers]; exact ne_zero_of_dvd_ne_zero hm₂_pos.ne' hbr_ord
    have hR_dvd : Nat.card R ∣ m₁ * m₂ :=
      (Subgroup.card_dvd_of_surjective hθ_surj).trans <| by
        rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers]; exact mul_dvd_mul har_ord hbr_ord
    obtain ⟨_, hKZK_card⟩ :=
      finite_and_card_dvd_of_normal_quotient ND hND_fin (Finite.of_surjective θ hθ_surj)
    have _ : ZK.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hab_idx : ⁅aK, bK⁆ ^ ZK.index = 1 := Subgroup.pow_index_center_eq_one_of_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top aK) (Subgroup.mem_top bK))
    have hidx_dvd : ZK.index ∣ (m₁ * m₂) ^ 2 := by
      rw [Subgroup.index_eq_card, hKZK_card, sq]; exact mul_dvd_mul hND_dvd hR_dvd
    rcases hidx_dvd with ⟨t, ht⟩
    have habK_pow : ⁅aK, bK⁆ ^ ((m₁ * m₂) ^ 2) = 1 := by rw [ht, pow_mul, hab_idx, one_pow]
    calc
      ⁅π x, π y⁆ ^ ((m₁ * m₂) ^ 2) = K.subtype (⁅aK, bK⁆ ^ ((m₁ * m₂) ^ 2)) := by
        rw [map_pow, map_commutatorElement]; rfl
      _ = 1 := by rw [habK_pow, map_one]
  let P_exp : Subgroup Q := {
    carrier := {u : Q | u ∈ Dbar ∧ u ^ ((m₁ * m₂) ^ 2) = 1}
    one_mem' := ⟨Dbar.one_mem, one_pow _⟩
    mul_mem' := fun {u v} hu hv ↦ ⟨Dbar.mul_mem hu.1 hv.1, by
      have hc : Commute u v := congrArg Subtype.val (mul_comm' (⟨u, hu.1⟩ : Dbar) ⟨v, hv.1⟩)
      rw [hc.mul_pow, hu.2, hv.2, mul_one]⟩
    inv_mem' := fun {u} hu ↦ ⟨Dbar.inv_mem hu.1, by rw [inv_pow, hu.2, inv_one]⟩ }
  have hDbar_le_P : Dbar ≤ P_exp := by
    rw [hDbar_eq, Subgroup.commutator_le]
    exact fun a ha b hb ↦ ⟨hDbar_eq ▸ Subgroup.commutator_mem_commutator ha hb, hgen_pow a ha b hb⟩
  let r_rank := @Group.rank Dbar _
  have hDbar_dvd : Nat.card Dbar ∣ (m₁ * m₂) ^ (2 * r_rank) := by
    rw [pow_mul]
    exact @card_dvd_exponent_pow_rank' Dbar commGroupDbar hDbar_fg ((m₁ * m₂) ^ 2)
      fun z ↦ Subtype.ext (hDbar_le_P z.2).2
  have _ : Finite Dbar := Nat.finite_of_card_ne_zero fun hzero ↦
    (pow_ne_zero (2 * r_rank) hm_pos.ne') (zero_dvd_iff.mp (hzero ▸ hDbar_dvd))
  have hker_map : fD.ker.map D.subtype = D' := by
    ext g; simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subtype.ext_iff, fD,
      MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_one]
    exact ⟨fun ⟨d, hdD', hdg⟩ ↦ hdg ▸ (QuotientGroup.eq_one_iff (d : G)).mp hdD',
      fun hgD' ↦ ⟨⟨g, Subgroup.commutator_le_self D hgD'⟩,
        (QuotientGroup.eq_one_iff g).mpr hgD', rfl⟩⟩
  let eKer : fD.ker ≃* D' :=
    (Subgroup.equivMapOfInjective fD.ker D.subtype D.subtype_injective).trans
      (MulEquiv.subgroupCongr hker_map)
  let eQuotD : D ⧸ fD.ker ≃* Dbar := QuotientGroup.quotientKerEquivOfSurjective fD hfD_surj
  obtain ⟨hD_fin, hD_card⟩ := finite_and_card_dvd_of_normal_quotient fD.ker
    (Finite.of_equiv _ eKer.symm.toEquiv) (Finite.of_equiv _ eQuotD.symm.toEquiv)
  refine ⟨hD_fin, k₁ + 2 * r_rank, ?_⟩
  rw [hD_card, Nat.card_congr eKer.toEquiv, Nat.card_congr eQuotD.toEquiv, pow_add]
  exact mul_dvd_mul hD'_dvd hDbar_dvd
private theorem map_marginalSubgroup_commElem_le_left {G : Type*} [Group G] {S₁ S₂ : Finset ℕ}
    {u₁ u₂ : FreeGroup ℕ} (hS : Disjoint S₁ S₂) (hu₁ : IsOuterCommWordOn S₁ u₁)
    (hu₂ : IsOuterCommWordOn S₂ u₂) :
    let C₂ := Subgroup.centralizer (Group.verbalSubgroup G {u₂} : Set G)
    have : C₂.Normal := normal_centralizer_of_normal (Group.verbalSubgroup G {u₂})
    (marginalSubgroup G {commElem u₁ u₂}).map (QuotientGroup.mk' C₂) ≤
      marginalSubgroup (G ⧸ C₂) {u₁} := by
  intro C₂ _ y hy; rcases hy with ⟨x, hx, rfl⟩
  let π₂ := QuotientGroup.mk' C₂
  rw [mem_marginalSubgroup_iff]; intro w hw i q; rw [Set.mem_singleton_iff.mp hw]
  choose g hg using fun k ↦ QuotientGroup.mk'_surjective C₂ (q k)
  have hg' : ∀ k, π₂ (g k) = q k := hg
  have hupd : Function.update q i (q i * π₂ x) = π₂ ∘ Function.update g i (g i * x) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [hg']
    · simp [hj, hg']
  rw [hupd, ← (funext hg' : π₂ ∘ g = q), ← FreeGroup.map_evalWord, ← FreeGroup.map_evalWord]
  let a₁ := FreeGroup.evalWord u₁ g
  let a₁' := FreeGroup.evalWord u₁ (Function.update g i (g i * x))
  suffices hmem : a₁' * a₁⁻¹ ∈ C₂ by
    have h1 : π₂ (a₁' * a₁⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  by_cases hi₁ : i ∈ S₁
  · change a₁' * a₁⁻¹ ∈ Subgroup.centralizer (Group.verbalSubgroup G {u₂} : Set G)
    rw [Group.verbalSubgroup_singleton_eq_closure_wordValues, Subgroup.centralizer_closure,
      Subgroup.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩; let g₀ : ℕ → G := fun k ↦ if k ∈ S₁ then g k else h k
    have hi_not₂ : i ∉ S₂ := Finset.disjoint_left.mp hS hi₁
    have hu₁_g₀ : FreeGroup.evalWord u₁ g₀ = a₁ := hu₁.evalWord_congr fun k hk ↦ by simp [g₀, hk]
    have hu₁_upd : FreeGroup.evalWord u₁ (Function.update g₀ i (g₀ i * x)) = a₁' :=
      hu₁.evalWord_congr fun k hk ↦ by
        by_cases hki : k = i
        · subst hki; simp [g₀, hi₁]
        · simp [Function.update_of_ne hki, g₀, hk]
    have hu₂_g₀ : FreeGroup.evalWord u₂ g₀ = FreeGroup.evalWord u₂ h :=
      hu₂.evalWord_congr fun k hk ↦ by simp [g₀, Finset.disjoint_left.mp hS.symm hk]
    have hu₂_upd : FreeGroup.evalWord u₂ (Function.update g₀ i (g₀ i * x)) =
        FreeGroup.evalWord u₂ h :=
      hu₂.evalWord_congr fun k hk ↦ by
        simp [Function.update_of_ne (fun heq ↦ hi_not₂ (heq ▸ hk) : k ≠ i), g₀,
          Finset.disjoint_left.mp hS.symm hk]
    have hmarg := hx (commElem u₁ u₂) (Set.mem_singleton _) i g₀
    rw [evalWord_commElem, evalWord_commElem, hu₁_upd, hu₂_upd, hu₁_g₀, hu₂_g₀] at hmarg
    set z₀ := FreeGroup.evalWord u₂ h
    have hcancel : a₁'⁻¹ * z₀⁻¹ * a₁' = a₁⁻¹ * z₀⁻¹ * a₁ :=
      mul_right_cancel (b := z₀) (by simpa only [commElem_def, mul_assoc] using hmarg)
    refine Commute.inv_left_iff.mp ?_
    calc
      z₀⁻¹ * (a₁' * a₁⁻¹) = a₁' * (a₁'⁻¹ * z₀⁻¹ * a₁') * a₁⁻¹ := by group
      _ = a₁' * (a₁⁻¹ * z₀⁻¹ * a₁) * a₁⁻¹ := by rw [hcancel]
      _ = (a₁' * a₁⁻¹) * z₀⁻¹ := by group
  · have heq : a₁' = a₁ := hu₁.evalWord_congr fun k hk ↦
      Function.update_of_ne (fun (hki : k = i) ↦ hi₁ (hki ▸ hk)) _ g
    rw [heq, mul_inv_cancel]; exact C₂.one_mem
private theorem schur_baer_commElem_factor {G : Type u} [Group G] {S₁ S₂ : Finset ℕ}
    {u₁ u₂ : FreeGroup ℕ} (hS : Disjoint S₁ S₂) (hu₁ : IsOuterCommWordOn S₁ u₁)
    (hu₂ : IsOuterCommWordOn S₂ u₂) (ihu₁ : IsSchurBaerVariety.{u} {u₁})
    (hfin : Finite (G ⧸ marginalSubgroup G {commElem u₁ u₂})) :
    let H₁ := Group.verbalSubgroup G {u₁}; let H₂ := Group.verbalSubgroup G {u₂}
    let C₂ := Subgroup.centralizer (H₂ : Set G)
    Finite (H₁ ⧸ C₂.subgroupOf H₁) ∧ ∃ k₁ : ℕ, Nat.card (H₁ ⧸ C₂.subgroupOf H₁) ∣
        Nat.card (G ⧸ marginalSubgroup G {commElem u₁ u₂}) ^ k₁ := by
  intro H₁ H₂ C₂; have _ : C₂.Normal := normal_centralizer_of_normal H₂
  let π₂ := QuotientGroup.mk' C₂
  let Mw := marginalSubgroup G {commElem u₁ u₂}; let M₁ := marginalSubgroup (G ⧸ C₂) {u₁}
  have hmapM : Mw.map π₂ ≤ M₁ := map_marginalSubgroup_commElem_le_left hS hu₁ hu₂
  obtain ⟨hQM₁_fin, hQM₁_dvd⟩ := finite_and_card_dvd_of_ker_le (QuotientGroup.mk' Mw)
    ((QuotientGroup.mk' M₁).comp π₂)
    ((QuotientGroup.mk'_surjective M₁).comp (QuotientGroup.mk'_surjective C₂)) fun x hx ↦ by
      rw [QuotientGroup.ker_mk'] at hx
      exact (QuotientGroup.eq_one_iff (π₂ x)).mpr (hmapM (Subgroup.mem_map_of_mem π₂ hx))
  obtain ⟨_, k₁, hk₁⟩ := ihu₁ (G ⧸ C₂) hQM₁_fin
  have hVu₁_eq : (π₂.comp H₁.subtype).range = Group.verbalSubgroup (G ⧸ C₂) {u₁} := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype,
      Group.map_verbalSubgroup_of_surjective π₂ (QuotientGroup.mk'_surjective C₂) {u₁}]
  have hker_eq : (π₂.comp H₁.subtype).ker = C₂.subgroupOf H₁ := by
    ext h; exact QuotientGroup.eq_one_iff (h : G)
  let eH₁ : H₁ ⧸ C₂.subgroupOf H₁ ≃* Group.verbalSubgroup (G ⧸ C₂) {u₁} :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans
      ((QuotientGroup.quotientKerEquivRange (π₂.comp H₁.subtype)).trans
        (MulEquiv.subgroupCongr hVu₁_eq))
  refine ⟨Finite.of_equiv _ eH₁.symm.toEquiv, k₁, ?_⟩
  rw [Nat.card_congr eH₁.toEquiv]; exact hk₁.trans (pow_dvd_pow_of_dvd hQM₁_dvd k₁)
/-- **Baer's Theorem (Single Outer Commutator Word on Support `S`)**: every outer commutator word
defines a Schur–Baer variety. -/
theorem IsOuterCommWordOn.isSchurBaerVariety_singleton {S : Finset ℕ} {w : FreeGroup ℕ} (hw :
    IsOuterCommWordOn S w) : IsSchurBaerVariety.{u} {w} := by
  induction hw with
  | of i =>
    intro G _ hfin
    have heqM : marginalSubgroup G {FreeGroup.of i} = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ by simpa using hx _ (Set.mem_singleton _) i (fun _ ↦ 1)
    have heqV : Group.verbalSubgroup G {FreeGroup.of i} = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        simpa using Group.evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.of i)) fun _ ↦ x
    let eQ : G ⧸ marginalSubgroup G {FreeGroup.of i} ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq heqM).trans QuotientGroup.quotientBot
    have _ : Finite G := Finite.of_equiv _ eQ.toEquiv
    let eV : Group.verbalSubgroup G {FreeGroup.of i} ≃* G :=
      (MulEquiv.subgroupCongr heqV).trans Subgroup.topEquiv
    refine ⟨Finite.of_equiv _ eV.symm.toEquiv, 1, ?_⟩
    rw [pow_one, Nat.card_congr eV.toEquiv, Nat.card_congr eQ.toEquiv]
  | @comm S₁ S₂ u₁ u₂ hS hu₁ hu₂ ihu₁ ihu₂ =>
    intro G _ hfin
    have heqM_swap : marginalSubgroup G {commElem u₂ u₁} =
        marginalSubgroup G {commElem u₁ u₂} := by
      ext x; simp only [mem_marginalSubgroup_iff, Set.forall_mem_singleton, evalWord_commElem]
      exact ⟨fun h i g ↦ inv_injective (by simpa only [inv_commElem] using h i g),
        fun h i g ↦ inv_injective (by simpa only [inv_commElem] using h i g)⟩
    let eSwap : G ⧸ marginalSubgroup G {commElem u₁ u₂} ≃*
        G ⧸ marginalSubgroup G {commElem u₂ u₁} :=
      QuotientGroup.quotientMulEquivOfEq heqM_swap.symm
    obtain ⟨hQ₁_fin, k₁, hk₁⟩ := schur_baer_commElem_factor hS hu₁ hu₂ ihu₁ hfin
    obtain ⟨hQ₂_fin, k₂, hk₂⟩ :=
      schur_baer_commElem_factor hS.symm hu₂ hu₁ ihu₂ (Finite.of_equiv _ eSwap.toEquiv)
    rw [Nat.card_congr eSwap.symm.toEquiv] at hk₂
    obtain ⟨hcomm_fin, k₃, hk₃⟩ := baer_commutator_finite_and_card_dvd
      (Group.verbalSubgroup G {u₁}) (Group.verbalSubgroup G {u₂}) hQ₁_fin hQ₂_fin
    have heqV := IsOuterCommWordOn.verbalSubgroup_commElem (G := G) hS hu₁ hu₂
    refine ⟨heqV ▸ hcomm_fin, (k₁ + k₂) * k₃, ?_⟩
    rw [heqV]; refine hk₃.trans ?_; rw [pow_mul, pow_add]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul hk₁ hk₂) k₃
/-- **Baer's Theorem (Single Word)**: every outer commutator word defines a Schur–Baer variety. -/
theorem isSchurBaerVariety_singleton {w : FreeGroup ℕ} (hw : IsOuterCommWord w) :
    IsSchurBaerVariety.{u} {w} := let ⟨_, hSw⟩ := hw; hSw.isSchurBaerVariety_singleton
/-- **Baer's Theorem (Finite Outer Commutator Sets)**: every finite set `V` of outer commutator
words defines a Schur–Baer variety. -/
theorem isSchurBaerVariety_of_finite_outerComm {V : Set (FreeGroup ℕ)} (hfinV : V.Finite) (hV :
    IsOuterCommWordSet V) : IsSchurBaerVariety.{u} V := by
  classical
  obtain ⟨F, rfl⟩ := hfinV.exists_finset_coe; clear hfinV
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]; intro G _ _
    have hbot : Group.verbalSubgroup G (∅ : Set (FreeGroup ℕ)) = ⊥ :=
      (Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet _).mpr fun _ h ↦ False.elim h
    refine ⟨hbot ▸ inferInstance, 0, ?_⟩; rw [hbot, pow_zero]; simp
  | @insert w F _ ih =>
    rw [Finset.coe_insert] at hV ⊢
    have hSB_w := isSchurBaerVariety_singleton.{u} (hV w (Set.mem_insert w (F : Set (FreeGroup ℕ))))
    have hSB_F := ih fun v hv ↦ hV v (Set.mem_insert_of_mem w hv)
    intro G _ hfin; let M := marginalSubgroup G (insert w (F : Set (FreeGroup ℕ)))
    obtain ⟨hQw_fin, hQw_dvd⟩ := finite_and_card_dvd_of_ker_le (QuotientGroup.mk' M)
      (QuotientGroup.mk' (marginalSubgroup G {w})) (QuotientGroup.mk'_surjective _) <| by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        exact marginalSubgroup_anti (Set.singleton_subset_iff.mpr (Set.mem_insert w _))
    obtain ⟨hQF_fin, hQF_dvd⟩ := finite_and_card_dvd_of_ker_le (QuotientGroup.mk' M)
      (QuotientGroup.mk' (marginalSubgroup G (F : Set (FreeGroup ℕ))))
      (QuotientGroup.mk'_surjective _) <| by
        rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        exact marginalSubgroup_anti (Set.subset_insert w (F : Set (FreeGroup ℕ)))
    obtain ⟨_, k₁, hk₁⟩ := hSB_w G hQw_fin; obtain ⟨_, k₂, hk₂⟩ := hSB_F G hQF_fin
    let W₁ := Group.verbalSubgroup G {w}; let W₂ := Group.verbalSubgroup G (F : Set (FreeGroup ℕ))
    let S_sup : Subgroup G := W₁ ⊔ W₂; let N₂ : Subgroup S_sup := W₂.subgroupOf S_sup
    have _ : N₂.Normal := Subgroup.normal_subgroupOf
    let eN₂ : N₂ ≃* W₂ :=
      (Subgroup.equivMapOfInjective N₂ S_sup.subtype S_sup.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le (le_sup_right : W₂ ≤ S_sup)))
    let eIso₂ : W₁ ⧸ W₂.subgroupOf W₁ ≃* S_sup ⧸ N₂ :=
      QuotientGroup.quotientInfEquivProdNormalQuotient W₁ W₂
    have _ : (W₂.subgroupOf W₁).Normal := Subgroup.normal_subgroupOf
    have _ : Finite (W₁ ⧸ W₂.subgroupOf W₁) :=
      Finite.of_surjective (QuotientGroup.mk' (W₂.subgroupOf W₁)) (QuotientGroup.mk'_surjective _)
    obtain ⟨hSup_fin, hSup_card⟩ := finite_and_card_dvd_of_normal_quotient N₂
      (Finite.of_equiv _ eN₂.symm.toEquiv) (Finite.of_equiv _ eIso₂.toEquiv)
    have heqV := verbalSubgroup_insert G w (F : Set (FreeGroup ℕ))
    refine ⟨heqV ▸ hSup_fin, k₂ + k₁, ?_⟩
    rw [heqV, hSup_card, Nat.card_congr eN₂.toEquiv, Nat.card_congr eIso₂.symm.toEquiv, pow_add]
    exact mul_dvd_mul (hk₂.trans (pow_dvd_pow_of_dvd hQF_dvd k₂))
      ((Subgroup.card_dvd_of_surjective (QuotientGroup.mk'_surjective _)).trans
        (hk₁.trans (pow_dvd_pow_of_dvd hQw_dvd k₁)))
end SchurBaer

end Papers.arxiv_2303_05765
