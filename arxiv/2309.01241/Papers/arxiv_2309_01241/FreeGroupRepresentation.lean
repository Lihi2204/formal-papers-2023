module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Oliynyk, Veronika Prokhorchuk, "On a
   finite state representation of $GL(n,\mathbb{Z})$", arXiv:2309.01241 (v1),
   https://arxiv.org/abs/2309.01241. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01241.MooreDiagrams
public import PaperLib.GroupTheory.GroupAction.RootedTree.BlockCoding
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

import TauCeti.GroupTheory.FreeGroup.Linear

/-!
# Finite-State Representation of a Free Group of Rank 2

This module formalizes Theorem 2 and its prefix-block intertwining
proof in Section 4 of Andriy Oliynyk and Veronika Prokhorchuk, *On a finite state representation of
$GL(n,\mathbb{Z})$* (`arXiv:2309.01241`, `arXiv:2309.01241v1`), under standard Lean axioms:

1. **Alphabet bijection, prefix-block coding, $\mathrm{GL}(2,\mathbb{Z})$ images, and Sanov's
   theorem (`section4AlphabetEquiv`, `section4BlockEquiv`, `section4WordEncode`,
   `phiGL_two_elemTransv_one_zero_one`, `phiGL_two_elemTransv_zero_one_one`,
   `phiGL_two_elemTransv_one_zero_two`, `phiGL_two_elemTransv_zero_one_two`,
   `injective_freeGroup_lift_bsT1Sq_bsS1Sq`)**:
   The alphabet bijection $\mathbb{F}_2^2 \xrightarrow{\sim} \mathrm{Fin}\,4$, the two-bit block
   bijection $1 \mapsto 00, 2 \mapsto 11, 3 \mapsto 10, 4 \mapsto 01$ and induced tree-vertex
   injection `section4WordEncode`, images of elementary $2 \times 2$ transvections and their
   squares under $\varphi_2$, and injectivity of `FreeGroup.lift ![bsT1 2 _ ^ 2, bsS1 2 _ ^ 2]`.
2. **Wreath recursions of squared generators, block-intertwining identities, and Theorem 2
   (`bsS1_commute_bsS2`, `restrictLetter_bsT1_sq`, `restrictLetter_bsT2_sq`,
   `restrictLetter_bsT1_mul_bsT2`, `restrictLetter_bsS1_sq`, `restrictLetter_bsS2_sq`,
   `restrictLetter_bsS1_mul_bsS2`, `freeGenA_section4WordEncode`–`freeGenF_section4WordEncode`,
   `closureBsSqMulEquivClosureFreeGen`, `injective_freeGroup_lift_freeGenA_freeGenD`,
   `freeGroupRankTwoMulEquiv`, `freeGenBasis`, `isFreeGroup_closure_freeGenA_freeGenD`,
   `freeGroupRankTwoFiniteStateMulEquiv`, `freeGenFiniteStateBasis`,
   `isFreeGroup_closure_freeGenFiniteState`)**:
   Explicit first-level wreath recursions of $t_1^2, t_2^2, t_1 t_2$ and $s_1^2, s_2^2, s_1 s_2$,
   all six prefix-block intertwining identities for $a, b, c, d, e, f$, and the rank-$2$
   free-group isomorphism for $\langle a, d \rangle$ in both `TreeAut (Fin 2)` and
   `TreeAut.finiteStateSubgroup (Fin 2)`.

## Main declarations

- `Papers.arxiv_2309_01241.section4AlphabetEquiv`,
  `Papers.arxiv_2309_01241.section4BlockEquiv`, `Papers.arxiv_2309_01241.section4WordEncode`,
  `Papers.arxiv_2309_01241.injective_freeGroup_lift_bsT1Sq_bsS1Sq`
- `Papers.arxiv_2309_01241.bsS1_commute_bsS2`,
  `Papers.arxiv_2309_01241.restrictLetter_bsT1_sq`,
  `Papers.arxiv_2309_01241.restrictLetter_bsT2_sq`,
  `Papers.arxiv_2309_01241.restrictLetter_bsT1_mul_bsT2`,
  `Papers.arxiv_2309_01241.restrictLetter_bsS1_sq`,
  `Papers.arxiv_2309_01241.restrictLetter_bsS2_sq`,
  `Papers.arxiv_2309_01241.restrictLetter_bsS1_mul_bsS2`
- `Papers.arxiv_2309_01241.freeGenA_section4WordEncode`,
  `Papers.arxiv_2309_01241.freeGenB_section4WordEncode`,
  `Papers.arxiv_2309_01241.freeGenC_section4WordEncode`,
  `Papers.arxiv_2309_01241.freeGenD_section4WordEncode`,
  `Papers.arxiv_2309_01241.freeGenE_section4WordEncode`,
  `Papers.arxiv_2309_01241.freeGenF_section4WordEncode`
- `Papers.arxiv_2309_01241.closureBsSqMulEquivClosureFreeGen`,
  `Papers.arxiv_2309_01241.injective_freeGroup_lift_freeGenA_freeGenD`,
  `Papers.arxiv_2309_01241.freeGroupRankTwoMulEquiv`,
  `Papers.arxiv_2309_01241.freeGenBasis`,
  `Papers.arxiv_2309_01241.isFreeGroup_closure_freeGenA_freeGenD`,
  `Papers.arxiv_2309_01241.injective_freeGroup_lift_freeGenFiniteState`,
  `Papers.arxiv_2309_01241.freeGroupRankTwoFiniteStateMulEquiv`,
  `Papers.arxiv_2309_01241.freeGenFiniteStateBasis`,
  `Papers.arxiv_2309_01241.isFreeGroup_closure_freeGenFiniteState`

## Source correspondence & errata

- `references.tex` (`arXiv:2309.01241v1`), Section 4
  (lines 363–447): Theorem 2 and its proof.
- See `README.md#formalization-notes` for lines 372, 420, 427, and 443
  ($f(v^{s_1 s_2}) = (f(v))^e$).
-/

public section

namespace Papers.arxiv_2309_01241

open TreeAut TreeAut.BrunnerSidki

/-! ### 1. Alphabet Bijection, Block Coding, $\mathrm{GL}(2,\mathbb{Z})$ Images, and Sanov -/

section BlockCodingAndSanov

private theorem fin2_add_right_cancel (a b : Fin 2) : a + b + a = b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem fin2_add_self_right (a b : Fin 2) : b + (a + b) = a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit alphabet bijection `(Fin 2 → Fin 2) ≃ Fin 4` sending
`(0, 0) ↦ 0`, `(1, 0) ↦ 1`, `(0, 1) ↦ 2`, and `(1, 1) ↦ 3`. -/
def section4AlphabetEquiv : (Fin 2 → Fin 2) ≃ Fin 4 where
  toFun x := ⟨(x 0).val + 2 * (x 1).val, by have := (x 0).2; have := (x 1).2; omega⟩
  invFun m i := if i = 0 then ⟨m.val % 2, by omega⟩ else ⟨m.val / 2, by omega⟩
  left_inv x := by
    funext i; have h0 := (x 0).2; have h1 := (x 1).2
    fin_cases i <;> exact Fin.ext (by dsimp; omega)
  right_inv m := Fin.ext (by have := m.2; dsimp; omega)

/-- Forward evaluation of `section4AlphabetEquiv`. -/
@[simp, grind =]
theorem section4AlphabetEquiv_apply (x : Fin 2 → Fin 2) :
    (section4AlphabetEquiv x).val = (x 0).val + 2 * (x 1).val := by rfl

/-- Bijection `(Fin 2 → Fin 2) ≃ List.Vector (Fin 2) 2` between first-level vertices of
$\mathcal{T}_4$ and second-level vertices of $\mathcal{T}_2$ sending `(x₀, x₁)` to `[x₀ + x₁, x₀]`
(`(0, 0) ↦ 00`, `(1, 0) ↦ 11`, `(0, 1) ↦ 10`, `(1, 1) ↦ 01`). -/
def section4BlockEquiv : (Fin 2 → Fin 2) ≃ List.Vector (Fin 2) 2 where
  toFun x := ⟨[x 0 + x 1, x 0], rfl⟩
  invFun v i := if i = 0 then v.get 1 else v.get 0 + v.get 1
  left_inv x := by funext i; fin_cases i <;> [rfl; exact fin2_add_right_cancel (x 0) (x 1)]
  right_inv v := by
    apply List.Vector.ext; intro i; fin_cases i <;> [exact fin2_add_self_right _ _; rfl]

/-- Underlying two-bit list of `section4BlockEquiv x` equals `[x 0 + x 1, x 0]`. -/
@[simp, grind =]
theorem toList_section4BlockEquiv (x : Fin 2 → Fin 2) :
    (section4BlockEquiv x).toList = [x 0 + x 1, x 0] := by rfl

/-- Inverse evaluation of `section4BlockEquiv`. -/
@[simp, grind =]
theorem section4BlockEquiv_symm_apply (v : List.Vector (Fin 2) 2) (i : Fin 2) :
    section4BlockEquiv.symm v i = if i = 0 then v.get 1 else v.get 0 + v.get 1 := by rfl

/-- Prefix-block word injection `List (Fin 2 → Fin 2) → List (Fin 2)` from vertices of
$\mathcal{T}_4$ to even-level vertices of $\mathcal{T}_2$. -/
def section4WordEncode : List (Fin 2 → Fin 2) → List (Fin 2) :=
  TreeAut.blockEncodeWord section4BlockEquiv

/-- Definitional unfolding of `section4WordEncode`. -/
theorem section4WordEncode_def :
    section4WordEncode = TreeAut.blockEncodeWord section4BlockEquiv := by rfl

/-- Encoding the empty word gives `[]`. -/
@[simp, grind =]
theorem section4WordEncode_nil : section4WordEncode [] = [] := by
  rw [section4WordEncode_def, TreeAut.blockEncodeWord_nil]

/-- Encoding `x :: v` prepends `[x 0 + x 1, x 0]` to `section4WordEncode v`. -/
@[simp, grind =]
theorem section4WordEncode_cons (x : Fin 2 → Fin 2) (v : List (Fin 2 → Fin 2)) :
    section4WordEncode (x :: v) = [x 0 + x 1, x 0] ++ section4WordEncode v := by
  rw [section4WordEncode_def, TreeAut.blockEncodeWord_cons, toList_section4BlockEquiv]

/-- `section4WordEncode` preserves word concatenation. -/
@[simp, grind =]
theorem section4WordEncode_append (u v : List (Fin 2 → Fin 2)) :
    section4WordEncode (u ++ v) = section4WordEncode u ++ section4WordEncode v := by
  rw [section4WordEncode_def, TreeAut.blockEncodeWord_append]

/-- The vertex encoding `section4WordEncode : List (Fin 2 → Fin 2) → List (Fin 2)` is injective. -/
theorem section4WordEncode_injective : Function.Injective section4WordEncode :=
  TreeAut.blockEncodeWord_injective section4BlockEquiv

private theorem transvectionUnit_congr_fin2 {a b a' b' : Fin 2} (ha : a = a') (hb : b = b')
    (h : a ≠ b) (h' : a' ≠ b') (c : ℤ) :
    TauCeti.transvectionUnit h c = TauCeti.transvectionUnit h' c := by
  subst ha hb; rfl

private theorem elemSwap_conj_elemTransv_one_zero (c : ℤ) :
    elemSwap (0 : Fin 2) 1 * elemTransv (one_ne_zero : (1 : Fin 2) ≠ 0) c *
      elemSwap (0 : Fin 2) 1 = elemTransv (zero_ne_one : (0 : Fin 2) ≠ 1) c := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hPinv : (TauCeti.permutationGL (k := ℤ) σ)⁻¹ = TauCeti.permutationGL (k := ℤ) σ :=
    inv_eq_iff_mul_eq_one.mpr (by rw [← map_mul, Equiv.swap_mul_self, map_one])
  have hc := TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL
    (A := ℤ) σ (one_ne_zero : (1 : Fin 2) ≠ 0) c
  rw [hPinv] at hc
  rw [elemSwap_def, elemTransv_def, elemTransv_def]
  exact hc.trans (transvectionUnit_congr_fin2 (Equiv.swap_apply_right 0 1)
    (Equiv.swap_apply_left 0 1) _ _ c)

private theorem elemTransv_two_eq_sq {i j : Fin 2} (hij : i ≠ j) :
    elemTransv hij 2 = elemTransv hij 1 ^ 2 := by
  rw [elemTransv_def, elemTransv_def, sq, ← TauCeti.transvectionUnit_add]; rfl

/-- Under `phiGL 2`, the lower-triangular transvection $\begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$ maps to `op (bsT1 2 _)`. -/
theorem phiGL_two_elemTransv_one_zero_one :
    phiGL 2 (elemTransv (one_ne_zero : (1 : Fin 2) ≠ 0) 1) =
      MulOpposite.op (bsT1 2 (by decide)) :=
  phiGL_elemTransv_h10_one 2 (by decide)

/-- Under `phiGL 2`, the upper-triangular transvection $\begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix}$ maps to `op (bsS1 2 _)`. -/
theorem phiGL_two_elemTransv_zero_one_one :
    phiGL 2 (elemTransv (zero_ne_one : (0 : Fin 2) ≠ 1) 1) =
      MulOpposite.op (bsS1 2 (by decide)) := by
  rw [← elemSwap_conj_elemTransv_one_zero 1, map_mul, map_mul, phiGL_elemSwap,
    phiGL_two_elemTransv_one_zero_one, ← MulOpposite.op_mul, ← MulOpposite.op_mul, bsS1_def]
  rfl

/-- Under `phiGL 2`, the matrix $\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ maps to
`op (bsT1 2 _ ^ 2)`. -/
theorem phiGL_two_elemTransv_one_zero_two :
    phiGL 2 (elemTransv (one_ne_zero : (1 : Fin 2) ≠ 0) 2) =
      MulOpposite.op (bsT1 2 (by decide) ^ 2) := by
  rw [elemTransv_two_eq_sq, map_pow, phiGL_two_elemTransv_one_zero_one, MulOpposite.op_pow]

/-- Under `phiGL 2`, the matrix $\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ maps to
`op (bsS1 2 _ ^ 2)`. -/
theorem phiGL_two_elemTransv_zero_one_two :
    phiGL 2 (elemTransv (zero_ne_one : (0 : Fin 2) ≠ 1) 2) =
      MulOpposite.op (bsS1 2 (by decide) ^ 2) := by
  rw [elemTransv_two_eq_sq, map_pow, phiGL_two_elemTransv_zero_one_one, MulOpposite.op_pow]

private def unopInvMulEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun x := x.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv x := by simp
  right_inv g := by simp
  map_mul' x y := by simp [mul_inv_rev]

/-- By Sanov's theorem (`TauCeti.injective_freeGroup_lift_transvection_two`) and injectivity of
`phiGL 2`, the free-group homomorphism sending generators `0, 1` to
`bsT1 2 _ ^ 2` and `bsS1 2 _ ^ 2` in `TreeAut (Fin 2 → Fin 2)` is injective. -/
theorem injective_freeGroup_lift_bsT1Sq_bsS1Sq :
    Function.Injective
      (FreeGroup.lift ![bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2]) := by
  let sanovHom : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    FreeGroup.lift ![Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (2 : ℤ),
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (2 : ℤ)]
  have htoGL_inj : Function.Injective
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
    fun _ _ h ↦ Subtype.ext (congrArg Units.val h)
  let swapInvHom : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![(FreeGroup.of (1 : Fin 2))⁻¹, (FreeGroup.of (0 : Fin 2))⁻¹]
  have hswap_idem : swapInvHom.comp swapInvHom = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp [swapInvHom]
  have hswap_inj : Function.Injective swapInvHom :=
    Function.LeftInverse.injective fun w ↦ congrArg (· w) hswap_idem
  let compHom : FreeGroup (Fin 2) →* TreeAut (Fin 2 → Fin 2) :=
    (unopInvMulEquiv (TreeAut (Fin 2 → Fin 2))).toMonoidHom.comp
      ((phiGL 2).comp (Matrix.SpecialLinearGroup.toGL.comp (sanovHom.comp swapInvHom)))
  have hcomp_eq : compHom = FreeGroup.lift ![bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2] := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp only [compHom, swapInvHom, sanovHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_inv, FreeGroup.lift_apply_of,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, TauCeti.toGL_transvection_eq_transvectionUnit,
        ← elemTransv_def, phiGL_two_elemTransv_one_zero_two]
      simp [unopInvMulEquiv]
    · simp only [compHom, swapInvHom, sanovHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_inv,
        FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        TauCeti.toGL_transvection_eq_transvectionUnit, ← elemTransv_def,
        phiGL_two_elemTransv_zero_one_two]
      simp [unopInvMulEquiv]
  rw [← hcomp_eq]
  exact (unopInvMulEquiv _).injective.comp
    ((phiGL_injective 2).comp
      (htoGL_inj.comp (TauCeti.injective_freeGroup_lift_transvection_two.comp hswap_inj)))

end BlockCodingAndSanov

/-! ### 2. Block-Intertwining Identities and Theorem 2 -/

section IntertwiningAndTheorem2

private def bit2 (a b : Fin 2) : Fin 2 → Fin 2 := fun k ↦ if k = 0 then a else b
private theorem bit2_zero (a b : Fin 2) : bit2 a b 0 = a := rfl
private theorem bit2_one (a b : Fin 2) : bit2 a b 1 = b := rfl
private theorem fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private theorem piPerm2_bit2 (a b : Fin 2) :
    piPerm 2 0 1 (bit2 a b) = bit2 b a := by
  funext k; fin_cases k <;> simp [piPerm_apply, bit2]

private theorem fin2_fn_eq_bit2 (x : Fin 2 → Fin 2) : x = bit2 (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

private theorem flp_bsT1_bit2 (a b : Fin 2) :
    (bsT1 2 (by decide)).firstLevelPerm (bit2 a b) = bit2 (a + b) b := by
  funext k; rw [bsT1_def, firstLevelPerm_transvectionAut]; fin_cases k <;> rfl

private theorem flp_bsT2_bit2 (a b : Fin 2) :
    (bsT2 2 (by decide)).firstLevelPerm (bit2 a b) = bit2 (a + b + 1) b := by
  funext k; rw [bsT2_def, firstLevelPerm_transvectionCarryAut]; fin_cases k <;> rfl

private theorem rl_bsT1_bit2 (a b : Fin 2) :
    (bsT1 2 (by decide)).restrictLetter (bit2 a b) =
      if b = 1 ∧ a = 1 then bsT2 2 (by decide) else bsT1 2 (by decide) := by
  rw [bsT1_def, bsT2_def, restrictLetter_transvectionAut]; rfl

private theorem rl_bsT2_bit2 (a b : Fin 2) :
    (bsT2 2 (by decide)).restrictLetter (bit2 a b) =
      if b = 0 ∧ a = 0 then bsT1 2 (by decide) else bsT2 2 (by decide) := by
  rw [bsT1_def, bsT2_def, restrictLetter_transvectionCarryAut]; rfl

private theorem flp_bsS1_bit2 (a b : Fin 2) :
    (bsS1 2 (by decide)).firstLevelPerm (bit2 a b) = bit2 a (b + a) := by
  rw [bsS1_def, TreeAut.firstLevelPerm_mul, TreeAut.firstLevelPerm_mul, firstLevelPerm_paperS]
  change piPerm 2 0 1 ((bsT1 2 (by decide)).firstLevelPerm (piPerm 2 0 1 (bit2 a b))) = _
  rw [piPerm2_bit2, flp_bsT1_bit2, piPerm2_bit2]

private theorem flp_bsS2_bit2 (a b : Fin 2) :
    (bsS2 2 (by decide)).firstLevelPerm (bit2 a b) = bit2 a (b + a + 1) := by
  rw [bsS2_def, TreeAut.firstLevelPerm_mul, TreeAut.firstLevelPerm_mul, firstLevelPerm_paperS]
  change piPerm 2 0 1 ((bsT2 2 (by decide)).firstLevelPerm (piPerm 2 0 1 (bit2 a b))) = _
  rw [piPerm2_bit2, flp_bsT2_bit2, piPerm2_bit2]

private theorem rl_bsS1_bit2 (a b : Fin 2) :
    (bsS1 2 (by decide)).restrictLetter (bit2 a b) =
      if a = 1 ∧ b = 1 then bsS2 2 (by decide) else bsS1 2 (by decide) := by
  rw [bsS1_def, bsS2_def, TreeAut.restrictLetter_mul, TreeAut.restrictLetter_mul,
    firstLevelPerm_paperS, restrictLetter_paperS, restrictLetter_paperS]
  change paperS 2 0 1 * (bsT1 2 (by decide)).restrictLetter (piPerm 2 0 1 (bit2 a b)) *
      paperS 2 0 1 = _
  rw [piPerm2_bit2, rl_bsT1_bit2]; split_ifs <;> rfl

private theorem rl_bsS2_bit2 (a b : Fin 2) :
    (bsS2 2 (by decide)).restrictLetter (bit2 a b) =
      if a = 0 ∧ b = 0 then bsS1 2 (by decide) else bsS2 2 (by decide) := by
  rw [bsS1_def, bsS2_def, TreeAut.restrictLetter_mul, TreeAut.restrictLetter_mul,
    firstLevelPerm_paperS, restrictLetter_paperS, restrictLetter_paperS]
  change paperS 2 0 1 * (bsT2 2 (by decide)).restrictLetter (piPerm 2 0 1 (bit2 a b)) *
      paperS 2 0 1 = _
  rw [piPerm2_bit2, rl_bsT2_bit2]; split_ifs <;> rfl

/-- The opposite elementary transvection automorphisms `bsS1 2 _` and `bsS2 2 _` commute in
`TreeAut (Fin 2 → Fin 2)`. -/
theorem bsS1_commute_bsS2 : Commute (bsS1 2 (by decide)) (bsS2 2 (by decide)) := by
  have hS : paperS 2 0 1 * paperS 2 0 1 = 1 := by simpa [sq] using paperS_sq 2 0 1
  rw [Commute, SemiconjBy, bsS1_def, bsS2_def]
  change (paperS 2 0 1 * bsT1 2 (by decide) * paperS 2 0 1) *
      (paperS 2 0 1 * bsT2 2 (by decide) * paperS 2 0 1) =
    (paperS 2 0 1 * bsT2 2 (by decide) * paperS 2 0 1) *
      (paperS 2 0 1 * bsT1 2 (by decide) * paperS 2 0 1)
  calc _ = paperS 2 0 1 * (bsT1 2 (by decide) * (paperS 2 0 1 * paperS 2 0 1) *
          bsT2 2 (by decide)) * paperS 2 0 1 := by group
    _ = paperS 2 0 1 * (bsT2 2 (by decide) * (paperS 2 0 1 * paperS 2 0 1) *
          bsT1 2 (by decide)) * paperS 2 0 1 := by
        rw [hS, mul_one, mul_one, (bsT1_commute_bsT2 2 (by decide)).eq]
    _ = _ := by group

/-- Single-letter section of `bsT1 2 _ ^ 2` at `x : Fin 2 → Fin 2` (`t_1^2 = (t_1^2, t_1^2,
t_1 t_2, t_1 t_2)`). -/
theorem restrictLetter_bsT1_sq (x : Fin 2 → Fin 2) :
    (bsT1 2 (by decide) ^ 2).restrictLetter x =
      if x 1 = 0 then bsT1 2 (by decide) ^ 2 else bsT1 2 (by decide) * bsT2 2 (by decide) := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  have hcomm := (bsT1_commute_bsT2 2 (by decide)).symm.eq
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsT1_bit2, rl_bsT1_bit2, bit2_one,
      fin2_one_add_one, hcomm]

/-- Single-letter section of `bsT2 2 _ ^ 2` at `x : Fin 2 → Fin 2` (`t_2^2 = (t_1 t_2, t_1 t_2,
t_2^2, t_2^2)`). -/
theorem restrictLetter_bsT2_sq (x : Fin 2 → Fin 2) :
    (bsT2 2 (by decide) ^ 2).restrictLetter x =
      if x 1 = 0 then bsT1 2 (by decide) * bsT2 2 (by decide) else bsT2 2 (by decide) ^ 2 := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  have hcomm := (bsT1_commute_bsT2 2 (by decide)).symm.eq
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsT2_bit2, rl_bsT2_bit2, bit2_one,
      fin2_one_add_one, hcomm]

/-- Single-letter section of `bsT1 2 _ * bsT2 2 _` at `x : Fin 2 → Fin 2`. -/
theorem restrictLetter_bsT1_mul_bsT2 (x : Fin 2 → Fin 2) :
    (bsT1 2 (by decide) * bsT2 2 (by decide)).restrictLetter x =
      if x 0 = 0 ∧ x 1 = 0 then bsT1 2 (by decide) ^ 2
      else if x 0 = 1 ∧ x 1 = 1 then bsT2 2 (by decide) ^ 2
      else bsT1 2 (by decide) * bsT2 2 (by decide) := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsT2_bit2, rl_bsT1_bit2, rl_bsT2_bit2,
      bit2_zero, bit2_one, fin2_one_add_one]

/-- Single-letter section of `bsS1 2 _ ^ 2` at `x : Fin 2 → Fin 2` (`s_1^2 = (s_1^2, s_1 s_2,
s_1^2, s_1 s_2)`). -/
theorem restrictLetter_bsS1_sq (x : Fin 2 → Fin 2) :
    (bsS1 2 (by decide) ^ 2).restrictLetter x =
      if x 0 = 0 then bsS1 2 (by decide) ^ 2 else bsS1 2 (by decide) * bsS2 2 (by decide) := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  have hcomm := bsS1_commute_bsS2.symm.eq
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsS1_bit2, rl_bsS1_bit2, bit2_zero,
      fin2_one_add_one, hcomm]

/-- Single-letter section of `bsS2 2 _ ^ 2` at `x : Fin 2 → Fin 2` (`s_2^2 = (s_1 s_2, s_2^2,
s_1 s_2, s_2^2)`). -/
theorem restrictLetter_bsS2_sq (x : Fin 2 → Fin 2) :
    (bsS2 2 (by decide) ^ 2).restrictLetter x =
      if x 0 = 0 then bsS1 2 (by decide) * bsS2 2 (by decide) else bsS2 2 (by decide) ^ 2 := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  have hcomm := bsS1_commute_bsS2.symm.eq
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsS2_bit2, rl_bsS2_bit2, bit2_zero,
      fin2_one_add_one, hcomm]

/-- Single-letter section of `bsS1 2 _ * bsS2 2 _` at `x : Fin 2 → Fin 2`. -/
theorem restrictLetter_bsS1_mul_bsS2 (x : Fin 2 → Fin 2) :
    (bsS1 2 (by decide) * bsS2 2 (by decide)).restrictLetter x =
      if x 0 = 0 ∧ x 1 = 0 then bsS1 2 (by decide) ^ 2
      else if x 0 = 1 ∧ x 1 = 1 then bsS2 2 (by decide) ^ 2
      else bsS1 2 (by decide) * bsS2 2 (by decide) := by
  rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [sq, TreeAut.restrictLetter_mul, flp_bsS2_bit2, rl_bsS1_bit2, rl_bsS2_bit2,
      bit2_zero, bit2_one, fin2_one_add_one]

private def famGT : Fin 3 → TreeAut (Fin 2 → Fin 2)
  | 0 => bsT1 2 (by decide) ^ 2
  | 1 => bsT1 2 (by decide) * bsT2 2 (by decide)
  | _ => bsT2 2 (by decide) ^ 2

private def famHT : Fin 3 → TreeAut (Fin 2)
  | 0 => freeGenA | 1 => freeGenB | _ => freeGenC

private def stepT : Fin 3 → (Fin 2 → Fin 2) → Fin 3
  | 0, x => if x 1 = 0 then 0 else 1
  | 1, x => if x 0 = 0 ∧ x 1 = 0 then 0 else if x 0 = 1 ∧ x 1 = 1 then 2 else 1
  | _, x => if x 1 = 0 then 1 else 2

private theorem intertwine_familyT (q : Fin 3) (v : List (Fin 2 → Fin 2)) :
    famHT q (section4WordEncode v) = section4WordEncode (famGT q v) := by
  rw [section4WordEncode_def]
  refine TreeAut.blockEncodeWord_family section4BlockEquiv famGT famHT stepT
    (fun s x ↦ ?_) (fun s x ↦ ?_) (fun s x ↦ ?_) q v
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famGT, famHT, freeGenA_def, freeGenB_def, freeGenC_def, sq,
        TreeAut.firstLevelPerm_mul, flp_bsT1_bit2, flp_bsT2_bit2, bit2_zero, bit2_one]
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famHT, stepT, freeGenA_def, freeGenB_def, freeGenC_def, bit2_zero, bit2_one]
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    have hcomm := (bsT1_commute_bsT2 2 (by decide)).symm.eq
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famGT, stepT, sq, TreeAut.restrictLetter_mul, flp_bsT1_bit2, flp_bsT2_bit2,
        rl_bsT1_bit2, rl_bsT2_bit2, bit2_zero, bit2_one, fin2_one_add_one, hcomm]

private def famGS : Fin 3 → TreeAut (Fin 2 → Fin 2)
  | 0 => bsS1 2 (by decide) ^ 2
  | 1 => bsS1 2 (by decide) * bsS2 2 (by decide)
  | _ => bsS2 2 (by decide) ^ 2

private def famHS : Fin 3 → TreeAut (Fin 2)
  | 0 => freeGenD | 1 => freeGenE | _ => freeGenF

private def stepS : Fin 3 → (Fin 2 → Fin 2) → Fin 3
  | 0, x => if x 0 = 0 then 0 else 1
  | 1, x => if x 0 = 0 ∧ x 1 = 0 then 0 else if x 0 = 1 ∧ x 1 = 1 then 2 else 1
  | _, x => if x 0 = 0 then 1 else 2

private theorem intertwine_familyS (q : Fin 3) (v : List (Fin 2 → Fin 2)) :
    famHS q (section4WordEncode v) = section4WordEncode (famGS q v) := by
  rw [section4WordEncode_def]
  refine TreeAut.blockEncodeWord_family section4BlockEquiv famGS famHS stepS
    (fun s x ↦ ?_) (fun s x ↦ ?_) (fun s x ↦ ?_) q v
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famGS, famHS, freeGenD_def, freeGenE_def, freeGenF_def, sq,
        TreeAut.firstLevelPerm_mul, flp_bsS1_bit2, flp_bsS2_bit2, bit2_zero, bit2_one]
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famHS, stepS, freeGenD_def, freeGenE_def, freeGenF_def, bit2_zero, bit2_one]
  · rw [fin2_fn_eq_bit2 x]; generalize x 0 = a; generalize x 1 = b
    have hcomm := bsS1_commute_bsS2.symm.eq
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [famGS, stepS, sq, TreeAut.restrictLetter_mul, flp_bsS1_bit2, flp_bsS2_bit2,
        rl_bsS1_bit2, rl_bsS2_bit2, bit2_zero, bit2_one, fin2_one_add_one, hcomm]

/-- First block-intertwining identity: `freeGenA` on `section4WordEncode v` encodes the action of
`bsT1 2 _ ^ 2` on `v`. -/
theorem freeGenA_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenA (section4WordEncode v) = section4WordEncode ((bsT1 2 (by decide) ^ 2) v) :=
  intertwine_familyT 0 v

/-- Second block-intertwining identity: `freeGenB` on `section4WordEncode v` encodes the action of
`bsT1 2 _ * bsT2 2 _` on `v`. -/
theorem freeGenB_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenB (section4WordEncode v) =
      section4WordEncode ((bsT1 2 (by decide) * bsT2 2 (by decide)) v) :=
  intertwine_familyT 1 v

/-- Third block-intertwining identity: `freeGenC` on `section4WordEncode v` encodes the action of
`bsT2 2 _ ^ 2` on `v`. -/
theorem freeGenC_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenC (section4WordEncode v) = section4WordEncode ((bsT2 2 (by decide) ^ 2) v) :=
  intertwine_familyT 2 v

/-- Fourth block-intertwining identity: `freeGenD` on `section4WordEncode v` encodes the action of
`bsS1 2 _ ^ 2` on `v`. -/
theorem freeGenD_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenD (section4WordEncode v) = section4WordEncode ((bsS1 2 (by decide) ^ 2) v) :=
  intertwine_familyS 0 v

/-- Fifth block-intertwining identity: `freeGenE` on `section4WordEncode v` encodes the action of
`bsS1 2 _ * bsS2 2 _` on `v`. -/
theorem freeGenE_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenE (section4WordEncode v) =
      section4WordEncode ((bsS1 2 (by decide) * bsS2 2 (by decide)) v) :=
  intertwine_familyS 1 v

/-- Sixth block-intertwining identity: `freeGenF` on `section4WordEncode v` encodes the action of
`bsS2 2 _ ^ 2` on `v`. -/
theorem freeGenF_section4WordEncode (v : List (Fin 2 → Fin 2)) :
    freeGenF (section4WordEncode v) = section4WordEncode ((bsS2 2 (by decide) ^ 2) v) :=
  intertwine_familyS 2 v

private theorem range_pair_fin2 {G : Type*} (x y : G) :
    Set.range ![x, y] = ({x, y} : Set G) := by
  ext g; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

private theorem range_freeGroup_lift_pair {G : Type*} [Group G] (x y : G) :
    (FreeGroup.lift ![x, y]).range = Subgroup.closure ({x, y} : Set G) := by
  rw [FreeGroup.range_lift_eq_closure, range_pair_fin2]

private theorem freeGroup_lift_intertwines_section4WordEncode (w : FreeGroup (Fin 2))
    (v : List (Fin 2 → Fin 2)) :
    FreeGroup.lift ![freeGenA, freeGenD] w (section4WordEncode v) =
      section4WordEncode
        (FreeGroup.lift ![bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2] w v) := by
  let φ := FreeGroup.lift ![bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2]
  let ψ := FreeGroup.lift ![freeGenA, freeGenD]
  have hw : w ∈ TreeAut.blockEncodeIntertwineSubgroup section4BlockEquiv φ ψ := by
    have htop : (⊤ : Subgroup (FreeGroup (Fin 2))) ≤
        TreeAut.blockEncodeIntertwineSubgroup section4BlockEquiv φ ψ := by
      rw [← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, TreeAut.mem_blockEncodeIntertwineSubgroup_iff]
      intro u; fin_cases i
      · simpa [φ, ψ, section4WordEncode_def] using freeGenA_section4WordEncode u
      · simpa [φ, ψ, section4WordEncode_def] using freeGenD_section4WordEncode u
    exact htop trivial
  rw [TreeAut.mem_blockEncodeIntertwineSubgroup_iff] at hw
  simpa [φ, ψ, section4WordEncode_def] using hw v

/-- Group isomorphism between the subgroup $\langle t_1^2, s_1^2 \rangle \le
\mathrm{Aut}(\mathcal{T}_4)$ and the subgroup $\langle a, d \rangle \le
\mathrm{Aut}(\mathcal{T}_2)$ induced by prefix-block intertwining. -/
noncomputable def closureBsSqMulEquivClosureFreeGen :
    Subgroup.closure ({bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2} :
      Set (TreeAut (Fin 2 → Fin 2))) ≃*
    Subgroup.closure ({freeGenA, freeGenD} : Set (TreeAut (Fin 2))) :=
  (MulEquiv.subgroupCongr
    (range_freeGroup_lift_pair (bsT1 2 (by decide) ^ 2) (bsS1 2 (by decide) ^ 2)).symm).trans
    ((TreeAut.blockEncodeRangeEquiv section4BlockEquiv
      (φ := FreeGroup.lift ![bsT1 2 (by decide) ^ 2, bsS1 2 (by decide) ^ 2])
      (ψ := FreeGroup.lift ![freeGenA, freeGenD])
      (fun w u ↦ by simpa [section4WordEncode_def] using
        freeGroup_lift_intertwines_section4WordEncode w u)).trans
      (MulEquiv.subgroupCongr (range_freeGroup_lift_pair freeGenA freeGenD)))

/-- The free-group homomorphism `FreeGroup (Fin 2) →* TreeAut (Fin 2)` sending generators `0, 1`
to `freeGenA` and `freeGenD` is injective. -/
theorem injective_freeGroup_lift_freeGenA_freeGenD :
    Function.Injective (FreeGroup.lift ![freeGenA, freeGenD]) := by
  intro w₁ w₂ hw
  apply injective_freeGroup_lift_bsT1Sq_bsS1Sq
  exact (TreeAut.eq_iff_of_blockEncode section4BlockEquiv
    (fun w u ↦ by simpa [section4WordEncode_def] using
      freeGroup_lift_intertwines_section4WordEncode w u) w₁ w₂).mp hw

/-- Explicit group isomorphism from the rank-$2$ free group `FreeGroup (Fin 2)` onto the subgroup
$\langle a, d \rangle \le \mathrm{Aut}(\mathcal{T}_2)$ generated by `freeGenA` and `freeGenD`. -/
noncomputable def freeGroupRankTwoMulEquiv :
    FreeGroup (Fin 2) ≃* Subgroup.closure ({freeGenA, freeGenD} : Set (TreeAut (Fin 2))) :=
  (MonoidHom.ofInjective injective_freeGroup_lift_freeGenA_freeGenD).trans
    (MulEquiv.subgroupCongr (range_freeGroup_lift_pair freeGenA freeGenD))

/-- Evaluating `freeGroupRankTwoMulEquiv` on `w` yields `FreeGroup.lift ![freeGenA, freeGenD] w`
in `TreeAut (Fin 2)`. -/
@[simp]
theorem coe_freeGroupRankTwoMulEquiv_apply (w : FreeGroup (Fin 2)) :
    ((freeGroupRankTwoMulEquiv w :
      Subgroup.closure ({freeGenA, freeGenD} : Set (TreeAut (Fin 2)))) : TreeAut (Fin 2)) =
      FreeGroup.lift ![freeGenA, freeGenD] w := by rfl

/-- Explicit rank-$2$ `FreeGroupBasis` indexed by `Fin 2` for the subgroup generated by `freeGenA`
and `freeGenD` in `TreeAut (Fin 2)`. -/
noncomputable def freeGenBasis :
    FreeGroupBasis (Fin 2) (Subgroup.closure ({freeGenA, freeGenD} : Set (TreeAut (Fin 2)))) :=
  (FreeGroupBasis.ofFreeGroup (Fin 2)).map freeGroupRankTwoMulEquiv

/-- The subgroup $\langle a, d \rangle \le \mathrm{Aut}(\mathcal{T}_2)$ generated by `freeGenA`
and `freeGenD` is a free group. -/
theorem isFreeGroup_closure_freeGenA_freeGenD :
    IsFreeGroup (Subgroup.closure ({freeGenA, freeGenD} : Set (TreeAut (Fin 2)))) :=
  IsFreeGroup.ofMulEquiv freeGroupRankTwoMulEquiv

/-- The free-group homomorphism `FreeGroup (Fin 2) →* TreeAut.finiteStateSubgroup (Fin 2)` sending
`0, 1` to `freeGenAFiniteState` and `freeGenDFiniteState` is injective. -/
theorem injective_freeGroup_lift_freeGenFiniteState :
    Function.Injective (FreeGroup.lift ![freeGenAFiniteState, freeGenDFiniteState]) := by
  have hcomp :
      (TreeAut.finiteStateSubgroup (Fin 2)).subtype.comp
        (FreeGroup.lift ![freeGenAFiniteState, freeGenDFiniteState]) =
      FreeGroup.lift ![freeGenA, freeGenD] := by
    apply FreeGroup.ext_hom; intro i; fin_cases i <;> simp
  intro w₁ w₂ hw
  exact injective_freeGroup_lift_freeGenA_freeGenD
    (by simpa [← hcomp] using congrArg (TreeAut.finiteStateSubgroup (Fin 2)).subtype hw)

/-- Explicit group isomorphism from the rank-$2$ free group `FreeGroup (Fin 2)` onto the subgroup
$\langle a, d \rangle \le \mathrm{FAut}(\mathcal{T}_2)$ inside
`TreeAut.finiteStateSubgroup (Fin 2)`. -/
noncomputable def freeGroupRankTwoFiniteStateMulEquiv :
    FreeGroup (Fin 2) ≃*
      Subgroup.closure
        ({freeGenAFiniteState, freeGenDFiniteState} : Set (TreeAut.finiteStateSubgroup (Fin 2))) :=
  (MonoidHom.ofInjective injective_freeGroup_lift_freeGenFiniteState).trans
    (MulEquiv.subgroupCongr
      (range_freeGroup_lift_pair freeGenAFiniteState freeGenDFiniteState))

/-- Explicit rank-$2$ `FreeGroupBasis` indexed by `Fin 2` for the subgroup generated by
`freeGenAFiniteState` and `freeGenDFiniteState` inside `TreeAut.finiteStateSubgroup (Fin 2)`. -/
noncomputable def freeGenFiniteStateBasis :
    FreeGroupBasis (Fin 2)
      (Subgroup.closure
        ({freeGenAFiniteState, freeGenDFiniteState} :
          Set (TreeAut.finiteStateSubgroup (Fin 2)))) :=
  (FreeGroupBasis.ofFreeGroup (Fin 2)).map freeGroupRankTwoFiniteStateMulEquiv

/-- The subgroup generated by `freeGenAFiniteState` and `freeGenDFiniteState` inside
`TreeAut.finiteStateSubgroup (Fin 2)` is a free group. -/
theorem isFreeGroup_closure_freeGenFiniteState :
    IsFreeGroup
      (Subgroup.closure
        ({freeGenAFiniteState, freeGenDFiniteState} :
          Set (TreeAut.finiteStateSubgroup (Fin 2)))) :=
  IsFreeGroup.ofMulEquiv freeGroupRankTwoFiniteStateMulEquiv

end IntertwiningAndTheorem2

end Papers.arxiv_2309_01241
