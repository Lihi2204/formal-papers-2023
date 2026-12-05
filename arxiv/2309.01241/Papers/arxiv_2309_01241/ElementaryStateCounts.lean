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

public import Papers.arxiv_2309_01241.TransvectionStates

/-!
# Elementary Matrix State Counts

This module formalizes Theorem 1 (`\label{estimation_of_automaton_size}`, items 1–3) of Section 3
of Andriy Oliynyk and Veronika Prokhorchuk, *On a finite state representation of $GL(n,\mathbb{Z})$*
(`arXiv:2309.01241`, `arXiv:2309.01241v1`), together with genuine-carrier counterexamples and sharp
repaired theorems under standard Lean axioms:

1. **Permutation matrices (Theorem 1, item 1)**: exact state count $m(A) = 1$ for `elemSwap i j`
   and every permutation matrix (`stateCount_phiGL_elemSwap`, `stateCount_phiGL_permutationGL`,
   `stateCount_phiGL_of_mem_range_permutationGL`).
2. **Sign-flip matrices (Theorem 1, item 2 — factorizations, sharp repair, and counterexamples)**:
   the elementary factorizations `elemSignFlip_i0_eq_prod` and `elemSignFlip_eq_conj_i0`, the
   factorization bound $m(E_i) \le 8$ (`stateCount_phiGL_elemSignFlip_le_eight`), the $2$-adic
   two's-complement Mealy automaton `diagFlipMealy` proving $m(E_i) = 2 \ne 8$
   (`stateCount_phiGL_elemSignFlip_eq_two`, `stateCount_phiGL_elemSignFlip_ne_eight`), and the
   non-existence of a homomorphism sending $T_{21}(1), E_{12}$ to the literal `paperT1, paperS`
   (`not_exists_hom_GL_paperT1_paperS`).
3. **Elementary transvections (Theorem 1, item 3)**: swap-conjugation formulas relating
   $T_{ij}(k)$ to $T_{21}(k)$ (`elemSwap_mul_elemTransv_mul_elemSwap`, `elemTransv_i0_i1_eq_conj`,
   `elemTransv_i0_eq_conj`, `elemTransv_i1_eq_conj`, `elemTransv_eq_double_conj`) and the exact
   state count $m(T_{ij}(k)) = |k| + 1$ (`stateCount_phiGL_elemTransv`).

## Main declarations

- `Papers.arxiv_2309_01241.stateCount_phiGL_elemSwap`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_permutationGL`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_of_mem_range_permutationGL`
- `Papers.arxiv_2309_01241.elemSignFlip_i0_eq_prod`,
  `Papers.arxiv_2309_01241.elemSignFlip_eq_conj_i0`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_elemSignFlip_le_eight`,
  `Papers.arxiv_2309_01241.diagFlipMealy`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_elemSignFlip_eq_two`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_elemSignFlip_ne_eight`,
  `Papers.arxiv_2309_01241.not_exists_hom_GL_paperT1_paperS`
- `Papers.arxiv_2309_01241.elemSwap_mul_elemTransv_mul_elemSwap`,
  `Papers.arxiv_2309_01241.elemTransv_i0_i1_eq_conj`,
  `Papers.arxiv_2309_01241.elemTransv_i0_eq_conj`,
  `Papers.arxiv_2309_01241.elemTransv_i1_eq_conj`,
  `Papers.arxiv_2309_01241.elemTransv_eq_double_conj`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_elemTransv`

## Source correspondence & errata

- `references.tex` (`arXiv:2309.01241v1`), lines 221–270.
- See `README.md#formalization-notes` for Theorem 1(2) ($m(E_i) = 2$ vs. $8$) and
  `not_exists_hom_GL_paperT1_paperS`.
-/

public section

namespace Papers.arxiv_2309_01241

open TreeAut TreeAut.BrunnerSidki

/-! ### 1. Permutation Matrices (Theorem 1, Item 1) -/

section Permutations

/-- The product of two rooted tree automorphisms with state count `1` again has state count `1`. -/
theorem stateCount_mul_eq_one {X : Type*} {g h : TreeAut X}
    (hg : g.stateCount = 1) (hh : h.stateCount = 1) : (g * h).stateCount = 1 := by
  obtain ⟨σ, rfl⟩ := TreeAut.stateCount_eq_one_iff_exists_constPermAut.mp hg
  obtain ⟨τ, rfl⟩ := TreeAut.stateCount_eq_one_iff_exists_constPermAut.mp hh
  rw [← map_mul, TreeAut.stateCount_constPermAut]

/-- Every elementary coordinate-swap matrix `elemSwap i j` has exact state count `1`. -/
@[grind =]
theorem stateCount_phiGL_elemSwap (n : ℕ) (i j : Fin n) :
    (phiGL n (elemSwap i j)).unop.stateCount = 1 := by
  rw [phiGL_elemSwap, MulOpposite.unop_op, stateCount_paperS]

/-- Every permutation matrix `TauCeti.permutationGL σ` in `GL (Fin n) ℤ` has state count `1`. -/
@[grind =]
theorem stateCount_phiGL_permutationGL (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (phiGL n (TauCeti.permutationGL σ)).unop.stateCount = 1 := by
  rw [phiGL_def, TreeAut.BrunnerSidki.brunnerSidkiHom_permutationGL,
    TreeAut.stateCount_constPermAut]

/-- Every matrix in `(TauCeti.permutationGL).range` has exact state count `1` under `phiGL n`. -/
theorem stateCount_phiGL_of_mem_range_permutationGL {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hA : A ∈ (TauCeti.permutationGL (ι := Fin n) (k := ℤ)).range) :
    (phiGL n A).unop.stateCount = 1 := by
  rcases hA with ⟨σ, rfl⟩; exact stateCount_phiGL_permutationGL n σ

end Permutations

/-! ### 2. Sign-Flip Matrices: Factorizations, Sharp State Count, and Counterexamples -/

section SignFlips

/-- `elemSwap i j` is an involution in `GL (Fin n) ℤ`. -/
theorem elemSwap_sq {n : ℕ} (i j : Fin n) : elemSwap i j ^ 2 = 1 := by
  rw [elemSwap_def, sq, ← map_mul, Equiv.swap_mul_self, map_one]

/-- `elemSwap i j` equals its own inverse in `GL (Fin n) ℤ`. -/
@[simp]
theorem elemSwap_inv {n : ℕ} (i j : Fin n) : (elemSwap i j)⁻¹ = elemSwap i j := by
  rw [inv_eq_iff_mul_eq_one, ← sq, elemSwap_sq]

/-- `elemSignFlip i` is an involution in `GL (Fin n) ℤ`. -/
theorem elemSignFlip_sq {n : ℕ} (i : Fin n) : elemSignFlip i ^ 2 = 1 := by
  rw [elemSignFlip_def, sq, ← map_mul]
  convert map_one TauCeti.diagGL; ext k; by_cases hk : k = i <;> simp [hk]

/-- `elemSignFlip i` equals its own inverse in `GL (Fin n) ℤ`. -/
@[simp]
theorem elemSignFlip_inv {n : ℕ} (i : Fin n) : (elemSignFlip i)⁻¹ = elemSignFlip i := by
  rw [inv_eq_iff_mul_eq_one, ← sq, elemSignFlip_sq]

/-- Elementary factorization $E_1 = T_{21}(1) E_{12} T_{21}(-1) E_{12} T_{21}(1) E_{12}$
for $n \ge 2$. -/
theorem elemSignFlip_i0_eq_prod {n : ℕ} (hn : 2 ≤ n) :
    elemSignFlip (i0 n hn) =
      elemTransv (h10 n hn) 1 * elemSwap (i0 n hn) (i1 n hn) *
        elemTransv (h10 n hn) (-1) * elemSwap (i0 n hn) (i1 n hn) *
        elemTransv (h10 n hn) 1 * elemSwap (i0 n hn) (i1 n hn) := by
  let P : Matrix.GeneralLinearGroup (Fin n) ℤ :=
    TauCeti.permutationGL (Equiv.swap (i0 n hn) (i1 n hn))
  have hP (r s : Fin n) : (P : Matrix (Fin n) (Fin n) ℤ) r s =
      if r = Equiv.swap (i0 n hn) (i1 n hn) s then 1 else 0 := by
    have h := TauCeti.coe_mul_permutationGL_apply (k := ℤ)
      (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) (Equiv.swap (i0 n hn) (i1 n hn)) r s
    rw [one_mul] at h; simpa [P, Units.val_one, Matrix.one_apply] using h
  have hPmul (M : Matrix (Fin n) (Fin n) ℤ) (r s : Fin n) :
      (M * (P : Matrix (Fin n) (Fin n) ℤ)) r s = M r (Equiv.swap (i0 n hn) (i1 n hn) s) := by
    rw [Matrix.mul_apply]
    have hs (k : Fin n) : M r k * (P : Matrix (Fin n) (Fin n) ℤ) k s =
        if k = Equiv.swap (i0 n hn) (i1 n hn) s then M r k else 0 := by
      rw [hP]; split_ifs <;> simp
    simp [hs]
  have hMulT (c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) (r s : Fin n) :
      (M * (TauCeti.transvectionUnit (h10 n hn) c : Matrix (Fin n) (Fin n) ℤ)) r s =
        if s = i0 n hn then M r (i0 n hn) + c * M r (i1 n hn) else M r s := by
    rw [TauCeti.coe_transvectionUnit]
    by_cases hs : s = i0 n hn <;> [(subst hs; simp [Matrix.mul_transvection_apply_same]); simp [hs]]
  have hT1 (r s : Fin n) :
      (TauCeti.transvectionUnit (h10 n hn) (1 : ℤ) : Matrix (Fin n) (Fin n) ℤ) r s =
        (if r = s then 1 else 0) + (if r = i1 n hn ∧ s = i0 n hn then 1 else 0) := by
    simp [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.one_apply,
      Matrix.single_apply, eq_comm]
  rw [elemSignFlip_def, elemTransv_def, elemTransv_def, elemSwap_def]
  change TauCeti.diagGL (Pi.mulSingle (i0 n hn) (-1 : ℤˣ)) =
    TauCeti.transvectionUnit (h10 n hn) 1 * P * TauCeti.transvectionUnit (h10 n hn) (-1) * P *
      TauCeti.transvectionUnit (h10 n hn) 1 * P
  apply Units.ext; ext a b; rw [TauCeti.diagGL_apply]
  simp only [Units.val_mul, hPmul, hMulT, hT1]
  have hne := h10 n hn
  rcases eq_or_ne a (i0 n hn) with rfl | ha0
  · rcases eq_or_ne b (i0 n hn) with rfl | hb0
    · simp [hne, hne.symm]
    · rcases eq_or_ne b (i1 n hn) with rfl | hb1
      · simp [hne, hne.symm]
      · simp [hb0, Ne.symm hb0, hne.symm, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
  · rcases eq_or_ne a (i1 n hn) with rfl | ha1
    · rcases eq_or_ne b (i0 n hn) with rfl | hb0
      · simp [hne]
      · rcases eq_or_ne b (i1 n hn) with rfl | hb1
        · simp [hne]
        · simp [hb0, Ne.symm hb1, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
    · rcases eq_or_ne b (i0 n hn) with rfl | hb0
      · simp [ha0, ha1]
      · rcases eq_or_ne b (i1 n hn) with rfl | hb1
        · simp [ha0, ha1]
        · simp [ha0, ha1, hb0, Equiv.swap_apply_of_ne_of_ne hb0 hb1]

/-- Conjugation identity $E_i = E_{1i} E_1 E_{1i}$ expressing any diagonal sign-flip matrix as a
swap conjugate of `elemSignFlip (i0 n hn)`. -/
theorem elemSignFlip_eq_conj_i0 {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    elemSignFlip i =
      elemSwap (i0 n hn) i * elemSignFlip (i0 n hn) * elemSwap (i0 n hn) i := by
  symm
  calc elemSwap (i0 n hn) i * elemSignFlip (i0 n hn) * elemSwap (i0 n hn) i
      = TauCeti.permutationGL (Equiv.swap (i0 n hn) i) *
          TauCeti.diagGL (Pi.mulSingle (i0 n hn) (-1 : ℤˣ)) *
          (TauCeti.permutationGL (Equiv.swap (i0 n hn) i))⁻¹ := by
        rw [← elemSwap_def (i0 n hn) i, elemSwap_inv, elemSwap_def, elemSignFlip_def]
    _ = elemSignFlip i := by
        rw [TauCeti.permutationGL_mul_diagGL_mul_inv, elemSignFlip_def]
        congr 1; funext k
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hk0 : k = i0 n hn
          · subst hk0; simp [hki, Ne.symm hki]
          · simp [hki, hk0, Equiv.swap_apply_of_ne_of_ne hk0 hki]

/-- Upper bound `(phiGL n (elemSignFlip i)).unop.stateCount ≤ 8` obtained from the elementary
factorizations `elemSignFlip_i0_eq_prod` and `elemSignFlip_eq_conj_i0` via
`stateCount_phiGL_listProd_le`. -/
theorem stateCount_phiGL_elemSignFlip_le_eight {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (phiGL n (elemSignFlip i)).unop.stateCount ≤ 8 := by
  have hpos : (phiGL n (elemTransv (h10 n hn) 1)).unop.stateCount = 2 := by
    rw [phiGL_elemTransv_h10_one, MulOpposite.unop_op, ← pow_one (bsT1 n hn)]
    exact stateCount_bsT1_pow hn le_rfl
  have hneg : (phiGL n (elemTransv (h10 n hn) (-1))).unop.stateCount = 2 := by
    have hinv : elemTransv (h10 n hn) (-1) = (elemTransv (h10 n hn) 1)⁻¹ := by
      rw [elemTransv_def, elemTransv_def, TauCeti.transvectionUnit_inv]
    rw [hinv, map_inv, MulOpposite.unop_inv, TreeAut.stateCount_inv, hpos]
  let L : List (Matrix.GeneralLinearGroup (Fin n) ℤ) :=
    [elemSwap (i0 n hn) i, elemTransv (h10 n hn) 1, elemSwap (i0 n hn) (i1 n hn),
      elemTransv (h10 n hn) (-1), elemSwap (i0 n hn) (i1 n hn), elemTransv (h10 n hn) 1,
      elemSwap (i0 n hn) (i1 n hn), elemSwap (i0 n hn) i]
  have hprod : L.prod = elemSignFlip i := by
    rw [elemSignFlip_eq_conj_i0 hn i, elemSignFlip_i0_eq_prod hn]; simp [L, mul_assoc]
  have hle := stateCount_phiGL_listProd_le n L
  rw [hprod] at hle
  exact hle.trans_eq (by
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      stateCount_phiGL_elemSwap, hpos, hneg]
    decide)

/-- Coordinate bit-flip permutation on `ι → Fin 2` swapping bit `i` (`0 ↔ 1`) and fixing all
other coordinates. -/
def coordFlipBit {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Fin 2) where
  toFun x k := if k = i then Equiv.swap (0 : Fin 2) 1 (x i) else x k
  invFun x k := if k = i then Equiv.swap (0 : Fin 2) 1 (x i) else x k
  left_inv x := by funext k; by_cases hk : k = i <;> simp [hk]
  right_inv x := by funext k; by_cases hk : k = i <;> simp [hk]

/-- Definitional unfolding of `coordFlipBit i` as a function on `ι → Fin 2`. -/
theorem coordFlipBit_def {ι : Type*} [DecidableEq ι] (i : ι) :
    (coordFlipBit i : (ι → Fin 2) → (ι → Fin 2)) =
      fun x k ↦ if k = i then Equiv.swap (0 : Fin 2) 1 (x i) else x k := by rfl

/-- Evaluating `coordFlipBit i x` at coordinate `k`. -/
@[simp, grind =]
theorem coordFlipBit_apply {ι : Type*} [DecidableEq ι] (i : ι) (x : ι → Fin 2) (k : ι) :
    coordFlipBit i x k = if k = i then Equiv.swap (0 : Fin 2) 1 (x i) else x k := by rfl

/-- Two-state `Bool` Mealy automaton realizing $2$-adic two's-complement negation on coordinate
`i`: state `false` copies bits until the first `1` at coordinate `i`, after which state `true`
flips all subsequent bits at coordinate `i`. -/
def diagFlipMealy {ι : Type*} [DecidableEq ι] (i : ι) :
    TreeAut.MealyAutomaton Bool (ι → Fin 2) where
  output b := if b then coordFlipBit i else 1
  step b x := b || decide (x i = 1)

/-- Output permutation of `diagFlipMealy i` at state `b : Bool`. -/
@[simp, grind =]
theorem diagFlipMealy_output {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool) :
    (diagFlipMealy i).output b = if b then coordFlipBit i else 1 := by rfl

/-- State transition of `diagFlipMealy i` at state `b : Bool` and input `x`. -/
@[simp, grind =]
theorem diagFlipMealy_step {ι : Type*} [DecidableEq ι] (i : ι) (b : Bool) (x : ι → Fin 2) :
    (diagFlipMealy i).step b x = (b || decide (x i = 1)) := by rfl

private theorem vecMul_elemSignFlip {n : ℕ} (i : Fin n) (v : Fin n → ℤ) (j : Fin n) :
    Matrix.vecMul v (elemSignFlip i : Matrix (Fin n) (Fin n) ℤ) j =
      if j = i then -v i else v j := by
  rw [elemSignFlip_def, Matrix.vecMul, dotProduct]
  have hcol : ∀ a : Fin n,
      (TauCeti.diagGL (Pi.mulSingle i (-1 : ℤˣ)) : Matrix (Fin n) (Fin n) ℤ) a j =
        if a = j then if j = i then -1 else 1 else 0 := fun a ↦ by
    rw [TauCeti.diagGL_apply]
    by_cases haj : a = j <;> [(subst haj; by_cases hij : a = i <;> simp [hij]); simp [haj]]
  simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hji : j = i <;> [(subst hji; simp); simp [hji]]

/-- State `b : Bool` of `diagFlipMealy i` induces
`affine2AdicAut (elemSignFlip i) (if b then -Pi.single i 1 else 0)`. -/
theorem diagFlipMealy_toTreeAut {n : ℕ} (i : Fin n) (b : Bool) :
    (diagFlipMealy i).toTreeAut b =
      affine2AdicAut (elemSignFlip i) (if b then -Pi.single i (1 : ℤ) else 0) := by
  let g : Bool → TreeAut (Fin n → Fin 2) :=
    fun s ↦ affine2AdicAut (elemSignFlip i) (if s then (-Pi.single i (1 : ℤ) : Fin n → ℤ) else 0)
  refine ((diagFlipMealy i).eq_toTreeAut_of_wreathMk (g := g) (fun s ↦ ?_) b).symm
  have hs (x : Fin n → Fin 2) (k : Fin n) :
      (Matrix.vecMul (fun a ↦ ((x a : Fin 2) : ℤ)) (elemSignFlip i : Matrix (Fin n) (Fin n) ℤ) +
        (if s then (-Pi.single i (1 : ℤ) : Fin n → ℤ) else 0)) k =
        if k = i then -((x i : Fin 2) : ℤ) - (if s then 1 else 0) else ((x k : Fin 2) : ℤ) := by
    rw [Pi.add_apply, vecMul_elemSignFlip]
    by_cases hk : k = i <;> cases s <;> simp [hk, sub_eq_add_neg]
  have hbit : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  change g s = _; rw [← wreathMk_firstLevelPerm_restrictLetter (g s)]
  refine congrArg₂ wreathMk ?_ (funext fun x ↦ ?_)
  · ext x k; dsimp [g]; rw [firstLevelPerm_affine2AdicAut, hs x k]
    refine Int.natCast_inj.mp ?_; rw [modTwoFin_val]; simp only [diagFlipMealy_output]
    by_cases hk : k = i
    · subst hk; rcases hbit (x k) with hxi | hxi <;> cases s <;> simp [hxi]
    · rcases hbit (x k) with hxk | hxk <;> cases s <;> simp [hk, hxk]
  · dsimp [g]; rw [restrictLetter_affine2AdicAut]
    refine congrArg (affine2AdicAut (elemSignFlip i)) (funext fun k ↦ ?_)
    rw [carryStep_def]; dsimp only; rw [hs x k]
    by_cases hk : k = i
    · subst hk; rcases hbit (x k) with hxi | hxi <;> cases s <;> simp [hxi]
    · have := (x k).2
      by_cases hxi : x i = 1 <;> cases s <;> simp [hk, hxi] <;> omega

/-- State `false` of `diagFlipMealy i` realizes `(phiGL n (elemSignFlip i)).unop`. -/
theorem diagFlipMealy_toTreeAut_false {n : ℕ} (i : Fin n) :
    (diagFlipMealy i).toTreeAut false = (phiGL n (elemSignFlip i)).unop := by
  rw [diagFlipMealy_toTreeAut, unop_phiGL]; simp

/-- Sharp repaired state count for diagonal sign-flip matrices: every `elemSignFlip i` in
`GL (Fin n) ℤ` has exact state count `2` under `phiGL n`. -/
@[grind =]
theorem stateCount_phiGL_elemSignFlip_eq_two (n : ℕ) (i : Fin n) :
    (phiGL n (elemSignFlip i)).unop.stateCount = 2 := by
  rw [← diagFlipMealy_toTreeAut_false]
  have hinj : Function.Injective (diagFlipMealy i).toTreeAut := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first | rfl |
      exact absurd (congrArg (fun g : TreeAut (Fin n → Fin 2) ↦ g.firstLevelPerm 0 i) h) (by simp)
  have hreach : ∀ s : Bool,
      ∃ v : List (Fin n → Fin 2), (diagFlipMealy i).stepWord false v = s := by
    rintro (_ | _) <;> [exact ⟨[], rfl⟩; exact ⟨[Pi.single i (1 : Fin 2)], by simp⟩]
  rw [(diagFlipMealy i).stateCount_toTreeAut_eq_of_injective_of_reachable false hinj hreach,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Genuine-carrier refutation of the claim $m(E_i) = 8$: for every `n` and `i : Fin n`,
`(phiGL n (elemSignFlip i)).unop.stateCount ≠ 8`. -/
theorem stateCount_phiGL_elemSignFlip_ne_eight (n : ℕ) (i : Fin n) :
    (phiGL n (elemSignFlip i)).unop.stateCount ≠ 8 := by
  rw [stateCount_phiGL_elemSignFlip_eq_two]; decide

private def bit01 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) : Fin n → Fin 2 :=
  fun k ↦ if k = i0 n hn then a else if k = i1 n hn then b else 0

private theorem bit01_i0 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) :
    bit01 n hn a b (i0 n hn) = a := by simp [bit01]

private theorem bit01_i1 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) :
    bit01 n hn a b (i1 n hn) = b := by simp [bit01, h10 n hn]

private theorem bit01_ne_of_fst {n : ℕ} (hn : 2 ≤ n) {a₁ a₂ b₁ b₂ : Fin 2} (ha : a₁ ≠ a₂) :
    bit01 n hn a₁ b₁ ≠ bit01 n hn a₂ b₂ := fun h ↦
  ha (by simpa [bit01_i0] using congrFun h (i0 n hn))

private theorem tauPerm_bit01 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) :
    tauPerm n hn (bit01 n hn a b) = bit01 n hn (a + b) b := by
  funext k; by_cases hk0 : k = i0 n hn
  · subst hk0; simp [bit01_i0, bit01_i1]
  · by_cases hk1 : k = i1 n hn <;> [(subst hk1; simp [hk0, bit01_i1]); simp [bit01, hk0, hk1]]

private theorem sigmaTauPerm_bit01 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) :
    (sigmaPerm n (by omega) * tauPerm n hn) (bit01 n hn a b) = bit01 n hn (a + b + 1) b := by
  funext k; rw [Equiv.Perm.mul_apply, sigmaPerm_apply, tauPerm_bit01]
  change (if k = i0 n hn then bit01 n hn (a + b) b (i0 n hn) + 1
    else bit01 n hn (a + b) b k) = _
  by_cases hk0 : k = i0 n hn
  · subst hk0; simp [bit01_i0]
  · by_cases hk1 : k = i1 n hn <;> [(subst hk1; simp [hk0, bit01_i1]); simp [bit01, hk0, hk1]]

private theorem piPerm_bit01 (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2) :
    piPerm n (i0 n hn) (i1 n hn) (bit01 n hn a b) = bit01 n hn b a := by
  funext k; rw [piPerm_apply]; by_cases hk0 : k = i0 n hn
  · subst hk0; simp [bit01_i0, bit01_i1]
  · by_cases hk1 : k = i1 n hn
    · subst hk1; simp [bit01_i0, bit01_i1]
    · simp [bit01, hk0, hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]

private theorem paperS_bit01_cons (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2)
    (w : List (Fin n → Fin 2)) :
    paperS n (i0 n hn) (i1 n hn) (bit01 n hn a b :: w) =
      bit01 n hn b a :: paperS n (i0 n hn) (i1 n hn) w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperS, piPerm_bit01, restrictLetter_paperS]

private theorem paperT1_bit01_cons (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2)
    (w : List (Fin n → Fin 2)) :
    paperT1 n hn (bit01 n hn a b :: w) =
      bit01 n hn (a + b) b :: if a = 1 ∧ b = 1 then paperT2 n hn w else paperT1 n hn w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT1, tauPerm_bit01, restrictLetter_paperT1,
    bit01_i0, bit01_i1]; split_ifs <;> rfl

private theorem paperT2_bit01_cons (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2)
    (w : List (Fin n → Fin 2)) :
    paperT2 n hn (bit01 n hn a b :: w) =
      bit01 n hn (a + b + 1) b :: if a = 1 ∧ b = 0 then paperT1 n hn w else paperT2 n hn w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT2, sigmaTauPerm_bit01, restrictLetter_paperT2,
    bit01_i0, bit01_i1]; split_ifs <;> rfl

private theorem paperT1_inv_bit01_cons (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2)
    (w : List (Fin n → Fin 2)) :
    (paperT1 n hn)⁻¹ (bit01 n hn a b :: w) =
      bit01 n hn (a + b) b :: if a = 0 ∧ b = 1 then (paperT2 n hn)⁻¹ w else (paperT1 n hn)⁻¹ w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT1_inv, tauPerm_bit01, restrictLetter_paperT1_inv,
    bit01_i0, bit01_i1]; split_ifs <;> rfl

private theorem paperT2_inv_bit01_cons (n : ℕ) (hn : 2 ≤ n) (a b : Fin 2)
    (w : List (Fin n → Fin 2)) :
    (paperT2 n hn)⁻¹ (bit01 n hn a b :: w) =
      bit01 n hn (a + b + 1) b ::
        if a = 0 ∧ b = 0 then (paperT1 n hn)⁻¹ w else (paperT2 n hn)⁻¹ w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT2_inv, sigmaTauPerm_bit01,
    restrictLetter_paperT2_inv, bit01_i0, bit01_i1]; split_ifs <;> rfl

private theorem fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl
private theorem fin2_one_eq_zero : ((1 : Fin 2) = 0) = False := by decide
private theorem fin2_zero_eq_one : ((0 : Fin 2) = 1) = False := by decide

/-- No group homomorphism `GL (Fin n) ℤ →* (TreeAut (Fin n → Fin 2))ᵐᵒᵖ` maps
`elemTransv (h10 n hn) 1 ↦ op (paperT1 n hn)` and
`elemSwap (i0 n hn) (i1 n hn) ↦ op (paperS n (i0 n hn) (i1 n hn))`, because the image of the
involution `elemSignFlip (i0 n hn)` fails to have order dividing `2` at depth `3`. -/
theorem not_exists_hom_GL_paperT1_paperS {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ φ : Matrix.GeneralLinearGroup (Fin n) ℤ →* (TreeAut (Fin n → Fin 2))ᵐᵒᵖ,
      φ (elemTransv (h10 n hn) 1) = MulOpposite.op (paperT1 n hn) ∧
      φ (elemSwap (i0 n hn) (i1 n hn)) =
        MulOpposite.op (paperS n (i0 n hn) (i1 n hn)) := by
  rintro ⟨φ, hT, hS⟩
  have hTinv : elemTransv (h10 n hn) (-1) = (elemTransv (h10 n hn) 1)⁻¹ := by
    rw [elemTransv_def, elemTransv_def, TauCeti.transvectionUnit_inv]
  have hφ_inv : φ (elemTransv (h10 n hn) (-1)) = MulOpposite.op (paperT1 n hn)⁻¹ := by
    rw [hTinv, map_inv, hT, MulOpposite.op_inv]
  let g := paperS n (i0 n hn) (i1 n hn) * paperT1 n hn * paperS n (i0 n hn) (i1 n hn) *
    (paperT1 n hn)⁻¹ * paperS n (i0 n hn) (i1 n hn) * paperT1 n hn
  have hφ_E : φ (elemSignFlip (i0 n hn)) = MulOpposite.op g := by
    rw [elemSignFlip_i0_eq_prod hn]; simp only [map_mul, hT, hS, hφ_inv, g, mul_assoc]; rfl
  have hsq : g ^ 2 = 1 := MulOpposite.op_injective (by
    rw [MulOpposite.op_pow, ← hφ_E, ← map_pow, elemSignFlip_sq, map_one, MulOpposite.op_one])
  let w : List (Fin n → Fin 2) := [bit01 n hn 1 0, bit01 n hn 0 0, bit01 n hn 0 0]
  have hg1 : g w = [bit01 n hn 1 0, bit01 n hn 1 0, bit01 n hn 0 1] := by
    simp only [g, w, TreeAut.mul_apply, paperS_bit01_cons, paperT1_bit01_cons,
      paperT2_bit01_cons, paperT1_inv_bit01_cons, paperT2_inv_bit01_cons, TreeAut.apply_nil,
      add_zero, zero_add, fin2_one_add_one, fin2_one_eq_zero, fin2_zero_eq_one,
      and_self, and_true, and_false, ↓reduceIte]
  have hg2 : g (g w) = [bit01 n hn 1 0, bit01 n hn 0 0, bit01 n hn 1 0] := by
    rw [hg1]; simp only [g, TreeAut.mul_apply, paperS_bit01_cons, paperT1_bit01_cons,
      paperT2_bit01_cons, paperT1_inv_bit01_cons, paperT2_inv_bit01_cons, TreeAut.apply_nil,
      add_zero, zero_add, fin2_one_add_one, fin2_one_eq_zero, fin2_zero_eq_one,
      and_self, and_true, and_false, ↓reduceIte]
  have hfix := congrArg (fun u : TreeAut (Fin n → Fin 2) ↦ u w) hsq
  rw [sq, TreeAut.mul_apply, hg2, TreeAut.one_apply] at hfix
  exact bit01_ne_of_fst hn (by decide : (1 : Fin 2) ≠ 0)
    (List.cons.inj (List.cons.inj (List.cons.inj hfix).2).2).1

end SignFlips

/-! ### 3. Elementary Transvections (Theorem 1, Item 3) -/

section Transvections

private theorem elemTransv_congr {n : ℕ} {a b a' b' : Fin n} (ha : a = a') (hb : b = b')
    (h : a ≠ b) (h' : a' ≠ b') (k : ℤ) : elemTransv h k = elemTransv h' k := by
  subst ha hb; rfl

/-- Conjugating `elemTransv huv k` by `elemSwap a b` applies `Equiv.swap a b` to both indices. -/
theorem elemSwap_mul_elemTransv_mul_elemSwap {n : ℕ} (a b : Fin n) {u v : Fin n}
    (huv : u ≠ v) (k : ℤ) :
    elemSwap a b * elemTransv huv k * elemSwap a b =
      elemTransv ((Equiv.swap a b).injective.ne huv) k := by
  have h := TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL
    (A := ℤ) (Equiv.swap a b) huv k
  rw [← elemSwap_def a b, elemSwap_inv, elemSwap_def] at h
  rw [elemSwap_def, elemTransv_def, h, ← elemTransv_def]
  exact elemTransv_congr (by simp) (by simp) _ _ k

/-- Permutation conjugation $T_{12}(k) = E_{12} T_{21}(k) E_{12}$ for $n \ge 2$. -/
theorem elemTransv_i0_i1_eq_conj {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    elemTransv (h10 n hn).symm k =
      elemSwap (i0 n hn) (i1 n hn) * elemTransv (h10 n hn) k * elemSwap (i0 n hn) (i1 n hn) := by
  rw [elemSwap_mul_elemTransv_mul_elemSwap]; exact elemTransv_congr (by simp) (by simp) _ _ k

/-- Permutation conjugation $T_{i1}(k) = E_{2i} T_{21}(k) E_{2i}$ for $i \ne i_0$. -/
theorem elemTransv_i0_eq_conj {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi0 : i ≠ i0 n hn) (k : ℤ) :
    elemTransv hi0 k =
      elemSwap (i1 n hn) i * elemTransv (h10 n hn) k * elemSwap (i1 n hn) i := by
  rw [elemSwap_mul_elemTransv_mul_elemSwap]
  exact elemTransv_congr (by simp)
    (Equiv.swap_apply_of_ne_of_ne (h10 n hn).symm hi0.symm).symm _ _ k

/-- Permutation conjugation $T_{2j}(k) = E_{1j} T_{21}(k) E_{1j}$ for $i_1 \ne j$. -/
theorem elemTransv_i1_eq_conj {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj1 : i1 n hn ≠ j) (k : ℤ) :
    elemTransv hj1 k =
      elemSwap (i0 n hn) j * elemTransv (h10 n hn) k * elemSwap (i0 n hn) j := by
  rw [elemSwap_mul_elemTransv_mul_elemSwap]
  exact elemTransv_congr (Equiv.swap_apply_of_ne_of_ne (h10 n hn) hj1).symm (by simp) _ _ k

/-- Double swap conjugation $T_{ij}(k) = E_{2i} E_{1j} T_{21}(k) E_{1j} E_{2i}$ for $i \ne j$ and
$j \ne i_1$ (covering in particular all $3 \le i, j \le n$ with $i \ne j$). -/
theorem elemTransv_eq_double_conj {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hij : i ≠ j) (hj1 : j ≠ i1 n hn) (k : ℤ) :
    elemTransv hij k =
      elemSwap (i1 n hn) i * elemSwap (i0 n hn) j * elemTransv (h10 n hn) k *
        elemSwap (i0 n hn) j * elemSwap (i1 n hn) i := by
  calc elemTransv hij k
      = elemSwap (i1 n hn) i * elemTransv hj1.symm k * elemSwap (i1 n hn) i := by
        rw [elemSwap_mul_elemTransv_mul_elemSwap]
        exact elemTransv_congr (by simp)
          (Equiv.swap_apply_of_ne_of_ne hj1 hij.symm).symm _ _ k
    _ = _ := by rw [elemTransv_i1_eq_conj hn hj1.symm k]; simp only [mul_assoc]

/-- Exact state count of any elementary transvection `elemTransv hij k` in `GL (Fin n) ℤ`:
`(phiGL n (elemTransv hij k)).unop.stateCount = k.natAbs + 1`. -/
@[grind =]
theorem stateCount_phiGL_elemTransv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : ℤ) :
    (phiGL n (elemTransv hij k)).unop.stateCount = k.natAbs + 1 := by
  rw [phiGL_def, elemTransv_def]
  have hnat (m : ℕ) :
      (brunnerSidkiHom (TauCeti.transvectionUnit hij (m : ℤ))).unop.stateCount = m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := stateCount_transvectionAut_pow_mul_carry hij hm (Nat.zero_le m)
      rwa [show transvectionAut hij ^ (m - 0 : ℕ) * transvectionCarryAut hij ^ 0 =
        (brunnerSidkiHom (TauCeti.transvectionUnit hij (m : ℤ))).unop from by
          rw [Nat.sub_zero, ← zpow_natCast, ← zpow_natCast, Nat.cast_zero,
            transvectionAut_zpow_mul_transvectionCarryAut_zpow, add_zero, Pi.single_zero,
            unop_brunnerSidkiHom]] at h
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simpa using hnat m
  · have hneg : (brunnerSidkiHom (TauCeti.transvectionUnit hij k)).unop =
        ((brunnerSidkiHom (TauCeti.transvectionUnit hij (-k))).unop)⁻¹ := by
      rw [← TauCeti.transvectionUnit_inv, map_inv, MulOpposite.unop_inv, inv_inv]
    rw [hneg, TreeAut.stateCount_inv]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    rw [hm, hnat m, ← Int.natAbs_neg, hm, Int.natAbs_natCast]

/-- `elemTransv hij k` has strictly more than `1` state if and only if `k ≠ 0`. -/
theorem one_lt_stateCount_phiGL_elemTransv_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : ℤ) :
    1 < (phiGL n (elemTransv hij k)).unop.stateCount ↔ k ≠ 0 := by
  rw [stateCount_phiGL_elemTransv]; omega

end Transvections

end Papers.arxiv_2309_01241
