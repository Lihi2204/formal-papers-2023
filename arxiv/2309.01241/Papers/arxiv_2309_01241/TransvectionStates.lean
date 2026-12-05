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

public import Papers.arxiv_2309_01241.Defs

/-!
# Transvection Commutativity, Power State Sets, and Self-Similar Closures

This module formalizes Lemma 1, Equation `(1)`, Lemma 2, and Proposition 1 of Section 3 of
Andriy Oliynyk and Veronika Prokhorchuk, *On a
finite state representation of $GL(n,\mathbb{Z})$* (`arXiv:2309.01241`, `arXiv:2309.01241v1`),
under standard Lean axioms, establishing every statement both for the Brunner–Sidki transvection
pair `(bsT1, bsT2)` (and general coordinate pairs `hij : i ≠ j`) and for the source paper's literal
pair `(paperT1, paperT2)`.

## Main declarations

- **General transvection carry dynamics & Mealy automaton**:
  `Papers.arxiv_2309_01241.transvectionAut_zpow_mul_transvectionCarryAut_zpow`,
  `Papers.arxiv_2309_01241.commute_transvectionAut_transvectionCarryAut`,
  `Papers.arxiv_2309_01241.transvectionPairHom`, `Papers.arxiv_2309_01241.transvectionMealy`,
  `Papers.arxiv_2309_01241.stateSet_transvectionAut_pow_mul_carry`,
  `Papers.arxiv_2309_01241.stateCount_transvectionAut_pow_mul_carry`
- **Lemma 1**: `Papers.arxiv_2309_01241.bsT1_commute_bsT2`,
  `Papers.arxiv_2309_01241.paperT1_commute_paperT2`,
  `Papers.arxiv_2309_01241.firstLevelPerm_paperT1_mul_paperT2`,
  `Papers.arxiv_2309_01241.restrictLetter_paperT1_mul_paperT2`,
  `Papers.arxiv_2309_01241.restrictLetter_paperT2_mul_paperT1`
- **Equation `(1)` & Lemma 2**:
  `Papers.arxiv_2309_01241.restrictLetter_paperT_even_odd`,
  `Papers.arxiv_2309_01241.bsT_pow_mul_injective`,
  `Papers.arxiv_2309_01241.paperT_pow_mul_injective`,
  `Papers.arxiv_2309_01241.stateSet_bsT1_pow_mul_bsT2_pow`,
  `Papers.arxiv_2309_01241.stateSet_paperT1_pow_mul_paperT2_pow`,
  `Papers.arxiv_2309_01241.stateCount_bsT1_pow`, `Papers.arxiv_2309_01241.stateCount_bsT2_pow`,
  `Papers.arxiv_2309_01241.stateCount_paperT1_pow`,
  `Papers.arxiv_2309_01241.stateCount_paperT2_pow`
- **Proposition 1**:
  `Papers.arxiv_2309_01241.selfSimilarClosureBsT1MulEquiv`,
  `Papers.arxiv_2309_01241.selfSimilarClosureBsT2MulEquiv`,
  `Papers.arxiv_2309_01241.selfSimilarClosurePaperT1MulEquiv`,
  `Papers.arxiv_2309_01241.selfSimilarClosurePaperT2MulEquiv`

## Source correspondence

- `references.tex` (`arXiv:2309.01241v1`), Section 3
  (lines 147–219): Lemma 1, Eq. `(1)`,
  Lemma 2, and Proposition 1.

## Formalization Notes

None (Lemma 1, Eq. `(1)`, Lemma 2, and Proposition 1 hold verbatim for both `(paperT1, paperT2)`
and `(bsT1, bsT2)`).
-/

public section

namespace Papers.arxiv_2309_01241

open TreeAut TreeAut.BrunnerSidki

/-! ### 1. General Transvection Carry Mealy Automaton and Self-Similar Closure -/

section GeneralTransvections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem vecMul_transvectionUnit_local {i j : ι} (hij : i ≠ j) (c : ℤ)
    (v : ι → ℤ) (b : ι) :
    Matrix.vecMul v (TauCeti.transvectionUnit hij c : Matrix ι ι ℤ) b =
      v b + if b = j then c * v i else 0 := by
  rw [Matrix.vecMul, dotProduct, TauCeti.coe_transvectionUnit]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    mul_add, Finset.sum_add_distrib]
  congr 1; · simp [mul_ite]
  · by_cases hbj : b = j <;> [(subst hbj; simp [mul_comm]); simp [hbj, Ne.symm hbj]]

private def transvectionAffineHom {i j : ι} (hij : i ≠ j) :
    Multiplicative ℤ × Multiplicative ℤ →* TreeAut (ι → Fin 2) where
  toFun p := affine2AdicAut (TauCeti.transvectionUnit hij (Multiplicative.toAdd p.1))
    (Pi.single j (Multiplicative.toAdd p.2))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
    rw [affine2AdicAut_mul, add_comm (Multiplicative.toAdd p.1) (Multiplicative.toAdd q.1),
      TauCeti.transvectionUnit_add]
    congr 1; funext b; rw [Pi.add_apply, vecMul_transvectionUnit_local]
    by_cases hbj : b = j <;> [(subst hbj; simp [hij, add_comm]); simp [hbj]]

/-- Exact formula for `transvectionAut hij ^ a * transvectionCarryAut hij ^ b`. -/
theorem transvectionAut_zpow_mul_transvectionCarryAut_zpow {i j : ι} (hij : i ≠ j) (a b : ℤ) :
    transvectionAut hij ^ a * transvectionCarryAut hij ^ b =
      affine2AdicAut (TauCeti.transvectionUnit hij (a + b)) (Pi.single j b) := by
  have h1 : transvectionAut hij = transvectionAffineHom hij (Multiplicative.ofAdd 1, 1) := by
    simp [transvectionAffineHom, transvectionAut_def]
  have h2 : transvectionCarryAut hij =
      transvectionAffineHom hij (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
    simp [transvectionAffineHom, transvectionCarryAut_def]
  rw [h1, h2, ← map_zpow, ← map_zpow, ← map_mul]; simp [transvectionAffineHom]

/-- `transvectionAut hij` and `transvectionCarryAut hij` commute in `TreeAut (ι → Fin 2)`. -/
theorem commute_transvectionAut_transvectionCarryAut {i j : ι} (hij : i ≠ j) :
    Commute (transvectionAut hij) (transvectionCarryAut hij) := by
  rw [Commute, SemiconjBy]; have h1 := transvectionAut_zpow_mul_transvectionCarryAut_zpow hij 1 1
  have h2 : transvectionCarryAut hij * transvectionAut hij =
      affine2AdicAut (TauCeti.transvectionUnit hij (1 + 1)) (Pi.single j 1) := by
    rw [transvectionCarryAut_def, transvectionAut_def, unop_brunnerSidkiHom, affine2AdicAut_mul,
      TauCeti.transvectionUnit_add]
    congr 1; simp
  simpa using h1.trans h2.symm

/-- Homomorphism `ℤ² →* TreeAut (ι → Fin 2)` sending `(a, b)` to
`transvectionAut hij ^ a * transvectionCarryAut hij ^ b`. -/
def transvectionPairHom {i j : ι} (hij : i ≠ j) :
    Multiplicative ℤ × Multiplicative ℤ →* TreeAut (ι → Fin 2) where
  toFun p := transvectionAut hij ^ Multiplicative.toAdd p.1 *
    transvectionCarryAut hij ^ Multiplicative.toAdd p.2
  map_one' := by simp
  map_mul' p q := by
    let a₁ := Multiplicative.toAdd p.1; let a₂ := Multiplicative.toAdd q.1
    let b₁ := Multiplicative.toAdd p.2; let b₂ := Multiplicative.toAdd q.2
    have hc := ((commute_transvectionAut_transvectionCarryAut hij).zpow_zpow a₂ b₁).eq
    change transvectionAut hij ^ (a₁ + a₂) * transvectionCarryAut hij ^ (b₁ + b₂) = _
    simp only [zpow_add, mul_assoc]; rw [← mul_assoc (transvectionAut hij ^ a₂), hc]
    dsimp only [a₁, a₂, b₁, b₂]; group

/-- Evaluating `transvectionPairHom hij` at `(a, b)`. -/
@[simp, grind =]
theorem transvectionPairHom_apply {i j : ι} (hij : i ≠ j)
    (p : Multiplicative ℤ × Multiplicative ℤ) :
    transvectionPairHom hij p = transvectionAut hij ^ Multiplicative.toAdd p.1 *
      transvectionCarryAut hij ^ Multiplicative.toAdd p.2 := by rfl

/-- The homomorphism `transvectionPairHom hij : Multiplicative ℤ × Multiplicative ℤ →* TreeAut`
is injective. -/
theorem transvectionPairHom_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (transvectionPairHom hij) := by
  intro p q h; simp only [transvectionPairHom_apply,
    transvectionAut_zpow_mul_transvectionCarryAut_zpow, affine2AdicAut_eq_iff] at h
  have h1 := TauCeti.transvectionUnit_injective hij h.1
  have h2 : Multiplicative.toAdd p.2 = Multiplicative.toAdd q.2 := by simpa using congrFun h.2 j
  have h1' : Multiplicative.toAdd p.1 = Multiplicative.toAdd q.1 := by omega
  ext <;> [exact h1'; exact h2]

private theorem isSelfSimilar_closure_transvectionPair {i j : ι} (hij : i ≠ j) :
    IsSelfSimilar
      (Subgroup.closure ({transvectionAut hij, transvectionCarryAut hij} : Set _)) := by
  apply isSelfSimilar_closure_of_forall_restrictLetter_mem; rintro g (rfl | rfl) x
  · rw [restrictLetter_transvectionAut]; split_ifs <;> exact Subgroup.subset_closure (by simp)
  · rw [restrictLetter_transvectionCarryAut]; split_ifs <;> exact Subgroup.subset_closure (by simp)

private theorem closure_transvectionPair_le_range {i j : ι} (hij : i ≠ j) :
    Subgroup.closure ({transvectionAut hij, transvectionCarryAut hij} : Set _) ≤
      (transvectionPairHom hij).range := by
  rw [Subgroup.closure_le]; rintro g (rfl | rfl)
  · exact ⟨(Multiplicative.ofAdd 1, 1), by simp⟩
  · exact ⟨(1, Multiplicative.ofAdd 1), by simp⟩

/-- The self-similar closure of `transvectionAut hij` equals `(transvectionPairHom hij).range`. -/
theorem selfSimilarClosure_transvectionAut_eq {i j : ι} (hij : i ≠ j) :
    (transvectionAut hij).selfSimilarClosure = (transvectionPairHom hij).range := by
  refine le_antisymm ((selfSimilarClosure_le_of_isSelfSimilar (Subgroup.subset_closure (Or.inl rfl))
    (isSelfSimilar_closure_transvectionPair hij)).trans (closure_transvectionPair_le_range hij)) ?_
  rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]; intro ⟨a, b⟩ _
  rw [Subgroup.mem_comap, transvectionPairHom_apply]
  have hb : transvectionCarryAut hij ∈ (transvectionAut hij).selfSimilarClosure := by
    have hr := restrict_mem_selfSimilarClosure (transvectionAut hij) [fun _ ↦ 1]
    rwa [restrict_singleton, restrictLetter_transvectionAut, ite_eq_left ⟨rfl, rfl⟩] at hr
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (self_mem_selfSimilarClosure _) _)
    (Subgroup.zpow_mem _ hb _)

/-- The self-similar closure of `transvectionCarryAut hij` equals
`(transvectionPairHom hij).range`. -/
theorem selfSimilarClosure_transvectionCarryAut_eq {i j : ι} (hij : i ≠ j) :
    (transvectionCarryAut hij).selfSimilarClosure = (transvectionPairHom hij).range := by
  refine le_antisymm ((selfSimilarClosure_le_of_isSelfSimilar (Subgroup.subset_closure (Or.inr rfl))
    (isSelfSimilar_closure_transvectionPair hij)).trans (closure_transvectionPair_le_range hij)) ?_
  rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap]; intro ⟨a, b⟩ _
  rw [Subgroup.mem_comap, transvectionPairHom_apply]
  have ha : transvectionAut hij ∈ (transvectionCarryAut hij).selfSimilarClosure := by
    have hr := restrict_mem_selfSimilarClosure (transvectionCarryAut hij) [0]
    rwa [restrict_singleton, restrictLetter_transvectionCarryAut, ite_eq_left ⟨rfl, rfl⟩] at hr
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha _)
    (Subgroup.zpow_mem _ (self_mem_selfSimilarClosure _) _)

/-- Explicit group isomorphism
`(transvectionAut hij).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosureTransvectionMulEquiv {i j : ι} (hij : i ≠ j) :
    (transvectionAut hij).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (selfSimilarClosure_transvectionAut_eq hij)).trans
    (MonoidHom.ofInjective (transvectionPairHom_injective hij)).symm

/-- Explicit group isomorphism
`(transvectionCarryAut hij).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosureTransvectionCarryMulEquiv {i j : ι} (hij : i ≠ j) :
    (transvectionCarryAut hij).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (selfSimilarClosure_transvectionCarryAut_eq hij)).trans
    (MonoidHom.ofInjective (transvectionPairHom_injective hij)).symm

/-- Invertible `(n + 1)`-state Mealy automaton on `Fin (n + 1)` realizing the carry dynamics of
`transvectionUnit hij (n : ℤ)` with carries `0, …, n`. -/
def transvectionMealy {i j : ι} (hij : i ≠ j) (n : ℕ) :
    MealyAutomaton (Fin (n + 1)) (ι → Fin 2) where
  output c :=
    { toFun := fun x b ↦ if b = j then ⟨((x j).val + n * (x i).val + c.1) % 2, by omega⟩ else x b
      invFun := fun x b ↦ if b = j then ⟨((x j).val + n * (x i).val + c.1) % 2, by omega⟩ else x b
      left_inv := fun x ↦ by funext b; by_cases hb : b = j <;>
        [(subst hb; simp only [↓reduceIte, hij]; exact Fin.ext (by dsimp; have := (x b).2; omega));
          simp [hb]]
      right_inv := fun x ↦ by funext b; by_cases hb : b = j <;>
        [(subst hb; simp only [↓reduceIte, hij]; exact Fin.ext (by dsimp; have := (x b).2; omega));
          simp [hb]] }
  step c x := ⟨((x j).val + n * (x i).val + c.1) / 2, by
    have hxi : (x i).val ≤ 1 := Nat.lt_succ_iff.mp (x i).2
    have hxj : (x j).val ≤ 1 := Nat.lt_succ_iff.mp (x j).2
    have hc : c.1 ≤ n := Nat.lt_succ_iff.mp c.2
    have hmul : n * (x i).val ≤ n := by simpa using Nat.mul_le_mul_left n hxi
    omega⟩

/-- State `c : Fin (n + 1)` of `transvectionMealy hij n` induces
`affine2AdicAut (TauCeti.transvectionUnit hij n) (Pi.single j c.1)`. -/
@[simp, grind =]
theorem transvectionMealy_toTreeAut {i j : ι} (hij : i ≠ j) (n : ℕ) (c : Fin (n + 1)) :
    (transvectionMealy hij n).toTreeAut c =
      affine2AdicAut (TauCeti.transvectionUnit hij (n : ℤ)) (Pi.single j (c.1 : ℤ)) := by
  let g : Fin (n + 1) → TreeAut (ι → Fin 2) :=
    fun s ↦ affine2AdicAut (TauCeti.transvectionUnit hij (n : ℤ)) (Pi.single j (s.1 : ℤ))
  refine ((transvectionMealy hij n).eq_toTreeAut_of_wreathMk (g := g) (fun s ↦ ?_) c).symm
  rw [← wreathMk_firstLevelPerm_restrictLetter (g s)]
  refine congrArg₂ wreathMk ?_ (funext fun x ↦ ?_)
  · ext x b; dsimp [g]; rw [firstLevelPerm_affine2AdicAut]; refine Int.natCast_inj.mp ?_
    rw [modTwoFin_val, Pi.add_apply, vecMul_transvectionUnit_local]; dsimp [transvectionMealy]
    by_cases hbj : b = j
    · subst hbj; simp only [↓reduceIte, Pi.single_eq_same]; omega
    · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).2; omega
  · dsimp [g]; rw [restrictLetter_affine2AdicAut]
    refine congrArg (affine2AdicAut (TauCeti.transvectionUnit hij (n : ℤ))) (funext fun b ↦ ?_)
    rw [carryStep_def]; dsimp only
    rw [Pi.add_apply, vecMul_transvectionUnit_local]; dsimp [transvectionMealy]
    by_cases hbj : b = j
    · subst hbj; simp only [↓reduceIte, Pi.single_eq_same]
    · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).2; omega

omit [Fintype ι] in
private theorem stepWord_transvectionMealy_val {i j : ι} (hij : i ≠ j) (n : ℕ)
    (c : Fin (n + 1)) (v : List (ι → Fin 2)) : ((transvectionMealy hij n).stepWord c v).1 =
      ((decodeBits v j).toNat + n * (decodeBits v i).toNat + c.1) / 2 ^ v.length := by
  induction v generalizing c with
  | nil => simp
  | cons x v ih =>
    obtain ⟨mi, hmi⟩ := Int.eq_ofNat_of_zero_le (decodeBits_nonneg v i)
    obtain ⟨mj, hmj⟩ := Int.eq_ofNat_of_zero_le (decodeBits_nonneg v j)
    have hi : (decodeBits (x :: v) i).toNat = (x i).val + 2 * (decodeBits v i).toNat := by
      rw [decodeBits_cons, hmi]; norm_cast
    have hj : (decodeBits (x :: v) j).toNat = (x j).val + 2 * (decodeBits v j).toNat := by
      rw [decodeBits_cons, hmj]; norm_cast
    rw [MealyAutomaton.stepWord_cons, ih, hi, hj, List.length_cons, pow_succ']
    dsimp [transvectionMealy]
    set S : ℕ := (x j).val + n * (x i).val + c.1
    set U : ℕ := (decodeBits v j).toNat + n * (decodeBits v i).toNat
    have hS : S = S % 2 + 2 * (S / 2) := (Nat.div_add_mod S 2).symm.trans (add_comm _ _)
    have hnum : (x j).val + 2 * (decodeBits v j).toNat +
        n * ((x i).val + 2 * (decodeBits v i).toNat) + c.1 = S % 2 + 2 * (U + S / 2) := by
      have : S + 2 * U = (S % 2 + 2 * (S / 2)) + 2 * U := by rw [← hS]
      dsimp [S, U] at this ⊢; linarith
    rw [hnum, show (decodeBits v j).toNat + n * (decodeBits v i).toNat + S / 2 = U + S / 2 from rfl,
      ← Nat.div_div_eq_div_mul]; refine congrArg (· / 2 ^ v.length) ?_
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt S (by decide)),
      zero_add]

omit [Fintype ι] in
private theorem transvectionMealy_reachable {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 1 ≤ n)
    (l d : Fin (n + 1)) : ∃ v : List (ι → Fin 2), (transvectionMealy hij n).stepWord l v = d := by
  let v0 : List (ι → Fin 2) := List.replicate (n + 1) 0
  have hv0 : (transvectionMealy hij n).stepWord l v0 = 0 := by
    apply Fin.ext; rw [stepWord_transvectionMealy_val]; simp only [v0, decodeBits_replicate_zero,
      Int.toNat_zero, mul_zero, zero_add, List.length_replicate, Fin.val_zero]
    exact Nat.div_eq_of_lt (l.2.trans Nat.lt_two_pow_self)
  let m : ℕ := n + 1
  have hm_lt : n < 2 ^ m := lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.lt_two_pow_self).le
  have hexAB : ∃ A B : ℕ, A < 2 ^ m ∧ B < 2 ^ m ∧ B + n * A = d.1 * 2 ^ m := by
    by_cases hd : d.1 = n
    · refine ⟨2 ^ m - 1, n, Nat.sub_lt (by positivity) Nat.zero_lt_one, hm_lt, ?_⟩
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [hd]; zify [hpow]; ring
    · have hdn : d.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp d.2) hd
      refine ⟨(d.1 * 2 ^ m) / n, (d.1 * 2 ^ m) % n, ?_, (Nat.mod_lt _ hn).trans hm_lt,
        by rw [add_comm, Nat.div_add_mod]⟩
      rw [Nat.div_lt_iff_lt_mul hn]
      exact (Nat.mul_lt_mul_of_pos_right hdn (by positivity)).trans_eq (mul_comm _ _)
  obtain ⟨A, B, hA, hB, hAB⟩ := hexAB
  let v1 : List (ι → Fin 2) :=
    encodeBits m (fun k ↦ if k = i then (A : ℤ) else if k = j then (B : ℤ) else 0)
  have hv1 : (transvectionMealy hij n).stepWord 0 v1 = d := by
    apply Fin.ext; rw [stepWord_transvectionMealy_val]
    have hi : decodeBits v1 i = (A : ℤ) := by
      rw [decodeBits_encodeBits, ite_eq_left rfl]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg A) (by exact_mod_cast hA)
    have hj : decodeBits v1 j = (B : ℤ) := by
      rw [decodeBits_encodeBits, ite_eq_right hij.symm, ite_eq_left rfl]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg B) (by exact_mod_cast hB)
    rw [hi, hj, Int.toNat_natCast, Int.toNat_natCast, Fin.val_zero, add_zero, hAB]
    simp only [v1, length_encodeBits]; exact Nat.mul_div_left d.1 (by positivity)
  exact ⟨v0 ++ v1, by rw [MealyAutomaton.stepWord_append, hv0, hv1]⟩

private theorem transvectionMealy_toTreeAut_pow {i j : ι} (hij : i ≠ j) {n : ℕ}
    (d : Fin (n + 1)) : (transvectionMealy hij n).toTreeAut d =
      transvectionAut hij ^ (n - d.1 : ℕ) * transvectionCarryAut hij ^ d.1 := by
  rw [transvectionMealy_toTreeAut, ← zpow_natCast, ← zpow_natCast,
    transvectionAut_zpow_mul_transvectionCarryAut_zpow,
    show ((n - d.1 : ℕ) : ℤ) + (d.1 : ℤ) = (n : ℤ) by omega]

/-- Exact state set of `transvectionAut hij ^ (n - l) * transvectionCarryAut hij ^ l` for `1 ≤ n`
and `l ≤ n`. -/
theorem stateSet_transvectionAut_pow_mul_carry {i j : ι} (hij : i ≠ j) {n l : ℕ}
    (hn : 1 ≤ n) (hl : l ≤ n) :
    (transvectionAut hij ^ (n - l : ℕ) * transvectionCarryAut hij ^ l).stateSet =
      Set.range (fun d : Fin (n + 1) ↦
        transvectionAut hij ^ (n - d.1 : ℕ) * transvectionCarryAut hij ^ d.1) := by
  let l' : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  have hss := (transvectionMealy hij n).stateSet_toTreeAut_eq l'
    (transvectionMealy_reachable hij hn l')
  rw [← transvectionMealy_toTreeAut_pow hij l', hss, MealyAutomaton.stateSet_def]
  ext g; simp only [Set.mem_range, transvectionMealy_toTreeAut_pow]

/-- Exact state count `n + 1` of `transvectionAut hij ^ (n - l) * transvectionCarryAut hij ^ l`
for `1 ≤ n` and `l ≤ n`. -/
theorem stateCount_transvectionAut_pow_mul_carry {i j : ι} (hij : i ≠ j) {n l : ℕ}
    (hn : 1 ≤ n) (hl : l ≤ n) :
    (transvectionAut hij ^ (n - l : ℕ) * transvectionCarryAut hij ^ l).stateCount = n + 1 := by
  let l' : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
  have hinj : Function.Injective (transvectionMealy hij n).toTreeAut := fun c₁ c₂ h ↦ by
    rw [transvectionMealy_toTreeAut, transvectionMealy_toTreeAut, affine2AdicAut_eq_iff] at h
    exact Fin.ext (Int.ofNat.inj (by simpa using congrFun h.2 j))
  rw [← transvectionMealy_toTreeAut_pow hij l',
    (transvectionMealy hij n).stateCount_toTreeAut_eq_of_injective_of_reachable l'
      hinj (transvectionMealy_reachable hij hn l'), Nat.card_eq_fintype_card, Fintype.card_fin]

end GeneralTransvections

/-! ### 2. Commutativity and Section Equations (Lemma 1) -/

section Commutativity

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- `bsT1 n hn` and `bsT2 n hn` commute in `TreeAut (Fin n → Fin 2)`. -/
theorem bsT1_commute_bsT2 (n : ℕ) (hn : 2 ≤ n) : Commute (bsT1 n hn) (bsT2 n hn) := by
  rw [bsT1_def, bsT2_def]
  exact commute_transvectionAut_transvectionCarryAut (h10 n hn)

/-- `paperT1 n hn` and `paperT2 n hn` commute in `TreeAut (Fin n → Fin 2)`. -/
theorem paperT1_commute_paperT2 (n : ℕ) (hn : 2 ≤ n) :
    Commute (paperT1 n hn) (paperT2 n hn) := by
  rw [← conjPaperAut_conj_bsT1 n hn, ← conjPaperAut_conj_bsT2 n hn]
  exact ((bsT1_commute_bsT2 n hn).map (MulAut.conj (conjPaperAut n hn)).toMonoidHom)

/-- First-level permutation of `paperT1 n hn * paperT2 n hn` equals `sigmaPerm n _`. -/
theorem firstLevelPerm_paperT1_mul_paperT2 (n : ℕ) (hn : 2 ≤ n) :
    (paperT1 n hn * paperT2 n hn).firstLevelPerm = sigmaPerm n (by omega) := by
  rw [TreeAut.firstLevelPerm_mul, firstLevelPerm_paperT1, firstLevelPerm_paperT2,
    (commute_sigmaPerm_tauPerm n hn).eq, ← mul_assoc, ← sq, tauPerm_sq, one_mul]

/-- First-level permutation of `paperT2 n hn * paperT1 n hn` equals `sigmaPerm n _`. -/
theorem firstLevelPerm_paperT2_mul_paperT1 (n : ℕ) (hn : 2 ≤ n) :
    (paperT2 n hn * paperT1 n hn).firstLevelPerm = sigmaPerm n (by omega) := by
  rw [← (paperT1_commute_paperT2 n hn).eq, firstLevelPerm_paperT1_mul_paperT2]

/-- Single-letter section of `paperT1 n hn * paperT2 n hn` at `x`. -/
theorem restrictLetter_paperT1_mul_paperT2 (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Fin 2) :
    (paperT1 n hn * paperT2 n hn).restrictLetter x =
      if x (i0 n hn) = 1 ∧ x (i1 n hn) = 0 then paperT1 n hn ^ 2
      else if x (i0 n hn) = 1 ∧ x (i1 n hn) = 1 then paperT2 n hn ^ 2
      else paperT1 n hn * paperT2 n hn := by
  rw [TreeAut.restrictLetter_mul, firstLevelPerm_paperT2, restrictLetter_paperT1,
    restrictLetter_paperT2]
  simp only [Equiv.Perm.mul_apply, sigmaPerm_apply, tauPerm_apply]
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := h10 n hn
  rcases fin2_eq_zero_or_one (x ⟨0, by omega⟩) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (x ⟨1, by omega⟩) with h1 | h1 <;>
    simp [hne, h0, h1, sq]

/-- Single-letter section of `paperT2 n hn * paperT1 n hn` at `x`. -/
theorem restrictLetter_paperT2_mul_paperT1 (n : ℕ) (hn : 2 ≤ n) (x : Fin n → Fin 2) :
    (paperT2 n hn * paperT1 n hn).restrictLetter x =
      if x (i0 n hn) = 1 ∧ x (i1 n hn) = 0 then paperT1 n hn ^ 2
      else if x (i0 n hn) = 1 ∧ x (i1 n hn) = 1 then paperT2 n hn ^ 2
      else paperT2 n hn * paperT1 n hn := by
  rw [← (paperT1_commute_paperT2 n hn).eq, restrictLetter_paperT1_mul_paperT2]

end Commutativity

/-! ### 3. States of Powers and Even/Odd Section Calculus (Lemma 2) -/

section PowersAndStates

private theorem fin2_val_eq_zero_or_one (z : Fin 2) :
    (z.val : ℤ) = 0 ∧ z = 0 ∨ (z.val : ℤ) = 1 ∧ z = 1 := by
  fin_cases z <;> simp

/-- Explicit first-level section formula for
`paperT1 n hn ^ (2 * k₁ + ε₁) * paperT2 n hn ^ (2 * k₂ + ε₂)` with `ε₁, ε₂ ∈ {0, 1}`. -/
theorem restrictLetter_paperT_even_odd (n : ℕ) (hn : 2 ≤ n) (k₁ k₂ ε₁ ε₂ : ℕ)
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (x : Fin n → Fin 2) :
    (paperT1 n hn ^ (2 * k₁ + ε₁) * paperT2 n hn ^ (2 * k₂ + ε₂)).restrictLetter x =
      if x (i0 n hn) = 0 ∧ x (i1 n hn) = 0 then
        paperT1 n hn ^ (2 * k₁ + ε₁ + k₂) * paperT2 n hn ^ (k₂ + ε₂)
      else if x (i0 n hn) = 1 ∧ x (i1 n hn) = 0 then
        paperT1 n hn ^ (2 * k₁ + ε₁ + k₂ + ε₂) * paperT2 n hn ^ k₂
      else if x (i0 n hn) = 0 ∧ x (i1 n hn) = 1 then
        paperT1 n hn ^ (k₁ + ε₁) * paperT2 n hn ^ (k₁ + 2 * k₂ + ε₂)
      else
        paperT1 n hn ^ k₁ * paperT2 n hn ^ (k₁ + ε₁ + 2 * k₂ + ε₂) := by
  let a : ℕ := 2 * k₁ + ε₁
  let b : ℕ := 2 * k₂ + ε₂
  rw [← conjPaperAut_conj_bsT_pow_mul n hn a b, conjPaperAut_def, TreeAut.restrictLetter_mul,
    TreeAut.restrictLetter_mul, TreeAut.restrictLetter_inv]
  simp only [TreeAut.restrictLetter_constPermAut, TreeAut.firstLevelPerm_inv,
    TreeAut.firstLevelPerm_constPermAut, conjPaperPerm_inv, bsT1_def, bsT2_def]
  rw [← zpow_natCast (TreeAut.BrunnerSidki.transvectionAut (h10 n hn)) a,
    ← zpow_natCast (TreeAut.BrunnerSidki.transvectionCarryAut (h10 n hn)) b,
    transvectionAut_zpow_mul_transvectionCarryAut_zpow,
    TreeAut.BrunnerSidki.restrictLetter_affine2AdicAut]
  let y := conjPaperPerm n hn x
  have hcarry : TreeAut.BrunnerSidki.carryStep (TauCeti.transvectionUnit (h10 n hn) ((a : ℤ) + b))
      (Pi.single (i0 n hn) (b : ℤ)) y =
      Pi.single (i0 n hn)
        (((y (i0 n hn)).val + ((a : ℤ) + b) * (y (i1 n hn)).val + b) / 2) := by
    funext k
    rw [TreeAut.BrunnerSidki.carryStep_def]
    dsimp only
    rw [Pi.add_apply, Matrix.vecMul, dotProduct, TauCeti.coe_transvectionUnit]
    have hcol : ∀ u : Fin n, (Matrix.transvection (i1 n hn) (i0 n hn) ((a : ℤ) + b)) u k =
        (if u = k then 1 else 0) +
          if u = i1 n hn ∧ k = i0 n hn then ((a : ℤ) + b) else 0 := fun u ↦ by
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]
    by_cases hk : k = i0 n hn
    · subst hk
      have hs : ∑ u : Fin n, ((y u : Fin 2) : ℤ) *
          (Matrix.transvection (i1 n hn) (i0 n hn) ((a : ℤ) + b)) u (i0 n hn) =
          (y (i0 n hn)).val + ((a : ℤ) + b) * (y (i1 n hn)).val := by
        simp only [hcol, ↓reduceIte, and_true, mul_add, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      rw [hs, Pi.single_eq_same, Pi.single_eq_same, add_assoc]
    · have hs : ∑ u : Fin n, ((y u : Fin 2) : ℤ) *
          (Matrix.transvection (i1 n hn) (i0 n hn) ((a : ℤ) + b)) u k = (y k).val := by
        simp [hcol, hk]
      have hy2 := (y k).2
      rw [hs, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, add_zero]; omega
  rw [hcarry]
  set b' : ℤ := ((y (i0 n hn)).val + ((a : ℤ) + b) * (y (i1 n hn)).val + b) / 2
  have hsplit : TreeAut.BrunnerSidki.affine2AdicAut
      (TauCeti.transvectionUnit (h10 n hn) ((a : ℤ) + b)) (Pi.single (i0 n hn) b') =
      bsT1 n hn ^ ((a : ℤ) + b - b') * bsT2 n hn ^ b' := by
    rw [bsT1_def, bsT2_def,
      transvectionAut_zpow_mul_transvectionCarryAut_zpow, sub_add_cancel]
  rw [hsplit, ← conjPaperAut_def, conjPaperAut_conj_bsT_zpow_mul]
  rcases fin2_val_eq_zero_or_one (x (i0 n hn)) with ⟨_, hx0⟩ | ⟨_, hx0⟩ <;>
    rcases fin2_val_eq_zero_or_one (x (i1 n hn)) with ⟨_, hx1⟩ | ⟨_, hx1⟩
  · have hb' : b' = ((k₂ + ε₂ : ℕ) : ℤ) := by
      dsimp only [b', y, a, b]
      simp only [conjPaperPerm_apply, Fin.isValue, true_and, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte, hx0, hx1]
      rcases hε₂ with rfl | rfl <;> omega
    have ha' : (a : ℤ) + b - b' = ((2 * k₁ + ε₁ + k₂ : ℕ) : ℤ) := by dsimp only [a, b]; omega
    rw [ha', hb', zpow_natCast, zpow_natCast]; simp [hx0, hx1]
  · have hb' : b' = ((k₁ + 2 * k₂ + ε₂ : ℕ) : ℤ) := by
      dsimp only [b', y, a, b]
      simp only [conjPaperPerm_apply, Fin.isValue, true_and, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte, hx0, hx1]
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> omega
    have ha' : (a : ℤ) + b - b' = ((k₁ + ε₁ : ℕ) : ℤ) := by dsimp only [a, b]; omega
    rw [ha', hb', zpow_natCast, zpow_natCast]; simp [hx0, hx1]
  · have hb' : b' = (k₂ : ℤ) := by
      dsimp only [b', y, a, b]
      simp only [conjPaperPerm_apply, Fin.isValue, true_and, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte, hx0, hx1]
      rcases hε₂ with rfl | rfl <;> omega
    have ha' : (a : ℤ) + b - b' = ((2 * k₁ + ε₁ + k₂ + ε₂ : ℕ) : ℤ) := by dsimp only [a, b]; omega
    rw [ha', hb', zpow_natCast, zpow_natCast]; simp [hx0, hx1]
  · have hb' : b' = ((k₁ + ε₁ + 2 * k₂ + ε₂ : ℕ) : ℤ) := by
      dsimp only [b', y, a, b]
      simp only [conjPaperPerm_apply, Fin.isValue, true_and, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Fin.mk.injEq, one_ne_zero, false_and, ↓reduceIte, hx0, hx1]
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> omega
    have ha' : (a : ℤ) + b - b' = (k₁ : ℤ) := by dsimp only [a, b]; omega
    rw [ha', hb', zpow_natCast, zpow_natCast]; simp [hx0, hx1]

/-- Distinct `d : Fin (m + 1)` produce distinct products `bsT1 n hn ^ (m - d.1) * bsT2 n hn ^ d.1`.
-/
theorem bsT_pow_mul_injective {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Function.Injective (fun d : Fin (m + 1) ↦ bsT1 n hn ^ (m - d.1) * bsT2 n hn ^ d.1) := by
  intro d₁ d₂ h
  have h' : transvectionPairHom (h10 n hn)
      (Multiplicative.ofAdd ((m - d₁.1 : ℕ) : ℤ), Multiplicative.ofAdd (d₁.1 : ℤ)) =
      transvectionPairHom (h10 n hn)
        (Multiplicative.ofAdd ((m - d₂.1 : ℕ) : ℤ), Multiplicative.ofAdd (d₂.1 : ℤ)) := by
    simpa [bsT1_def, bsT2_def] using h
  have hp := transvectionPairHom_injective (h10 n hn) h'
  have h2 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℤ ↦ Multiplicative.toAdd p.2) hp
  exact Fin.ext (Int.ofNat.inj h2)

/-- Distinct `d : Fin (m + 1)` produce distinct products
`paperT1 n hn ^ (m - d.1) * paperT2 n hn ^ d.1`. -/
theorem paperT_pow_mul_injective {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Function.Injective
      (fun d : Fin (m + 1) ↦ paperT1 n hn ^ (m - d.1) * paperT2 n hn ^ d.1) := by
  intro d₁ d₂ h; dsimp only at h
  apply bsT_pow_mul_injective hn m
  apply (MulAut.conj (conjPaperAut n hn)).injective
  change conjPaperAut n hn * (bsT1 n hn ^ (m - d₁.1) * bsT2 n hn ^ d₁.1) *
      (conjPaperAut n hn)⁻¹ =
    conjPaperAut n hn * (bsT1 n hn ^ (m - d₂.1) * bsT2 n hn ^ d₂.1) * (conjPaperAut n hn)⁻¹
  rw [conjPaperAut_conj_bsT_pow_mul, conjPaperAut_conj_bsT_pow_mul, h]

/-- State set of `bsT1 n hn ^ (m - l) * bsT2 n hn ^ l` for `1 ≤ m` and `l ≤ m`. -/
theorem stateSet_bsT1_pow_mul_bsT2_pow {n : ℕ} (hn : 2 ≤ n) {m l : ℕ}
    (hm : 1 ≤ m) (hl : l ≤ m) :
    (bsT1 n hn ^ (m - l) * bsT2 n hn ^ l).stateSet =
      Set.range (fun d : Fin (m + 1) ↦ bsT1 n hn ^ (m - d.1) * bsT2 n hn ^ d.1) := by
  simp only [bsT1_def, bsT2_def]
  exact stateSet_transvectionAut_pow_mul_carry (h10 n hn) hm hl

/-- State set of `paperT1 n hn ^ (m - l) * paperT2 n hn ^ l` for `1 ≤ m` and `l ≤ m`. -/
theorem stateSet_paperT1_pow_mul_paperT2_pow {n : ℕ} (hn : 2 ≤ n) {m l : ℕ}
    (hm : 1 ≤ m) (hl : l ≤ m) :
    (paperT1 n hn ^ (m - l) * paperT2 n hn ^ l).stateSet =
      Set.range (fun d : Fin (m + 1) ↦ paperT1 n hn ^ (m - d.1) * paperT2 n hn ^ d.1) := by
  rw [← conjPaperAut_conj_bsT_pow_mul n hn (m - l) l, conjPaperAut_def,
    TreeAut.stateSet_conj_constPermAut, stateSet_bsT1_pow_mul_bsT2_pow hn hm hl,
    ← Set.range_comp]
  congr 1; funext d; dsimp [Function.comp_def]
  rw [← conjPaperAut_def, conjPaperAut_conj_bsT_pow_mul]

/-- Exact state count `m + 1` for `bsT1 n hn ^ (m - l) * bsT2 n hn ^ l` when `1 ≤ m`, `l ≤ m`. -/
theorem stateCount_bsT1_pow_mul_bsT2_pow {n : ℕ} (hn : 2 ≤ n) {m l : ℕ}
    (hm : 1 ≤ m) (hl : l ≤ m) :
    (bsT1 n hn ^ (m - l) * bsT2 n hn ^ l).stateCount = m + 1 := by
  simp only [bsT1_def, bsT2_def]
  exact stateCount_transvectionAut_pow_mul_carry (h10 n hn) hm hl

/-- Exact state count `m + 1` for `paperT1 n hn ^ (m - l) * paperT2 n hn ^ l` when
`1 ≤ m`, `l ≤ m`. -/
theorem stateCount_paperT1_pow_mul_paperT2_pow {n : ℕ} (hn : 2 ≤ n) {m l : ℕ}
    (hm : 1 ≤ m) (hl : l ≤ m) :
    (paperT1 n hn ^ (m - l) * paperT2 n hn ^ l).stateCount = m + 1 := by
  rw [← conjPaperAut_conj_bsT_pow_mul n hn (m - l) l, conjPaperAut_def,
    TreeAut.stateCount_conj_constPermAut, stateCount_bsT1_pow_mul_bsT2_pow hn hm hl]

/-- Exact state count `m + 1` for `bsT1 n hn ^ m` when `1 ≤ m`. -/
theorem stateCount_bsT1_pow {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (bsT1 n hn ^ m).stateCount = m + 1 := by
  simpa using stateCount_bsT1_pow_mul_bsT2_pow hn hm (Nat.zero_le m)

/-- Exact state count `m + 1` for `bsT2 n hn ^ m` when `1 ≤ m`. -/
theorem stateCount_bsT2_pow {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (bsT2 n hn ^ m).stateCount = m + 1 := by
  simpa using stateCount_bsT1_pow_mul_bsT2_pow hn hm le_rfl

/-- Exact state count `m + 1` for `paperT1 n hn ^ m` when `1 ≤ m`. -/
theorem stateCount_paperT1_pow {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (paperT1 n hn ^ m).stateCount = m + 1 := by
  simpa using stateCount_paperT1_pow_mul_paperT2_pow hn hm (Nat.zero_le m)

/-- Exact state count `m + 1` for `paperT2 n hn ^ m` when `1 ≤ m`. -/
theorem stateCount_paperT2_pow {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (paperT2 n hn ^ m).stateCount = m + 1 := by
  simpa using stateCount_paperT1_pow_mul_paperT2_pow hn hm le_rfl

/-- Exact state count `k.natAbs + 1` for `paperT1 n hn ^ k` for every `k : ℤ`. -/
theorem stateCount_paperT1_zpow {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (paperT1 n hn ^ k).stateCount = k.natAbs + 1 := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp; simpa using stateCount_paperT1_pow hn hm]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hpos : 1 ≤ m := by omega
    have hpow : paperT1 n hn ^ k = (paperT1 n hn ^ m)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← hm, neg_neg]
    rw [hpow, TreeAut.stateCount_inv, stateCount_paperT1_pow hn hpos, ← Int.natAbs_neg, hm,
      Int.natAbs_natCast]

/-- The automorphisms `bsT1 n hn` and `bsT2 n hn` are distinct. -/
theorem bsT1_ne_bsT2 (n : ℕ) (hn : 2 ≤ n) : bsT1 n hn ≠ bsT2 n hn := fun h ↦ by
  apply paperT1_ne_paperT2 n hn
  rw [← conjPaperAut_conj_bsT1 n hn, ← conjPaperAut_conj_bsT2 n hn, h]

/-- State set of `bsT1 n hn` equals `{bsT1 n hn, bsT2 n hn}`. -/
@[simp]
theorem stateSet_bsT1 (n : ℕ) (hn : 2 ≤ n) :
    (bsT1 n hn).stateSet = {bsT1 n hn, bsT2 n hn} := by
  have h := stateSet_bsT1_pow_mul_bsT2_pow hn (le_rfl : 1 ≤ 1) (Nat.zero_le 1)
  simp only [Nat.sub_zero, pow_one, pow_zero, mul_one] at h
  rw [h]; ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- State set of `bsT2 n hn` equals `{bsT1 n hn, bsT2 n hn}`. -/
@[simp]
theorem stateSet_bsT2 (n : ℕ) (hn : 2 ≤ n) :
    (bsT2 n hn).stateSet = {bsT1 n hn, bsT2 n hn} := by
  have h := stateSet_bsT1_pow_mul_bsT2_pow hn (le_rfl : 1 ≤ 1) le_rfl
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul] at h
  rw [h]; ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp
  · rintro (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- `bsT1 n hn` is finite-state. -/
@[simp]
theorem isFiniteState_bsT1 (n : ℕ) (hn : 2 ≤ n) : (bsT1 n hn).IsFiniteState := by
  rw [bsT1_def, TreeAut.BrunnerSidki.transvectionAut_def]
  exact TreeAut.BrunnerSidki.isFiniteState_brunnerSidkiHom _

/-- `bsT2 n hn` is finite-state. -/
@[simp]
theorem isFiniteState_bsT2 (n : ℕ) (hn : 2 ≤ n) : (bsT2 n hn).IsFiniteState := by
  rw [bsT2_def, TreeAut.BrunnerSidki.transvectionCarryAut_def]
  exact TreeAut.BrunnerSidki.isFiniteState_affine2AdicAut _ _

/-- Exact state count of `bsT1 n hn` is `2`. -/
@[simp]
theorem stateCount_bsT1 (n : ℕ) (hn : 2 ≤ n) : (bsT1 n hn).stateCount = 2 := by
  simpa using stateCount_bsT1_pow hn (le_rfl : 1 ≤ 1)

/-- Exact state count of `bsT2 n hn` is `2`. -/
@[simp]
theorem stateCount_bsT2 (n : ℕ) (hn : 2 ≤ n) : (bsT2 n hn).stateCount = 2 := by
  simpa using stateCount_bsT2_pow hn (le_rfl : 1 ≤ 1)

/-- Exact state count `k.natAbs + 1` for `bsT1 n hn ^ k` for every `k : ℤ`. -/
theorem stateCount_bsT1_zpow {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    (bsT1 n hn ^ k).stateCount = k.natAbs + 1 := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp; simpa using stateCount_bsT1_pow hn hm]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have hpos : 1 ≤ m := by omega
    have hpow : bsT1 n hn ^ k = (bsT1 n hn ^ m)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← hm, neg_neg]
    rw [hpow, TreeAut.stateCount_inv, stateCount_bsT1_pow hn hpos, ← Int.natAbs_neg, hm,
      Int.natAbs_natCast]

end PowersAndStates

/-! ### 4. Self-Similar Closures (Proposition 1) -/

section SelfSimilarClosures

/-- Group isomorphism `(bsT1 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosureBsT1MulEquiv (n : ℕ) (hn : 2 ≤ n) :
    (bsT1 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (congrArg TreeAut.selfSimilarClosure (bsT1_def n hn))).trans
    (selfSimilarClosureTransvectionMulEquiv (h10 n hn))

/-- Group isomorphism `(bsT2 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosureBsT2MulEquiv (n : ℕ) (hn : 2 ≤ n) :
    (bsT2 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (congrArg TreeAut.selfSimilarClosure (bsT2_def n hn))).trans
    (selfSimilarClosureTransvectionCarryMulEquiv (h10 n hn))

/-- The self-similar closure of `paperT1 n hn` is the conjugate image of
`(bsT1 n hn).selfSimilarClosure` under `conjPaperAut n hn`. -/
theorem selfSimilarClosure_paperT1_eq (n : ℕ) (hn : 2 ≤ n) :
    (paperT1 n hn).selfSimilarClosure =
      Subgroup.map (MulAut.conj (conjPaperAut n hn)).toMonoidHom
        (bsT1 n hn).selfSimilarClosure := by
  rw [TreeAut.selfSimilarClosure_def, TreeAut.selfSimilarClosure_def, MonoidHom.map_closure]
  congr 1
  rw [← conjPaperAut_conj_bsT1 n hn, conjPaperAut_def, TreeAut.stateSet_conj_constPermAut]
  rfl

/-- The self-similar closure of `paperT2 n hn` is the conjugate image of
`(bsT2 n hn).selfSimilarClosure` under `conjPaperAut n hn`. -/
theorem selfSimilarClosure_paperT2_eq (n : ℕ) (hn : 2 ≤ n) :
    (paperT2 n hn).selfSimilarClosure =
      Subgroup.map (MulAut.conj (conjPaperAut n hn)).toMonoidHom
        (bsT2 n hn).selfSimilarClosure := by
  rw [TreeAut.selfSimilarClosure_def, TreeAut.selfSimilarClosure_def, MonoidHom.map_closure]
  congr 1
  rw [← conjPaperAut_conj_bsT2 n hn, conjPaperAut_def, TreeAut.stateSet_conj_constPermAut]
  rfl

/-- Group isomorphism
`(paperT1 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosurePaperT1MulEquiv (n : ℕ) (hn : 2 ≤ n) :
    (paperT1 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  ((MulEquiv.subgroupCongr (selfSimilarClosure_paperT1_eq n hn)).trans
    ((MulAut.conj (conjPaperAut n hn)).subgroupMap (bsT1 n hn).selfSimilarClosure).symm).trans
    (selfSimilarClosureBsT1MulEquiv n hn)

/-- Group isomorphism
`(paperT2 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
noncomputable def selfSimilarClosurePaperT2MulEquiv (n : ℕ) (hn : 2 ≤ n) :
    (paperT2 n hn).selfSimilarClosure ≃* Multiplicative ℤ × Multiplicative ℤ :=
  ((MulEquiv.subgroupCongr (selfSimilarClosure_paperT2_eq n hn)).trans
    ((MulAut.conj (conjPaperAut n hn)).subgroupMap (bsT2 n hn).selfSimilarClosure).symm).trans
    (selfSimilarClosureBsT2MulEquiv n hn)

end SelfSimilarClosures

end Papers.arxiv_2309_01241
