module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.Defs

/-!
# Homogeneous Cubic Bent Functions via Bent 4-Concatenation

This module formalizes Section 5 (Proposition 5 and Eq. (5.1)) of Polujan, Pasalic, Kudin, and
Zhang, *Bent functions satisfying the dual bent condition and permutations with the
$(\mathcal{A}_m)$
property* (`arXiv:2310.10162v1`), inside `namespace Papers.«arxiv-2310.10162»` under standard Lean
axioms:

- `Papers.«arxiv-2310.10162».anfCoeff_concat4`: exact formula for every algebraic normal form
  coefficient `BooleanFunction.anfCoeff (concat4 f₁ f₂ f₃ f₄) S`, classified by membership of the
  last two variables `Fin.natAdd n 0` and `Fin.natAdd n 1` in $S$.
- `Papers.«arxiv-2310.10162».concat4_add_eq`: the algebraic decomposition
  $f(z, z_{n+1}, z_{n+2}) = f_1(z) + z_{n+1} q_3(z) + z_{n+2} q_2(z) + z_{n+1} z_{n+2} s(z)$
  (Eq. (5.1)) when $f_2 = f_1 + q_2$, $f_3 = f_1 + q_3$, and
  $f_4 = f_1 + f_2 + f_3 + s$.
- `Papers.«arxiv-2310.10162».isHomogeneous_cubic_and_isBentZMod2_concat4_iff` and
  `Papers.«arxiv-2310.10162».isHomogeneous_cubic_and_isBentZMod2_concat4_iff_of_isHomogeneous`
  (Proposition 5): given a homogeneous cubic bent
  function $f_1 \in \mathcal{B}_{2m}$ and (weakly or strictly) homogeneous quadratic functions
  $q_2, q_3 \in \mathcal{B}_{2m}$ such that $f_2 = f_1 + q_2$, $f_3 = f_1 + q_3$, and
  $f_1 + f_2 + f_3$ are bent, setting $f_4 = f_1 + f_2 + f_3 + s$, the 4-concatenation
  $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2m+2}$ is
  homogeneous cubic and bent if and only if $s$ is linear and $f_1^* + f_2^* + f_3^* = f_4^* + 1$.

## Main declarations

- `Papers.«arxiv-2310.10162».embedFinset`, `Papers.«arxiv-2310.10162».restrictFinset`: index-set
  embedding and restriction between `Fin n` and `Fin (n + 2)`.
- `Papers.«arxiv-2310.10162».anfCoeff_concat4`: exact ANF coefficients of a 4-concatenation.
- `Papers.«arxiv-2310.10162».concat4_add_eq`: algebraic decomposition (Eq. (5.1)).
- `Papers.«arxiv-2310.10162».isHomogeneous_cubic_and_isBentZMod2_concat4_iff`,
  `Papers.«arxiv-2310.10162».isHomogeneous_cubic_and_isBentZMod2_concat4_iff_of_isHomogeneous`:
  Proposition 5.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 5, Eq. (5.1): `concat4_add_eq` and `anfCoeff_concat4`.
- Section 5, Proposition 5:
  `isHomogeneous_cubic_and_isBentZMod2_concat4_iff` and
  `isHomogeneous_cubic_and_isBentZMod2_concat4_iff_of_isHomogeneous`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

/-! ### 1. Exact ANF Coefficients of a 4-Concatenation -/

section Concat4ANF

private lemma prod_mvX_eq_monomial_aux {k : ℕ} (V : Finset (Fin k)) :
    (∏ j ∈ V, (MvPolynomial.X j : MvPolynomial (Fin k) (ZMod 2))) =
      MvPolynomial.monomial (∑ j ∈ V, Finsupp.single j 1) 1 := by
  induction V using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a W ha ih =>
    have hX : (MvPolynomial.X a : MvPolynomial (Fin k) (ZMod 2)) =
        MvPolynomial.monomial (Finsupp.single a 1) 1 := by
      calc (MvPolynomial.X a : MvPolynomial (Fin k) (ZMod 2))
          = MvPolynomial.C 1 * MvPolynomial.X a := by simp
        _ = MvPolynomial.monomial (Finsupp.single a 1) 1 := MvPolynomial.C_mul_X_eq_monomial
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hX, MvPolynomial.monomial_mul_monomial,
      one_mul]

private lemma finset_sum_single_nat_aux {k : ℕ} (V : Finset (Fin k)) (j : Fin k) :
    (∑ i ∈ V, Finsupp.single i (1 : ℕ)) j = if j ∈ V then 1 else 0 := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

/-- Embed a subset $T \subseteq \mathrm{Fin}\,n$ into $\mathrm{Fin}\,(n + 2)$ along the lower $n$
coordinates via `Fin.castAdd 2`. -/
def embedFinset (n : ℕ) (T : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  T.image (Fin.castAdd 2)

/-- Definitional unfolding of `embedFinset`. -/
lemma embedFinset_def (n : ℕ) (T : Finset (Fin n)) :
    embedFinset n T = T.image (Fin.castAdd 2) := by rfl

/-- Restrict a subset $S \subseteq \mathrm{Fin}\,(n + 2)$ to its lower $n$ coordinates in
$\mathrm{Fin}\,n$. -/
def restrictFinset (n : ℕ) (S : Finset (Fin (n + 2))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ Fin.castAdd 2 i ∈ S

/-- Definitional unfolding of `restrictFinset`. -/
lemma restrictFinset_def (n : ℕ) (S : Finset (Fin (n + 2))) :
    restrictFinset n S = Finset.univ.filter fun i : Fin n ↦ Fin.castAdd 2 i ∈ S := by rfl

/-- Membership in `embedFinset n T`. -/
@[simp, grind =]
lemma mem_embedFinset {n : ℕ} {T : Finset (Fin n)} {j : Fin (n + 2)} :
    j ∈ embedFinset n T ↔ ∃ i ∈ T, Fin.castAdd 2 i = j := by
  rw [embedFinset_def]
  exact Finset.mem_image

/-- Membership in `restrictFinset n S`. -/
@[simp, grind =]
lemma mem_restrictFinset {n : ℕ} {S : Finset (Fin (n + 2))} {i : Fin n} :
    i ∈ restrictFinset n S ↔ Fin.castAdd 2 i ∈ S := by
  rw [restrictFinset_def]
  simp

private lemma castAdd_two_ne_natAdd_zero {n : ℕ} (i : Fin n) :
    Fin.castAdd 2 i ≠ Fin.natAdd n (0 : Fin 2) := fun h ↦ by
  have hval := congrArg Fin.val h; simp at hval; omega

private lemma castAdd_two_ne_natAdd_one {n : ℕ} (i : Fin n) :
    Fin.castAdd 2 i ≠ Fin.natAdd n (1 : Fin 2) := fun h ↦ by
  have hval := congrArg Fin.val h; simp at hval; omega

private lemma natAdd_zero_ne_natAdd_one (n : ℕ) :
    Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n (1 : Fin 2) := fun h ↦ by
  have hval := congrArg Fin.val h; simp at hval

private lemma natAdd0_notMem_embedFinset {n : ℕ} (T : Finset (Fin n)) :
    Fin.natAdd n (0 : Fin 2) ∉ embedFinset n T := by
  intro h
  rcases mem_embedFinset.mp h with ⟨i, _, hi⟩
  exact castAdd_two_ne_natAdd_zero i hi

private lemma natAdd1_notMem_embedFinset {n : ℕ} (T : Finset (Fin n)) :
    Fin.natAdd n (1 : Fin 2) ∉ embedFinset n T := by
  intro h
  rcases mem_embedFinset.mp h with ⟨i, _, hi⟩
  exact castAdd_two_ne_natAdd_one i hi

private lemma card_embedFinset {n : ℕ} (T : Finset (Fin n)) :
    (embedFinset n T).card = T.card := by
  rw [embedFinset_def]
  exact Finset.card_image_of_injective T (Fin.castAdd_injective n 2)

private lemma restrictFinset_embedFinset {n : ℕ} (T : Finset (Fin n)) :
    restrictFinset n (embedFinset n T) = T := by
  ext i
  simp [(Fin.castAdd_injective n 2).eq_iff]

private def splitFinsetEquiv (n : ℕ) :
    (Finset (Fin n) × Bool × Bool) ≃ Finset (Fin (n + 2)) where
  toFun p :=
    let U₀ := embedFinset n p.1
    let U₁ := if p.2.1 then insert (Fin.natAdd n (0 : Fin 2)) U₀ else U₀
    if p.2.2 then insert (Fin.natAdd n (1 : Fin 2)) U₁ else U₁
  invFun U :=
    (restrictFinset n U, decide (Fin.natAdd n (0 : Fin 2) ∈ U),
      decide (Fin.natAdd n (1 : Fin 2) ∈ U))
  left_inv := by
    rintro ⟨T, b₁, b₂⟩
    dsimp only
    have h01 := natAdd_zero_ne_natAdd_one n
    cases b₁ <;> cases b₂ <;>
      refine Prod.ext (by
          ext i
          simp [castAdd_two_ne_natAdd_zero i, castAdd_two_ne_natAdd_one i,
            (Fin.castAdd_injective n 2).eq_iff])
        (Prod.ext (by simp [castAdd_two_ne_natAdd_zero, h01])
          (by simp [castAdd_two_ne_natAdd_one, h01.symm]))
  right_inv U := by
    ext j
    have h01 := natAdd_zero_ne_natAdd_one n
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · cases hb₁ : decide (Fin.natAdd n (0 : Fin 2) ∈ U) <;>
        cases hb₂ : decide (Fin.natAdd n (1 : Fin 2) ∈ U)
      · simp [of_decide_eq_false hb₁, of_decide_eq_false hb₂, (Fin.castAdd_injective n 2).eq_iff]
      · simp [of_decide_eq_false hb₁, of_decide_eq_true hb₂, castAdd_two_ne_natAdd_one i,
          (Fin.castAdd_injective n 2).eq_iff]
      · simp [of_decide_eq_true hb₁, of_decide_eq_false hb₂, castAdd_two_ne_natAdd_zero i,
          (Fin.castAdd_injective n 2).eq_iff]
      · simp [of_decide_eq_true hb₁, of_decide_eq_true hb₂, castAdd_two_ne_natAdd_zero i,
          castAdd_two_ne_natAdd_one i, (Fin.castAdd_injective n 2).eq_iff]
    · fin_cases k
      · change Fin.natAdd n (0 : Fin 2) ∈ _ ↔ Fin.natAdd n (0 : Fin 2) ∈ U
        cases hb₁ : decide (Fin.natAdd n (0 : Fin 2) ∈ U) <;>
          cases hb₂ : decide (Fin.natAdd n (1 : Fin 2) ∈ U)
        · simp [of_decide_eq_false hb₁, of_decide_eq_false hb₂, castAdd_two_ne_natAdd_zero]
        · simp [of_decide_eq_false hb₁, of_decide_eq_true hb₂, castAdd_two_ne_natAdd_zero, h01]
        · simp [of_decide_eq_true hb₁, of_decide_eq_false hb₂]
        · simp [of_decide_eq_true hb₁, of_decide_eq_true hb₂]
      · change Fin.natAdd n (1 : Fin 2) ∈ _ ↔ Fin.natAdd n (1 : Fin 2) ∈ U
        cases hb₁ : decide (Fin.natAdd n (0 : Fin 2) ∈ U) <;>
          cases hb₂ : decide (Fin.natAdd n (1 : Fin 2) ∈ U)
        · simp [of_decide_eq_false hb₁, of_decide_eq_false hb₂, castAdd_two_ne_natAdd_one]
        · simp [of_decide_eq_false hb₁, of_decide_eq_true hb₂]
        · simp [of_decide_eq_true hb₁, of_decide_eq_false hb₂, castAdd_two_ne_natAdd_one,
            h01.symm]
        · simp [of_decide_eq_true hb₁, of_decide_eq_true hb₂]

/-- Exact ANF coefficient formula for `concat4 f₁ f₂ f₃ f₄` at every monomial
$S \subseteq \mathrm{Fin}\,(n + 2)$, classified by whether the last two coordinates
`Fin.natAdd n 0` and `Fin.natAdd n 1` belong to $S$. -/
theorem anfCoeff_concat4 {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (S : Finset (Fin (n + 2))) :
    anfCoeff (concat4 f₁ f₂ f₃ f₄) S =
      let T := restrictFinset n S
      match decide (Fin.natAdd n (0 : Fin 2) ∈ S), decide (Fin.natAdd n (1 : Fin 2) ∈ S) with
      | false, false => anfCoeff f₁ T
      | true,  false => anfCoeff (f₁ + f₃) T
      | false, true  => anfCoeff (f₁ + f₂) T
      | true,  true  => anfCoeff (f₁ + f₂ + f₃ + f₄) T := by
  let g₁ := f₁
  let g₂ := f₁ + f₃
  let g₃ := f₁ + f₂
  let g₄ := f₁ + f₂ + f₃ + f₄
  let c : Finset (Fin (n + 2)) → ZMod 2 := fun U ↦
    let T := restrictFinset n U
    match decide (Fin.natAdd n (0 : Fin 2) ∈ U), decide (Fin.natAdd n (1 : Fin 2) ∈ U) with
    | false, false => anfCoeff g₁ T
    | true,  false => anfCoeff g₂ T
    | false, true  => anfCoeff g₃ T
    | true,  true  => anfCoeff g₄ T
  let P : MvPolynomial (Fin (n + 2)) (ZMod 2) :=
    ∑ U : Finset (Fin (n + 2)), MvPolynomial.C (c U) * ∏ j ∈ U, MvPolynomial.X j
  have hP_ml : IsMultilinearPoly P := by
    intro m hm j
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨U, _, hmU⟩
    have hprod_mon :
        (MvPolynomial.C (c U) * ∏ k ∈ U, MvPolynomial.X k : MvPolynomial (Fin (n + 2)) (ZMod 2)) =
          MvPolynomial.monomial (∑ k ∈ U, Finsupp.single k 1) (c U) := by
      rw [prod_mvX_eq_monomial_aux U, MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod_mon] at hmU
    have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmU)
    subst hmeq
    rw [finset_sum_single_nat_aux U j]
    split_ifs <;> omega
  have hP_eval : ∀ z : Fin (n + 2) → ZMod 2, MvPolynomial.eval z P = concat4 f₁ f₂ f₃ f₄ z := by
    intro z
    let e := splitFinsetEquiv n
    rw [show MvPolynomial.eval z P = ∑ U : Finset (Fin (n + 2)),
        c U * ∏ j ∈ U, z j by simp [P, map_sum, map_mul, map_prod]]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h01 := natAdd_zero_ne_natAdd_one n
    have he_c : ∀ (T : Finset (Fin n)) (b₁ b₂ : Bool),
        c (e (T, b₁, b₂)) =
          match b₁, b₂ with
          | false, false => anfCoeff g₁ T
          | true,  false => anfCoeff g₂ T
          | false, true  => anfCoeff g₃ T
          | true,  true  => anfCoeff g₄ T := by
      intro T b₁ b₂
      have hleft := e.left_inv (T, b₁, b₂)
      have hT : restrictFinset n (e (T, b₁, b₂)) = T := congrArg Prod.fst hleft
      have hb₁ : decide (Fin.natAdd n (0 : Fin 2) ∈ e (T, b₁, b₂)) = b₁ :=
        congrArg (fun p ↦ p.2.1) hleft
      have hb₂ : decide (Fin.natAdd n (1 : Fin 2) ∈ e (T, b₁, b₂)) = b₂ :=
        congrArg (fun p ↦ p.2.2) hleft
      dsimp only [c]; rw [hT, hb₁, hb₂]
    have he_prod : ∀ (T : Finset (Fin n)) (b₁ b₂ : Bool),
        (∏ j ∈ e (T, b₁, b₂), z j) =
          (if b₁ then z (Fin.natAdd n (0 : Fin 2)) else 1) *
          (if b₂ then z (Fin.natAdd n (1 : Fin 2)) else 1) *
          ∏ i ∈ T, z (Fin.castAdd 2 i) := by
      intro T b₁ b₂
      have hprod_emb : (∏ j ∈ embedFinset n T, z j) = ∏ i ∈ T, z (Fin.castAdd 2 i) := by
        rw [embedFinset_def]
        exact Finset.prod_image (fun _ _ _ _ h ↦ Fin.castAdd_injective n 2 h)
      cases b₁ <;> cases b₂
      · simp [e, splitFinsetEquiv, hprod_emb]
      · simp [e, splitFinsetEquiv, Finset.prod_insert (natAdd1_notMem_embedFinset T), hprod_emb]
      · simp [e, splitFinsetEquiv, Finset.prod_insert (natAdd0_notMem_embedFinset T), hprod_emb]
      · have h1not : Fin.natAdd n (1 : Fin 2) ∉ insert (Fin.natAdd n (0 : Fin 2))
            (embedFinset n T) := by
          simp [h01.symm, natAdd1_notMem_embedFinset T]
        simp only [e, splitFinsetEquiv, Equiv.coe_fn_mk, ↓reduceIte, Finset.prod_insert h1not,
          Finset.prod_insert (natAdd0_notMem_embedFinset T), hprod_emb]
        ring
    simp_rw [he_c, he_prod]
    have hbool_sum : ∀ F : Bool → ZMod 2, (∑ b : Bool, F b) = F false + F true := fun F ↦ by
      rw [Fintype.sum_bool, add_comm]
    simp_rw [hbool_sum]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Finset.sum_add_distrib]
    have heval_g : ∀ (g : (Fin n → ZMod 2) → ZMod 2),
        (∑ T : Finset (Fin n), anfCoeff g T * ∏ i ∈ T, z (Fin.castAdd 2 i)) =
          g (splitLastTwo n z).1 := fun g ↦ by
      have h := eval_anfPoly g (splitLastTwo n z).1
      rw [anfPoly_def, map_sum] at h
      simpa only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
        splitLastTwo_apply] using h
    have hpull : ∀ (k : ZMod 2) (g : (Fin n → ZMod 2) → ZMod 2),
        (∑ T : Finset (Fin n), anfCoeff g T * (k * ∏ i ∈ T, z (Fin.castAdd 2 i))) =
          k * g (splitLastTwo n z).1 := fun k g ↦ by
      rw [← heval_g g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [heval_g g₁, hpull (z (Fin.natAdd n (1 : Fin 2))) g₃,
      hpull (z (Fin.natAdd n (0 : Fin 2))) g₂,
      hpull (z (Fin.natAdd n (0 : Fin 2)) * z (Fin.natAdd n (1 : Fin 2))) g₄]
    rw [concat4_def]
    simp only [splitLastTwo_apply, g₁, g₂, g₃, g₄, Pi.add_apply]
    ring
  have hP_eq : anfPoly (concat4 f₁ f₂ f₃ f₄) = P :=
    eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) hP_ml fun z ↦ by
      rw [eval_anfPoly, hP_eval]
  rw [← coeff_anfPoly, hP_eq]
  change (∑ U : Finset (Fin (n + 2)),
      MvPolynomial.C (c U) * ∏ j ∈ U, MvPolynomial.X j).coeff (∑ j ∈ S, Finsupp.single j 1) = c S
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single S]
  · rw [prod_mvX_eq_monomial_aux S, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]
  · intro U _ hUS
    rw [prod_mvX_eq_monomial_aux U, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    have hne : ∑ j ∈ U, Finsupp.single j (1 : ℕ) ≠ ∑ j ∈ S, Finsupp.single j (1 : ℕ) := by
      intro heq; apply hUS; ext k
      have hk := DFunLike.congr_fun heq k
      rw [finset_sum_single_nat_aux U k, finset_sum_single_nat_aux S k] at hk
      split_ifs at hk with h1 h2 h2 <;> simp_all
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma card_split_lastTwo {n : ℕ} (S : Finset (Fin (n + 2))) :
    S.card = (restrictFinset n S).card +
      (if Fin.natAdd n (0 : Fin 2) ∈ S then 1 else 0) +
      (if Fin.natAdd n (1 : Fin 2) ∈ S then 1 else 0) := by
  have hS := ((splitFinsetEquiv n).apply_symm_apply S).symm
  conv_lhs => rw [hS]
  dsimp only [splitFinsetEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have h01 := natAdd_zero_ne_natAdd_one n
  by_cases h0 : Fin.natAdd n (0 : Fin 2) ∈ S <;> by_cases h1 : Fin.natAdd n (1 : Fin 2) ∈ S
  · have h1not : Fin.natAdd n (1 : Fin 2) ∉
        insert (Fin.natAdd n (0 : Fin 2)) (embedFinset n (restrictFinset n S)) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨h01.symm, natAdd1_notMem_embedFinset _⟩
    rw [decide_eq_true h0, decide_eq_true h1]
    simp only [h0, h1, ↓reduceIte, Finset.card_insert_of_notMem h1not,
      Finset.card_insert_of_notMem (natAdd0_notMem_embedFinset _), card_embedFinset]
  · rw [decide_eq_true h0, decide_eq_false h1]
    simp only [h0, h1, ↓reduceIte, Bool.false_eq_true,
      Finset.card_insert_of_notMem (natAdd0_notMem_embedFinset _), card_embedFinset, add_zero]
  · rw [decide_eq_false h0, decide_eq_true h1]
    simp only [h0, h1, ↓reduceIte, Bool.false_eq_true,
      Finset.card_insert_of_notMem (natAdd1_notMem_embedFinset _), card_embedFinset, add_zero]
  · rw [decide_eq_false h0, decide_eq_false h1]
    simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, card_embedFinset, add_zero]

end Concat4ANF

/-! ### 2. Homogeneous Cubic Bent Concatenation Criterion -/

section HomogeneousCubicCriterion

/-- Algebraic decomposition of the 4-concatenation
$f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ when $f_2 = f_1 + q_2$,
$f_3 = f_1 + q_3$, and $f_4 = f_1 + f_2 + f_3 + s$:
$f(z, z_{n+1}, z_{n+2}) = f_1(z) + z_{n+1} q_3(z) + z_{n+2} q_2(z) + z_{n+1} z_{n+2} s(z)$. -/
theorem concat4_add_eq {n : ℕ} (f₁ q₂ q₃ s : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin (n + 2) → ZMod 2) :
    let f₂ := f₁ + q₂
    let f₃ := f₁ + q₃
    let f₄ := f₁ + f₂ + f₃ + s
    let p := splitLastTwo n z
    concat4 f₁ f₂ f₃ f₄ z =
      f₁ p.1 + p.2.1 * q₃ p.1 + p.2.2 * q₂ p.1 + p.2.1 * p.2.2 * s p.1 := by
  dsimp only
  rw [concat4_def]
  simp only [Pi.add_apply]
  have hcancel : ∀ a b : ZMod 2, a + (a + b) = b := fun a b ↦ by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hcancel (f₁ _) (q₃ _), hcancel (f₁ _) (q₂ _), hcancel _ (s _)]

/-- Let $f_1 \in \mathcal{B}_{2m}$ be a homogeneous cubic bent function and let
$q_2, q_3 \in \mathcal{B}_{2m}$ be weakly homogeneous quadratic functions such that
$f_2 = f_1 + q_2$, $f_3 = f_1 + q_3$, and $f_1 + f_2 + f_3$ are bent. Setting
$f_4 = f_1 + f_2 + f_3 + s$ for $s \in \mathcal{B}_{2m}$, the 4-concatenation
$f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2m+2}$ is homogeneous
cubic and bent if and only if $s$ is linear (`IsLinearZMod s`) and the dual bent identity
$f_1^* + f_2^* + f_3^* = f_4^* + 1$ holds. -/
theorem isHomogeneous_cubic_and_isBentZMod2_concat4_iff {m : ℕ}
    {f₁ q₂ q₃ s : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁_hom : IsHomogeneousOfDegree 3 f₁) (hf₁_bent : IsBentZMod2 f₁)
    (hq₂_hom : IsWeaklyHomogeneousOfDegree 2 q₂) (hq₃_hom : IsWeaklyHomogeneousOfDegree 2 q₃)
    (hf₂_bent : IsBentZMod2 (f₁ + q₂)) (hf₃_bent : IsBentZMod2 (f₁ + q₃))
    (hf₁₂₃_bent : IsBentZMod2 (f₁ + (f₁ + q₂) + (f₁ + q₃))) :
    let f₂ := f₁ + q₂
    let f₃ := f₁ + q₃
    let f₄ := f₁ + f₂ + f₃ + s
    (IsHomogeneousOfDegree 3 (concat4 f₁ f₂ f₃ f₄) ∧
        IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄)) ↔
      (IsLinearZMod s ∧
        ∀ z : Fin (2 * m) → ZMod 2,
          bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z =
            bentDualZMod2 f₄ z + 1) := by
  dsimp only
  set f₂ := f₁ + q₂
  set f₃ := f₁ + q₃
  set f₄ := f₁ + f₂ + f₃ + s
  have h12 : f₁ + f₂ = q₂ := by
    ext z; simp only [f₂, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h13 : f₁ + f₃ = q₃ := by
    ext z; simp only [f₃, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h1234 : f₁ + f₂ + f₃ + f₄ = s := by
    ext z; simp only [f₄, Pi.add_apply]
    have h' : ∀ a b : ZMod 2, a + (a + b) = (a + a) + b := fun _ _ ↦ by ring
    rw [h', CharTwo.add_self_eq_zero, zero_add]
  have hdual_iff :
      (∀ z : Fin (2 * m) → ZMod 2,
          bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z =
            bentDualZMod2 f₄ z + 1) ↔
        ∀ z : Fin (2 * m) → ZMod 2,
          bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z +
            bentDualZMod2 f₄ z = 1 := by
    refine forall_congr' fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]
      have h1 : bentDualZMod2 f₄ z + 1 + bentDualZMod2 f₄ z =
          (bentDualZMod2 f₄ z + bentDualZMod2 f₄ z) + 1 := by ring
      rw [h1, CharTwo.add_self_eq_zero, zero_add]
    · have h1 := congrArg (· + bentDualZMod2 f₄ z) h
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm 1] at h1
      exact h1
  have hhom_iff : IsHomogeneousOfDegree 3 (concat4 f₁ f₂ f₃ f₄) ↔ IsLinearZMod s := by
    rw [isLinearZMod_iff_isWeaklyHomogeneous_one]
    constructor
    · intro hhom
      rw [isWeaklyHomogeneousOfDegree_iff]
      intro T hT
      let S : Finset (Fin (2 * m + 2)) :=
        insert (Fin.natAdd (2 * m) (1 : Fin 2))
          (insert (Fin.natAdd (2 * m) (0 : Fin 2)) (embedFinset (2 * m) T))
      have h0S : Fin.natAdd (2 * m) (0 : Fin 2) ∈ S := by simp [S]
      have h1S : Fin.natAdd (2 * m) (1 : Fin 2) ∈ S := by simp [S]
      have hrest : restrictFinset (2 * m) S = T := by
        ext i
        simp [S, castAdd_two_ne_natAdd_zero i, castAdd_two_ne_natAdd_one i,
          (Fin.castAdd_injective (2 * m) 2).eq_iff]
      have hcoeff : anfCoeff (concat4 f₁ f₂ f₃ f₄) S ≠ 0 := by
        rw [anfCoeff_concat4, hrest, decide_eq_true h0S, decide_eq_true h1S, h1234]
        exact hT
      have hcard3 := (isHomogeneousOfDegree_iff.mp hhom).2 S hcoeff
      have hcard_split := card_split_lastTwo S
      rw [hrest] at hcard_split
      simp only [h0S, h1S, ↓reduceIte] at hcard_split
      omega
    · intro hs_lin
      rw [isHomogeneousOfDegree_iff]
      constructor
      · rcases (isHomogeneousOfDegree_iff.mp hf₁_hom).1 with ⟨T, hTcard, hTne⟩
        refine ⟨embedFinset (2 * m) T, by rw [card_embedFinset, hTcard], ?_⟩
        rw [anfCoeff_concat4, restrictFinset_embedFinset,
          decide_eq_false (natAdd0_notMem_embedFinset T),
          decide_eq_false (natAdd1_notMem_embedFinset T)]
        exact hTne
      · intro S hSne
        rw [anfCoeff_concat4] at hSne
        have hsplit := card_split_lastTwo S
        by_cases h0 : Fin.natAdd (2 * m) (0 : Fin 2) ∈ S <;>
          by_cases h1 : Fin.natAdd (2 * m) (1 : Fin 2) ∈ S
        · rw [decide_eq_true h0, decide_eq_true h1, h1234] at hSne
          have hcardT := isWeaklyHomogeneousOfDegree_iff.mp hs_lin _ hSne
          simp only [h0, h1, ↓reduceIte] at hsplit; omega
        · rw [decide_eq_true h0, decide_eq_false h1, h13] at hSne
          have hcardT := isWeaklyHomogeneousOfDegree_iff.mp hq₃_hom _ hSne
          simp only [h0, h1, ↓reduceIte] at hsplit; omega
        · rw [decide_eq_false h0, decide_eq_true h1, h12] at hSne
          have hcardT := isWeaklyHomogeneousOfDegree_iff.mp hq₂_hom _ hSne
          simp only [h0, h1, ↓reduceIte] at hsplit; omega
        · rw [decide_eq_false h0, decide_eq_false h1] at hSne
          have hcardT := (isHomogeneousOfDegree_iff.mp hf₁_hom).2 _ hSne
          simp only [h0, h1, ↓reduceIte] at hsplit; omega
  have hf₄_bent_of_lin : IsLinearZMod s → IsBentZMod2 f₄ := by
    intro hslin
    rcases isLinearZMod_iff.mp hslin with ⟨a, ha⟩
    have hEA : IsEAEquivalent (f₁ + f₂ + f₃) f₄ :=
      ⟨LinearEquiv.refl (ZMod 2) (Fin (2 * m) → ZMod 2), 0, a, 0, fun z ↦ by
        simp only [LinearEquiv.refl_apply, add_zero, f₄, Pi.add_apply, ha z]⟩
    exact hEA.isBentZMod2_iff.mp hf₁₂₃_bent
  constructor
  · rintro ⟨hhom, hfbent⟩
    have hslin : IsLinearZMod s := hhom_iff.mp hhom
    have hf₄_bent : IsBentZMod2 f₄ := hf₄_bent_of_lin hslin
    exact ⟨hslin, hdual_iff.mpr ((isBentZMod2_concat4_iff hf₁_bent hf₂_bent hf₃_bent hf₄_bent).mp
      hfbent)⟩
  · rintro ⟨hslin, hdual⟩
    have hf₄_bent : IsBentZMod2 f₄ := hf₄_bent_of_lin hslin
    exact ⟨hhom_iff.mpr hslin,
      (isBentZMod2_concat4_iff hf₁_bent hf₂_bent hf₃_bent hf₄_bent).mpr (hdual_iff.mp hdual)⟩

/-- Strict-homogeneity specialization of `isHomogeneous_cubic_and_isBentZMod2_concat4_iff` for
homogeneous quadratic functions $q_2, q_3 \in \mathcal{B}_{2m}$ (`IsHomogeneousOfDegree 2`):
given a homogeneous cubic bent function $f_1 \in \mathcal{B}_{2m}$ such that $f_2 = f_1 + q_2$,
$f_3 = f_1 + q_3$, and $f_1 + f_2 + f_3$ are bent, setting $f_4 = f_1 + f_2 + f_3 + s$, the
4-concatenation $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2m+2}$ is
homogeneous cubic and bent if and only if $s$ is linear and $f_1^* + f_2^* + f_3^* = f_4^* + 1$. -/
theorem isHomogeneous_cubic_and_isBentZMod2_concat4_iff_of_isHomogeneous {m : ℕ}
    {f₁ q₂ q₃ s : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁_hom : IsHomogeneousOfDegree 3 f₁) (hf₁_bent : IsBentZMod2 f₁)
    (hq₂_hom : IsHomogeneousOfDegree 2 q₂) (hq₃_hom : IsHomogeneousOfDegree 2 q₃)
    (hf₂_bent : IsBentZMod2 (f₁ + q₂)) (hf₃_bent : IsBentZMod2 (f₁ + q₃))
    (hf₁₂₃_bent : IsBentZMod2 (f₁ + (f₁ + q₂) + (f₁ + q₃))) :
    let f₂ := f₁ + q₂
    let f₃ := f₁ + q₃
    let f₄ := f₁ + f₂ + f₃ + s
    (IsHomogeneousOfDegree 3 (concat4 f₁ f₂ f₃ f₄) ∧
        IsBentZMod2 (n := 2 * (m + 1)) (concat4 f₁ f₂ f₃ f₄)) ↔
      (IsLinearZMod s ∧
        ∀ z : Fin (2 * m) → ZMod 2,
          bentDualZMod2 f₁ z + bentDualZMod2 f₂ z + bentDualZMod2 f₃ z =
            bentDualZMod2 f₄ z + 1) := by
  exact isHomogeneous_cubic_and_isBentZMod2_concat4_iff hf₁_hom hf₁_bent hq₂_hom.weakly
    hq₃_hom.weakly hf₂_bent hf₃_bent hf₁₂₃_bent

end HomogeneousCubicCriterion

end Papers.arxiv_2310_10162
