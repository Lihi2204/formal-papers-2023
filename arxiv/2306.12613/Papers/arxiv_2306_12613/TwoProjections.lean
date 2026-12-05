module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_12613.Preliminaries

import Mathlib.Data.List.Destutter
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Multivariable Characteristic Polynomials of Two Projections

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Section 3.1 of Kate Howell
and Rongwei Yang, *The Characteristic Polynomial of Projections*
(`main.tex`, lines 209–259), proving that
$Q_p(z) = \det(z_0 I + z_1 p_1 + z_2 p_2)$ is a complete unitary invariant for pairs of complex
orthogonal projection matrices.

1. **Unitary equivalence and Specht–Procesi criterion**: links `Matrix.AreUnitarilySimilarFamily`,
   `Matrix.areUnitarilySimilarFamily_iff_exists_unitary_mul_eq`,
   `Matrix.areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord`, and
   `Matrix.areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint` from
   `PaperLib.Analysis.Matrix.ProcesiUnitary` via `unitaryEquiv_iff_exists_unitary_mul_eq` and
   `specht_procesi_unitary_equiv_iff_trace_star_words` to orthogonal projections `IsStarProjection`.
2. **Alternating-word reduction and Lemma 3.3**: reduces finite words in two projections via
   `List.destutter (· ≠ ·)`, proves `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul`,
   and sharpens it via Newton's identities to the `|m| - 1` Cayley–Hamilton bound.
3. **Claims 1–3 and Theorem 3.4**: isolates the two strictly alternating words in
   `(t • p 0 + p 1) ^ (2 * n)`, bounds non-alternating balanced words, recovers
   `((p 0 * p 1) ^ j).trace` from `jointCharpoly`, and proves
   `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq`.
4. **Symmetric characteristic polynomials (Corollary 3.5)**: shows swap symmetry of
   `jointCharpoly p` implies `(p 0).rank = (p 1).rank`.
5. **Involutions (Corollary 3.6)**: establishes $p \leftrightarrow 2p - I$, gives a $2 \times 2$
   counterexample refuting the literal statement without self-adjointness, and proves the sharp
   repaired theorem under `IsSelfAdjoint` and `unitaryGroup`.
6. **Non-vacuity witness**: non-commuting rank-$2$ projections on `Fin 3` with nontrivial unitary
   intertwiner $U \notin \{I, -I\}$ verifying all main theorems jointly.

## Main declarations

* `isStarProjection_conj_unitary`, `isIdempotentElem_trace_eq_rank`,
  `unitaryEquiv_iff_exists_unitary_mul_eq`,
  `specht_procesi_unitary_equiv_iff_trace_star_words`,
  `areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isStarProjection`
* `prod_map_destutter_ne_of_isIdempotentElem`,
  `trace_list_prod_fin_two_of_isIdempotentElem`,
  `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul`,
  `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul_le`
* `trace_list_prod_ofFn_alternating_zero`, `trace_list_prod_ofFn_alternating_one`,
  `trace_list_prod_ofFn_non_alternating_le`,
  `trace_pow_mul_eq_of_jointCharpoly_eq`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq`,
  `areUnitarilySimilarFamily_pair_iff_jointCharpoly_eq`
* `rank_eq_of_rename_swap_jointCharpoly_eq`,
  `rank_eq_of_rename_swap_jointCharpoly_pair_eq`
* `two_smul_sub_one_sq_eq_one`, `isSelfAdjoint_two_smul_sub_one`,
  `two_smul_sub_one_mem_unitaryGroup`, `isStarProjection_inv_two_smul_add_one`,
  `isSelfAdjoint_iff_mem_unitaryGroup_of_sq_eq_one`,
  `exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one`
* `noncommutingRankTwoProjP`, `noncommutingRankTwoProjP_def`,
  `noncommutingRankTwoProjQ`, `noncommutingRankTwoProjQ_def`,
  `noncommutingRankTwoProjU`, `noncommutingRankTwoProjU_def`,
  `noncommutingRankTwoProj_witness`

## Source correspondence

Coverage of `main.tex` Section 3.1 (`lines 209–259`):
* Definition 3.1 (`lines 215–217`): `unitaryEquiv_iff_exists_unitary_mul_eq` (recalling
  `Matrix.AreUnitarilySimilarFamily` and
  `Matrix.areUnitarilySimilarFamily_iff_exists_unitary_mul_eq`).
* Theorem 3.2 (`\label{CD}`, `lines 220–222`):
  `specht_procesi_unitary_equiv_iff_trace_star_words` (recalling
  `Matrix.areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord`),
  `Matrix.areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint`,
  `areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isStarProjection`.
* Lemma 3.3 (`\label{2tr}`, `lines 224–227`):
  `trace_list_prod_fin_two_of_isIdempotentElem`,
  `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul`,
  `areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul_le`.
* Theorem 3.4 (`\label{main}`, `lines 228–245`) and Claims 1–3 (`lines 233–244`):
  `trace_list_prod_ofFn_alternating_zero`, `trace_list_prod_ofFn_alternating_one`,
  `trace_list_prod_ofFn_non_alternating_le`,
  `trace_pow_mul_eq_of_jointCharpoly_eq`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq`,
  `areUnitarilySimilarFamily_pair_iff_jointCharpoly_eq`.
* Corollary 3.5 (`lines 248–253`):
  `rank_eq_of_rename_swap_jointCharpoly_eq`,
  `rank_eq_of_rename_swap_jointCharpoly_pair_eq`.
* Corollary 3.6 (`lines 255–258`):
  `two_smul_sub_one_sq_eq_one`, `isSelfAdjoint_two_smul_sub_one`,
  `two_smul_sub_one_mem_unitaryGroup`, `isStarProjection_inv_two_smul_add_one`,
  `isSelfAdjoint_iff_mem_unitaryGroup_of_sq_eq_one`,
  `exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one`,
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one`.

## Formalization notes

* **Corollary 3.6** (`main.tex`, `lines 255–258`): The literal
  statement claims that two pairs of involutions (`r_i ^ 2 = I`, `s_i ^ 2 = I`) are simultaneously
  unitarily equivalent whenever `Q_r = Q_s`, omitting the hypothesis that the involutions are
  self-adjoint (equivalently unitary). Over `ℂ`, an algebraic involution `r` with `r ^ 2 = 1`
  produces a self-adjoint projection `(r + 1) / 2` only when `rᴴ = r`. For non-self-adjoint
  involutions, the claim is false: taking `r i = diag(1, -1)` and
  `s i = [[1, 1], [0, -1]]` in `M₂(ℂ)` gives `r_i ^ 2 = I`, `s_i ^ 2 = I`, and `Q_r = Q_s`, yet
  `¬ AreUnitarilySimilarFamily r s`
  (`exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily`).
  Adding `(∀ i, IsSelfAdjoint (r i))` and `(∀ i, IsSelfAdjoint (s i))` (or equivalently
  `r i ∈ unitaryGroup m ℂ` and `s i ∈ unitaryGroup m ℂ`) yields the sharp repaired equivalence
  (`areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one` and
  `areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12613

open Matrix

/-! ### 1. Unitary equivalence and Specht–Procesi criterion for projections -/

section StarProjectionBasics

/-- Unitary conjugation preserves orthogonal projections (`IsStarProjection`). -/
theorem isStarProjection_conj_unitary {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {U p : Matrix m m R} (hU : U ∈ unitaryGroup m R)
    (hp : IsStarProjection p) : IsStarProjection (U * p * Uᴴ) := by
  rw [isStarProjection_iff']
  have hU_mul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  refine ⟨?_, ?_⟩
  · calc
      (U * p * Uᴴ) * (U * p * Uᴴ)
        = U * p * (Uᴴ * U) * (p * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = U * (p * p) * Uᴴ := by
        rw [hU_mul, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc U p p]
      _ = U * p * Uᴴ := by rw [hp.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, Matrix.mul_assoc]

/-- The trace of an idempotent square matrix over a field equals its rank cast to the field. -/
theorem isIdempotentElem_trace_eq_rank {m K : Type*} [Fintype m] [Field K] {P : Matrix m m K}
    (hP : IsIdempotentElem P) : P.trace = (P.rank : K) := by
  classical
  have hlin : IsIdempotentElem P.mulVecLin := by
    rw [← Matrix.toLin'_apply']
    exact hP.map (Matrix.toLinAlgEquiv' : Matrix m m K ≃ₐ[K] Module.End K (m → K))
  have htr : LinearMap.trace K (m → K) P.mulVecLin = P.trace := by
    rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  rw [← htr, Matrix.rank]
  exact (LinearMap.IsIdempotentElem.isProj_range P.mulVecLin hlin).trace

/-- **Unitary equivalence intertwining characterization**: two indexed matrix families `A, B`
over a commutative star-ring are simultaneously unitarily similar (`AreUnitarilySimilarFamily A B`)
if and only if there exists a unitary matrix `U ∈ unitaryGroup m R` satisfying `U * A i = B i * U`
for every index `i`. -/
theorem unitaryEquiv_iff_exists_unitary_mul_eq {ι m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] (A B : ι → Matrix m m R) :
    AreUnitarilySimilarFamily A B ↔ ∃ U ∈ unitaryGroup m R, ∀ i, U * A i = B i * U :=
  areUnitarilySimilarFamily_iff_exists_unitary_mul_eq A B

/-- **Specht–Procesi criterion**: two indexed families `A, B : ι → Matrix m m ℂ` of complex
matrices are simultaneously unitarily similar if and only if they have equal traces on every
family star-word `w : FreeMonoid (ι × Bool)` in `(A i, (A i)ᴴ)`. -/
theorem specht_procesi_unitary_equiv_iff_trace_star_words {ι m : Type*} [Fintype m]
    [DecidableEq m] (A B : ι → Matrix m m ℂ) :
    AreUnitarilySimilarFamily A B ↔
      ∀ w : FreeMonoid (ι × Bool),
        (evalFamilyStarWord A w).trace = (evalFamilyStarWord B w).trace :=
  areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord A B

/-- **Specht–Procesi trace-word criterion for orthogonal projections**: two families of complex
orthogonal projection matrices (`IsStarProjection`) are simultaneously unitarily similar if and
only if they have identical traces on every finite word `l : List ι`. -/
theorem areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isStarProjection {ι m : Type*}
    [Fintype m] [DecidableEq m] {p q : ι → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hq : ∀ i, IsStarProjection (q i)) :
    AreUnitarilySimilarFamily p q ↔ ∀ l : List ι, (l.map p).prod.trace = (l.map q).prod.trace :=
  areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint
    (fun i ↦ (hp i).isSelfAdjoint) (fun i ↦ (hq i).isSelfAdjoint)

end StarProjectionBasics

/-! ### 2. Alternating-word reduction, Lemma 3.3, and the `|m| - 1` Cayley–Hamilton bound -/

section TwoProjectionsTrace

private lemma prod_map_destutter'_ne_of_isIdempotentElem {α M : Type*} [DecidableEq α] [Monoid M]
    {p : α → M} (hp : ∀ i, IsIdempotentElem (p i)) (a : α) (l : List α) :
    ((l.destutter' (· ≠ ·) a).map p).prod = ((a :: l).map p).prod := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.destutter'_cons]
    split_ifs with hab
    · rw [List.map_cons, List.prod_cons, ih b]
      rfl
    · obtain rfl : a = b := not_ne_iff.mp hab
      rw [ih a]
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, (hp a).eq]

/-- Collapsing consecutive duplicate indices via `List.destutter (· ≠ ·)` preserves the product of
any family of idempotent elements in a monoid. -/
theorem prod_map_destutter_ne_of_isIdempotentElem {α M : Type*} [DecidableEq α] [Monoid M]
    {p : α → M} (hp : ∀ i, IsIdempotentElem (p i)) (l : List α) :
    ((l.destutter (· ≠ ·)).map p).prod = (l.map p).prod := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.destutter_cons']
    exact prod_map_destutter'_ne_of_isIdempotentElem hp a l

private lemma mem_destutter'_ne_iff {α : Type*} [DecidableEq α] {x : α} :
    ∀ (a : α) (l : List α), x ∈ l.destutter' (· ≠ ·) a ↔ x ∈ a :: l
  | a, [] => by simp
  | a, b :: l => by
    rw [List.destutter'_cons]
    split_ifs with hab
    · simp [mem_destutter'_ne_iff b l]
    · obtain rfl : a = b := not_ne_iff.mp hab
      rw [mem_destutter'_ne_iff a l]
      simp

private lemma mem_destutter_ne_iff {α : Type*} [DecidableEq α] {l : List α} {x : α} :
    x ∈ l.destutter (· ≠ ·) ↔ x ∈ l := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.destutter_cons']
    exact mem_destutter'_ne_iff a l

private lemma trace_pow_mul_comm {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    (A B : Matrix m m R) (r : ℕ) : ((A * B) ^ r).trace = ((B * A) ^ r).trace := by
  cases r with
  | zero => simp
  | succ k =>
    have hpow : ∀ n : ℕ, (A * B) ^ (n + 1) = A * ((B * A) ^ n * B) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        simp only [pow_succ, Matrix.mul_assoc]
    rw [hpow k, trace_mul_comm A ((B * A) ^ k * B), Matrix.mul_assoc, ← pow_succ]

private def altList (a : Fin 2) : ℕ → List (Fin 2)
  | 0 => []
  | k + 1 => a :: altList (a + 1) k

private lemma altList_length (a : Fin 2) (k : ℕ) : (altList a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [altList, ih]

private lemma altList_eq_of_isChain_cons :
    ∀ (l : List (Fin 2)) (a : Fin 2), (a :: l).IsChain (· ≠ ·) → a :: l = altList a (l.length + 1)
  | [], a, _ => rfl
  | b :: l, a, h => by
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
    have hb : b = a + 1 := by
      fin_cases a <;> fin_cases b <;> simp_all
    subst hb
    have ih := altList_eq_of_isChain_cons l (a + 1) htail
    simp only [altList, List.length_cons]
    exact congrArg (a :: ·) ih

private lemma altList_add_two (a : Fin 2) (k : ℕ) :
    altList a (k + 2) = a :: (a + 1) :: altList a k := by
  have ha : (a + 1) + 1 = a := by fin_cases a <;> decide
  simp [altList, ha]

private lemma prod_map_altList_two_mul {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    (p : Fin 2 → Matrix m m R) (a : Fin 2) (r : ℕ) :
    ((altList a (2 * r)).map p).prod = (p a * p (a + 1)) ^ r := by
  induction r with
  | zero => simp [altList]
  | succ r ih =>
    rw [Nat.mul_add, altList_add_two, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, ih, ← Matrix.mul_assoc, ← pow_succ']

private lemma prod_map_altList_two_mul_add_one {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (p : Fin 2 → Matrix m m R) (a : Fin 2) (r : ℕ) :
    ((altList a (2 * r + 1)).map p).prod = (p a * p (a + 1)) ^ r * p a := by
  induction r with
  | zero => simp [altList]
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, altList_add_two, List.map_cons,
      List.map_cons, List.prod_cons, List.prod_cons, ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← pow_succ']

private lemma trace_prod_map_altList {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    {p : Fin 2 → Matrix m m R} (hp : ∀ i, IsIdempotentElem (p i)) (a : Fin 2) {k : ℕ}
    (hk : 2 ≤ k) : ((altList a k).map p).prod.trace = ((p 0 * p 1) ^ (k / 2)).trace := by
  have hswap : ∀ r : ℕ, ((p a * p (a + 1)) ^ r).trace = ((p 0 * p 1) ^ r).trace := by
    intro r
    fin_cases a
    · rfl
    · exact trace_pow_mul_comm (p 1) (p 0) r
  rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
  · subst hr
    rw [prod_map_altList_two_mul, Nat.mul_div_right _ (by decide), hswap r]
  · subst hr
    have hr1 : 1 ≤ r := by omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [prod_map_altList_two_mul_add_one, show (2 * (s + 1) + 1) / 2 = s + 1 from by omega,
      trace_mul_comm ((p a * p (a + 1)) ^ (s + 1)) (p a), pow_succ', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, (hp a).eq, ← pow_succ', hswap]

/-- Alternating-word trace reduction for two idempotent matrices: every finite word
`l : List (Fin 2)` evaluates under `trace` to `(Fintype.card m : R)` (when `l = []`),
`(p 0).trace` (when `l.destutter (· ≠ ·) = [0]`), `(p 1).trace` (when
`l.destutter (· ≠ ·) = [1]`), or `((p 0 * p 1) ^ r).trace` for
`r = (l.destutter (· ≠ ·)).length / 2 ≥ 1` (depending only on `l`). -/
theorem trace_list_prod_fin_two_of_isIdempotentElem {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] {p : Fin 2 → Matrix m m R} (hp : ∀ i, IsIdempotentElem (p i))
    (l : List (Fin 2)) :
    (l = [] ∧ (l.map p).prod.trace = (Fintype.card m : R)) ∨
    (l.destutter (· ≠ ·) = [0] ∧ (l.map p).prod.trace = (p 0).trace) ∨
    (l.destutter (· ≠ ·) = [1] ∧ (l.map p).prod.trace = (p 1).trace) ∨
    (2 ≤ (l.destutter (· ≠ ·)).length ∧ 1 ≤ (l.destutter (· ≠ ·)).length / 2 ∧
      (l.map p).prod.trace = ((p 0 * p 1) ^ ((l.destutter (· ≠ ·)).length / 2)).trace) := by
  have hprod : (l.map p).prod = ((l.destutter (· ≠ ·)).map p).prod :=
    (prod_map_destutter_ne_of_isIdempotentElem hp l).symm
  have hchain : (l.destutter (· ≠ ·)).IsChain (· ≠ ·) := List.isChain_destutter _ l
  rcases hl' : l.destutter (· ≠ ·) with _ | ⟨a, t⟩
  · left
    have hnil : l = [] := (List.destutter_eq_nil _).mp hl'
    subst hnil
    exact ⟨rfl, by simp⟩
  · cases t with
    | nil =>
      fin_cases a
      · right; left; exact ⟨rfl, by rw [hprod, hl']; simp⟩
      · right; right; left; exact ⟨rfl, by rw [hprod, hl']; simp⟩
    | cons b t' =>
      right; right; right
      have hlen : 2 ≤ (a :: b :: t').length := by simp
      refine ⟨hlen, by omega, ?_⟩
      have halt : a :: b :: t' = altList a (a :: b :: t').length := by
        simpa using altList_eq_of_isChain_cons (b :: t') a (hl' ▸ hchain)
      rw [hprod, hl', halt, altList_length]
      exact trace_prod_map_altList hp a hlen

/-- **Two-projection trace criterion**: two pairs of complex orthogonal projection matrices `p, q`
are simultaneously unitarily similar if and only if `(p 0).trace = (q 0).trace`,
`(p 1).trace = (q 1).trace`, and `((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace` for all
`j ≥ 1`. -/
theorem areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul {m : Type*} [Fintype m]
    [DecidableEq m] {p q : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hq : ∀ i, IsStarProjection (q i)) :
    AreUnitarilySimilarFamily p q ↔
      (p 0).trace = (q 0).trace ∧ (p 1).trace = (q 1).trace ∧
        ∀ j ≥ 1, ((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace := by
  rw [areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isStarProjection hp hq]
  refine ⟨fun h ↦ ⟨?_, ?_, fun j hj ↦ ?_⟩, fun ⟨h0, h1, hj⟩ l ↦ ?_⟩
  · simpa using h [0]
  · simpa using h [1]
  · have halt := h (altList 0 (2 * j))
    rwa [prod_map_altList_two_mul, prod_map_altList_two_mul] at halt
  · rcases trace_list_prod_fin_two_of_isIdempotentElem
        (fun i ↦ (hp i).isIdempotentElem) l with
      ⟨hlp, hp_eq⟩ | ⟨hl0, hp_eq⟩ | ⟨hl1, hp_eq⟩ | ⟨hlen, hr, hp_eq⟩ <;>
      rcases trace_list_prod_fin_two_of_isIdempotentElem
          (fun i ↦ (hq i).isIdempotentElem) l with
        ⟨hlq, hq_eq⟩ | ⟨hl0', hq_eq⟩ | ⟨hl1', hq_eq⟩ | ⟨hlen', _, hq_eq⟩ <;>
      simp_all [hj _]

private lemma eq_one_of_isStarProjection_trace_eq_card {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : IsStarProjection P) (htr : P.trace = (Fintype.card m : ℂ)) :
    P = 1 := by
  have hsub : (1 - P).trace = 0 := by simp [trace_sub, trace_one, htr]
  have hzero : 1 - P = 0 :=
    Matrix.IsIdempotentElem.eq_zero_of_trace_eq_zero hP.one_sub.isIdempotentElem hsub
  exact (sub_eq_zero.mp hzero).symm

private lemma det_eq_zero_of_isIdempotentElem_ne_one {m K : Type*} [Fintype m] [DecidableEq m]
    [Field K] {P : Matrix m m K} (hP : IsIdempotentElem P) (hne : P ≠ 1) : P.det = 0 := by
  by_contra hdet
  have hunit : IsUnit P := (isUnit_iff_isUnit_det P).mpr (Ne.isUnit hdet)
  obtain ⟨u, rfl⟩ := hunit
  have hmul := congrArg (u⁻¹.val * ·) hP.eq
  simp only [← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul, Units.val_one] at hmul
  exact hne hmul

private lemma det_mul_eq_zero_of_not_both_trace_eq_card {m : Type*} [Fintype m] [DecidableEq m]
    {p : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hnot : ¬ ((p 0).trace = (Fintype.card m : ℂ) ∧ (p 1).trace = (Fintype.card m : ℂ))) :
    (p 0 * p 1).det = 0 := by
  by_cases htr0 : (p 0).trace = (Fintype.card m : ℂ)
  · have htr1 : (p 1).trace ≠ (Fintype.card m : ℂ) := fun h ↦ hnot ⟨htr0, h⟩
    have hne1 : p 1 ≠ 1 := fun h ↦ htr1 (by simp [h, trace_one])
    rw [det_mul, det_eq_zero_of_isIdempotentElem_ne_one (hp 1).isIdempotentElem hne1, mul_zero]
  · have hne0 : p 0 ≠ 1 := fun h ↦ htr0 (by simp [h, trace_one])
    rw [det_mul, det_eq_zero_of_isIdempotentElem_ne_one (hp 0).isIdempotentElem hne0, zero_mul]

/-- **Bounded-degree two-projection trace criterion**: two pairs of complex orthogonal projections
are simultaneously unitarily similar if and only if `(p 0).trace = (q 0).trace`,
`(p 1).trace = (q 1).trace`, and `((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace` for all
`1 ≤ j ≤ Fintype.card m - 1`. -/
theorem areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul_le {m : Type*} [Fintype m]
    [DecidableEq m] {p q : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hq : ∀ i, IsStarProjection (q i)) :
    AreUnitarilySimilarFamily p q ↔
      (p 0).trace = (q 0).trace ∧ (p 1).trace = (q 1).trace ∧
        ∀ j, 1 ≤ j → j ≤ Fintype.card m - 1 →
          ((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace := by
  rw [areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul hp hq]
  refine ⟨fun ⟨h0, h1, hj⟩ ↦ ⟨h0, h1, fun j hj1 _ ↦ hj j hj1⟩,
    fun ⟨h0, h1, hj⟩ ↦ ⟨h0, h1, fun j hj1 ↦ ?_⟩⟩
  by_cases hfull : (p 0).trace = (Fintype.card m : ℂ) ∧ (p 1).trace = (Fintype.card m : ℂ)
  · have hp0 : p 0 = 1 := eq_one_of_isStarProjection_trace_eq_card (hp 0) hfull.1
    have hp1 : p 1 = 1 := eq_one_of_isStarProjection_trace_eq_card (hp 1) hfull.2
    have hq0 : q 0 = 1 := eq_one_of_isStarProjection_trace_eq_card (hq 0) (h0.symm.trans hfull.1)
    have hq1 : q 1 = 1 := eq_one_of_isStarProjection_trace_eq_card (hq 1) (h1.symm.trans hfull.2)
    simp [hp0, hp1, hq0, hq1]
  · have hfull_q : ¬ ((q 0).trace = (Fintype.card m : ℂ) ∧
        (q 1).trace = (Fintype.card m : ℂ)) := fun hq_full ↦
      hfull ⟨h0.trans hq_full.1, h1.trans hq_full.2⟩
    have hdet_p := det_mul_eq_zero_of_not_both_trace_eq_card hp hfull
    have hdet_q := det_mul_eq_zero_of_not_both_trace_eq_card hq hfull_q
    have hrev : (p 0 * p 1).charpolyRev = (q 0 * q 1).charpolyRev := by
      ext r
      rcases lt_trichotomy r (Fintype.card m) with hr | rfl | hr
      · exact coeff_charpolyRev_eq_of_trace_pow_eq fun i hi1 hir ↦
          hj i hi1 (hir.trans (Nat.le_sub_one_of_lt hr))
      · rw [coeff_charpolyRev_card, coeff_charpolyRev_card, hdet_p, hdet_q]
      · rw [coeff_charpolyRev_eq_zero _ hr, coeff_charpolyRev_eq_zero _ hr]
    exact trace_pow_eq_of_charpolyRev_eq hrev hj1

end TwoProjectionsTrace

/-! ### 3. Alternating-word degree bounds (Claims 1–3) and Theorem 3.4 -/

section MainTheorem

private lemma list_ofFn_alt (a : Fin 2) (k : ℕ) :
    List.ofFn (fun i : Fin k ↦ if Even (i : ℕ) then a else a + 1) = altList a k := by
  induction k generalizing a with
  | zero => simp [altList]
  | succ k ih =>
    rw [List.ofFn_succ]
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [Fin.val_zero, h0, ↓reduceIte, Fin.val_succ, altList]
    congr 1
    have hstep : (fun i : Fin k ↦ if Even ((i : ℕ) + 1) then a else a + 1) =
        fun i : Fin k ↦ if Even (i : ℕ) then a + 1 else (a + 1) + 1 := by
      funext i
      have ha : (a + 1) + 1 = a := by fin_cases a <;> decide
      by_cases hi : Even (i : ℕ) <;> simp [hi, Nat.even_add_one, ha]
    rw [hstep, ih (a + 1)]

/-- **Even-starting strictly alternating word trace**: for any pair `p : Fin 2 → Matrix m m R`,
the strictly alternating word of length `2 * n` starting with `0` has trace
`((p 0 * p 1) ^ n).trace`. -/
theorem trace_list_prod_ofFn_alternating_zero {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (p : Fin 2 → Matrix m m R) (n : ℕ) :
    ((List.ofFn (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (0 : Fin 2) else 1)).map p).prod.trace =
      ((p 0 * p 1) ^ n).trace := by
  have hfun : (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (0 : Fin 2) else 1) =
      fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (0 : Fin 2) else 0 + 1 := by
    funext k; rfl
  rw [hfun, list_ofFn_alt 0 (2 * n), prod_map_altList_two_mul]
  rfl

/-- **Odd-starting strictly alternating word trace**: for any pair `p : Fin 2 → Matrix m m R`,
the strictly alternating word of length `2 * n` starting with `1` has trace
`((p 0 * p 1) ^ n).trace`. -/
theorem trace_list_prod_ofFn_alternating_one {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] (p : Fin 2 → Matrix m m R) (n : ℕ) :
    ((List.ofFn (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (1 : Fin 2) else 0)).map p).prod.trace =
      ((p 0 * p 1) ^ n).trace := by
  have hfun : (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (1 : Fin 2) else 0) =
      fun k : Fin (2 * n) ↦ if Even (k : ℕ) then (1 : Fin 2) else 1 + 1 := by
    funext k
    simp [show (1 : Fin 2) + 1 = 0 from by decide]
  rw [hfun, list_ofFn_alt 1 (2 * n), prod_map_altList_two_mul]
  simpa [show (1 : Fin 2) + 1 = 0 from by decide] using trace_pow_mul_comm (p 1) (p 0) n

private lemma card_filter_even_fin_two_mul (n : ℕ) :
    (Finset.univ.filter (fun k : Fin (2 * n) ↦ Even (k : ℕ))).card = n := by
  have hbij : Finset.univ.filter (fun k : Fin (2 * n) ↦ Even (k : ℕ)) =
      Finset.univ.image (fun i : Fin n ↦ ⟨2 * i.1, by omega⟩) := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨⟨m, by omega⟩, by dsimp; omega⟩
    · rintro ⟨⟨i, hi⟩, hEq⟩
      dsimp at hEq
      exact ⟨i, by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext <| by
    have hv := congrArg Fin.val hij
    dsimp at hv
    omega), Finset.card_fin]

private lemma card_filter_odd_fin_two_mul (n : ℕ) :
    (Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ Even (k : ℕ))).card = n := by
  have hdisj :
      (Finset.univ.filter (fun k : Fin (2 * n) ↦ Even (k : ℕ))).card +
        (Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ Even (k : ℕ))).card = 2 * n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  rw [card_filter_even_fin_two_mul] at hdisj
  omega

private lemma list_count_ofFn {N : ℕ} {α : Type*} [DecidableEq α] (w : Fin N → α) (a : α) :
    (List.ofFn w).count a = (Finset.univ.filter (fun k : Fin N ↦ w k = a)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun k ↦ w k.succ)]
    simp only [Finset.card_filter, Fin.sum_univ_succ]
    by_cases h0 : w 0 = a <;> simp [h0, add_comm]

private lemma ofFn_succ_eq_of_isChain {M : ℕ} {w : Fin (M + 1) → Fin 2}
    (hc : (List.ofFn w).IsChain (· ≠ ·)) :
    w = (fun k : Fin (M + 1) ↦ if Even (k : ℕ) then w 0 else w 0 + 1) := by
  have hcw : (w 0 :: List.ofFn (fun i : Fin M ↦ w i.succ)).IsChain (· ≠ ·) := by
    rwa [← List.ofFn_succ]
  have halt := altList_eq_of_isChain_cons _ (w 0) hcw
  rw [List.length_ofFn, ← list_ofFn_alt (w 0) (M + 1)] at halt
  rw [← List.ofFn_succ] at halt
  exact List.ofFn_injective halt

private lemma ofFn_eq_alternating_of_isChain {n : ℕ} (hn : 1 ≤ n) {w : Fin (2 * n) → Fin 2}
    (hc : (List.ofFn w).IsChain (· ≠ ·)) :
    w = (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then 0 else 1) ∨
      w = (fun k : Fin (2 * n) ↦ if Even (k : ℕ) then 1 else 0) := by
  obtain ⟨M, hM⟩ : ∃ M, 2 * n = M + 1 := ⟨2 * n - 1, by omega⟩
  let w' : Fin (M + 1) → Fin 2 := fun k ↦ w ⟨k.1, by omega⟩
  have hof : List.ofFn w' = List.ofFn w := List.ext_get (by simp [hM]) fun i h₁ h₂ ↦ by
    rw [List.get_ofFn, List.get_ofFn]
    rfl
  have hc' : (List.ofFn w').IsChain (· ≠ ·) := hof ▸ hc
  have hw' := ofFn_succ_eq_of_isChain hc'
  have hw_eq : w = fun k : Fin (2 * n) ↦ if Even (k : ℕ) then w' 0 else w' 0 + 1 := by
    funext k
    have hk := congrFun hw' ⟨k.1, by omega⟩
    simpa [w'] using hk
  by_cases h0 : w' 0 = 0
  · left
    rw [hw_eq]
    funext k
    simp [h0]
  · have h1 : w' 0 = 1 := by
      have ha := Fin.isLt (w' 0)
      ext; omega
    right
    rw [hw_eq]
    funext k
    simp [h1, show (1 : Fin 2) + 1 = 0 from by decide]

/-- **Non-alternating balanced word trace bound**: if `n ≥ 1` and `w : Fin (2 * n) → Fin 2` has
`n` occurrences of `0` (and hence `n` occurrences of `1`) and is not one of the two strictly
alternating words, then `List.ofFn w` contains adjacent equal entries, so collapsing duplicates via
`List.destutter (· ≠ ·)` yields length `≤ 2 * n - 1`, and for any pair of idempotent matrices `p`,
`((List.ofFn w).map p).prod.trace` equals `((p 0 * p 1) ^ r).trace` where
`r = ((List.ofFn w).destutter (· ≠ ·)).length / 2` satisfies `1 ≤ r ≤ n - 1` and depends solely
on `w`. -/
theorem trace_list_prod_ofFn_non_alternating_le {m R : Type*} [Fintype m] [DecidableEq m]
    [CommSemiring R] {p : Fin 2 → Matrix m m R} (hp : ∀ i, IsIdempotentElem (p i)) {n : ℕ}
    (hn : 1 ≤ n) {w : Fin (2 * n) → Fin 2}
    (hw : (Finset.univ.filter (fun k : Fin (2 * n) ↦ w k = 0)).card = n)
    (hw0 : w ≠ fun k : Fin (2 * n) ↦ if Even (k : ℕ) then 0 else 1)
    (hw1 : w ≠ fun k : Fin (2 * n) ↦ if Even (k : ℕ) then 1 else 0) :
    (List.ofFn w).destutter (· ≠ ·) ≠ List.ofFn w ∧
      ((List.ofFn w).destutter (· ≠ ·)).length ≤ 2 * n - 1 ∧
      1 ≤ ((List.ofFn w).destutter (· ≠ ·)).length / 2 ∧
      ((List.ofFn w).destutter (· ≠ ·)).length / 2 ≤ n - 1 ∧
      ((List.ofFn w).map p).prod.trace =
        ((p 0 * p 1) ^ (((List.ofFn w).destutter (· ≠ ·)).length / 2)).trace := by
  have hnot_chain : ¬ (List.ofFn w).IsChain (· ≠ ·) := fun hc ↦ by
    rcases ofFn_eq_alternating_of_isChain hn hc with h | h
    · exact hw0 h
    · exact hw1 h
  have hne : (List.ofFn w).destutter (· ≠ ·) ≠ List.ofFn w :=
    mt (List.destutter_eq_self_iff (· ≠ ·) (List.ofFn w)).mp hnot_chain
  have hsub : List.Sublist ((List.ofFn w).destutter (· ≠ ·)) (List.ofFn w) :=
    List.destutter_sublist (· ≠ ·) (List.ofFn w)
  have hlt_len : ((List.ofFn w).destutter (· ≠ ·)).length < (List.ofFn w).length := by
    refine lt_of_le_of_ne hsub.length_le fun hlen ↦ hne (hsub.eq_of_length hlen)
  rw [List.length_ofFn] at hlt_len
  have hle_len : ((List.ofFn w).destutter (· ≠ ·)).length ≤ 2 * n - 1 := by omega
  have hmem0 : (0 : Fin 2) ∈ List.ofFn w := by
    have hpos : 0 < (Finset.univ.filter (fun k : Fin (2 * n) ↦ w k = 0)).card := by omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hk
    exact hk.2 ▸ List.mem_ofFn.mpr ⟨k, rfl⟩
  have hmem1 : (1 : Fin 2) ∈ List.ofFn w := by
    have hne1 : (Finset.univ.filter (fun k : Fin (2 * n) ↦ w k = 1)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hsub_all : ∀ k : Fin (2 * n), w k = 0 := by
        intro k
        by_cases hk : w k = 0
        · exact hk
        · exfalso
          have hk1 : w k = 1 := by
            have hlt := Fin.isLt (w k)
            ext; omega
          exact Finset.eq_empty_iff_forall_notMem.mp hem k (Finset.mem_filter.mpr
            ⟨Finset.mem_univ k, hk1⟩)
      have hcard : (Finset.univ.filter (fun k : Fin (2 * n) ↦ w k = 0)).card = 2 * n := by
        rw [Finset.filter_true_of_mem (fun k _ ↦ hsub_all k), Finset.card_fin]
      omega
    obtain ⟨k, hk⟩ := hne1
    rw [Finset.mem_filter] at hk
    exact hk.2 ▸ List.mem_ofFn.mpr ⟨k, rfl⟩
  have h0d : (0 : Fin 2) ∈ (List.ofFn w).destutter (· ≠ ·) := mem_destutter_ne_iff.mpr hmem0
  have h1d : (1 : Fin 2) ∈ (List.ofFn w).destutter (· ≠ ·) := mem_destutter_ne_iff.mpr hmem1
  rcases trace_list_prod_fin_two_of_isIdempotentElem hp (List.ofFn w) with
    ⟨hnil, _⟩ | ⟨hl0, _⟩ | ⟨hl1, _⟩ | ⟨_, hr1, htr⟩
  · simp [hnil] at hmem0
  · rw [hl0] at h1d; simp at h1d
  · rw [hl1] at h0d; simp at h0d
  · exact ⟨hne, hle_len, hr1, by omega, htr⟩

private lemma add_pow_eq_sum_ofFn {A : Type*} [Semiring A] (M₀ M₁ : A) (N : ℕ) :
    (M₀ + M₁) ^ N =
      ∑ w : Fin N → Fin 2, (List.ofFn (fun k : Fin N ↦ if w k = 0 then M₀ else M₁)).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin 2))
      (fun x : Fin 2 × (∀ _ : Fin N, Fin 2) ↦
        (List.ofFn (fun k : Fin (N + 1) ↦
          if Fin.consEquiv (fun _ : Fin (N + 1) ↦ Fin 2) x k = 0 then M₀ else M₁)).prod)
      (fun w : Fin (N + 1) → Fin 2 ↦
        (List.ofFn (fun k : Fin (N + 1) ↦ if w k = 0 then M₀ else M₁)).prod)
      (fun _ ↦ rfl)
    rw [← hsplit, Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [List.ofFn_succ, List.prod_cons]
      simp [Fin.consEquiv_apply]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [List.ofFn_succ, List.prod_cons]
      simp [Fin.consEquiv_apply]

private lemma prod_map_X_smul_add {m : Type*} [Fintype m] [DecidableEq m]
    (p : Fin 2 → Matrix m m ℂ) (l : List (Fin 2)) :
    (l.map (fun i ↦ if i = 0 then (Polynomial.X : Polynomial ℂ) • (p 0).map Polynomial.C
      else (p 1).map Polynomial.C)).prod =
      (Polynomial.X : Polynomial ℂ) ^ (l.count 0) • ((l.map p).prod).map Polynomial.C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.count_cons]
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, beq_self_eq_true, List.map_cons, List.prod_cons,
        Matrix.map_mul, smul_mul_smul, pow_succ, mul_comm (Polynomial.X ^ (l.count 0))]
    · have ha1 : a = 1 := by fin_cases a <;> simp_all
      subst ha1
      simp only [one_ne_zero, ↓reduceIte, beq_iff_eq, List.map_cons, List.prod_cons,
        Matrix.map_mul, Matrix.mul_smul, add_zero]

private noncomputable def pencilPoly {m : Type*} (p : Fin 2 → Matrix m m ℂ) :
    Matrix m m (Polynomial ℂ) :=
  (Polynomial.X : Polynomial ℂ) • (p 0).map Polynomial.C + (p 1).map Polynomial.C

private lemma map_eval_pencilPoly {m : Type*} (p : Fin 2 → Matrix m m ℂ) (t : ℂ) :
    (pencilPoly p).map (Polynomial.evalRingHom t) = linearPencilHomog p ![t, 1] := by
  ext r c : 1
  simp [pencilPoly, linearPencilHomog_apply, Fin.sum_univ_two]
  ring

private lemma coeff_trace_pencilPoly_pow {m : Type*} [Fintype m] [DecidableEq m]
    (p : Fin 2 → Matrix m m ℂ) (N k : ℕ) :
    ((pencilPoly p ^ N).trace).coeff k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin N → Fin 2 ↦
          (Finset.univ.filter (fun j : Fin N ↦ w j = 0)).card = k),
        ((List.ofFn w).map p).prod.trace := by
  have hpow : pencilPoly p ^ N =
      ∑ w : Fin N → Fin 2,
        (Polynomial.X : Polynomial ℂ) ^ ((List.ofFn w).count 0) •
          (((List.ofFn w).map p).prod).map Polynomial.C := by
    rw [pencilPoly, add_pow_eq_sum_ofFn]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← prod_map_X_smul_add p (List.ofFn w), List.map_ofFn]
    rfl
  rw [hpow, trace_sum, Polynomial.finsetSum_coeff]
  have htrC (M : Matrix m m ℂ) : (M.map Polynomial.C).trace = Polynomial.C M.trace :=
    (AddMonoidHom.map_trace (Polynomial.C : ℂ →+* Polynomial ℂ).toAddMonoidHom M).symm
  simp_rw [trace_smul, htrC, smul_eq_mul, mul_comm (Polynomial.X ^ _),
    Polynomial.coeff_C_mul_X_pow, list_count_ofFn, eq_comm (a := k)]
  rw [← Finset.sum_filter]

/-- **Alternating power trace recovery from `jointCharpoly`**: if two pairs of complex orthogonal
projections `p, q` satisfy `jointCharpoly p = jointCharpoly q`, then `(p 0).trace = (q 0).trace`,
`(p 1).trace = (q 1).trace`, and `((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace` for every
`j ≥ 1`. -/
theorem trace_pow_mul_eq_of_jointCharpoly_eq {m : Type*} [Fintype m] [DecidableEq m]
    {p q : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hq : ∀ i, IsStarProjection (q i)) (hQ : jointCharpoly p = jointCharpoly q) :
    (p 0).trace = (q 0).trace ∧ (p 1).trace = (q 1).trace ∧
      ∀ j ≥ 1, ((p 0 * p 1) ^ j).trace = ((q 0 * q 1) ^ j).trace := by
  have htr0 : (p 0).trace = (q 0).trace := trace_eq_of_jointCharpoly_eq hQ 0
  have htr1 : (p 1).trace = (q 1).trace := trace_eq_of_jointCharpoly_eq hQ 1
  refine ⟨htr0, htr1, fun j hj ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | _ n ih =>
    have hpoly_eq : (pencilPoly p ^ (2 * n)).trace = (pencilPoly q ^ (2 * n)).trace := by
      refine Polynomial.funext fun t ↦ ?_
      have heval (f : Fin 2 → Matrix m m ℂ) :
          ((pencilPoly f ^ (2 * n)).trace).eval t =
            (linearPencilHomog f ![t, 1] ^ (2 * n)).trace := by
        rw [← Polynomial.coe_evalRingHom, ← map_eval_pencilPoly f t, ← Matrix.map_pow]
        simp only [trace, diag_apply, map_sum, map_apply]
      rw [heval p, heval q]
      have hcp := charpoly_linearPencilHomog_eq_of_jointCharpoly_eq hQ ![t, 1]
      have hrev := (charpolyRev_eq_charpolyRev_iff (rfl : Fintype.card m = Fintype.card m)).mpr hcp
      exact trace_pow_eq_of_charpolyRev_eq hrev (by omega)
    have hcoeff := congrArg (fun f : Polynomial ℂ ↦ f.coeff n) hpoly_eq
    rw [coeff_trace_pencilPoly_pow, coeff_trace_pencilPoly_pow] at hcoeff
    let w₀ : Fin (2 * n) → Fin 2 := fun k ↦ if Even (k : ℕ) then 0 else 1
    let w₁ : Fin (2 * n) → Fin 2 := fun k ↦ if Even (k : ℕ) then 1 else 0
    let S : Finset (Fin (2 * n) → Fin 2) := Finset.univ.filter
      (fun w : Fin (2 * n) → Fin 2 ↦ (Finset.univ.filter (fun j : Fin (2 * n) ↦ w j = 0)).card = n)
    have hw0_mem : w₀ ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfil : Finset.univ.filter (fun j : Fin (2 * n) ↦ w₀ j = 0) =
          Finset.univ.filter (fun j : Fin (2 * n) ↦ Even (j : ℕ)) := by
        ext j; simp [w₀]
      rw [hfil, card_filter_even_fin_two_mul]
    have hw1_mem : w₁ ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfil : Finset.univ.filter (fun j : Fin (2 * n) ↦ w₁ j = 0) =
          Finset.univ.filter (fun j : Fin (2 * n) ↦ ¬ Even (j : ℕ)) := by
        ext j; simp [w₁]
      rw [hfil, card_filter_odd_fin_two_mul]
    have hw0_ne_w1 : w₀ ≠ w₁ := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩
      simp [w₀, w₁] at h0
    let S' := (S.erase w₁).erase w₀
    have hsplit (f : Fin 2 → Matrix m m ℂ) :
        ∑ w ∈ S, ((List.ofFn w).map f).prod.trace =
          2 * ((f 0 * f 1) ^ n).trace + ∑ w ∈ S', ((List.ofFn w).map f).prod.trace := by
      rw [← Finset.add_sum_erase S _ hw0_mem,
        ← Finset.add_sum_erase (S.erase w₀) _ (Finset.mem_erase.mpr ⟨hw0_ne_w1.symm, hw1_mem⟩),
        Finset.erase_right_comm]
      have htr_w0 : ((List.ofFn w₀).map f).prod.trace = ((f 0 * f 1) ^ n).trace :=
        trace_list_prod_ofFn_alternating_zero f n
      have htr_w1 : ((List.ofFn w₁).map f).prod.trace = ((f 0 * f 1) ^ n).trace :=
        trace_list_prod_ofFn_alternating_one f n
      rw [htr_w0, htr_w1]
      ring
    have hS'_eq :
        ∑ w ∈ S', ((List.ofFn w).map p).prod.trace =
          ∑ w ∈ S', ((List.ofFn w).map q).prod.trace := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
      have hne0 : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hne1 : w ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have hw_card : (Finset.univ.filter (fun k : Fin (2 * n) ↦ w k = 0)).card = n :=
        (Finset.mem_filter.mp hwS).2
      obtain ⟨_, _, hr1_p, hrn_p, htr_p⟩ :=
        trace_list_prod_ofFn_non_alternating_le (fun i ↦ (hp i).isIdempotentElem) hj hw_card
          hne0 hne1
      obtain ⟨_, _, _, _, htr_q⟩ :=
        trace_list_prod_ofFn_non_alternating_le (fun i ↦ (hq i).isIdempotentElem) hj hw_card
          hne0 hne1
      rw [htr_p, htr_q]
      exact ih _ (by omega) hr1_p
    change ∑ w ∈ S, ((List.ofFn w).map p).prod.trace =
        ∑ w ∈ S, ((List.ofFn w).map q).prod.trace at hcoeff
    rw [hsplit p, hsplit q, hS'_eq] at hcoeff
    have hmul2 : (2 : ℂ) * ((p 0 * p 1) ^ n).trace = (2 : ℂ) * ((q 0 * q 1) ^ n).trace :=
      add_right_cancel hcoeff
    exact mul_left_cancel₀ (by norm_num) hmul2

/-- **Multivariable characteristic polynomial completeness for two projections**: two pairs
`p, q : Fin 2 → Matrix m m ℂ` of complex orthogonal projection matrices are simultaneously unitarily
similar if and only if they have the same multivariable characteristic polynomial
`jointCharpoly p = jointCharpoly q`. -/
theorem areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq {m : Type*} [Fintype m]
    [DecidableEq m] {p q : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hq : ∀ i, IsStarProjection (q i)) :
    AreUnitarilySimilarFamily p q ↔ jointCharpoly p = jointCharpoly q :=
  ⟨jointCharpoly_eq_of_areUnitarilySimilarFamily, fun hQ ↦
    (areUnitarilySimilarFamily_fin_two_iff_trace_pow_mul hp hq).mpr
      (trace_pow_mul_eq_of_jointCharpoly_eq hp hq hQ)⟩

/-- **Multivariable characteristic polynomial completeness (explicit pair form)**: two pairs
`(p₁, p₂)` and `(q₁, q₂)` of complex orthogonal projection matrices are simultaneously unitarily
similar if and only if `jointCharpoly ![p₁, p₂] = jointCharpoly ![q₁, q₂]`. -/
theorem areUnitarilySimilarFamily_pair_iff_jointCharpoly_eq {m : Type*} [Fintype m]
    [DecidableEq m] {p₁ p₂ q₁ q₂ : Matrix m m ℂ} (hp₁ : IsStarProjection p₁)
    (hp₂ : IsStarProjection p₂) (hq₁ : IsStarProjection q₁) (hq₂ : IsStarProjection q₂) :
    AreUnitarilySimilarFamily ![p₁, p₂] ![q₁, q₂] ↔
      jointCharpoly ![p₁, p₂] = jointCharpoly ![q₁, q₂] :=
  areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)

end MainTheorem

/-! ### 4. Corollary 3.5: Symmetric characteristic polynomials -/

section SymmetricRank

/-- **Symmetric characteristic polynomial rank equality**: if `p : Fin 2 → Matrix m m ℂ` is a pair
of orthogonal projection matrices whose multivariable characteristic polynomial `jointCharpoly p` is
symmetric with respect to swapping the two projection variables, then `p 0` and `p 1` have the
same rank. -/
theorem rank_eq_of_rename_swap_jointCharpoly_eq {m : Type*} [Fintype m] [DecidableEq m]
    {p : Fin 2 → Matrix m m ℂ} (hp : ∀ i, IsStarProjection (p i))
    (hQ : MvPolynomial.rename (Option.map (Equiv.swap (0 : Fin 2) 1)) (jointCharpoly p) =
      jointCharpoly p) :
    (p 0).rank = (p 1).rank := by
  let q : Fin 2 → Matrix m m ℂ := p ∘ (Equiv.swap (0 : Fin 2) 1)
  have hq : ∀ i, IsStarProjection (q i) := fun i ↦ hp (Equiv.swap 0 1 i)
  have hQq : jointCharpoly q = jointCharpoly p := by
    change jointCharpoly (p ∘ (Equiv.swap (0 : Fin 2) 1).symm) = jointCharpoly p
    rw [← rename_option_map_jointCharpoly]
    exact hQ
  have hsim : AreUnitarilySimilarFamily q p :=
    (areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq hq hp).mpr hQq
  obtain ⟨U, hU, hU_eq⟩ := (areUnitarilySimilarFamily_def q p).mp hsim
  have hU0 := hU_eq 0
  change U * p 1 * Uᴴ = p 0 at hU0
  have hu : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨_, (det_of_mem_unitary hU).2⟩
  have hu' : IsUnit Uᴴ.det :=
    isUnit_iff_exists_inv.mpr ⟨_, (det_of_mem_unitary (Unitary.star_mem hU)).2⟩
  rw [← hU0, rank_mul_eq_left_of_isUnit_det Uᴴ (U * p 1) hu',
    rank_mul_eq_right_of_isUnit_det U (p 1) hu]

/-- **Symmetric characteristic polynomial rank equality (explicit pair form)**: if
`p₁, p₂ : Matrix m m ℂ` are orthogonal projections and `jointCharpoly ![p₁, p₂]` is invariant under
swapping the two projection variables, then `p₁.rank = p₂.rank`. -/
theorem rank_eq_of_rename_swap_jointCharpoly_pair_eq {m : Type*} [Fintype m] [DecidableEq m]
    {p₁ p₂ : Matrix m m ℂ} (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (hQ : MvPolynomial.rename (Option.map (Equiv.swap (0 : Fin 2) 1)) (jointCharpoly ![p₁, p₂]) =
      jointCharpoly ![p₁, p₂]) :
    p₁.rank = p₂.rank := by
  simpa using rank_eq_of_rename_swap_jointCharpoly_eq (fun i ↦ by fin_cases i <;> assumption) hQ

end SymmetricRank

/-! ### 5. Corollary 3.6: Projection–involution bijection, counterexample, and repaired theorem -/

section Involutions

/-- If `p` is an orthogonal projection (`IsStarProjection p`), then `(2 : R) • p - 1` is an
involution: `((2 : R) • p - 1) ^ 2 = 1`. -/
theorem two_smul_sub_one_sq_eq_one {m R : Type*} [Fintype m] [DecidableEq m] [Ring R] [Star R]
    {p : Matrix m m R} (hp : IsStarProjection p) : ((2 : R) • p - 1) ^ 2 = 1 := by
  have hp2 : p * p = p := hp.isIdempotentElem.eq
  have h2p : (2 : R) • p = p + p := two_smul R p
  rw [sq, h2p]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hp2]
  abel

/-- If `p` is an orthogonal projection, then `(2 : R) • p - 1` is self-adjoint. -/
theorem isSelfAdjoint_two_smul_sub_one {m R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    [StarRing R] {p : Matrix m m R} (hp : IsStarProjection p) :
    IsSelfAdjoint ((2 : R) • p - 1) := by
  rw [two_smul, IsSelfAdjoint, star_sub, star_add, hp.isSelfAdjoint.star_eq, star_one]

/-- If `p` is an orthogonal projection, then `(2 : R) • p - 1` lies in `unitaryGroup m R`. -/
theorem two_smul_sub_one_mem_unitaryGroup {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    [StarRing R] {p : Matrix m m R} (hp : IsStarProjection p) :
    (2 : R) • p - 1 ∈ unitaryGroup m R := by
  have heq : (2 : R) • p - 1 = 2 * p - 1 := by rw [two_smul, two_mul]
  rw [heq]
  exact hp.two_mul_sub_one_mem_unitary

/-- Conversely, if `r` is a self-adjoint involution (`r ^ 2 = 1` and `IsSelfAdjoint r`) over `ℂ`,
then `(2 : ℂ)⁻¹ • (r + 1)` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_inv_two_smul_add_one {m : Type*} [Fintype m] [DecidableEq m]
    {r : Matrix m m ℂ} (hsq : r ^ 2 = 1) (hsa : IsSelfAdjoint r) :
    IsStarProjection ((2 : ℂ)⁻¹ • (r + 1)) := by
  rw [isStarProjection_iff']
  refine ⟨?_, ?_⟩
  · have hrr : r * r = 1 := by simpa [sq] using hsq
    rw [smul_mul_smul, mul_add, add_mul, add_mul, hrr]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [show (1 : Matrix m m ℂ) + r + (r + 1) = (2 : ℂ) • (r + 1) by rw [two_smul]; abel,
      smul_smul]
    norm_num
  · have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    rw [star_smul, h2, star_add, hsa.star_eq, star_one]

/-- An involution (`r ^ 2 = 1`) over a commutative star-ring is self-adjoint if and only if it is
unitary (`r ∈ unitaryGroup m R`). -/
theorem isSelfAdjoint_iff_mem_unitaryGroup_of_sq_eq_one {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [StarRing R] {r : Matrix m m R} (hsq : r ^ 2 = 1) :
    IsSelfAdjoint r ↔ r ∈ unitaryGroup m R := by
  have hrr : r * r = 1 := by simpa [sq] using hsq
  refine ⟨fun hsa ↦ ?_, fun hu ↦ ?_⟩
  · rw [mem_unitaryGroup_iff, hsa.star_eq, hrr]
  · have hmul : star r * r = 1 := Unitary.star_mul_self_of_mem hu
    rw [IsSelfAdjoint]
    calc
      star r = star r * (r * r) := by rw [hrr, Matrix.mul_one]
      _ = (star r * r) * r := by rw [Matrix.mul_assoc]
      _ = r := by rw [hmul, Matrix.one_mul]

/-- **Non-self-adjoint involution counterexample**: without assuming self-adjointness (or
unitarity) of the involutions, two pairs of complex $2 \times 2$ involutions can have identical
multivariable characteristic polynomials without being simultaneously unitarily similar.
Specifically, `r i = diag(1, -1)` and `s i = [[1, 1], [0, -1]]` satisfy `r i ^ 2 = 1`,
`s i ^ 2 = 1`, and `jointCharpoly r = jointCharpoly s`, yet `¬ AreUnitarilySimilarFamily r s`. -/
theorem exists_involutions_jointCharpoly_eq_not_areUnitarilySimilarFamily :
    ∃ r s : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, r i ^ 2 = 1) ∧ (∀ i, s i ^ 2 = 1) ∧
        jointCharpoly r = jointCharpoly s ∧ ¬ AreUnitarilySimilarFamily r s := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]
  let S₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, -1]]
  let r : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ R₀
  let s : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ S₀
  refine ⟨r, s, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [sq]
    ext a b : 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [r, R₀]
  · intro _
    rw [sq]
    ext a b : 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [s, S₀]
  · rw [jointCharpoly_eq_iff_forall_eval]
    intro z₀ z'
    have hr_det : (z₀ • 1 + linearPencilHomog r z').det =
        (z₀ + (z' 0 + z' 1)) * (z₀ - (z' 0 + z' 1)) := by
      rw [det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        linearPencilHomog_apply, Fin.sum_univ_two, r, R₀, smul_eq_mul,
        of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    have hs_det : (z₀ • 1 + linearPencilHomog s z').det =
        (z₀ + (z' 0 + z' 1)) * (z₀ - (z' 0 + z' 1)) := by
      rw [det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        linearPencilHomog_apply, Fin.sum_univ_two, s, S₀, smul_eq_mul,
        of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    rw [hr_det, hs_det]
  · intro hsim
    obtain ⟨U, _, hU⟩ := (areUnitarilySimilarFamily_def r s).mp hsim
    have h0 := hU 0
    have hR0 : R₀ᴴ = R₀ := by
      ext a b : 1
      fin_cases a <;> fin_cases b <;> simp [R₀]
    have hS0 : S₀ᴴ = S₀ := by
      have hconj := congrArg Matrix.conjTranspose h0
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hR0,
        ← Matrix.mul_assoc] at hconj
      exact hconj.symm.trans h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hS0
    norm_num [S₀] at h01

/-- **Self-adjoint involution completeness**: two pairs `r, s : Fin 2 → Matrix m m ℂ` of
self-adjoint involutions (`r i ^ 2 = 1` and `IsSelfAdjoint (r i)`) are simultaneously unitarily
similar if and only if `jointCharpoly r = jointCharpoly s`. -/
theorem areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one
    {m : Type*} [Fintype m] [DecidableEq m] {r s : Fin 2 → Matrix m m ℂ}
    (hr_sq : ∀ i, r i ^ 2 = 1) (hr_sa : ∀ i, IsSelfAdjoint (r i))
    (hs_sq : ∀ i, s i ^ 2 = 1) (hs_sa : ∀ i, IsSelfAdjoint (s i)) :
    AreUnitarilySimilarFamily r s ↔ jointCharpoly r = jointCharpoly s := by
  let p : Fin 2 → Matrix m m ℂ := fun i ↦ (2 : ℂ)⁻¹ • (r i + 1)
  let q : Fin 2 → Matrix m m ℂ := fun i ↦ (2 : ℂ)⁻¹ • (s i + 1)
  have hp : ∀ i, IsStarProjection (p i) := fun i ↦
    isStarProjection_inv_two_smul_add_one (hr_sq i) (hr_sa i)
  have hq : ∀ i, IsStarProjection (q i) := fun i ↦
    isStarProjection_inv_two_smul_add_one (hs_sq i) (hs_sa i)
  have h2_unit : IsUnit (2 : ℂ) := by norm_num
  have hr_eq : r = fun i ↦ (2 : ℂ) • p i - 1 := by
    funext i
    dsimp [p]
    rw [smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul, add_sub_cancel_right]
  have hs_eq : s = fun i ↦ (2 : ℂ) • q i - 1 := by
    funext i
    dsimp [q]
    rw [smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul, add_sub_cancel_right]
  have hsim_iff : AreUnitarilySimilarFamily r s ↔ AreUnitarilySimilarFamily p q := by
    rw [areUnitarilySimilarFamily_def, areUnitarilySimilarFamily_def]
    refine ⟨fun ⟨U, hU, hUr⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩, fun ⟨U, hU, hUp⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩⟩
    · have hUU : U * (1 : Matrix m m ℂ) * Uᴴ = 1 := by
        rw [Matrix.mul_one]
        simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
      dsimp [p, q]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hUr i, hUU]
    · have hUU : U * (1 : Matrix m m ℂ) * Uᴴ = 1 := by
        rw [Matrix.mul_one]
        simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
      rw [hr_eq, hs_eq]
      dsimp only
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUp i, hUU]
  have hQ_iff : jointCharpoly r = jointCharpoly s ↔ jointCharpoly p = jointCharpoly q := by
    rw [hr_eq, hs_eq]
    exact jointCharpoly_two_smul_sub_one_eq_iff h2_unit
  rw [hsim_iff, hQ_iff]
  exact areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq hp hq

/-- **Unitary involution completeness**: two pairs `r, s : Fin 2 → Matrix m m ℂ` of unitary
involutions (`r i ^ 2 = 1` and `r i ∈ unitaryGroup m ℂ`) are simultaneously unitarily similar if
and only if `jointCharpoly r = jointCharpoly s`. -/
theorem areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_unitary_sq_eq_one
    {m : Type*} [Fintype m] [DecidableEq m] {r s : Fin 2 → Matrix m m ℂ}
    (hr_sq : ∀ i, r i ^ 2 = 1) (hr_u : ∀ i, r i ∈ unitaryGroup m ℂ)
    (hs_sq : ∀ i, s i ^ 2 = 1) (hs_u : ∀ i, s i ∈ unitaryGroup m ℂ) :
    AreUnitarilySimilarFamily r s ↔ jointCharpoly r = jointCharpoly s :=
  areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one
    hr_sq (fun i ↦ (isSelfAdjoint_iff_mem_unitaryGroup_of_sq_eq_one (hr_sq i)).mpr (hr_u i))
    hs_sq (fun i ↦ (isSelfAdjoint_iff_mem_unitaryGroup_of_sq_eq_one (hs_sq i)).mpr (hs_u i))

end Involutions

/-! ### 6. Intended-domain joint non-vacuity witness on `Fin 3` -/

section Witness

/-- Concrete pair of non-commuting rank-$2$ orthogonal projection matrices on `Fin 3`:
$p_0 = \mathrm{diag}(1, 1, 0)$ and
$p_1 = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 9/25 & 12/25 \\ 0 & 12/25 & 16/25 \end{pmatrix}$. -/
noncomputable def noncommutingRankTwoProjP : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![1, 0, 0], ![0, (9 / 25 : ℂ), (12 / 25 : ℂ)],
      ![0, (12 / 25 : ℂ), (16 / 25 : ℂ)]]

/-- Definitional expansion of `noncommutingRankTwoProjP`. -/
theorem noncommutingRankTwoProjP_def (i : Fin 2) :
    noncommutingRankTwoProjP i = match i with
      | 0 => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
      | 1 => Matrix.of ![![1, 0, 0], ![0, (9 / 25 : ℂ), (12 / 25 : ℂ)],
          ![0, (12 / 25 : ℂ), (16 / 25 : ℂ)]] := by
  fin_cases i <;> rfl

/-- Nontrivial unitary matrix $U \in U(3) \setminus \{I, -I\}$ acting by cyclic coordinate shift
with a phase $i$. -/
noncomputable def noncommutingRankTwoProjU : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, Complex.I, 0]]

/-- Definitional expansion of `noncommutingRankTwoProjU`. -/
theorem noncommutingRankTwoProjU_def :
    noncommutingRankTwoProjU = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, Complex.I, 0]] := rfl

/-- The conjugate pair $q_i = U p_i U^*$ obtained by rotating `noncommutingRankTwoProjP` by
`noncommutingRankTwoProjU`. -/
noncomputable def noncommutingRankTwoProjQ : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun i ↦ noncommutingRankTwoProjU * noncommutingRankTwoProjP i * noncommutingRankTwoProjUᴴ

/-- Definitional expansion of `noncommutingRankTwoProjQ`. -/
theorem noncommutingRankTwoProjQ_def (i : Fin 2) :
    noncommutingRankTwoProjQ i =
      noncommutingRankTwoProjU * noncommutingRankTwoProjP i * noncommutingRankTwoProjUᴴ := rfl

/-- **Intended-domain joint non-vacuity witness** on `Fin 3`: `noncommutingRankTwoProjP` and
`noncommutingRankTwoProjQ` are genuine non-commuting pairs of rank-$2$ orthogonal projections
(`p 0 * p 1 ≠ p 1 * p 0`), distinct (`p ≠ q`), simultaneously unitarily similar via
`U ∉ {1, -1}`, with equal `jointCharpoly`, swap-symmetric `jointCharpoly p` forcing
`(p 0).rank = (p 1).rank = 2`, and simultaneously unitarily similar associated self-adjoint unitary
involutions `r i = 2 • p i - 1` and `s i = 2 • q i - 1` with `jointCharpoly r = jointCharpoly s`. -/
theorem noncommutingRankTwoProj_witness :
    let p := noncommutingRankTwoProjP
    let q := noncommutingRankTwoProjQ
    let U := noncommutingRankTwoProjU
    let r : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ (2 : ℂ) • p i - 1
    let s : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun i ↦ (2 : ℂ) • q i - 1
    (∀ i, IsStarProjection (p i)) ∧
      (∀ i, IsStarProjection (q i)) ∧
      p 0 * p 1 ≠ p 1 * p 0 ∧
      p ≠ q ∧
      U ∈ unitaryGroup (Fin 3) ℂ ∧
      U ≠ 1 ∧
      U ≠ -1 ∧
      AreUnitarilySimilarFamily p q ∧
      jointCharpoly p = jointCharpoly q ∧
      MvPolynomial.rename (Option.map (Equiv.swap (0 : Fin 2) 1)) (jointCharpoly p) =
        jointCharpoly p ∧
      (p 0).rank = 2 ∧
      (p 0).rank = (p 1).rank ∧
      (∀ i, r i ^ 2 = 1 ∧ IsSelfAdjoint (r i) ∧ r i ∈ unitaryGroup (Fin 3) ℂ) ∧
      (∀ i, s i ^ 2 = 1 ∧ IsSelfAdjoint (s i) ∧ s i ∈ unitaryGroup (Fin 3) ℂ) ∧
      AreUnitarilySimilarFamily r s ∧
      jointCharpoly r = jointCharpoly s := by
  intro p q U r s
  have hp : ∀ i, IsStarProjection (p i) := by
    intro i
    rw [isStarProjection_iff']
    fin_cases i
    · refine ⟨?_, ?_⟩
      · ext a b : 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> norm_num [p, noncommutingRankTwoProjP_def]
      · ext a b : 1
        fin_cases a <;> fin_cases b <;> simp [p, noncommutingRankTwoProjP_def]
    · refine ⟨?_, ?_⟩
      · ext a b : 1
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> norm_num [p, noncommutingRankTwoProjP_def]
      · ext a b : 1
        fin_cases a <;> fin_cases b <;>
          simp [p, noncommutingRankTwoProjP_def, Matrix.star_apply]
  have hU_mem : U ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b : 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [U, noncommutingRankTwoProjU_def, Matrix.star_apply]
  have hq : ∀ i, IsStarProjection (q i) := fun i ↦ isStarProjection_conj_unitary hU_mem (hp i)
  have hnc : p 0 * p 1 ≠ p 1 * p 0 := by
    intro h
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 2) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h12
    norm_num [p, noncommutingRankTwoProjP_def] at h12
  have hpq_ne : p ≠ q := by
    intro h
    have h00 := congrArg (fun f : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ ↦ f 0 0 0) h
    simp only [q, noncommutingRankTwoProjQ_def, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply] at h00
    norm_num [p, U, noncommutingRankTwoProjP_def, noncommutingRankTwoProjU_def] at h00
  have hU_ne1 : U ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    norm_num [U, noncommutingRankTwoProjU_def] at h00
  have hU_neg1 : U ≠ -1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
    norm_num [U, noncommutingRankTwoProjU_def] at h00
  have hsim : AreUnitarilySimilarFamily p q :=
    (areUnitarilySimilarFamily_def p q).mpr ⟨U, hU_mem, fun _ ↦ rfl⟩
  have hQ : jointCharpoly p = jointCharpoly q :=
    (areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq hp hq).mp hsim
  let S : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, (3 / 5 : ℂ), (4 / 5 : ℂ)], ![0, (4 / 5 : ℂ), (-3 / 5 : ℂ)]]
  have hS_mem : S ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b : 1
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.star_apply] <;> norm_num
  have hS_swap : AreUnitarilySimilarFamily (p ∘ Equiv.swap (0 : Fin 2) 1) p := by
    rw [areUnitarilySimilarFamily_def]
    refine ⟨S, hS_mem, fun i ↦ ?_⟩
    fin_cases i <;> ext a b : 1 <;>
      rw [Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
        Function.comp_apply] <;>
      fin_cases a <;> fin_cases b <;>
      norm_num [S, p, noncommutingRankTwoProjP_def]
  have hQ_symm : MvPolynomial.rename (Option.map (Equiv.swap (0 : Fin 2) 1)) (jointCharpoly p) =
      jointCharpoly p := by
    rw [rename_option_map_jointCharpoly]
    exact jointCharpoly_eq_of_areUnitarilySimilarFamily hS_swap
  have hrk_eq : (p 0).rank = (p 1).rank :=
    rank_eq_of_rename_swap_jointCharpoly_eq hp hQ_symm
  have hrk0 : (p 0).rank = 2 := by
    have htr : (p 0).trace = (2 : ℂ) := by
      rw [trace, Fin.sum_univ_three]
      norm_num [p, noncommutingRankTwoProjP_def]
    have hrt : ((p 0).rank : ℂ) = 2 :=
      (isIdempotentElem_trace_eq_rank (hp 0).isIdempotentElem).symm.trans htr
    exact Nat.cast_injective hrt
  have hr_props : ∀ i, r i ^ 2 = 1 ∧ IsSelfAdjoint (r i) ∧ r i ∈ unitaryGroup (Fin 3) ℂ :=
    fun i ↦ ⟨two_smul_sub_one_sq_eq_one (hp i), isSelfAdjoint_two_smul_sub_one (hp i),
      two_smul_sub_one_mem_unitaryGroup (hp i)⟩
  have hs_props : ∀ i, s i ^ 2 = 1 ∧ IsSelfAdjoint (s i) ∧ s i ∈ unitaryGroup (Fin 3) ℂ :=
    fun i ↦ ⟨two_smul_sub_one_sq_eq_one (hq i), isSelfAdjoint_two_smul_sub_one (hq i),
      two_smul_sub_one_mem_unitaryGroup (hq i)⟩
  have hsim_rs : AreUnitarilySimilarFamily r s := by
    rw [areUnitarilySimilarFamily_def]
    refine ⟨U, hU_mem, fun i ↦ ?_⟩
    have hUU : U * (1 : Matrix (Fin 3) (Fin 3) ℂ) * Uᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
    dsimp [r, s]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUU]
    rfl
  have hQ_rs : jointCharpoly r = jointCharpoly s :=
    (areUnitarilySimilarFamily_fin_two_iff_jointCharpoly_eq_of_isSelfAdjoint_sq_eq_one
      (fun i ↦ (hr_props i).1) (fun i ↦ (hr_props i).2.1)
      (fun i ↦ (hs_props i).1) (fun i ↦ (hs_props i).2.1)).mp hsim_rs
  exact ⟨hp, hq, hnc, hpq_ne, hU_mem, hU_ne1, hU_neg1, hsim, hQ, hQ_symm, hrk0, hrk_eq,
    hr_props, hs_props, hsim_rs, hQ_rs⟩

end Witness

end Papers.arxiv_2306_12613
