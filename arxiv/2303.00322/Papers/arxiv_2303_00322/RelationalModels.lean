module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Kleene Algebra With Tests for
   Weighted Programs", arXiv:2303.00322, https://arxiv.org/abs/2303.00322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2303_00322.PartialSemigroup

/-!
# Relational Semantics and Matrix/Relational Lifting Lemmas

This module formalizes Definitions 3–4, Lemmas 1–2 (`lem:lifting`, `lem:constant`), and the remark
at `main.tex:353` of *Kleene Algebra With Tests for Weighted Programs* (`arXiv:2303.00322` by
Igor Sedlár, `main.tex:229-267, 343-358`).

## Main definitions

- `Papers.arxiv_2303_00322.RelWeightedKA`: the lifted relational algebra `S(X)`
  (`PartialSemigroupFun (cartPartialSemigroup X) S`) for complete idempotent semirings
  (Definition 4 & Lemma 1, `main.tex:248-267, 343-351`).
- `Papers.arxiv_2303_00322.CompleteMatrix`: arbitrary-index matrices over any
  `CompleteSemiring S` (Lemma 1(1)–(2) without idempotency).
- `Papers.arxiv_2303_00322.TransitionSystem`: `S^Σ`-transition systems `(X, L)`
  (Definition 3, `main.tex:229-236`) and their lifted relational semantics into `S(X)`.
- `Papers.arxiv_2303_00322.diagConstantSubsemiring`: diagonal-constant (scalar) matrices in
  `Matrix X X S`.

## Main results

- `lemma_lifting_matrix_semiring`, `lemma_lifting_matrix_idemSemiring`,
  `CompleteMatrix.instCompleteSemiring`, `RelWeightedKA.mul_apply_eq`:
  Lemma 1 (`lem:lifting`, `main.tex:343-351`) for both finite-state arbitrary semirings and
  arbitrary-state complete (idempotent) semirings.
- `tests_strict_subset_le_one`: witnesses the remark at `main.tex:353` that the test subalgebra
  of `S*_2(X)` is strictly smaller than `{λ | λ ≤ 1}` in general.
- `lemma_constant_literal_counterexample`, `lemma_constant_diag_matrix_equiv`,
  `lemma_constant_diag_complete_equiv`: disproof of the literal "all constant functions" wording
  of Lemma 2 (`lem:constant`, `main.tex:355-357`) together with the repaired isomorphism for
  diagonal-constant (scalar) functions.
-/

public section

namespace Papers.arxiv_2303_00322

universe u v

/-! ### Relational lifting `S(X)` and Lemma 1 (`lem:lifting`, `main.tex:248-267, 343-351`) -/

/-- The lifted relational algebra `S(X)` of functions `X × X → S` for a nonempty state space `X`
and complete idempotent semiring `S`, instantiated as `S^{Cart_X}`
(Definition 4 & Lemma 1(2)–(4), `main.tex:248-267, 343-351`). -/
abbrev RelWeightedKA (X : Type u) [Nonempty X] (S : Type v) : Type (max u v) :=
  PartialSemigroupFun (cartPartialSemigroup X) S

namespace RelWeightedKA

variable {X : Type u} [Nonempty X] {S : Type v} [CompleteIdemSemiring S]

/-- Multiplication in `S(X)` agrees with the relational composition formula
`(λ · λ')(s, t) = ∑_{u ∈ X} λ(s, u) · λ'(u, t)` of Definition 4 (`main.tex:254`). -/
theorem mul_apply_eq (f g : RelWeightedKA X S) (s t : X) :
    (f * g) (s, t) = ⨆ u : X, f (s, u) * g (u, t) := by
  have hm := PartialSemigroupFun.mul_apply (P := cartPartialSemigroup X) f g (s, t)
  rw [hm]
  apply le_antisymm
  · refine iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun ⟨hyz, hmul⟩ ↦ ?_
    rcases y with ⟨y₁, y₂⟩
    rcases z with ⟨z₁, z₂⟩
    change y₂ = z₁ at hyz
    change (y₁, z₂) = (s, t) at hmul
    have h1 : y₁ = s := congrArg Prod.fst hmul
    have h2 : z₂ = t := congrArg Prod.snd hmul
    subst hyz h1 h2
    exact le_iSup (fun u : X ↦ f (y₁, u) * g (u, z₂)) y₂
  · refine iSup_le fun u ↦ ?_
    exact le_iSup_of_le (s, u) (le_iSup_of_le (u, t) (le_iSup_of_le ⟨rfl, rfl⟩ le_rfl))

/-- Pointwise addition in `S(X)`. -/
theorem add_apply_eq (f g : RelWeightedKA X S) (s t : X) :
    (f + g) (s, t) = f (s, t) + g (s, t) := by rfl

/-- Unit `1 = id_X` in `S(X)` (Definition 4, `main.tex:251`). -/
theorem one_apply_eq (s t : X) :
    (1 : RelWeightedKA X S) (s, t) =
      @ite _ (s = t) (Classical.propDecidable _) 1 0 := by
  exact PartialSemigroupFun.one_apply (P := cartPartialSemigroup X) (s, t)

/-- Complementation on tests in `S(X)` (Definition 4, `main.tex:255-260`). -/
theorem compl_apply_eq (θ : KleeneAlgebraWithTests.tests (K := RelWeightedKA X S)) (s t : X) :
    (KleeneAlgebraWithTests.tests.compl θ : RelWeightedKA X S) (s, t) =
      @ite _ (s = t ∧ θ.1 (s, t) ≠ 1) (Classical.propDecidable _) 1 0 := by
  exact PartialSemigroupFun.compl_apply (P := cartPartialSemigroup X) θ (s, t)

end RelWeightedKA

/-- **Lemma 1(1)** (`lem:lifting`, `main.tex:346`) for finite `X` and an arbitrary semiring `S`:
`Matrix X X S` is a semiring (reusing Mathlib's `Matrix.instSemiring`). -/
@[expose, instance_reducible]
noncomputable def lemma_lifting_matrix_semiring (X : Type u) [Fintype X] [DecidableEq X]
    (S : Type v) [Semiring S] : Semiring (Matrix X X S) :=
  inferInstance

/-- **Lemma 1(2)** (`lem:lifting`, `main.tex:347`) for finite `X` and an arbitrary idempotent
semiring `S`: `Matrix X X S` is an idempotent semiring. -/
@[expose, instance_reducible]
noncomputable def lemma_lifting_matrix_idemSemiring (X : Type u) [Fintype X] [DecidableEq X]
    (S : Type v) [IdemSemiring S] : IdemSemiring (Matrix X X S) :=
  IdemSemiring.ofSemiring fun A ↦ by
    ext s t
    exact add_idem (A s t)

/-- Arbitrary-index matrices `X → X → S` over a general (not necessarily idempotent)
`CompleteSemiring S` (Definition 4 & Lemma 1(1)–(2), `main.tex:254, 346-347`). -/
@[ext]
structure CompleteMatrix (X : Type u) (S : Type u) : Type u where
  /-- Matrix entry function `X → X → S`. -/
  entry : X → X → S

namespace CompleteMatrix

variable {X : Type u} {S : Type u} [CompleteSemiring S]

instance : Zero (CompleteMatrix X S) := ⟨⟨fun _ _ ↦ 0⟩⟩

noncomputable instance : One (CompleteMatrix X S) :=
  ⟨⟨fun s t ↦ @ite _ (s = t) (Classical.propDecidable _) 1 0⟩⟩

instance : Add (CompleteMatrix X S) := ⟨fun A B ↦ ⟨fun s t ↦ A.entry s t + B.entry s t⟩⟩

noncomputable instance : Mul (CompleteMatrix X S) :=
  ⟨fun A B ↦ ⟨fun s t ↦ CompleteSemiring.csum (fun u : X ↦ A.entry s u * B.entry u t)⟩⟩

/-- **Lemma 1(1)–(2)** (`lem:lifting`, `main.tex:346-347`) for arbitrary (possibly infinite) `X`
and any `CompleteSemiring S`: `CompleteMatrix X S` is a `CompleteSemiring`. -/
noncomputable instance instCompleteSemiring : CompleteSemiring (CompleteMatrix X S) where
  add_assoc A B C := by ext s t; exact add_assoc _ _ _
  zero_add A := by ext s t; exact zero_add _
  add_zero A := by ext s t; exact add_zero _
  add_comm A B := by ext s t; exact add_comm _ _
  nsmul := nsmulRec
  mul_assoc A B C := by
    ext s t
    change CompleteSemiring.csum
        (fun u : X ↦ CompleteSemiring.csum (fun v : X ↦ A.entry s v * B.entry v u) * C.entry u t) =
      CompleteSemiring.csum
        (fun v : X ↦ A.entry s v * CompleteSemiring.csum (fun u : X ↦ B.entry v u * C.entry u t))
    simp_rw [CompleteSemiring.csum_mul, CompleteSemiring.mul_csum]
    rw [← CompleteSemiring.csum_sigma, ← CompleteSemiring.csum_sigma]
    let e : (Σ _u : X, X) ≃ (Σ _v : X, X) :=
      { toFun := fun p ↦ ⟨p.2, p.1⟩
        invFun := fun p ↦ ⟨p.2, p.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← CompleteSemiring.csum_equiv e]
    congr 1
    funext p
    exact mul_assoc _ _ _
  one_mul A := by
    classical
    ext s t
    change CompleteSemiring.csum
      (fun u : X ↦ (if s = u then (1 : S) else 0) * A.entry u t) = A.entry s t
    rw [CompleteSemiring.csum_eq_single _ s (fun u hu ↦ by simp [Ne.symm hu])]
    simp
  mul_one A := by
    classical
    ext s t
    change CompleteSemiring.csum
      (fun u : X ↦ A.entry s u * (if u = t then (1 : S) else 0)) = A.entry s t
    rw [CompleteSemiring.csum_eq_single _ t (fun u hu ↦ by simp [hu])]
    simp
  left_distrib A B C := by
    ext s t
    change CompleteSemiring.csum (fun u : X ↦ A.entry s u * (B.entry u t + C.entry u t)) =
      CompleteSemiring.csum (fun u : X ↦ A.entry s u * B.entry u t) +
        CompleteSemiring.csum (fun u : X ↦ A.entry s u * C.entry u t)
    simp_rw [left_distrib]
    exact CompleteSemiring.csum_add _ _
  right_distrib A B C := by
    ext s t
    change CompleteSemiring.csum (fun u : X ↦ (A.entry s u + B.entry s u) * C.entry u t) =
      CompleteSemiring.csum (fun u : X ↦ A.entry s u * C.entry u t) +
        CompleteSemiring.csum (fun u : X ↦ B.entry s u * C.entry u t)
    simp_rw [right_distrib]
    exact CompleteSemiring.csum_add _ _
  zero_mul A := by
    ext s t
    change CompleteSemiring.csum (fun u : X ↦ (0 : S) * A.entry u t) = 0
    simp_rw [zero_mul]
    exact CompleteSemiring.csum_zero
  mul_zero A := by
    ext s t
    change CompleteSemiring.csum (fun u : X ↦ A.entry s u * (0 : S)) = 0
    simp_rw [mul_zero]
    exact CompleteSemiring.csum_zero
  csum F := ⟨fun s t ↦ CompleteSemiring.csum (fun i ↦ (F i).entry s t)⟩
  csum_empty F := by ext s t; exact CompleteSemiring.csum_empty _
  csum_unique F := by ext s t; exact CompleteSemiring.csum_unique _
  csum_pbool F := by ext s t; exact CompleteSemiring.csum_pbool _
  csum_equiv e F := by ext s t; exact CompleteSemiring.csum_equiv e (fun k ↦ (F k).entry s t)
  csum_sigma F := by ext s t; exact CompleteSemiring.csum_sigma (fun i j ↦ (F i j).entry s t)
  mul_csum {ι} A F := by
    ext s t
    change CompleteSemiring.csum
        (fun u : X ↦ A.entry s u * CompleteSemiring.csum (fun i : ι ↦ (F i).entry u t)) =
      CompleteSemiring.csum
        (fun i : ι ↦ CompleteSemiring.csum (fun u : X ↦ A.entry s u * (F i).entry u t))
    simp_rw [CompleteSemiring.mul_csum]
    rw [← CompleteSemiring.csum_sigma, ← CompleteSemiring.csum_sigma]
    let e : (Σ _u : X, ι) ≃ (Σ _i : ι, X) :=
      { toFun := fun p ↦ ⟨p.2, p.1⟩
        invFun := fun p ↦ ⟨p.2, p.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact CompleteSemiring.csum_equiv e
      (fun p : Σ _i : ι, X ↦ A.entry s p.2 * (F p.1).entry p.2 t)
  csum_mul {ι} F A := by
    ext s t
    change CompleteSemiring.csum
        (fun u : X ↦ CompleteSemiring.csum (fun i : ι ↦ (F i).entry s u) * A.entry u t) =
      CompleteSemiring.csum
        (fun i : ι ↦ CompleteSemiring.csum (fun u : X ↦ (F i).entry s u * A.entry u t))
    simp_rw [CompleteSemiring.csum_mul]
    rw [← CompleteSemiring.csum_sigma, ← CompleteSemiring.csum_sigma]
    let e : (Σ _u : X, ι) ≃ (Σ _i : ι, X) :=
      { toFun := fun p ↦ ⟨p.2, p.1⟩
        invFun := fun p ↦ ⟨p.2, p.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact CompleteSemiring.csum_equiv e
      (fun p : Σ _i : ι, X ↦ (F p.1).entry s p.2 * A.entry p.2 t)

end CompleteMatrix

/-- Remark at `main.tex:353`: in `S*_2(X)` (e.g. for `S = TropicalENat` and any nonempty `X`),
the test subalgebra `B` is strictly smaller than `{λ | λ ≤ 1}`. -/
theorem tests_strict_subset_le_one (X : Type u) [Nonempty X] :
    ∃ f : RelWeightedKA X TropicalENat, f ≤ 1 ∧ f ∉ KleeneAlgebraWithTests.tests := by
  let f : RelWeightedKA X TropicalENat := PartialSemigroupFun.ofWeight (TropicalENat.ofNat 1)
  refine ⟨f, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ (cartPartialSemigroup X).I
    · rw [PartialSemigroupFun.ofWeight_apply_of_mem _ hp,
        PartialSemigroupFun.one_apply_of_mem hp]
      exact TropicalENat.le_one _
    · rw [PartialSemigroupFun.ofWeight_apply_of_notMem _ hp,
        PartialSemigroupFun.one_apply_of_notMem hp]
  · intro hmem
    obtain ⟨x⟩ := ‹Nonempty X›
    have hmemI : ((x, x) : (cartPartialSemigroup X).Carrier) ∈ (cartPartialSemigroup X).I := rfl
    have h01 := ((PartialSemigroupFun.mem_tests_iff f).mp hmem).1 (x, x)
    have hfx : f (x, x) = TropicalENat.ofNat 1 :=
      PartialSemigroupFun.ofWeight_apply_of_mem (P := cartPartialSemigroup X) _ hmemI
    rw [hfx] at h01
    rcases h01 with h0 | h1
    · exact TropicalENat.ofNat_ne_zero 1 h0
    · have := TropicalENat.ofNat_inj.mp (h1.trans TropicalENat.ofNat_zero.symm)
      exact Nat.one_ne_zero this

/-! ### Definition 3: `S^Σ`-transition systems and relational semantics (`main.tex:229-245`) -/

/-- An `S^Σ`-transition system `(X, L)` (Definition 3, `main.tex:229-236`):
a nonempty state space `X` together with interpretations of atomic programs as binary relations,
atomic Boolean tests as subsets of `X`, and atomic weightings as elements of `S`. -/
structure TransitionSystem (P B F S : Type*) where
  /-- State space `X`. -/
  State : Type u
  /-- Nonemptiness of `X`. -/
  nonempty : Nonempty State
  /-- Atomic program transition relations `L(p) ⊆ X × X`. -/
  progRel : P → Set (State × State)
  /-- Atomic Boolean test satisfaction sets `L(b) ⊆ X`. -/
  boolSet : B → Set State
  /-- Atomic weighting values `L(f) ∈ S`. -/
  weightVal : F → S

namespace TransitionSystem

/-- The canonical valuation induced by an `S^Σ`-transition system in `RelWeightedKA State S`
(matching the equivalent `S^{X × X}` representation at `main.tex:239-245`). -/
noncomputable def toValuation {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) :
    let _ : Nonempty M.State := M.nonempty
    Valuation P B F (RelWeightedKA M.State S) :=
  let _ : Nonempty M.State := M.nonempty
  { valProg := fun p ↦
      ⟨fun q ↦ @ite _ (q ∈ M.progRel p) (Classical.propDecidable _) 1 0⟩
    valBool := fun b ↦
      ⟨⟨fun q ↦ @ite _ (q.1 = q.2 ∧ q.1 ∈ M.boolSet b) (Classical.propDecidable _) 1 0⟩, by
        classical
        rw [PartialSemigroupFun.mem_tests_iff]
        refine ⟨fun q ↦ ?_, fun q hq ↦ ?_⟩
        · rw [PartialSemigroupFun.mk_apply]
          by_cases h : q.1 = q.2 ∧ q.1 ∈ M.boolSet b
          · have h2 : q.2 ∈ M.boolSet b := h.1 ▸ h.2
            exact Or.inr (by simp [h.1, h2])
          · exact Or.inl (by simp [h])
        · rw [PartialSemigroupFun.mk_apply]
          have hne : q.1 ≠ q.2 := hq
          simp [hne]⟩
    valWeight := fun f ↦
      ⟨PartialSemigroupFun.ofWeight (M.weightVal f),
        PartialSemigroupFun.ofWeight_mem_weights _⟩ }

/-- Relational semantics of a weighted regular program in an `S^Σ`-transition system
(`main.tex:247`). -/
noncomputable def evalProg {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) (p : WeightedProg P B F) :
    let _ : Nonempty M.State := M.nonempty
    RelWeightedKA M.State S :=
  let _ : Nonempty M.State := M.nonempty
  M.toValuation.evalProg p

theorem toValuation_valProg_apply {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) (p : P) (s t : M.State) :
    let _ : Nonempty M.State := M.nonempty
    M.toValuation.valProg p (s, t) =
      @ite _ ((s, t) ∈ M.progRel p) (Classical.propDecidable _) 1 0 := by rfl

theorem toValuation_valBool_apply {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) (b : B) (s t : M.State) :
    let _ : Nonempty M.State := M.nonempty
    (M.toValuation.valBool b : RelWeightedKA M.State S) (s, t) =
      @ite _ (s = t ∧ s ∈ M.boolSet b) (Classical.propDecidable _) 1 0 := by rfl

theorem toValuation_valWeight_apply {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) (f : F) (s t : M.State) :
    let _ : Nonempty M.State := M.nonempty
    (M.toValuation.valWeight f : RelWeightedKA M.State S) (s, t) =
      @ite _ (s = t) (Classical.propDecidable _) (M.weightVal f) 0 := by
  let _ : Nonempty M.State := M.nonempty
  by_cases h : s = t
  · have hm : ((s, t) : (cartPartialSemigroup M.State).Carrier) ∈
        (cartPartialSemigroup M.State).I := h
    exact (PartialSemigroupFun.ofWeight_apply_of_mem _ hm).trans (by simp [h])
  · have hm : ((s, t) : (cartPartialSemigroup M.State).Carrier) ∉
        (cartPartialSemigroup M.State).I := h
    exact (PartialSemigroupFun.ofWeight_apply_of_notMem _ hm).trans (by simp [h])

theorem evalProg_eq_toValuation {P B F : Type*} {S : Type v} [CompleteIdemSemiring S]
    (M : TransitionSystem.{u} P B F S) (p : WeightedProg P B F) :
    M.evalProg p = M.toValuation.evalProg p := by rfl

end TransitionSystem

/-! ### Lemma 2 (`lem:constant`, `main.tex:355-357`): counterexample & diagonal-constant repair -/

/-- Formalization note witness for Lemma 2 (`lem:constant`, `main.tex:355-357`):
on `X = Fin 2` and `S = ℕ`, the literally constant functions `Fin 2 × Fin 2 → ℕ` neither contain
the multiplicative identity `1 = id_X` nor close multiplicatively with `(c ↦ const c)` preserving
multiplication (`const 1 * const 1` has entry `2 ≠ 1`). -/
theorem lemma_constant_literal_counterexample :
    (¬ ∃ c : ℕ, ∀ s t : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℕ) s t = c) ∧
    (((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) * (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ))) 0 0 ≠ 1) := by
  constructor
  · rintro ⟨c, hc⟩
    have h00 : (1 : ℕ) = c := by simpa using hc 0 0
    have h01 : (0 : ℕ) = c := by simpa using hc 0 1
    exact Nat.one_ne_zero (h00.trans h01.symm)
  · decide

/-- The subsemiring of diagonal-constant (scalar) matrices in `Matrix X X S` for finite `X`
(repaired Lemma 2, `lem:constant`, `main.tex:355-357`). -/
def diagConstantSubsemiring (X : Type u) [Fintype X] [DecidableEq X]
    (S : Type v) [Semiring S] : Subsemiring (Matrix X X S) where
  carrier := {M | (∀ s t, s ≠ t → M s t = 0) ∧ (∀ s t, M s s = M t t)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  one_mem' := ⟨fun _ _ h ↦ Matrix.one_apply_ne h, fun _ _ ↦ by simp⟩
  add_mem' {A B} hA hB :=
    ⟨fun s t h ↦ by simp [hA.1 s t h, hB.1 s t h],
     fun s t ↦ by simp [hA.2 s t, hB.2 s t]⟩
  mul_mem' {A B} hA hB := by
    refine ⟨fun s t hst ↦ ?_, fun s t ↦ ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hsu : s = u
      · subst hsu
        rw [hB.1 s t hst, mul_zero]
      · rw [hA.1 s u hsu, zero_mul]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single s (fun u _ hus ↦ by rw [hA.1 s u hus.symm, zero_mul]) (by simp)]
      rw [Finset.sum_eq_single t (fun u _ hut ↦ by rw [hA.1 t u hut.symm, zero_mul]) (by simp)]
      rw [hA.2 s t, hB.2 s t]

/-- **Repaired Lemma 2** (`lem:constant`, `main.tex:355-357`) for finite nonempty `X` and any
semiring `S`: the subsemiring of diagonal-constant matrices in `S(X)` is isomorphic to `S`. -/
noncomputable def lemma_constant_diag_matrix_equiv (X : Type u) [Fintype X] [DecidableEq X]
    [Nonempty X] (S : Type v) [Semiring S] :
    diagConstantSubsemiring X S ≃+* S :=
  let x₀ : X := Classical.arbitrary X
  { toFun := fun M ↦ M.1 x₀ x₀
    invFun := fun c ↦ ⟨Matrix.diagonal fun _ ↦ c,
      ⟨fun _ _ h ↦ Matrix.diagonal_apply_ne _ h, fun _ _ ↦ by simp⟩⟩
    left_inv := fun M ↦ by
      apply Subtype.ext
      ext s t
      dsimp only
      by_cases hst : s = t
      · subst hst
        simpa using M.2.2 x₀ s
      · rw [Matrix.diagonal_apply_ne _ hst, M.2.1 s t hst]
    right_inv := fun c ↦ by simp
    map_mul' := fun A B ↦ by
      change (A.1 * B.1) x₀ x₀ = A.1 x₀ x₀ * B.1 x₀ x₀
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single x₀
        (fun u _ hux ↦ by rw [A.2.1 x₀ u hux.symm, zero_mul]) (by simp)]
    map_add' := fun _ _ ↦ rfl }

/-- **Repaired Lemma 2** (`lem:constant`, `main.tex:355-357`) for arbitrary nonempty `X` and any
complete idempotent semiring `S`: the subalgebra of diagonal-constant functions in `S(X)` is
isomorphic to `S` (immediate corollary of Theorem 1 on `Cart_X`). -/
noncomputable def lemma_constant_diag_complete_equiv (X : Type u) [Nonempty X]
    (S : Type v) [CompleteIdemSemiring S] :
    KAWT.weights (K := RelWeightedKA X S) ≃+* S :=
  PartialSemigroupFun.weightsEquiv (cartPartialSemigroup X) S

end Papers.arxiv_2303_00322
