module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame and Sajin Koroth, "On
   Disperser／Lifting Properties of the Index and Inner－Product Functions", lipics-itcs-2023-14,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.14. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_14.RowReduction
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Structured and Parity Communication Lifting

This module formalizes Section 4.1--4.2 of `lipics-itcs-2023-14`:
* `IsBobParity`: `(∗, ⊕)`-protocols where Bob's messages are `𝔽₂`-parities of his input bits.
* `IsBothParity`: `(⊕, ⊕)`-protocols where both players send `𝔽₂`-parities of their input bits.
* `lemma_4_2`: the simulation invariant maintained during Algorithm 1.
* `theorem_4_1_rel`, `theorem_4_1_fun`: for every `m ≥ 4`, any `(∗, ⊕)`-protocol `P` solving
  `R ∘ IND_m^N` yields a decision tree `T` solving `R` with `m ^ T.depth ≤ 4 ^ P.depth`, hence
  `(1 / 2) * C^{dt}(R) * log₂ m ≤ P.depth`.
* `theorem_4_3_rel`, `theorem_4_3_fun`: for every `ℓ ≥ 1` (`m = 2^ℓ`), any `(⊕, ⊕)`-protocol `P`
  solving `R ∘ IND_m^N` yields a decision tree `T` solving `R` with
  `(2 ^ ℓ) ^ T.depth ≤ P.leafCount ^ 2`, hence `C^{dt}(R) ≤ 2 * log_m(P.leafCount)`.
-/

open Finset

namespace Papers.lipics_itcs_2023_14

public section

/-! ### Helper: querying a list of coordinates in a decision tree -/

/-- Query each coordinate in `L` in turn, updating the partial assignment `z₀`, and then invoke
`cont` on the completed assignment. -/
def queryList {N : ℕ} {O : Type*} :
    List (Fin N) → ((Fin N → Bool) → Cslib.DecisionTree (Fin N) O) →
      (Fin N → Bool) → Cslib.DecisionTree (Fin N) O
  | [], cont, z₀ => cont z₀
  | i :: L, cont, z₀ =>
    .node i (queryList L cont (Function.update z₀ i false))
            (queryList L cont (Function.update z₀ i true))

/-- Evaluating `queryList L cont z₀` on `z` updates `z₀` with `z` on every coordinate of `L`. -/
theorem eval_queryList {N : ℕ} {O : Type*} (L : List (Fin N))
    (cont : (Fin N → Bool) → Cslib.DecisionTree (Fin N) O) (z₀ z : Fin N → Bool) :
    (queryList L cont z₀).eval z =
      (cont (fun k => if k ∈ L then z k else z₀ k)).eval z := by
  induction L generalizing z₀ with
  | nil => simp [queryList]
  | cons i L ih =>
    simp only [queryList, Cslib.DecisionTree.eval_node]
    have hstep : cond (z i)
        ((queryList L cont (Function.update z₀ i true)).eval z)
        ((queryList L cont (Function.update z₀ i false)).eval z) =
        (queryList L cont (Function.update z₀ i (z i))).eval z := by
      cases z i <;> rfl
    rw [hstep, ih]
    congr 2
    funext k
    by_cases hkL : k ∈ L
    · simp [hkL]
    · by_cases hki : k = i
      · subst hki; simp [hkL]
      · simp [hkL, hki, Function.update_of_ne]

/-- The depth of `queryList L cont z₀` equals `L.length + (cont z').depth` for some `z'` agreeing
with `z₀` outside `L`. -/
theorem depth_queryList {N : ℕ} {O : Type*} (L : List (Fin N))
    (cont : (Fin N → Bool) → Cslib.DecisionTree (Fin N) O) (z₀ : Fin N → Bool) :
    ∃ z' : Fin N → Bool, (∀ k ∉ L, z' k = z₀ k) ∧
      (queryList L cont z₀).depth = L.length + (cont z').depth := by
  induction L generalizing z₀ with
  | nil =>
    exact ⟨z₀, fun _ _ => rfl, by simp [queryList]⟩
  | cons i L ih =>
    obtain ⟨zF, hzF, hdF⟩ := ih (Function.update z₀ i false)
    obtain ⟨zT, hzT, hdT⟩ := ih (Function.update z₀ i true)
    simp only [queryList, Cslib.DecisionTree.depth_node, List.length_cons, hdF, hdT]
    rcases le_total (cont zF).depth (cont zT).depth with hle | hle
    · refine ⟨zT, fun k hk => ?_, ?_⟩
      · have hki : k ≠ i := fun h => hk (h ▸ List.mem_cons_self ..)
        have hkL : k ∉ L := fun h => hk (List.mem_cons_of_mem _ h)
        rw [hzT k hkL, Function.update_of_ne hki]
      · omega
    · refine ⟨zF, fun k hk => ?_, ?_⟩
      · have hki : k ≠ i := fun h => hk (h ▸ List.mem_cons_self ..)
        have hkL : k ∉ L := fun h => hk (List.mem_cons_of_mem _ h)
        rw [hzF k hkL, Function.update_of_ne hki]
      · omega

/-! ### Helper: inserting a list of fixed-index equations into `E_Y` -/

/-- Insert the single-variable equations `y (i, a i) = z i` for all `i ∈ L` into `E_Y`, assuming
none of `(i, a i)` is already a pivot and `L` has no duplicates. -/
def insertIndexList {α : Type*} [DecidableEq α] {N m : ℕ}
    (E : RowReducedSystem α (Fin N × Fin m)) (a : Fin N → Fin m) (z : Fin N → Bool) :
    (L : List (Fin N)) → L.Nodup → (∀ i ∈ L, (i, a i) ∉ E.pivots) →
      RowReducedSystem α (Fin N × Fin m)
  | [], _, _ => E
  | i :: L, hnd, hfresh =>
    let e : LinEq α (Fin N × Fin m) := LinEq.singleY (i, a i) (z i)
    have hp : (i, a i) ∈ (E.reduce e).yCoef := by
      rw [E.reduce_singleY_of_not_mem (hfresh i (List.mem_cons_self ..))]
      simp
    let E₁ := E.insertEq e (i, a i) hp
    have hfresh' : ∀ j ∈ L, (j, a j) ∉ E₁.pivots := by
      intro j hj hmem
      rw [RowReducedSystem.pivots_insertEq] at hmem
      rcases Finset.mem_insert.1 hmem with hEq | hOld
      · have hji : j = i := congrArg Prod.fst hEq
        exact (List.nodup_cons.1 hnd).1 (hji ▸ hj)
      · exact hfresh j (List.mem_cons_of_mem _ hj) hOld
    insertIndexList E₁ a z L (List.nodup_cons.1 hnd).2 hfresh'

theorem pivots_insertIndexList {α : Type*} [DecidableEq α] {N m : ℕ}
    (E : RowReducedSystem α (Fin N × Fin m)) (a : Fin N → Fin m) (z : Fin N → Bool)
    (L : List (Fin N)) (hnd : L.Nodup) (hfresh : ∀ i ∈ L, (i, a i) ∉ E.pivots) :
    (insertIndexList E a z L hnd hfresh).pivots =
      E.pivots ∪ (L.toFinset.image fun i => (i, a i)) := by
  induction L generalizing E with
  | nil => simp [insertIndexList]
  | cons i L ih =>
    simp only [insertIndexList]
    rw [ih, RowReducedSystem.pivots_insertEq]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, List.toFinset_cons]
    constructor
    · rintro ((rfl | hE) | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
      · exact Or.inl hE
      · exact Or.inr ⟨j, Or.inr hj, rfl⟩
    · rintro (hE | ⟨j, rfl | hj, rfl⟩)
      · exact Or.inl (Or.inr hE)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨j, hj, rfl⟩

theorem satisfies_insertIndexList_iff {α : Type*} [DecidableEq α] {N m : ℕ}
    (E : RowReducedSystem α (Fin N × Fin m)) (a : Fin N → Fin m) (z : Fin N → Bool)
    (L : List (Fin N)) (hnd : L.Nodup) (hfresh : ∀ i ∈ L, (i, a i) ∉ E.pivots)
    (x : α → Bool) (y : Fin N × Fin m → Bool) :
    (insertIndexList E a z L hnd hfresh).Satisfies x y ↔
      E.Satisfies x y ∧ ∀ i ∈ L, y (i, a i) = z i := by
  induction L generalizing E with
  | nil => simp [insertIndexList]
  | cons i L ih =>
    simp only [insertIndexList]
    rw [ih, RowReducedSystem.satisfies_insertEq_iff, LinEq.satisfies_singleY]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-! ### Bit encoding of Alice's input `Fin N → Fin (2 ^ ℓ)` -/

/-- Equivalence between Alice's pointer vector `Fin N → Fin (2 ^ ℓ)` and her `N * ℓ` input bits
`Fin N × Fin ℓ → Bool`, via `Cslib.BitString.equivFin`. -/
def aliceBitsEquiv (N ℓ : ℕ) : (Fin N → Fin (2 ^ ℓ)) ≃ (Fin N × Fin ℓ → Bool) where
  toFun x p := (Cslib.BitString.equivFin ℓ).symm (x p.1) p.2
  invFun w i := Cslib.BitString.equivFin ℓ (fun r => w (i, r))
  left_inv x := funext fun i => by simp
  right_inv w := funext fun ⟨i, r⟩ => by simp

/-- Extract the `r`-th bit of `j : Fin (2 ^ ℓ)`. -/
def indexBit {ℓ : ℕ} (j : Fin (2 ^ ℓ)) (r : Fin ℓ) : Bool :=
  (Cslib.BitString.equivFin ℓ).symm j r

theorem indexBit_eq {ℓ : ℕ} (j : Fin (2 ^ ℓ)) (r : Fin ℓ) :
    indexBit j r = (Cslib.BitString.equivFin ℓ).symm j r := by rfl

theorem aliceBitsEquiv_apply {N ℓ : ℕ} (x : Fin N → Fin (2 ^ ℓ)) (i : Fin N) (r : Fin ℓ) :
    aliceBitsEquiv N ℓ x (i, r) = indexBit (x i) r := by
  rfl

theorem eq_of_forall_indexBit_eq {ℓ : ℕ} {j₁ j₂ : Fin (2 ^ ℓ)}
    (h : ∀ r : Fin ℓ, indexBit j₁ r = indexBit j₂ r) : j₁ = j₂ :=
  (Cslib.BitString.equivFin ℓ).symm.injective (funext h)

/-! ### Protocol predicates for `(∗, ⊕)` and `(⊕, ⊕)` protocols -/

/-- A Boolean function on `ι → Bool` is an affine parity function over `𝔽₂`. -/
def IsParityFn {ι : Type*} (f : (ι → Bool) → Bool) : Prop :=
  ∃ (S : Finset ι) (c : Bool), f = fun w => Cslib.parityOn S w ^^ c

theorem isParityFn_of_eq {ι : Type*} {f : (ι → Bool) → Bool} (S : Finset ι) (c : Bool)
    (h : f = fun w => Cslib.parityOn S w ^^ c) : IsParityFn f := ⟨S, c, h⟩

/-- A deterministic protocol on `(Fin N → Fin m) × (Fin N → Fin m → Bool)` is a `(∗, ⊕)`-protocol
(Bob only sends parities of his input bits). -/
def IsBobParity {N m : ℕ} {O : Type*} :
    Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O → Prop
  | .output _ => True
  | .alice _ p₀ p₁ => IsBobParity p₀ ∧ IsBobParity p₁
  | .bob send p₀ p₁ => IsParityFn (fun w => send (Function.curry w)) ∧
      IsBobParity p₀ ∧ IsBobParity p₁

theorem isBobParity_output {N m : ℕ} {O : Type*} (o : O) :
    IsBobParity (N := N) (m := m) (.output o) := trivial
theorem isBobParity_alice {N m : ℕ} {O : Type*} (send : (Fin N → Fin m) → Bool)
    {p₀ p₁ : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O}
    (h₀ : IsBobParity p₀) (h₁ : IsBobParity p₁) : IsBobParity (.alice send p₀ p₁) := ⟨h₀, h₁⟩
theorem isBobParity_bob {N m : ℕ} {O : Type*} (send : (Fin N → Fin m → Bool) → Bool)
    {p₀ p₁ : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O}
    (hs : IsParityFn (fun w => send (Function.curry w))) (h₀ : IsBobParity p₀)
    (h₁ : IsBobParity p₁) : IsBobParity (.bob send p₀ p₁) := ⟨hs, h₀, h₁⟩

/-- A deterministic protocol on `(Fin N → Fin (2 ^ ℓ)) × (Fin N → Fin (2 ^ ℓ) → Bool)` is a
`(⊕, ⊕)`-protocol (both Alice and Bob send parities of their input bits). -/
def IsBothParity {N ℓ : ℕ} {O : Type*} :
    Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O → Prop
  | .output _ => True
  | .alice send p₀ p₁ => IsParityFn (fun w => send ((aliceBitsEquiv N ℓ).symm w)) ∧
      IsBothParity p₀ ∧ IsBothParity p₁
  | .bob send p₀ p₁ => IsParityFn (fun w => send (Function.curry w)) ∧
      IsBothParity p₀ ∧ IsBothParity p₁

theorem isBothParity_output {N ℓ : ℕ} {O : Type*} (o : O) :
    IsBothParity (N := N) (ℓ := ℓ) (.output o) := trivial
theorem isBothParity_alice {N ℓ : ℕ} {O : Type*} (send : (Fin N → Fin (2 ^ ℓ)) → Bool)
    {p₀ p₁ : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O}
    (hs : IsParityFn (fun w => send ((aliceBitsEquiv N ℓ).symm w))) (h₀ : IsBothParity p₀)
    (h₁ : IsBothParity p₁) : IsBothParity (.alice send p₀ p₁) := ⟨hs, h₀, h₁⟩
theorem isBothParity_bob {N ℓ : ℕ} {O : Type*} (send : (Fin N → Fin (2 ^ ℓ) → Bool) → Bool)
    {p₀ p₁ : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O}
    (hs : IsParityFn (fun w => send (Function.curry w))) (h₀ : IsBothParity p₀)
    (h₁ : IsBothParity p₁) : IsBothParity (.bob send p₀ p₁) := ⟨hs, h₀, h₁⟩

/-- A decision tree solves a search relation `R : (Fin N → Bool) → O → Prop` when its output
satisfies `R z (t.eval z)` for every `z : Fin N → Bool`. -/
def DecisionTreeSolves {N : ℕ} {O : Type*} (t : Cslib.DecisionTree (Fin N) O)
    (R : (Fin N → Bool) → O → Prop) : Prop :=
  ∀ z : Fin N → Bool, R z (t.eval z)

theorem decisionTreeSolves_iff {N : ℕ} {O : Type*} (t : Cslib.DecisionTree (Fin N) O)
    (R : (Fin N → Bool) → O → Prop) :
    DecisionTreeSolves t R ↔ ∀ z : Fin N → Bool, R z (t.eval z) := by rfl

/-! ### Helper: bounding `|X|` when fixed on `I` -/

theorem card_le_pow_of_fixed {N m : ℕ} (X : Finset (Fin N → Fin m))
    (I : Finset (Fin N)) (a : Fin N → Fin m) (hfix : ∀ x ∈ X, ∀ i ∈ I, x i = a i) :
    (X.card : ℝ) * (m : ℝ) ^ I.card ≤ (m : ℝ) ^ N := by
  classical
  have hI_le : I.card ≤ N := by simpa using Finset.card_le_univ I
  have hcard : X.card ≤ m ^ (N - I.card) := by
    let f : (Fin N → Fin m) → ({i : Fin N // i ∉ I} → Fin m) := fun x i => x i.1
    have hinj : Set.InjOn f (X : Set (Fin N → Fin m)) := by
      intro x hx y hy hxy
      funext i
      by_cases hi : i ∈ I
      · rw [hfix x hx i hi, hfix y hy i hi]
      · exact congrFun hxy ⟨i, hi⟩
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hcast : (X.card : ℝ) ≤ (m : ℝ) ^ (N - I.card) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ I.card)
  rwa [← pow_add, Nat.sub_add_cancel hI_le] at hmul

/-! ### Lemma 4.2 and Theorem 4.1: Lifting for `(∗, ⊕)`-protocols -/

/-- **Lemma 4.2 invariant** (`lipics-itcs-2023-14`, Lemma 4.2 (a)--(e)):
Simulation state invariant maintained during Algorithm 1 for a `(∗, ⊕)`-protocol `p` solving
`R ∘ IND_m^N` on inputs consistent with partial assignment `(I, z₀)`. -/
structure SemiStructuredState {N m : ℕ} {O : Type*}
    (R : (Fin N → Bool) → O → Prop)
    (p : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O)
    (X : Finset (Fin N → Fin m)) (I : Finset (Fin N)) (a : Fin N → Fin m)
    (z₀ : Fin N → Bool) (E : RowReducedSystem Empty (Fin N × Fin m)) : Prop where
  /-- `X` is nonempty. -/
  nonempty : X.Nonempty
  /-- All `x ∈ X` agree with `a` on queried coordinates `I`. -/
  fixed : ∀ x ∈ X, ∀ i ∈ I, x i = a i
  /-- `X` is `√m`-dense on the unqueried coordinates `univ \ I`. -/
  dense : Cslib.Communication.Lifting.IsDense (Real.sqrt m) (Finset.univ \ I) X
  /-- Every queried coordinate `(i, a i)` is a pivot of `E`. -/
  queried_pivot : ∀ i ∈ I, (i, a i) ∈ E.pivots
  /-- No pivot of `E` in an unqueried block `i ∉ I` collides with any `x ∈ X`. -/
  no_collision : ∀ q ∈ E.pivots, q.1 ∉ I → ∀ x ∈ X, x q.1 ≠ q.2
  /-- On `X × Sol(E)`, every queried gadget bit equals `z₀ i`. -/
  gadget_eq : ∀ x ∈ X, ∀ y : Fin N → Fin m → Bool,
    E.Satisfies Empty.elim (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i
  /-- Protocol `p` correctly solves `R ∘ IND_m^N` on `X × Sol(E)`. -/
  sound : ∀ x ∈ X, ∀ y : Fin N → Fin m → Bool,
    E.Satisfies Empty.elim (Function.uncurry y) →
      R (Cslib.Communication.Lifting.ind x y) (p.run x y)

/-- At a leaf `p = .output o`, any state satisfying `SemiStructuredState` certifies `R z o` for
every `z` agreeing with `z₀` on `I`. -/
theorem lemma_4_2_leaf {N m : ℕ} {O : Type*} {R : (Fin N → Bool) → O → Prop}
    {o : O} {X : Finset (Fin N → Fin m)} {I : Finset (Fin N)} {a : Fin N → Fin m}
    {z₀ : Fin N → Bool} {E : RowReducedSystem Empty (Fin N × Fin m)}
    (st : SemiStructuredState R (.output o) X I a z₀ E)
    {z : Fin N → Bool} (hz : ∀ i ∈ I, z i = z₀ i) :
    R z o := by
  obtain ⟨x₀, hx₀⟩ := st.nonempty
  let y_free : Fin N × Fin m → Bool := fun q => z q.1
  let y_flat : Fin N × Fin m → Bool := E.extend Empty.elim y_free
  let y : Fin N → Fin m → Bool := Function.curry y_flat
  have hEsat : E.Satisfies Empty.elim (Function.uncurry y) := by
    simpa [y, Function.uncurry_curry] using E.satisfies_extend Empty.elim y_free
  have hind : Cslib.Communication.Lifting.ind x₀ y = z := by
    funext i
    simp only [Cslib.Communication.Lifting.ind_apply]
    by_cases hi : i ∈ I
    · rw [st.gadget_eq x₀ hx₀ y hEsat i hi, hz i hi]
    · have hnotpiv : (i, x₀ i) ∉ E.pivots := fun hpiv =>
        st.no_collision (i, x₀ i) hpiv hi x₀ hx₀ rfl
      change y_flat (i, x₀ i) = z i
      exact E.extend_eq_of_not_mem Empty.elim y_free hnotpiv
  have hR := st.sound x₀ hx₀ y hEsat
  simpa [hind] using hR

/-- Density-restoration transition preserving `SemiStructuredState`: given a nonempty subset
`X₁ ⊆ X` avoiding all existing unqueried pivots of `E_mid`, restore `√m`-density on `univ \ I`,
query the newly fixed coordinates `J`, and advance `E_mid` by inserting `(i, α i)` for `i ∈ J`. -/
private theorem semiStructured_restore_step {N m : ℕ} {O : Type*} (hm : 1 ≤ m)
    {R : (Fin N → Bool) → O → Prop}
    {p' : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O}
    {X₁ : Finset (Fin N → Fin m)} {I : Finset (Fin N)} {a : Fin N → Fin m}
    {z₀ : Fin N → Bool} {E_mid : RowReducedSystem Empty (Fin N × Fin m)}
    (hX₁ : X₁.Nonempty)
    (hfix : ∀ x ∈ X₁, ∀ i ∈ I, x i = a i)
    (hqpiv : ∀ i ∈ I, (i, a i) ∈ E_mid.pivots)
    (hnocoll : ∀ q ∈ E_mid.pivots, q.1 ∉ I → ∀ x ∈ X₁, x q.1 ≠ q.2)
    (hgad : ∀ x ∈ X₁, ∀ y : Fin N → Fin m → Bool,
      E_mid.Satisfies Empty.elim (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i)
    (hsound : ∀ x ∈ X₁, ∀ y : Fin N → Fin m → Bool,
      E_mid.Satisfies Empty.elim (Function.uncurry y) →
        R (Cslib.Communication.Lifting.ind x y) (p'.run x y))
    (ih : ∀ (X' : Finset (Fin N → Fin m)) (I' : Finset (Fin N)) (a' : Fin N → Fin m)
        (z' : Fin N → Bool) (E' : RowReducedSystem Empty (Fin N × Fin m)),
      SemiStructuredState R p' X' I' a' z' E' →
      ∃ t : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
        (X'.card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
          (2 : ℝ) ^ p'.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) :
    ∃ t : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
      (X₁.card : ℝ) * (m : ℝ) ^ (I.card + t.depth) ≤
        (2 : ℝ) ^ p'.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
  classical
  have hτpos : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  obtain ⟨J, α, hJsub, hX'ne, hX'sub, hX'fix, hX'dense, hX'card⟩ :=
    Cslib.Communication.Lifting.exists_dense_agreeOn hτpos (Finset.univ \ I) hX₁
  set X' := Cslib.Communication.Lifting.agreeOn X₁ J α
  let I' : Finset (Fin N) := I ∪ J
  have hdisj : Disjoint I J := Finset.disjoint_left.2 fun i hiI hiJ =>
    (Finset.mem_sdiff.1 (hJsub hiJ)).2 hiI
  have hI'card : I'.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hF : Finset.univ \ I' = (Finset.univ \ I) \ J := by
    ext i; simp [I', Finset.mem_sdiff, Finset.mem_union]
  let a' : Fin N → Fin m := fun i => if i ∈ I then a i else α i
  have hfix' : ∀ x ∈ X', ∀ i ∈ I', x i = a' i := by
    intro x hx i hi
    rcases Finset.mem_union.1 hi with hiI | hiJ
    · simp only [a', hiI, ↓reduceIte]
      exact hfix x (hX'sub hx) i hiI
    · have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
      simp only [a', hiI, ↓reduceIte]
      exact hX'fix x hx i hiJ
  let L : List (Fin N) := J.toList
  have hLnd : L.Nodup := Finset.nodup_toList J
  have hLlen : L.length = J.card := Finset.length_toList J
  have hLfresh : ∀ i ∈ L, (i, a' i) ∉ E_mid.pivots := by
    intro i hiL hpiv
    have hiJ : i ∈ J := (Finset.mem_toList).1 hiL
    have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
    obtain ⟨x₀, hx₀⟩ := hX'ne
    have hxeq : x₀ i = a' i := hfix' x₀ hx₀ i (Finset.mem_union_right I hiJ)
    exact hnocoll (i, a' i) hpiv hiI x₀ (hX'sub hx₀) hxeq
  have hbranch : ∀ z' : Fin N → Bool, (∀ i ∈ I, z' i = z₀ i) →
      ∃ t : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
        (X'.card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
          (2 : ℝ) ^ p'.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
    intro z' hz'I
    let E' := insertIndexList E_mid a' z' L hLnd hLfresh
    have hst' : SemiStructuredState R p' X' I' a' z' E' :=
      { nonempty := hX'ne
        fixed := hfix'
        dense := hF ▸ hX'dense
        queried_pivot := fun i hi => by
          rw [pivots_insertIndexList]
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · simp only [a', hiI, ↓reduceIte]
            exact Finset.mem_union_left _ (hqpiv i hiI)
          · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
            simp [L, hiJ]
        no_collision := fun q hq hqI' x hx => by
          rw [pivots_insertIndexList] at hq
          rcases Finset.mem_union.1 hq with hqOld | hqNew
          · have hqI : q.1 ∉ I := fun h => hqI' (Finset.mem_union_left J h)
            exact hnocoll q hqOld hqI x (hX'sub hx)
          · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.1 hqNew
            have hiJ : i ∈ J := by simpa [L] using hiL
            exact absurd (Finset.mem_union_right I hiJ) hqI'
        gadget_eq := fun x hx y hEsat i hi => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            Empty.elim (Function.uncurry y)).1 hEsat
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · rw [hgad x (hX'sub hx) y hsat.1 i hiI, hz'I i hiI]
          · have hxi : x i = a' i := hfix' x hx i (Finset.mem_union_right I hiJ)
            rw [hxi]
            exact hsat.2 i (Finset.mem_toList.2 hiJ)
        sound := fun x hx y hEsat => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            Empty.elim (Function.uncurry y)).1 hEsat
          exact hsound x (hX'sub hx) y hsat.1 }
    exact ih X' I' a' z' E' hst'
  let cont : (Fin N → Bool) → Cslib.DecisionTree (Fin N) O := fun z' =>
    if h : ∀ i ∈ I, z' i = z₀ i then (hbranch z' h).choose else .leaf (p'.run a' (fun _ _ => false))
  refine ⟨queryList L cont z₀, ?_, ?_⟩
  · intro z hzI
    rw [eval_queryList]
    let z' : Fin N → Bool := fun k => if k ∈ L then z k else z₀ k
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      have hiL : i ∉ L := fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
      simp [z', hiL]
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    rw [hcont]
    refine (hbranch z' hz'I).choose_spec.1 z fun i hiI' => ?_
    rcases Finset.mem_union.1 hiI' with hiI | hiJ
    · rw [hz'I i hiI, hzI i hiI]
    · simp [z', L, hiJ]
  · obtain ⟨z', hz'out, hdepth⟩ := depth_queryList L cont z₀
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      exact hz'out i fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    have hbound := (hbranch z' hz'I).choose_spec.2
    rw [← hcont] at hbound
    rw [hdepth, hLlen]
    have hadd : I.card + (J.card + (cont z').depth) = I'.card + (cont z').depth := by omega
    rw [hadd, pow_add (Real.sqrt m)]
    calc (X₁.card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)
        ≤ ((X'.card : ℝ) * (Real.sqrt m) ^ J.card) * (m : ℝ) ^ (I'.card + (cont z').depth) :=
          mul_le_mul_of_nonneg_right hX'card (by positivity)
      _ = (Real.sqrt m) ^ J.card * ((X'.card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)) := by
          ring
      _ ≤ (Real.sqrt m) ^ J.card *
            ((2 : ℝ) ^ p'.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ (cont z').depth) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (2 : ℝ) ^ p'.depth * (m : ℝ) ^ N *
            ((Real.sqrt m) ^ J.card * (Real.sqrt m) ^ (cont z').depth) := by ring

/-- **Main recursive simulation for Algorithm 1 (Lemma 4.2 + Theorem 4.1)**:
For `m ≥ 4`, any state satisfying `SemiStructuredState` yields a decision tree solving `R` on all
inputs extending `(I, z₀)` with
`(X.card : ℝ) * m^(I.card + t.depth) ≤ 2^p.depth * m^N * (√m)^t.depth`. -/
theorem lemma_4_2_simulation {N m : ℕ} {O : Type*} (hm : 4 ≤ m)
    {R : (Fin N → Bool) → O → Prop}
    (p : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O)
    (hp : IsBobParity p) :
    ∀ (X : Finset (Fin N → Fin m)) (I : Finset (Fin N)) (a : Fin N → Fin m)
      (z₀ : Fin N → Bool) (E : RowReducedSystem Empty (Fin N × Fin m)),
    SemiStructuredState R p X I a z₀ E →
    ∃ t : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
      (X.card : ℝ) * (m : ℝ) ^ (I.card + t.depth) ≤
        (2 : ℝ) ^ p.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hτge2 : (2 : ℝ) ≤ Real.sqrt m := by
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h4
  induction p with
  | output o =>
    intro X I a z₀ E st
    refine ⟨.leaf o, fun z hz => lemma_4_2_leaf st hz, ?_⟩
    simp only [Cslib.DecisionTree.depth_leaf, add_zero, Cslib.Communication.Protocol.depth_output,
      pow_zero, one_mul, mul_one]
    exact card_le_pow_of_fixed X I a st.fixed
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro X I a z₀ E st
    rcases hp with ⟨hp₀, hp₁⟩
    let X₀ := X.filter fun x => send x = false
    let X₁ := X.filter fun x => send x = true
    have hsum : X₀.card + X₁.card = X.card := by
      have h := Finset.card_filter_add_card_filter_not (s := X) (p := fun x => send x = true)
      have hX0 : X.filter (fun x => ¬send x = true) = X₀ := by
        ext x; simp [X₀]
      rw [hX0] at h
      change X₁.card + X₀.card = X.card at h
      omega
    have hstep_branch : ∀ (b : Bool)
        (pb : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O)
        (Xb : Finset (Fin N → Fin m)),
        (∀ x ∈ Xb, x ∈ X ∧ send x = b) →
        (X.card : ℝ) ≤ 2 * (Xb.card : ℝ) →
        pb.depth + 1 ≤ (Cslib.Communication.Protocol.alice send p₀ p₁).depth →
        (∀ x y, send x = b →
          (Cslib.Communication.Protocol.alice send p₀ p₁).run x y = pb.run x y) →
        (∀ (X' : Finset (Fin N → Fin m)) (I' : Finset (Fin N)) (a' : Fin N → Fin m)
            (z' : Fin N → Bool) (E' : RowReducedSystem Empty (Fin N × Fin m)),
          SemiStructuredState R pb X' I' a' z' E' →
          ∃ t : Cslib.DecisionTree (Fin N) O,
            (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
            (X'.card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
              (2 : ℝ) ^ pb.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) →
        ∃ t : Cslib.DecisionTree (Fin N) O,
          (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
          (X.card : ℝ) * (m : ℝ) ^ (I.card + t.depth) ≤
            (2 : ℝ) ^ (Cslib.Communication.Protocol.alice send p₀ p₁).depth * (m : ℝ) ^ N *
              (Real.sqrt m) ^ t.depth := by
      intro b pb Xb hXb hcardXb hdep hrun ihb
      have hXbne : Xb.Nonempty := by
        rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
        have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.2 st.nonempty.card_pos
        linarith
      obtain ⟨t, hsol, hbd⟩ := semiStructured_restore_step hm1 (p' := pb) (E_mid := E)
        hXbne
        (fun x hx => st.fixed x (hXb x hx).1)
        st.queried_pivot
        (fun q hq hqI x hx => st.no_collision q hq hqI x (hXb x hx).1)
        (fun x hx => st.gadget_eq x (hXb x hx).1)
        (fun x hx y hEsat => by
          have h := st.sound x (hXb x hx).1 y hEsat
          rwa [hrun x y (hXb x hx).2] at h)
        ihb
      refine ⟨t, hsol, ?_⟩
      have hpow : (2 : ℝ) ^ (pb.depth + 1) ≤
          (2 : ℝ) ^ (Cslib.Communication.Protocol.alice send p₀ p₁).depth :=
        pow_le_pow_right₀ (by norm_num) hdep
      calc (X.card : ℝ) * (m : ℝ) ^ (I.card + t.depth)
          ≤ (2 * (Xb.card : ℝ)) * (m : ℝ) ^ (I.card + t.depth) :=
            mul_le_mul_of_nonneg_right hcardXb (by positivity)
        _ = 2 * ((Xb.card : ℝ) * (m : ℝ) ^ (I.card + t.depth)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ pb.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ = (2 : ℝ) ^ (pb.depth + 1) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
            rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (Cslib.Communication.Protocol.alice send p₀ p₁).depth * (m : ℝ) ^ N *
              (Real.sqrt m) ^ t.depth := by
            gcongr
    rcases le_total X₀.card X₁.card with hle | hle
    · refine hstep_branch true p₁ X₁
        (fun x hx => Finset.mem_filter.1 hx)
        (by exact_mod_cast (by omega : X.card ≤ 2 * X₁.card))
        (by simp [Cslib.Communication.Protocol.depth_alice])
        (fun x y hx => by simp [hx])
        (ih₁ hp₁)
    · refine hstep_branch false p₀ X₀
        (fun x hx => Finset.mem_filter.1 hx)
        (by exact_mod_cast (by omega : X.card ≤ 2 * X₀.card))
        (by simp [Cslib.Communication.Protocol.depth_alice])
        (fun x y hx => by simp [hx])
        (ih₀ hp₀)
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro X I a z₀ E st
    rcases hp with ⟨⟨S, c, hsend⟩, hp₀, hp₁⟩
    let e0 : LinEq Empty (Fin N × Fin m) := ⟨∅, S, c⟩
    have hsend_eq : ∀ y : Fin N → Fin m → Bool,
        send y = (e0.eval Empty.elim (Function.uncurry y) ^^ c) := by
      intro y
      have h := congrFun hsend (Function.uncurry y)
      simpa [e0, LinEq.eval_def, Function.curry_uncurry] using h
    by_cases hred : (E.reduce e0).yCoef.Nonempty
    · obtain ⟨q, hq⟩ := hred
      have hq_not_piv : q ∉ E.pivots := E.not_mem_pivots_of_mem_yCoef_reduce e0 hq
      let E₁ := E.insertEq e0 q hq
      have hdep : p₀.depth + 1 ≤ (Cslib.Communication.Protocol.bob send p₀ p₁).depth := by
        simp [Cslib.Communication.Protocol.depth_bob]
      have hpow : (2 : ℝ) ^ (p₀.depth + 1) ≤
          (2 : ℝ) ^ (Cslib.Communication.Protocol.bob send p₀ p₁).depth :=
        pow_le_pow_right₀ (by norm_num) hdep
      have hsound₁ : ∀ x ∈ X, ∀ y : Fin N → Fin m → Bool,
          E₁.Satisfies Empty.elim (Function.uncurry y) →
            R (Cslib.Communication.Lifting.ind x y) (p₀.run x y) := by
        intro x hx y hEsat
        have ⟨hE, he0⟩ := (E.satisfies_insertEq_iff e0 q hq Empty.elim (Function.uncurry y)).1 hEsat
        rw [LinEq.satisfies_iff] at he0
        have hsy : send y = false := by
          rw [hsend_eq y, he0]; cases c <;> rfl
        have h := st.sound x hx y hE
        simpa [hsy] using h
      by_cases hqI : q.1 ∈ I
      · have hst₁ : SemiStructuredState R p₀ X I a z₀ E₁ :=
          { nonempty := st.nonempty
            fixed := st.fixed
            dense := st.dense
            queried_pivot := fun i hi =>
              E.pivots_subset_insertEq e0 q hq (st.queried_pivot i hi)
            no_collision := fun r hr hrI x hx => by
              rw [RowReducedSystem.pivots_insertEq] at hr
              rcases Finset.mem_insert.1 hr with rfl | hrOld
              · exact absurd hqI hrI
              · exact st.no_collision r hrOld hrI x hx
            gadget_eq := fun x hx y hEsat =>
              st.gadget_eq x hx y
                ((E.satisfies_insertEq_iff e0 q hq Empty.elim (Function.uncurry y)).1 hEsat).1
            sound := hsound₁ }
        obtain ⟨t, hsol, hbd⟩ := ih₀ hp₀ X I a z₀ E₁ hst₁
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hpow' : (2 : ℝ) ^ p₀.depth ≤
            (2 : ℝ) ^ (Cslib.Communication.Protocol.bob send p₀ p₁).depth :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      · let X_clean := X.filter fun x => x q.1 ≠ q.2
        have hX_split : (X.filter fun x => x q.1 = q.2).card + X_clean.card = X.card :=
          Finset.card_filter_add_card_filter_not _
        have hcoll_le : ((X.filter fun x => x q.1 = q.2).card : ℝ) * Real.sqrt m ≤ X.card := by
          have hsub : ({q.1} : Finset (Fin N)) ⊆ Finset.univ \ I :=
            Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hqI⟩)
          have hdense := st.dense {q.1} hsub (Finset.singleton_nonempty q.1) (fun _ => q.2)
          simpa [Finset.card_singleton, pow_one] using hdense
        have hcard_clean : (X.card : ℝ) ≤ 2 * (X_clean.card : ℝ) := by
          have hsumR : ((X.filter fun x => x q.1 = q.2).card : ℝ) + (X_clean.card : ℝ) =
              (X.card : ℝ) := by exact_mod_cast hX_split
          nlinarith [show (0 : ℝ) ≤ ((X.filter fun x => x q.1 = q.2).card : ℝ) by positivity]
        have hXclean_ne : X_clean.Nonempty := by
          rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
          have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.2 st.nonempty.card_pos
          linarith
        obtain ⟨t, hsol, hbd⟩ := semiStructured_restore_step hm1 (p' := p₀) (E_mid := E₁)
          hXclean_ne
          (fun x hx => st.fixed x (Finset.mem_filter.1 hx).1)
          (fun i hi => E.pivots_subset_insertEq e0 q hq (st.queried_pivot i hi))
          (fun r hr hrI x hx => by
            rw [RowReducedSystem.pivots_insertEq] at hr
            rcases Finset.mem_insert.1 hr with rfl | hrOld
            · exact (Finset.mem_filter.1 hx).2
            · exact st.no_collision r hrOld hrI x (Finset.mem_filter.1 hx).1)
          (fun x hx y hEsat =>
            st.gadget_eq x (Finset.mem_filter.1 hx).1 y
              ((E.satisfies_insertEq_iff e0 q hq Empty.elim (Function.uncurry y)).1 hEsat).1)
          (fun x hx => hsound₁ x (Finset.mem_filter.1 hx).1)
          (ih₀ hp₀)
        refine ⟨t, hsol, ?_⟩
        calc (X.card : ℝ) * (m : ℝ) ^ (I.card + t.depth)
            ≤ (2 * (X_clean.card : ℝ)) * (m : ℝ) ^ (I.card + t.depth) :=
              mul_le_mul_of_nonneg_right hcard_clean (by positivity)
          _ = 2 * ((X_clean.card : ℝ) * (m : ℝ) ^ (I.card + t.depth)) := by ring
          _ ≤ 2 * ((2 : ℝ) ^ p₀.depth * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) :=
              mul_le_mul_of_nonneg_left hbd (by norm_num)
          _ = (2 : ℝ) ^ (p₀.depth + 1) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
              rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ (Cslib.Communication.Protocol.bob send p₀ p₁).depth * (m : ℝ) ^ N *
                (Real.sqrt m) ^ t.depth := by
              gcongr
    · rw [Finset.not_nonempty_iff_eq_empty] at hred
      let b₀ : Bool := (E.reduce e0).rhs
      have hconst : ∀ y : Fin N → Fin m → Bool,
          E.Satisfies Empty.elim (Function.uncurry y) → send y = b₀ := by
        intro y hEsat
        have hev := E.eval_eq_of_yCoef_reduce_eq_empty e0 hred hEsat
        rw [hsend_eq y, hev]
        have hx0 : (E.reduce e0).xCoef = ∅ := Finset.eq_empty_of_isEmpty _
        rw [hx0, Cslib.parityOn_empty, Bool.false_xor]
        change ((E.reduce e0).rhs ^^ c ^^ c) = (E.reduce e0).rhs
        cases (E.reduce e0).rhs <;> cases c <;> rfl
      cases hb₀ : b₀
      · have hst₀ : SemiStructuredState R p₀ X I a z₀ E :=
          { nonempty := st.nonempty
            fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsy : send y = false := (hconst y hEsat).trans hb₀
              simpa [hsy] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₀ hp₀ X I a z₀ E hst₀
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hpow : (2 : ℝ) ^ p₀.depth ≤
            (2 : ℝ) ^ (Cslib.Communication.Protocol.bob send p₀ p₁).depth :=
          pow_le_pow_right₀ (by norm_num) (by simp [Cslib.Communication.Protocol.depth_bob]; omega)
        gcongr
      · have hst₁ : SemiStructuredState R p₁ X I a z₀ E :=
          { nonempty := st.nonempty
            fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsy : send y = true := (hconst y hEsat).trans hb₀
              simpa [hsy] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₁ hp₁ X I a z₀ E hst₁
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hpow : (2 : ℝ) ^ p₁.depth ≤
            (2 : ℝ) ^ (Cslib.Communication.Protocol.bob send p₀ p₁).depth :=
          pow_le_pow_right₀ (by norm_num) (by simp [Cslib.Communication.Protocol.depth_bob]; omega)
        gcongr

/-- The full pointer space `Finset.univ` is `√m`-dense on any subset `F ⊆ Fin N`. -/
theorem isDense_univ_sqrt {N m : ℕ} (hm : 1 ≤ m) (F : Finset (Fin N)) :
    Cslib.Communication.Lifting.IsDense (Real.sqrt m) F
      (Finset.univ : Finset (Fin N → Fin m)) := by
  intro J _ _ α
  have hcard_univ : (Finset.univ : Finset (Fin N → Fin m)).card = m ^ N := by simp
  have hcard_filt : ((Finset.univ : Finset (Fin N → Fin m)).filter
      fun x => ∀ i ∈ J, x i = α i).card = m ^ (N - J.card) := by
    let e : {x : Fin N → Fin m // ∀ i ∈ J, x i = α i} ≃ ({i : Fin N // i ∉ J} → Fin m) :=
      { toFun := fun ⟨x, _⟩ ⟨i, _⟩ => x i
        invFun := fun f =>
          ⟨fun i => if h : i ∈ J then α i else f ⟨i, h⟩, fun i hi => by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun i => by
          by_cases h : i ∈ J
          · simp [h, hx i h]
          · simp [h]
        right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [hcard_univ, hcard_filt]
  have hJleN : J.card ≤ N := by simpa using Finset.card_le_univ J
  have hsqrt_le : Real.sqrt m ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)]
  calc ((m ^ (N - J.card) : ℕ) : ℝ) * (Real.sqrt m) ^ J.card
      ≤ (m : ℝ) ^ (N - J.card) * (m : ℝ) ^ J.card := by
        rw [Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _)
          (by positivity)
    _ = (m : ℝ) ^ N := by rw [← pow_add, Nat.sub_add_cancel hJleN]
    _ = ((m ^ N : ℕ) : ℝ) := by norm_cast

private theorem pow_le_sq_of_mul_pow_le {N m d : ℕ} {C : ℝ} (hm : 0 < m)
    (hbd : (m : ℝ) ^ N * (m : ℝ) ^ d ≤ C * (m : ℝ) ^ N * (Real.sqrt m) ^ d) :
    (m : ℝ) ^ d ≤ C ^ 2 := by
  have h1 : (m : ℝ) ^ d ≤ C * (Real.sqrt m) ^ d :=
    le_of_mul_le_mul_left (by linarith : (m : ℝ) ^ N * (m : ℝ) ^ d ≤
      (m : ℝ) ^ N * (C * (Real.sqrt m) ^ d)) (by positivity)
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt m) ^ d :=
    pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hm)) _
  have h2 : (Real.sqrt m) ^ d ≤ C := by
    have hsq : (Real.sqrt m) ^ d * (Real.sqrt m) ^ d = (m : ℝ) ^ d := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    nlinarith
  have hsq : ((Real.sqrt m) ^ d) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rwa [← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt (by positivity)] at hsq

/-- **Theorem 4.1 (relation form)** (`lipics-itcs-2023-14`, Theorem 4.1):
For every `m ≥ 4`, any `(∗, ⊕)`-protocol `P` solving `R ∘ IND_m^N` yields a decision tree `T`
solving `R` such that `m ^ T.depth ≤ 4 ^ P.depth` and
`(1 / 2) * T.depth * log₂ m ≤ P.depth`. -/
theorem theorem_4_1_rel {N m : ℕ} {O : Type*} (hm : 4 ≤ m)
    (R : (Fin N → Bool) → O → Prop)
    (P : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O)
    (hP : IsBobParity P)
    (hsolve : P.Solves (Cslib.Communication.Lifting.lift R) Set.univ Set.univ) :
    ∃ T : Cslib.DecisionTree (Fin N) O,
      DecisionTreeSolves T R ∧
      m ^ T.depth ≤ 4 ^ P.depth ∧
      (1 / 2 : ℝ) * (T.depth : ℝ) * Real.logb 2 m ≤ (P.depth : ℝ) := by
  have hmpos : 0 < m := by omega
  have hst0 : SemiStructuredState R P Finset.univ ∅ (fun _ => ⟨0, hmpos⟩) (fun _ => false)
      RowReducedSystem.empty :=
    { nonempty := ⟨fun _ => ⟨0, hmpos⟩, Finset.mem_univ _⟩
      fixed := fun _ _ _ hi => absurd hi (Finset.notMem_empty _)
      dense := isDense_univ_sqrt (by omega) (Finset.univ \ ∅)
      queried_pivot := fun _ hi => absurd hi (Finset.notMem_empty _)
      no_collision := fun _ hq => by simp at hq
      gadget_eq := fun _ _ _ _ _ hi => absurd hi (Finset.notMem_empty _)
      sound := fun x _ y _ => hsolve x (Set.mem_univ _) y (Set.mem_univ _) }
  obtain ⟨T, hsol, hbd⟩ := lemma_4_2_simulation hm P hP Finset.univ ∅ _ _ _ hst0
  have hcard_univ : ((Finset.univ : Finset (Fin N → Fin m)).card : ℝ) = (m : ℝ) ^ N := by simp
  rw [hcard_univ, Finset.card_empty, zero_add] at hbd
  have hpow_real : (m : ℝ) ^ T.depth ≤ (4 : ℝ) ^ P.depth := by
    have hsq := pow_le_sq_of_mul_pow_le hmpos hbd
    rw [← pow_mul, mul_comm P.depth 2, pow_mul] at hsq
    norm_num at hsq; exact hsq
  have hpow_nat : m ^ T.depth ≤ 4 ^ P.depth := by exact_mod_cast hpow_real
  have hlog : (1 / 2 : ℝ) * (T.depth : ℝ) * Real.logb 2 m ≤ (P.depth : ℝ) := by
    have h4 : (4 : ℝ) ^ P.depth = (2 : ℝ) ^ (2 * P.depth) := by rw [pow_mul]; norm_num
    rw [h4] at hpow_real
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_mul, Nat.cast_ofNat] at hlog_le
    linarith
  exact ⟨T, fun z => hsol z (fun _ hi => absurd hi (Finset.notMem_empty _)), hpow_nat, hlog⟩

/-- **Theorem 4.1 (function form)** (`lipics-itcs-2023-14`, Theorem 4.1):
For every `m ≥ 4` and Boolean function `f : (Fin N → Bool) → O`, every `(∗, ⊕)`-protocol `P`
computing `f ∘ IND_m^N` satisfies `(1 / 2) * C^{dt}(f) * log₂ m ≤ P.depth`. -/
theorem theorem_4_1_fun {N m : ℕ} {O : Type*} (hm : 4 ≤ m)
    (f : (Fin N → Bool) → O)
    (P : Cslib.Communication.Protocol (Fin N → Fin m) (Fin N → Fin m → Bool) O)
    (hP : IsBobParity P)
    (hcomp : ∀ x y, P.run x y = f (Cslib.Communication.Lifting.ind x y)) :
    (1 / 2 : ℝ) * (Cslib.DecisionTree.complexity f : ℝ) * Real.logb 2 m ≤ (P.depth : ℝ) := by
  obtain ⟨T, hsol, _, hlog⟩ :=
    theorem_4_1_rel hm (fun z o => o = f z) P hP (fun x _ y _ => hcomp x y)
  have hle : Cslib.DecisionTree.complexity f ≤ T.depth :=
    Cslib.DecisionTree.complexity_le_depth hsol
  have hlogm_nn : 0 ≤ Real.logb 2 m :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
  have hleR : (Cslib.DecisionTree.complexity f : ℝ) ≤ (T.depth : ℝ) := Nat.cast_le.2 hle
  nlinarith

/-! ### Theorem 4.3: Lifting for `(⊕, ⊕)`-protocols by leaf count -/

/-- Alice's affine subspace defined by a row-reduced system `E_X` on `Fin N × Fin ℓ`. -/
def aliceSubspace {N ℓ : ℕ} (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) :
    Finset (Fin N → Fin (2 ^ ℓ)) :=
  Finset.univ.filter fun x => E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x)

@[simp] theorem mem_aliceSubspace_iff {N ℓ : ℕ} (E_X : RowReducedSystem Empty (Fin N × Fin ℓ))
    (x : Fin N → Fin (2 ^ ℓ)) :
    x ∈ aliceSubspace E_X ↔ E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) := by
  simp [aliceSubspace]

/-- Exact cardinality of `aliceSubspace E_X`: `2 ^ (N * ℓ - E_X.pivots.card)`. -/
theorem card_aliceSubspace {N ℓ : ℕ} (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) :
    (aliceSubspace E_X).card = 2 ^ (N * ℓ - E_X.pivots.card) := by
  let e : {x : Fin N → Fin (2 ^ ℓ) // E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x)} ≃
      {w : Fin N × Fin ℓ → Bool // E_X.Satisfies Empty.elim w} :=
    { toFun := fun ⟨x, hx⟩ => ⟨aliceBitsEquiv N ℓ x, hx⟩
      invFun := fun ⟨w, hw⟩ => ⟨(aliceBitsEquiv N ℓ).symm w, by simpa using hw⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext ((aliceBitsEquiv N ℓ).symm_apply_apply x)
      right_inv := fun ⟨w, _⟩ => Subtype.ext ((aliceBitsEquiv N ℓ).apply_symm_apply w) }
  have hcard := E_X.card_solutionSet Empty.elim
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  rw [aliceSubspace, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype, hcard]

/-- `aliceSubspace E_X` is always nonempty. -/
theorem aliceSubspace_nonempty {N ℓ : ℕ} (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) :
    (aliceSubspace E_X).Nonempty := by
  rw [← Finset.card_pos, card_aliceSubspace]
  exact Nat.two_pow_pos _

/-- Adding a non-redundant linear equation to `E_X` cuts `aliceSubspace E_X` exactly in half. -/
theorem card_aliceSubspace_insertEq {N ℓ : ℕ}
    (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (e : LinEq Empty (Fin N × Fin ℓ))
    (p : Fin N × Fin ℓ) (hp : p ∈ (E_X.reduce e).yCoef) :
    (aliceSubspace E_X).card = 2 * (aliceSubspace (E_X.insertEq e p hp)).card := by
  rw [card_aliceSubspace, card_aliceSubspace, RowReducedSystem.card_pivots_insertEq]
  have hle : E_X.pivots.card + 1 ≤ N * ℓ := by
    have h := Finset.card_le_univ (E_X.insertEq e p hp).pivots
    rw [RowReducedSystem.card_pivots_insertEq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
    exact h
  have hsub : N * ℓ - E_X.pivots.card = (N * ℓ - (E_X.pivots.card + 1)) + 1 := by omega
  rw [hsub, pow_succ, mul_comm]

/-- Any nonempty coordinate-fixing fiber `agreeOn (aliceSubspace E_X) J α` is itself
`aliceSubspace E_X'` for some row-reduced system `E_X'`. -/
theorem exists_rowReduced_agreeOn {N ℓ : ℕ}
    (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (J : Finset (Fin N))
    (α : Fin N → Fin (2 ^ ℓ))
    (hne : (Cslib.Communication.Lifting.agreeOn (aliceSubspace E_X) J α).Nonempty) :
    ∃ E_X' : RowReducedSystem Empty (Fin N × Fin ℓ),
      aliceSubspace E_X' = Cslib.Communication.Lifting.agreeOn (aliceSubspace E_X) J α := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀E : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hx₀).1).2
  have hx₀J : ∀ i ∈ J, x₀ i = α i := (Finset.mem_filter.1 hx₀).2
  let eqs : List (LinEq Empty (Fin N × Fin ℓ)) :=
    J.toList.flatMap fun i =>
      (List.finRange ℓ).map fun r => LinEq.singleY (i, r) (indexBit (α i) r)
  have heqs₀ : ∀ e ∈ eqs, e.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) := by
    intro e he
    simp only [eqs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨i, hiL, r, rfl⟩ := he
    rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hx₀J i (Finset.mem_toList.1 hiL)]
  obtain ⟨E_X', _, hiff⟩ := E_X.insertConsistentList Empty.elim eqs hx₀E heqs₀
  refine ⟨E_X', ?_⟩
  ext x
  simp only [aliceSubspace, Cslib.Communication.Lifting.agreeOn, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [hiff]
  constructor
  · rintro ⟨hEx, hL⟩
    refine ⟨hEx, fun i hiJ => eq_of_forall_indexBit_eq fun r => ?_⟩
    have hmem : LinEq.singleY (α := Empty) (i, r) (indexBit (α i) r) ∈ eqs := by
      simp only [eqs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨i, Finset.mem_toList.2 hiJ, r, rfl⟩
    have hsat := hL _ hmem
    rwa [LinEq.satisfies_singleY, aliceBitsEquiv_apply] at hsat
  · rintro ⟨hEx, hJ⟩
    refine ⟨hEx, fun e he => ?_⟩
    simp only [eqs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨i, hiL, r, rfl⟩ := he
    rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hJ i (Finset.mem_toList.1 hiL)]

/-- Simulation state invariant for `(⊕, ⊕)`-protocols (Algorithm 2 / Theorem 4.3). -/
structure BothParityState {N ℓ : ℕ} {O : Type*}
    (R : (Fin N → Bool) → O → Prop)
    (p : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O)
    (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (I : Finset (Fin N))
    (a : Fin N → Fin (2 ^ ℓ)) (z₀ : Fin N → Bool)
    (E_Y : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))) : Prop where
  /-- All `x ∈ aliceSubspace E_X` agree with `a` on queried coordinates `I`. -/
  fixed : ∀ x ∈ aliceSubspace E_X, ∀ i ∈ I, x i = a i
  /-- `aliceSubspace E_X` is `√(2^ℓ)`-dense on the unqueried coordinates `univ \ I`. -/
  dense : Cslib.Communication.Lifting.IsDense (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ))
    (Finset.univ \ I) (aliceSubspace E_X)
  /-- Every queried coordinate `(i, a i)` is a pivot of `E_Y`. -/
  queried_pivot : ∀ i ∈ I, (i, a i) ∈ E_Y.pivots
  /-- No pivot of `E_Y` in an unqueried block `i ∉ I` collides with any `x ∈ aliceSubspace E_X`. -/
  no_collision : ∀ q ∈ E_Y.pivots, q.1 ∉ I → ∀ x ∈ aliceSubspace E_X, x q.1 ≠ q.2
  /-- On `aliceSubspace E_X × Sol(E_Y)`, every queried gadget bit equals `z₀ i`. -/
  gadget_eq : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
    E_Y.Satisfies Empty.elim (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i
  /-- Protocol `p` correctly solves `R ∘ IND_m^N` on `aliceSubspace E_X × Sol(E_Y)`. -/
  sound : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
    E_Y.Satisfies Empty.elim (Function.uncurry y) →
      R (Cslib.Communication.Lifting.ind x y) (p.run x y)

/-- Density-restoration step for Algorithm 2 (Theorem 4.3), preserving affineness of `X`. -/
private theorem bothParity_restore_step {N ℓ : ℕ} {O : Type*}
    {R : (Fin N → Bool) → O → Prop}
    {p' : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O}
    {E_X₁ : RowReducedSystem Empty (Fin N × Fin ℓ)} {I : Finset (Fin N)}
    {a : Fin N → Fin (2 ^ ℓ)} {z₀ : Fin N → Bool}
    {E_mid : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))}
    (hfix : ∀ x ∈ aliceSubspace E_X₁, ∀ i ∈ I, x i = a i)
    (hqpiv : ∀ i ∈ I, (i, a i) ∈ E_mid.pivots)
    (hnocoll : ∀ q ∈ E_mid.pivots, q.1 ∉ I → ∀ x ∈ aliceSubspace E_X₁, x q.1 ≠ q.2)
    (hgad : ∀ x ∈ aliceSubspace E_X₁, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
      E_mid.Satisfies Empty.elim (Function.uncurry y) → ∀ i ∈ I, y i (x i) = z₀ i)
    (hsound : ∀ x ∈ aliceSubspace E_X₁, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
      E_mid.Satisfies Empty.elim (Function.uncurry y) →
        R (Cslib.Communication.Lifting.ind x y) (p'.run x y))
    (ih : ∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
        (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
        (E_Y' : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))),
      BothParityState R p' E_X' I' a' z' E_Y' →
      ∃ t : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
        ((aliceSubspace E_X').card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I'.card + t.depth) ≤
          (p'.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
            (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ t.depth) :
    ∃ t : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
      ((aliceSubspace E_X₁).card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I.card + t.depth) ≤
        (p'.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
          (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ t.depth := by
  classical
  let m : ℕ := 2 ^ ℓ
  have hmpos : 0 < m := Nat.two_pow_pos ℓ
  have hτpos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hmpos)
  obtain ⟨J, α, hJsub, hX'ne, hX'sub, hX'fix, hX'dense, hX'card⟩ :=
    Cslib.Communication.Lifting.exists_dense_agreeOn hτpos (Finset.univ \ I)
      (aliceSubspace_nonempty E_X₁)
  obtain ⟨E_X', hEX'⟩ := exists_rowReduced_agreeOn E_X₁ J α hX'ne
  let I' : Finset (Fin N) := I ∪ J
  have hdisj : Disjoint I J := Finset.disjoint_left.2 fun i hiI hiJ =>
    (Finset.mem_sdiff.1 (hJsub hiJ)).2 hiI
  have hI'card : I'.card = I.card + J.card := Finset.card_union_of_disjoint hdisj
  have hF : Finset.univ \ I' = (Finset.univ \ I) \ J := by
    ext i; simp [I', Finset.mem_sdiff, Finset.mem_union]
  let a' : Fin N → Fin (2 ^ ℓ) := fun i => if i ∈ I then a i else α i
  have hfix' : ∀ x ∈ aliceSubspace E_X', ∀ i ∈ I', x i = a' i := by
    intro x hx i hi
    rw [hEX'] at hx
    rcases Finset.mem_union.1 hi with hiI | hiJ
    · simp only [a', hiI, ↓reduceIte]
      exact hfix x (hX'sub hx) i hiI
    · have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
      simp only [a', hiI, ↓reduceIte]
      exact hX'fix x hx i hiJ
  let L : List (Fin N) := J.toList
  have hLnd : L.Nodup := Finset.nodup_toList J
  have hLlen : L.length = J.card := Finset.length_toList J
  have hLfresh : ∀ i ∈ L, (i, a' i) ∉ E_mid.pivots := by
    intro i hiL hpiv
    have hiJ : i ∈ J := Finset.mem_toList.1 hiL
    have hiI : i ∉ I := Finset.disjoint_right.1 hdisj hiJ
    obtain ⟨x₀, hx₀⟩ := aliceSubspace_nonempty E_X'
    have hxeq : x₀ i = a' i := hfix' x₀ hx₀ i (Finset.mem_union_right I hiJ)
    exact hnocoll (i, a' i) hpiv hiI x₀ (hX'sub (hEX' ▸ hx₀)) hxeq
  have hbranch : ∀ z' : Fin N → Bool, (∀ i ∈ I, z' i = z₀ i) →
      ∃ t : Cslib.DecisionTree (Fin N) O,
        (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
        ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
          (p'.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by
    intro z' hz'I
    let E' := insertIndexList E_mid a' z' L hLnd hLfresh
    have hst' : BothParityState R p' E_X' I' a' z' E' :=
      { fixed := hfix'
        dense := hF ▸ (hEX'.symm ▸ hX'dense)
        queried_pivot := fun i hi => by
          rw [pivots_insertIndexList]
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · simp only [a', hiI, ↓reduceIte]
            exact Finset.mem_union_left _ (hqpiv i hiI)
          · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
            simp [L, hiJ]
        no_collision := fun q hq hqI' x hx => by
          rw [pivots_insertIndexList] at hq
          rcases Finset.mem_union.1 hq with hqOld | hqNew
          · have hqI : q.1 ∉ I := fun h => hqI' (Finset.mem_union_left J h)
            exact hnocoll q hqOld hqI x (hX'sub (hEX' ▸ hx))
          · obtain ⟨i, hiL, rfl⟩ := Finset.mem_image.1 hqNew
            have hiJ : i ∈ J := by simpa [L] using hiL
            exact absurd (Finset.mem_union_right I hiJ) hqI'
        gadget_eq := fun x hx y hEsat i hi => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            Empty.elim (Function.uncurry y)).1 hEsat
          rcases Finset.mem_union.1 hi with hiI | hiJ
          · rw [hgad x (hX'sub (hEX' ▸ hx)) y hsat.1 i hiI, hz'I i hiI]
          · have hxi : x i = a' i := hfix' x hx i (Finset.mem_union_right I hiJ)
            rw [hxi]
            exact hsat.2 i (Finset.mem_toList.2 hiJ)
        sound := fun x hx y hEsat => by
          have hsat := (satisfies_insertIndexList_iff E_mid a' z' L hLnd hLfresh
            Empty.elim (Function.uncurry y)).1 hEsat
          exact hsound x (hX'sub (hEX' ▸ hx)) y hsat.1 }
    exact ih E_X' I' a' z' E' hst'
  let cont : (Fin N → Bool) → Cslib.DecisionTree (Fin N) O := fun z' =>
    if h : ∀ i ∈ I, z' i = z₀ i then (hbranch z' h).choose else .leaf (p'.run a' (fun _ _ => false))
  refine ⟨queryList L cont z₀, ?_, ?_⟩
  · intro z hzI
    rw [eval_queryList]
    let z' : Fin N → Bool := fun k => if k ∈ L then z k else z₀ k
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      have hiL : i ∉ L := fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
      simp [z', hiL]
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    rw [hcont]
    refine (hbranch z' hz'I).choose_spec.1 z fun i hiI' => ?_
    rcases Finset.mem_union.1 hiI' with hiI | hiJ
    · rw [hz'I i hiI, hzI i hiI]
    · simp [z', L, hiJ]
  · obtain ⟨z', hz'out, hdepth⟩ := depth_queryList L cont z₀
    have hz'I : ∀ i ∈ I, z' i = z₀ i := by
      intro i hiI
      exact hz'out i fun h => Finset.disjoint_left.1 hdisj hiI (Finset.mem_toList.1 h)
    have hcont : cont z' = (hbranch z' hz'I).choose := dite_eq_left hz'I
    have hbound := (hbranch z' hz'I).choose_spec.2
    rw [← hcont] at hbound
    rw [hdepth, hLlen]
    have hadd : I.card + (J.card + (cont z').depth) = I'.card + (cont z').depth := by omega
    rw [← hEX'] at hX'card
    rw [hadd, pow_add (Real.sqrt m)]
    calc ((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)
        ≤ (((aliceSubspace E_X').card : ℝ) * (Real.sqrt m) ^ J.card) *
            (m : ℝ) ^ (I'.card + (cont z').depth) :=
          mul_le_mul_of_nonneg_right hX'card (by positivity)
      _ = (Real.sqrt m) ^ J.card *
            (((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + (cont z').depth)) := by
          ring
      _ ≤ (Real.sqrt m) ^ J.card *
            ((p'.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ (cont z').depth) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (p'.leafCount : ℝ) * (m : ℝ) ^ N *
            ((Real.sqrt m) ^ J.card * (Real.sqrt m) ^ (cont z').depth) := by ring

/-- **Main recursive simulation for Algorithm 2 (Theorem 4.3)**:
For every `ℓ ≥ 1` (`m = 2^ℓ`), any state satisfying `BothParityState` yields a decision tree `t`
solving `R` on inputs extending `(I, z₀)` with
`|X| * m^(|I| + t.depth) ≤ p.leafCount * m^N * (√m)^t.depth`. -/
theorem bothParity_simulation {N ℓ : ℕ} {O : Type*} (hℓ : 1 ≤ ℓ)
    {R : (Fin N → Bool) → O → Prop}
    (p : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O)
    (hp : IsBothParity p) :
    ∀ (E_X : RowReducedSystem Empty (Fin N × Fin ℓ)) (I : Finset (Fin N))
      (a : Fin N → Fin (2 ^ ℓ)) (z₀ : Fin N → Bool)
      (E_Y : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))),
    BothParityState R p E_X I a z₀ E_Y →
    ∃ t : Cslib.DecisionTree (Fin N) O,
      (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
      ((aliceSubspace E_X).card : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ (I.card + t.depth) ≤
        (p.leafCount : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) ^ N *
          (Real.sqrt ((2 ^ ℓ : ℕ) : ℝ)) ^ t.depth := by
  classical
  let m : ℕ := 2 ^ ℓ
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hτgt1 : (1 : ℝ) < Real.sqrt (m : ℝ) := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (m : ℝ) := Real.sqrt_lt_sqrt (by norm_num) hm1
  induction p with
  | output o =>
    intro E_X I a z₀ E_Y st
    have hst_semi : SemiStructuredState R (.output o) (aliceSubspace E_X) I a z₀ E_Y :=
      { nonempty := aliceSubspace_nonempty E_X
        fixed := st.fixed
        dense := st.dense
        queried_pivot := st.queried_pivot
        no_collision := st.no_collision
        gadget_eq := st.gadget_eq
        sound := st.sound }
    refine ⟨.leaf o, fun z hz => lemma_4_2_leaf hst_semi hz, ?_⟩
    simp only [Cslib.DecisionTree.depth_leaf, add_zero,
      Cslib.Communication.Protocol.leafCount_output, Nat.cast_one, one_mul, pow_zero, mul_one]
    exact card_le_pow_of_fixed (aliceSubspace E_X) I a st.fixed
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro E_X I a z₀ E_Y st
    rcases hp with ⟨⟨S, c, hsend⟩, hp₀, hp₁⟩
    let e0 : LinEq Empty (Fin N × Fin ℓ) := ⟨∅, S, c⟩
    have hsend_eq : ∀ x : Fin N → Fin (2 ^ ℓ),
        send x = (e0.eval Empty.elim (aliceBitsEquiv N ℓ x) ^^ c) := by
      intro x
      have h := congrFun hsend (aliceBitsEquiv N ℓ x)
      simpa [e0, LinEq.eval_def] using h
    by_cases hred : (E_X.reduce e0).yCoef.Nonempty
    · obtain ⟨r, hr⟩ := hred
      have hbranch : ∀ (b : Bool)
          (pb : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ))
            (Fin N → Fin (2 ^ ℓ) → Bool) O)
          (eb : LinEq Empty (Fin N × Fin ℓ))
          (hrb : r ∈ (E_X.reduce eb).yCoef),
          (∀ x, eb.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) → send x = b) →
          2 * pb.leafCount ≤ (Cslib.Communication.Protocol.alice send p₀ p₁).leafCount →
          (∀ x y, send x = b →
            (Cslib.Communication.Protocol.alice send p₀ p₁).run x y = pb.run x y) →
          (∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
              (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
              (E_Y' : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))),
            BothParityState R pb E_X' I' a' z' E_Y' →
            ∃ t : Cslib.DecisionTree (Fin N) O,
              (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
              ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
                (pb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) →
          ∃ t : Cslib.DecisionTree (Fin N) O,
            (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
            ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + t.depth) ≤
              ((Cslib.Communication.Protocol.alice send p₀ p₁).leafCount : ℝ) * (m : ℝ) ^ N *
                (Real.sqrt m) ^ t.depth := by
        intro b pb eb hrb heb hleaf hrun ihb
        let E_X₁ := E_X.insertEq eb r hrb
        have hsub : aliceSubspace E_X₁ ⊆ aliceSubspace E_X := by
          intro x hx
          simp only [aliceSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ((E_X.satisfies_insertEq_iff eb r hrb Empty.elim _).1 hx).1
        have hcard : ((aliceSubspace E_X).card : ℝ) = 2 * ((aliceSubspace E_X₁).card : ℝ) := by
          exact_mod_cast card_aliceSubspace_insertEq E_X eb r hrb
        obtain ⟨t, hsol, hbd⟩ := bothParity_restore_step (p' := pb) (E_X₁ := E_X₁) (E_mid := E_Y)
          (fun x hx => st.fixed x (hsub hx))
          st.queried_pivot
          (fun q hq hqI x hx => st.no_collision q hq hqI x (hsub hx))
          (fun x hx => st.gadget_eq x (hsub hx))
          (fun x hx y hEsat => by
            have hsat := (E_X.satisfies_insertEq_iff eb r hrb Empty.elim
              (aliceBitsEquiv N ℓ x)).1 (Finset.mem_filter.1 hx).2
            have h := st.sound x (hsub hx) y hEsat
            rwa [hrun x y (heb x hsat.2)] at h)
          ihb
        refine ⟨t, hsol, ?_⟩
        have hleafR : (2 : ℝ) * (pb.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.alice send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast hleaf
        calc ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + t.depth)
            = 2 * (((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I.card + t.depth)) := by
              rw [hcard]; ring
          _ ≤ 2 * ((pb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) :=
              mul_le_mul_of_nonneg_left hbd (by norm_num)
          _ = (2 * (pb.leafCount : ℝ)) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by ring
          _ ≤ ((Cslib.Communication.Protocol.alice send p₀ p₁).leafCount : ℝ) * (m : ℝ) ^ N *
                (Real.sqrt m) ^ t.depth := by
              gcongr
      rcases le_total p₀.leafCount p₁.leafCount with hle | hle
      · refine hbranch false p₀ e0 hr
          (fun x hx => by
            rw [LinEq.satisfies_iff] at hx
            rw [hsend_eq x, hx]; cases c <;> rfl)
          (by simp [Cslib.Communication.Protocol.leafCount_alice]; omega)
          (fun x y hx => by simp [hx])
          (ih₀ hp₀)
      · have hr_neg : r ∈ (E_X.reduce e0.neg).yCoef := by simpa using hr
        refine hbranch true p₁ e0.neg hr_neg
          (fun x hx => by
            rw [LinEq.satisfies_iff, LinEq.eval_neg, LinEq.rhs_neg] at hx
            rw [hsend_eq x, hx]; cases c <;> rfl)
          (by simp [Cslib.Communication.Protocol.leafCount_alice]; omega)
          (fun x y hx => by simp [hx])
          (ih₁ hp₁)
    · rw [Finset.not_nonempty_iff_eq_empty] at hred
      let b₀ : Bool := (E_X.reduce e0).rhs
      have hconst : ∀ x ∈ aliceSubspace E_X, send x = b₀ := by
        intro x hx
        have hEsat : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) := (Finset.mem_filter.1 hx).2
        have hev := E_X.eval_eq_of_yCoef_reduce_eq_empty e0 hred hEsat
        rw [hsend_eq x, hev]
        have hx0 : (E_X.reduce e0).xCoef = ∅ := Finset.eq_empty_of_isEmpty _
        rw [hx0, Cslib.parityOn_empty, Bool.false_xor]
        change ((E_X.reduce e0).rhs ^^ c ^^ c) = (E_X.reduce e0).rhs
        cases (E_X.reduce e0).rhs <;> cases c <;> rfl
      cases hb₀ : b₀
      · have hst₀ : BothParityState R p₀ E_X I a z₀ E_Y :=
          { fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsx : send x = false := (hconst x hx).trans hb₀
              simpa [hsx] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₀ hp₀ E_X I a z₀ E_Y hst₀
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hleaf : (p₀.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.alice send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast (by simp : p₀.leafCount ≤ p₀.leafCount + p₁.leafCount)
        gcongr
      · have hst₁ : BothParityState R p₁ E_X I a z₀ E_Y :=
          { fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsx : send x = true := (hconst x hx).trans hb₀
              simpa [hsx] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₁ hp₁ E_X I a z₀ E_Y hst₁
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hleaf : (p₁.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.alice send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast (by simp : p₁.leafCount ≤ p₀.leafCount + p₁.leafCount)
        gcongr
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro E_X I a z₀ E_Y st
    rcases hp with ⟨⟨S, c, hsend⟩, hp₀, hp₁⟩
    let e0 : LinEq Empty (Fin N × Fin (2 ^ ℓ)) := ⟨∅, S, c⟩
    have hsend_eq : ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
        send y = (e0.eval Empty.elim (Function.uncurry y) ^^ c) := by
      intro y
      have h := congrFun hsend (Function.uncurry y)
      simpa [e0, LinEq.eval_def, Function.curry_uncurry] using h
    by_cases hred : (E_Y.reduce e0).yCoef.Nonempty
    · obtain ⟨q, hq⟩ := hred
      have hbob_branch : ∀ (b : Bool)
          (pb : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ))
            (Fin N → Fin (2 ^ ℓ) → Bool) O)
          (eb : LinEq Empty (Fin N × Fin (2 ^ ℓ)))
          (hqb : q ∈ (E_Y.reduce eb).yCoef),
          (∀ y, eb.Satisfies Empty.elim (Function.uncurry y) → send y = b) →
          2 * pb.leafCount ≤ (Cslib.Communication.Protocol.bob send p₀ p₁).leafCount →
          (∀ x y, send y = b →
            (Cslib.Communication.Protocol.bob send p₀ p₁).run x y = pb.run x y) →
          (∀ (E_X' : RowReducedSystem Empty (Fin N × Fin ℓ)) (I' : Finset (Fin N))
              (a' : Fin N → Fin (2 ^ ℓ)) (z' : Fin N → Bool)
              (E_Y' : RowReducedSystem Empty (Fin N × Fin (2 ^ ℓ))),
            BothParityState R pb E_X' I' a' z' E_Y' →
            ∃ t : Cslib.DecisionTree (Fin N) O,
              (∀ z : Fin N → Bool, (∀ i ∈ I', z i = z' i) → R z (t.eval z)) ∧
              ((aliceSubspace E_X').card : ℝ) * (m : ℝ) ^ (I'.card + t.depth) ≤
                (pb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) →
          ∃ t : Cslib.DecisionTree (Fin N) O,
            (∀ z : Fin N → Bool, (∀ i ∈ I, z i = z₀ i) → R z (t.eval z)) ∧
            ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + t.depth) ≤
              ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) * (m : ℝ) ^ N *
                (Real.sqrt m) ^ t.depth := by
        intro b pb eb hqb heb hleaf hrun ihb
        let E_Y₁ := E_Y.insertEq eb q hqb
        have hsound₁ : ∀ x ∈ aliceSubspace E_X, ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
            E_Y₁.Satisfies Empty.elim (Function.uncurry y) →
              R (Cslib.Communication.Lifting.ind x y) (pb.run x y) := by
          intro x hx y hEsat
          have ⟨hE, heb_sat⟩ :=
            (E_Y.satisfies_insertEq_iff eb q hqb Empty.elim (Function.uncurry y)).1 hEsat
          have h := st.sound x hx y hE
          rwa [hrun x y (heb y heb_sat)] at h
        have hleafR : (2 : ℝ) * (pb.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast hleaf
        by_cases hqI : q.1 ∈ I
        · have hst₁ : BothParityState R pb E_X I a z₀ E_Y₁ :=
            { fixed := st.fixed
              dense := st.dense
              queried_pivot := fun i hi =>
                E_Y.pivots_subset_insertEq eb q hqb (st.queried_pivot i hi)
              no_collision := fun r hr hrI x hx => by
                rw [RowReducedSystem.pivots_insertEq] at hr
                rcases Finset.mem_insert.1 hr with rfl | hrOld
                · exact absurd hqI hrI
                · exact st.no_collision r hrOld hrI x hx
              gadget_eq := fun x hx y hEsat =>
                st.gadget_eq x hx y
                  ((E_Y.satisfies_insertEq_iff eb q hqb Empty.elim (Function.uncurry y)).1 hEsat).1
              sound := hsound₁ }
          obtain ⟨t, hsol, hbd⟩ := ihb E_X I a z₀ E_Y₁ hst₁
          refine ⟨t, hsol, hbd.trans ?_⟩
          have hle1 : (pb.leafCount : ℝ) ≤
              ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) := by linarith
          gcongr
        · have hex : ∃ x₀ ∈ aliceSubspace E_X, x₀ q.1 ≠ q.2 := by
            by_contra hall
            push Not at hall
            have hsub : ({q.1} : Finset (Fin N)) ⊆ Finset.univ \ I :=
              Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hqI⟩)
            have hdense := st.dense {q.1} hsub (Finset.singleton_nonempty q.1) (fun _ => q.2)
            have hfilt : ((aliceSubspace E_X).filter fun x => ∀ i ∈ ({q.1} : Finset (Fin N)),
                x i = q.2) = aliceSubspace E_X := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq]
              exact ⟨fun h => h.1, fun hx => ⟨hx, hall x hx⟩⟩
            rw [hfilt, Finset.card_singleton, pow_one] at hdense
            have hXpos : (0 : ℝ) < (aliceSubspace E_X).card :=
              Nat.cast_pos.2 (aliceSubspace_nonempty E_X).card_pos
            nlinarith
          obtain ⟨x₀, hx₀, hx₀ne⟩ := hex
          have hex_bit : ∃ r : Fin ℓ, indexBit (x₀ q.1) r ≠ indexBit q.2 r := by
            by_contra hEq
            push Not at hEq
            exact hx₀ne (eq_of_forall_indexBit_eq hEq)
          obtain ⟨r, hrne⟩ := hex_bit
          let ebit : LinEq Empty (Fin N × Fin ℓ) := LinEq.singleY (q.1, r) (!indexBit q.2 r)
          have hx₀bit : ebit.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) := by
            rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply]
            cases h1 : indexBit (x₀ q.1) r <;> cases h2 : indexBit q.2 r <;> simp_all
          have hstep_EX : ∃ E_X₁ : RowReducedSystem Empty (Fin N × Fin ℓ),
              aliceSubspace E_X₁ ⊆ aliceSubspace E_X ∧
              ((aliceSubspace E_X).card : ℝ) ≤ 2 * ((aliceSubspace E_X₁).card : ℝ) ∧
              ∀ x ∈ aliceSubspace E_X₁, x q.1 ≠ q.2 := by
            by_cases hredX : (E_X.reduce ebit).yCoef.Nonempty
            · obtain ⟨pbit, hpbit⟩ := hredX
              let E_X₁ := E_X.insertEq ebit pbit hpbit
              refine ⟨E_X₁, ?_, ?_, ?_⟩
              · intro x hx
                simp only [aliceSubspace, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact ((E_X.satisfies_insertEq_iff ebit pbit hpbit Empty.elim _).1 hx).1
              · have hcard := card_aliceSubspace_insertEq E_X ebit pbit hpbit
                exact_mod_cast hcard.le
              · intro x hx hxq
                have hsat := ((E_X.satisfies_insertEq_iff ebit pbit hpbit Empty.elim _).1
                  (Finset.mem_filter.1 hx).2).2
                rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hxq] at hsat
                cases indexBit q.2 r <;> simp at hsat
            · rw [Finset.not_nonempty_iff_eq_empty] at hredX
              have hnn : (0 : ℝ) ≤ (aliceSubspace E_X).card := by positivity
              refine ⟨E_X, Finset.Subset.refl _, by linarith, fun x hx hxq => ?_⟩
              have hE₀ : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x₀) :=
                (Finset.mem_filter.1 hx₀).2
              have hEx : E_X.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) :=
                (Finset.mem_filter.1 hx).2
              have h1 := E_X.eval_eq_of_yCoef_reduce_eq_empty ebit hredX hE₀
              have h2 := E_X.eval_eq_of_yCoef_reduce_eq_empty ebit hredX hEx
              have hsatx : ebit.Satisfies Empty.elim (aliceBitsEquiv N ℓ x) := by
                rw [LinEq.satisfies_iff] at hx₀bit ⊢
                rw [h2, ← h1, hx₀bit]
              rw [LinEq.satisfies_singleY, aliceBitsEquiv_apply, hxq] at hsatx
              cases indexBit q.2 r <;> simp at hsatx
          obtain ⟨E_X₁, hsubX, hcardX, havoid⟩ := hstep_EX
          obtain ⟨t, hsol, hbd⟩ := bothParity_restore_step (p' := pb) (E_X₁ := E_X₁) (E_mid := E_Y₁)
            (fun x hx => st.fixed x (hsubX hx))
            (fun i hi => E_Y.pivots_subset_insertEq eb q hqb (st.queried_pivot i hi))
            (fun r' hr' hr'I x hx => by
              rw [RowReducedSystem.pivots_insertEq] at hr'
              rcases Finset.mem_insert.1 hr' with rfl | hrOld
              · exact havoid x hx
              · exact st.no_collision r' hrOld hr'I x (hsubX hx))
            (fun x hx y hEsat =>
              st.gadget_eq x (hsubX hx) y
                ((E_Y.satisfies_insertEq_iff eb q hqb Empty.elim (Function.uncurry y)).1 hEsat).1)
            (fun x hx => hsound₁ x (hsubX hx))
            ihb
          refine ⟨t, hsol, ?_⟩
          calc ((aliceSubspace E_X).card : ℝ) * (m : ℝ) ^ (I.card + t.depth)
              ≤ (2 * ((aliceSubspace E_X₁).card : ℝ)) * (m : ℝ) ^ (I.card + t.depth) :=
                mul_le_mul_of_nonneg_right hcardX (by positivity)
            _ = 2 * (((aliceSubspace E_X₁).card : ℝ) * (m : ℝ) ^ (I.card + t.depth)) := by ring
            _ ≤ 2 * ((pb.leafCount : ℝ) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth) :=
                mul_le_mul_of_nonneg_left hbd (by norm_num)
            _ = (2 * (pb.leafCount : ℝ)) * (m : ℝ) ^ N * (Real.sqrt m) ^ t.depth := by ring
            _ ≤ ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) * (m : ℝ) ^ N *
                  (Real.sqrt m) ^ t.depth := by
                gcongr
      rcases le_total p₀.leafCount p₁.leafCount with hle | hle
      · refine hbob_branch false p₀ e0 hq
          (fun y hy => by
            rw [LinEq.satisfies_iff] at hy
            rw [hsend_eq y, hy]; cases c <;> rfl)
          (by simp [Cslib.Communication.Protocol.leafCount_bob]; omega)
          (fun x y hy => by simp [hy])
          (ih₀ hp₀)
      · have hq_neg : q ∈ (E_Y.reduce e0.neg).yCoef := by simpa using hq
        refine hbob_branch true p₁ e0.neg hq_neg
          (fun y hy => by
            rw [LinEq.satisfies_iff, LinEq.eval_neg, LinEq.rhs_neg] at hy
            rw [hsend_eq y, hy]; cases c <;> rfl)
          (by simp [Cslib.Communication.Protocol.leafCount_bob]; omega)
          (fun x y hy => by simp [hy])
          (ih₁ hp₁)
    · rw [Finset.not_nonempty_iff_eq_empty] at hred
      let b₀ : Bool := (E_Y.reduce e0).rhs
      have hconst : ∀ y : Fin N → Fin (2 ^ ℓ) → Bool,
          E_Y.Satisfies Empty.elim (Function.uncurry y) → send y = b₀ := by
        intro y hEsat
        have hev := E_Y.eval_eq_of_yCoef_reduce_eq_empty e0 hred hEsat
        rw [hsend_eq y, hev]
        have hx0 : (E_Y.reduce e0).xCoef = ∅ := Finset.eq_empty_of_isEmpty _
        rw [hx0, Cslib.parityOn_empty, Bool.false_xor]
        change ((E_Y.reduce e0).rhs ^^ c ^^ c) = (E_Y.reduce e0).rhs
        cases (E_Y.reduce e0).rhs <;> cases c <;> rfl
      cases hb₀ : b₀
      · have hst₀ : BothParityState R p₀ E_X I a z₀ E_Y :=
          { fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsy : send y = false := (hconst y hEsat).trans hb₀
              simpa [hsy] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₀ hp₀ E_X I a z₀ E_Y hst₀
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hleaf : (p₀.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast (by simp : p₀.leafCount ≤ p₀.leafCount + p₁.leafCount)
        gcongr
      · have hst₁ : BothParityState R p₁ E_X I a z₀ E_Y :=
          { fixed := st.fixed
            dense := st.dense
            queried_pivot := st.queried_pivot
            no_collision := st.no_collision
            gadget_eq := st.gadget_eq
            sound := fun x hx y hEsat => by
              have h := st.sound x hx y hEsat
              have hsy : send y = true := (hconst y hEsat).trans hb₀
              simpa [hsy] using h }
        obtain ⟨t, hsol, hbd⟩ := ih₁ hp₁ E_X I a z₀ E_Y hst₁
        refine ⟨t, hsol, hbd.trans ?_⟩
        have hleaf : (p₁.leafCount : ℝ) ≤
            ((Cslib.Communication.Protocol.bob send p₀ p₁).leafCount : ℝ) := by
          exact_mod_cast (by simp : p₁.leafCount ≤ p₀.leafCount + p₁.leafCount)
        gcongr

/-- **Theorem 4.3 (relation form)** (`lipics-itcs-2023-14`, Theorem 4.3):
For every `ℓ ≥ 1` (`m = 2 ^ ℓ ≥ 2`), any `(⊕, ⊕)`-protocol `P` solving `R ∘ IND_m^N` yields a
decision tree `T` solving `R` such that `(2 ^ ℓ) ^ T.depth ≤ P.leafCount ^ 2` and
`T.depth ≤ 2 * log_{2^ℓ}(P.leafCount)`. -/
theorem theorem_4_3_rel {N ℓ : ℕ} {O : Type*} (hℓ : 1 ≤ ℓ)
    (R : (Fin N → Bool) → O → Prop)
    (P : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O)
    (hP : IsBothParity P)
    (hsolve : P.Solves (Cslib.Communication.Lifting.lift R) Set.univ Set.univ) :
    ∃ T : Cslib.DecisionTree (Fin N) O,
      DecisionTreeSolves T R ∧
      (2 ^ ℓ) ^ T.depth ≤ P.leafCount ^ 2 ∧
      (T.depth : ℝ) ≤ 2 * Real.logb ((2 ^ ℓ : ℕ) : ℝ) (P.leafCount : ℝ) := by
  let m : ℕ := 2 ^ ℓ
  have hmpos : 0 < m := Nat.two_pow_pos ℓ
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  have hsub_univ : aliceSubspace (N := N) (ℓ := ℓ) RowReducedSystem.empty = Finset.univ := by
    ext x; simp [aliceSubspace]
  have hst0 : BothParityState R P RowReducedSystem.empty ∅ (fun _ => ⟨0, hmpos⟩) (fun _ => false)
      RowReducedSystem.empty :=
    { fixed := fun _ _ _ hi => absurd hi (Finset.notMem_empty _)
      dense := by
        rw [hsub_univ]
        exact isDense_univ_sqrt (by omega) (Finset.univ \ ∅)
      queried_pivot := fun _ hi => absurd hi (Finset.notMem_empty _)
      no_collision := fun _ hq => by simp at hq
      gadget_eq := fun _ _ _ _ _ hi => absurd hi (Finset.notMem_empty _)
      sound := fun x _ y _ => hsolve x (Set.mem_univ _) y (Set.mem_univ _) }
  obtain ⟨T, hsol, hbd⟩ := bothParity_simulation hℓ P hP _ ∅ _ _ _ hst0
  have hcard_univ : ((aliceSubspace (N := N) (ℓ := ℓ) RowReducedSystem.empty).card : ℝ) =
      (m : ℝ) ^ N := by
    rw [hsub_univ]; simp [m]
  rw [hcard_univ, Finset.card_empty, zero_add] at hbd
  have hpow_real : (m : ℝ) ^ T.depth ≤ (P.leafCount : ℝ) ^ 2 :=
    pow_le_sq_of_mul_pow_le hmpos hbd
  have hpow_nat : m ^ T.depth ≤ P.leafCount ^ 2 := by exact_mod_cast hpow_real
  have hlog : (T.depth : ℝ) ≤ 2 * Real.logb (m : ℝ) (P.leafCount : ℝ) := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hLpos : (0 : ℝ) < (P.leafCount : ℝ) := by
      exact_mod_cast Cslib.Communication.Protocol.leafCount_pos P
    have hlog_le := Real.logb_le_logb_of_le (b := (m : ℝ)) hm1 (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_self_eq_one hm1, mul_one, Real.logb_pow, Nat.cast_ofNat] at hlog_le
    exact hlog_le
  exact ⟨T, fun z => hsol z (fun _ hi => absurd hi (Finset.notMem_empty _)), hpow_nat, hlog⟩

/-- **Theorem 4.3 (function form)** (`lipics-itcs-2023-14`, Theorem 4.3):
For every `ℓ ≥ 1` (`m = 2 ^ ℓ`) and function `f : (Fin N → Bool) → O`, every `(⊕, ⊕)`-protocol
`P` computing `f ∘ IND_m^N` satisfies
`C^{dt}(f) ≤ 2 * log_{2^ℓ}(P.leafCount)`. -/
theorem theorem_4_3_fun {N ℓ : ℕ} {O : Type*} (hℓ : 1 ≤ ℓ)
    (f : (Fin N → Bool) → O)
    (P : Cslib.Communication.Protocol (Fin N → Fin (2 ^ ℓ)) (Fin N → Fin (2 ^ ℓ) → Bool) O)
    (hP : IsBothParity P)
    (hcomp : ∀ x y, P.run x y = f (Cslib.Communication.Lifting.ind x y)) :
    (Cslib.DecisionTree.complexity f : ℝ) ≤
      2 * Real.logb ((2 ^ ℓ : ℕ) : ℝ) (P.leafCount : ℝ) := by
  obtain ⟨T, hsol, _, hlog⟩ :=
    theorem_4_3_rel hℓ (fun z o => o = f z) P hP (fun x _ y _ => hcomp x y)
  have hle : (Cslib.DecisionTree.complexity f : ℝ) ≤ (T.depth : ℝ) :=
    Nat.cast_le.2 (Cslib.DecisionTree.complexity_le_depth hsol)
  exact hle.trans hlog

end

end Papers.lipics_itcs_2023_14
