module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11634.Defs

import PaperLib.SetTheory.Cardinal.FiniteDivision
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# Type-Level Results on Shoe Division, Sock Division, Sock Bundles, and Divisibility

Type-level theorems and reductions from Patrick Lutz, *"Conway and Doyle Can Divide by Three,
But I Can't"* (`arXiv:2309.11634`, DOI `10.1007/s00283-023-10296-0`):

- **Theorem 1 (`shoeDivision`)**: `ShoeDivision n` holds for every `n ≥ 1` (by choice-free
  Lindenbaum–Tarski / Conway–Doyle / Doyle–Qiu finite cardinal division).
- **Sock division by `1` (`sockDivision_one`)**: `SockDivision 1` holds unconditionally.
- **Theorem 2 reduction (`sockDivision_imp_countableChoiceForSize`)**: for `n ≥ 1` (in particular
  `n > 1`), `SockDivision n` implies `CountableChoiceForSize n` via the row/column grid
  construction on `⋃ i, A i × Fin n` and lexicographical choice on `ℕ × Fin n`.
- **Theorem 3 (`sockDivision_iff_mulEqRepeatedAdd`)**: for `n ≥ 1`, `SockDivision n` holds if
  and only if `MulEqRepeatedAdd n` holds.
- **Sock geometry (`sockBundle_trivializable_of_linearOrder`)**: under `SockDivision n`, every
  `n`-sock bundle over a linearly ordered base space `A` is trivializable.
- **Divisibility (`IsStronglyDivisible.isWeaklyDivisible`,
  `mulEqRepeatedAdd_imp_strongIffWeakDivisible`, `sockDivision_imp_strongIffWeakDivisible`)**:
  strong divisibility implies weak divisibility, and `SockDivision n` implies their equivalence.
- **Benchmarks**: `countableChoiceForSize_one`, `not_sockDivision_zero`, and
  `not_countableChoiceForSize_zero`.

## Source correspondence

- `conway_dividing.tex`:
  - Theorem 1 (`thm-shoe_division`, lines 55–82): `shoeDivision`, `shoeDivision_embedding`.
  - §2 (line 109): `sockDivision_one`.
  - Theorem 2 proof (`thm-sock_division`, lines 116–153):
    `sockDivision_imp_countableChoiceForSize`.
  - Theorem 3 (`thm-sock_multiplication`, lines 196–216):
    `mulEqRepeatedAdd_imp_sockDivision`, `sockDivision_imp_mulEqRepeatedAdd`,
    `sockDivision_iff_mulEqRepeatedAdd`.
  - §3 Sock Geometry (line 254): `sockBundle_trivializable_of_linearOrder`.
  - §3 Sock Division and Divisibility (lines 262–268):
    `IsStronglyDivisible.isWeaklyDivisible`, `mulEqRepeatedAdd_imp_strongIffWeakDivisible`,
    `sockDivision_imp_strongIffWeakDivisible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11634

open Function

universe u

/-! ### 1. Shoe Division (Theorem 1) and `n = 1` Sock Division -/

/-- **Theorem 1** (`thm-shoe_division` in Lutz 2023): shoe division by `n` holds for every `n ≥ 1`
(by choice-free Lindenbaum–Tarski / Conway–Doyle / Doyle–Qiu finite cardinal division). -/
theorem shoeDivision {n : ℕ} (hn : 1 ≤ n) : ShoeDivision.{u} n := fun A B ⟨e⟩ ↦
  Equiv.fin_mul_cancel hn
    ⟨(Equiv.prodComm (Fin n) A).trans (e.trans (Equiv.prodComm B (Fin n)))⟩

/-- Embedding form of Theorem 1 via `Function.Embedding.fin_mul_cancel`. -/
theorem shoeDivision_embedding {n : ℕ} (hn : 1 ≤ n) {A B : Type u}
    (h : Nonempty (A × Fin n ↪ B × Fin n)) : Nonempty (A ↪ B) := by
  obtain ⟨f⟩ := h
  exact Function.Embedding.fin_mul_cancel hn
    ⟨((Equiv.prodComm (Fin n) A).toEmbedding.trans f).trans
      (Equiv.prodComm B (Fin n)).toEmbedding⟩

private noncomputable def totalEquivBaseOfOne {A : Type u} (X : SockBundle.{u} 1 A) :
    X.TotalSpace ≃ A where
  toFun := X.proj
  invFun a :=
    let e := Classical.choice (X.fiber_card a)
    ⟨(e.symm 0).1, Set.mem_iUnion.mpr ⟨a, (e.symm 0).2⟩⟩
  left_inv x := by
    let a := X.proj x
    let e := Classical.choice (X.fiber_card a)
    have hx : x.1 ∈ X.fiber a := X.mem_fiber_proj x
    have h0 : e ⟨x.1, hx⟩ = 0 := Subsingleton.elim _ _
    have hEq : (⟨x.1, hx⟩ : X.fiber a) = e.symm 0 := e.eq_symm_apply.mpr h0
    refine Subtype.ext ?_
    dsimp only
    exact congrArg Subtype.val hEq.symm
  right_inv a := by
    let e := Classical.choice (X.fiber_card a)
    exact X.proj_eq_iff.mpr (e.symm 0).2

/-- Unconditional sock division by `1`: when fibers have size `1`, projection `X.proj` gives a
canonical bijection `X.TotalSpace ≃ A`. -/
theorem sockDivision_one : SockDivision.{u} 1 := fun X Y ⟨e⟩ ↦
  ⟨(totalEquivBaseOfOne X).symm.trans (e.trans (totalEquivBaseOfOne Y))⟩

/-! ### 2. Row/Column Grid Reduction from Sock Division to Countable Choice (Theorem 2) -/

private def seqRowBundle (n : ℕ) {U : Type u} (A : ℕ → Set U) :
    SockBundle.{u} n (↥(⋃ i : ℕ, A i)) where
  Ambient := U × Fin n
  fiber x := {p : U × Fin n | p.1 = x.1}
  disjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  fiber_card x :=
    ⟨{ toFun := fun ⟨p, _⟩ ↦ p.2
       invFun := fun k ↦ ⟨(x.1, k), rfl⟩
       left_inv := fun ⟨(_, _), hp⟩ ↦ Subtype.ext (Prod.ext hp.symm rfl)
       right_inv := fun _ ↦ rfl }⟩

private def seqColBundle {U : Type u} (n : ℕ) (A : ℕ → Set U)
    (hdisj : Pairwise (Disjoint on A)) (hcard : ∀ i : ℕ, Nonempty (A i ≃ Fin n)) :
    SockBundle.{u} n (ULift.{u} ℕ × Fin n) where
  Ambient := U × Fin n
  fiber p := {q : U × Fin n | q.1 ∈ A p.1.down ∧ q.2 = p.2}
  disjoint := by
    rintro ⟨⟨i₁⟩, k₁⟩ ⟨⟨i₂⟩, k₂⟩ hne
    dsimp only [onFun]
    rw [Set.disjoint_left]
    rintro ⟨u, k⟩ ⟨hu₁, hk₁⟩ ⟨hu₂, hk₂⟩
    dsimp only at hu₁ hk₁ hu₂ hk₂
    have hi : i₁ ≠ i₂ := by
      intro hieq
      apply hne
      subst hieq
      exact Prod.ext rfl (hk₁.symm.trans hk₂)
    exact (hdisj hi).notMem_of_mem_left hu₁ hu₂
  fiber_card p := by
    obtain ⟨e⟩ := hcard p.1.down
    refine ⟨{
      toFun := fun ⟨q, hq⟩ ↦ e ⟨q.1, hq.1⟩
      invFun := fun k ↦ ⟨((e.symm k).1, p.2), ⟨(e.symm k).2, rfl⟩⟩
      left_inv := fun ⟨⟨u, k⟩, ⟨hu, hk⟩⟩ ↦ by
        have h1 : (e.symm (e ⟨u, hu⟩)).1 = u :=
          congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)
        exact Subtype.ext (Prod.ext h1 hk.symm)
      right_inv := fun k ↦ e.apply_symm_apply k }⟩

private def seqGridEquiv {U : Type u} (n : ℕ) (A : ℕ → Set U)
    (hdisj : Pairwise (Disjoint on A)) (hcard : ∀ i : ℕ, Nonempty (A i ≃ Fin n)) :
    (seqRowBundle n A).TotalSpace ≃ (seqColBundle n A hdisj hcard).TotalSpace :=
  Equiv.subtypeEquivRight fun q ↦ by
    constructor
    · rintro hq
      obtain ⟨⟨u, hu⟩, hqu⟩ := Set.mem_iUnion.mp hq
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨(ULift.up i, q.2), hqu ▸ hi, rfl⟩
    · rintro hq
      obtain ⟨⟨⟨i⟩, k⟩, hqA, hqk⟩ := Set.mem_iUnion.mp hq
      exact Set.mem_iUnion.mpr ⟨⟨q.1, Set.mem_iUnion.mpr ⟨i, hqA⟩⟩, rfl⟩

/-- **Lutz's grid reduction (Theorem 2)**: for any `n ≥ 1`, `SockDivision n` implies countable
choice for pairwise disjoint families of sets of cardinality `n`. -/
theorem sockDivision_imp_countableChoiceForSize {n : ℕ} (hn : 1 ≤ n) :
    SockDivision.{u} n → CountableChoiceForSize.{u} n := by
  classical
  intro hdiv U A hdisj hcard
  obtain ⟨f⟩ := hdiv (seqRowBundle n A) (seqColBundle n A hdisj hcard)
    ⟨seqGridEquiv n A hdisj hcard⟩
  refine ⟨fun i ↦ ?_⟩
  let ea : A i ≃ Fin n := Classical.choice (hcard i)
  let key : Fin n → ℕ ×ₗ Fin n := fun k ↦
    let x := ea.symm k
    let p := f ⟨x.1, Set.mem_iUnion.mpr ⟨i, x.2⟩⟩
    toLex (p.1.down, p.2)
  let S : Finset (ℕ ×ₗ Fin n) := Finset.univ.image key
  have hSne : S.Nonempty := ⟨key ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  let m := S.min' hSne
  have hm : m ∈ S := S.min'_mem hSne
  let k₀ : Fin n := Classical.choose (Finset.mem_image.mp hm)
  exact ea.symm k₀

/-! ### 3. Equivalence with Multiplication as Repeated Addition (Theorem 3) -/

/-- Forward direction of Theorem 3: if multiplication by `n` equals repeated addition of `n`, then
`SockDivision n` follows from `ShoeDivision n` (`n ≥ 1`). -/
theorem mulEqRepeatedAdd_imp_sockDivision {n : ℕ} (hn : 1 ≤ n) :
    MulEqRepeatedAdd.{u} n → SockDivision.{u} n := by
  intro hmul A B X Y ⟨e⟩
  obtain ⟨eX⟩ := hmul X
  obtain ⟨eY⟩ := hmul Y
  exact shoeDivision hn A B ⟨eX.symm.trans (e.trans eY)⟩

private def repeatedBundle {n : ℕ} {A : Type u} (X : SockBundle.{u} n A) :
    SockBundle.{u} n (A × Fin n) where
  Ambient := X.TotalSpace × Fin n
  fiber p := {q : X.TotalSpace × Fin n | q.1.1 ∈ X.fiber p.1 ∧ q.2 = p.2}
  disjoint := by
    rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ hne
    dsimp only [onFun]
    rw [Set.disjoint_left]
    rintro ⟨x, k⟩ ⟨hx₁, hk₁⟩ ⟨hx₂, hk₂⟩
    dsimp only at hx₁ hk₁ hx₂ hk₂
    have ha : a₁ ≠ a₂ := by
      intro haeq
      apply hne
      subst haeq
      exact Prod.ext rfl (hk₁.symm.trans hk₂)
    exact (X.disjoint ha).notMem_of_mem_left hx₁ hx₂
  fiber_card p := by
    obtain ⟨e⟩ := X.fiber_card p.1
    refine ⟨{
      toFun := fun ⟨q, hq⟩ ↦ e ⟨q.1.1, hq.1⟩
      invFun := fun k ↦
        ⟨(⟨(e.symm k).1, Set.mem_iUnion.mpr ⟨p.1, (e.symm k).2⟩⟩, p.2), ⟨(e.symm k).2, rfl⟩⟩
      left_inv := fun ⟨⟨⟨u, hu⟩, k⟩, ⟨hu', hk⟩⟩ ↦ by
        have h1 : (e.symm (e ⟨u, hu'⟩)).1 = u :=
          congrArg Subtype.val (e.symm_apply_apply ⟨u, hu'⟩)
        exact Subtype.ext (Prod.ext (Subtype.ext h1) hk.symm)
      right_inv := fun k ↦ e.apply_symm_apply k }⟩

private def repeatedBundleTotalEquiv {n : ℕ} {A : Type u} (X : SockBundle.{u} n A) :
    (SockBundle.trivial n X.TotalSpace).TotalSpace ≃ (repeatedBundle X).TotalSpace :=
  (SockBundle.trivialTotalEquiv n X.TotalSpace).trans
    { toFun := fun q ↦
        ⟨q, Set.mem_iUnion.mpr ⟨(X.proj q.1, q.2), X.mem_fiber_proj q.1, rfl⟩⟩
      invFun := fun q ↦ q.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Backward direction of Theorem 3 (`thm-sock_multiplication`): `SockDivision n` implies
multiplication by `n` equals repeated addition of `n` (via rows vs. columns on
`⋃ a, X_a × Fin n`). -/
theorem sockDivision_imp_mulEqRepeatedAdd {n : ℕ} :
    SockDivision.{u} n → MulEqRepeatedAdd.{u} n :=
  fun hdiv _ X ↦ hdiv (SockBundle.trivial n X.TotalSpace) (repeatedBundle X)
    ⟨repeatedBundleTotalEquiv X⟩

/-- **Theorem 3** (`thm-sock_multiplication` in Lutz 2023): for `n ≥ 1`, sock division by `n` is
equivalent to multiplication by `n` equaling repeated addition of `n`. -/
theorem sockDivision_iff_mulEqRepeatedAdd {n : ℕ} (hn : 1 ≤ n) :
    SockDivision.{u} n ↔ MulEqRepeatedAdd.{u} n :=
  ⟨sockDivision_imp_mulEqRepeatedAdd, mulEqRepeatedAdd_imp_sockDivision hn⟩

/-! ### 4. Sock Geometry on Linearly Ordered Base Spaces (§3) -/

/-- **Sock geometry over linearly ordered base spaces** (§3, line 254 of Lutz 2023): if
`SockDivision n` holds and `A` admits a linear order, then every `n`-sock bundle over `A` is
trivializable (by transferring the lexicographic order on `A × Fin n` onto each fiber). -/
theorem sockBundle_trivializable_of_linearOrder {n : ℕ} (hdiv : SockDivision.{u} n)
    {A : Type u} [LinearOrder A] (X : SockBundle.{u} n A) : X.Trivializable := by
  classical
  obtain ⟨e⟩ := sockDivision_imp_mulEqRepeatedAdd hdiv X
  let key : X.TotalSpace → A ×ₗ Fin n := fun x ↦ toLex (e x)
  have hkey_inj : Injective key := fun _ _ h ↦ e.injective (toLex.injective h)
  have hfiber_equiv : ∀ a : A, Nonempty (X.fiber a ≃ Fin n) := fun a ↦ by
    let ea : X.fiber a ≃ Fin n := Classical.choice (X.fiber_card a)
    let f : Fin n → A ×ₗ Fin n :=
      fun k ↦ key ⟨(ea.symm k).1, Set.mem_iUnion.mpr ⟨a, (ea.symm k).2⟩⟩
    have hf_inj : Injective f := fun k₁ k₂ h ↦ by
      have h1 := congrArg (fun z : X.TotalSpace ↦ z.1) (hkey_inj h)
      exact ea.symm.injective (Subtype.ext h1)
    let S : Finset (A ×ₗ Fin n) := Finset.univ.image f
    have hcardS : S.card = n := by
      rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ, Fintype.card_fin]
    let iso : Fin n ≃o S := S.orderIsoOfFin hcardS
    let toFin : X.fiber a → Fin n := fun y ↦
      have hy : key ⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩ ∈ S :=
        Finset.mem_image.mpr ⟨ea y, Finset.mem_univ _,
          congrArg key (Subtype.ext (congrArg (fun z : X.fiber a ↦ z.1) (ea.symm_apply_apply y)))⟩
      iso.symm ⟨key ⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩, hy⟩
    let ofFin : Fin n → X.fiber a := fun k ↦
      ea.symm (Classical.choose (Finset.mem_image.mp (iso k).2))
    refine ⟨{
      toFun := toFin
      invFun := ofFin
      left_inv := fun y ↦ by
        have hspec := (Classical.choose_spec (Finset.mem_image.mp (iso (toFin y)).2)).2
        have h1 : (iso (toFin y)).1 = key ⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩ := by
          simp only [toFin, OrderIso.apply_symm_apply]
        have h2 := congrArg (fun z : X.TotalSpace ↦ z.1) (hkey_inj (hspec.trans h1))
        exact Subtype.ext h2
      right_inv := fun k ↦ by
        have hj := (Classical.choose_spec (Finset.mem_image.mp (iso k).2)).2
        have heq : (⟨key ⟨(ofFin k).1, Set.mem_iUnion.mpr ⟨a, (ofFin k).2⟩⟩,
            Finset.mem_image.mpr ⟨ea (ofFin k), Finset.mem_univ _,
              congrArg key (Subtype.ext
                (congrArg (fun z : X.fiber a ↦ z.1) (ea.symm_apply_apply (ofFin k))))⟩⟩ :
            S) = iso k :=
          Subtype.ext hj
        exact (iso.symm_apply_eq).mpr heq }⟩
  let toTriv : X.TotalSpace → A × Fin n := fun x ↦
    (X.proj x, Classical.choice (hfiber_equiv (X.proj x)) ⟨x.1, X.mem_fiber_proj x⟩)
  let ofTriv : A × Fin n → X.TotalSpace := fun ⟨a, k⟩ ↦
    let y := (Classical.choice (hfiber_equiv a)).symm k
    ⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩
  refine SockBundle.trivializable_iff.mpr ⟨{
    toFun := toTriv
    invFun := ofTriv
    left_inv := fun x ↦ by
      dsimp only [toTriv, ofTriv]
      let epx := Classical.choice (hfiber_equiv (X.proj x))
      have h1 : (epx.symm (epx ⟨x.1, X.mem_fiber_proj x⟩)).1 = x.1 :=
        congrArg Subtype.val (epx.symm_apply_apply ⟨x.1, X.mem_fiber_proj x⟩)
      exact Subtype.ext h1
    right_inv := fun ⟨a, k⟩ ↦ by
      let y := (Classical.choice (hfiber_equiv a)).symm k
      have hp : X.proj ⟨y.1, Set.mem_iUnion.mpr ⟨a, y.2⟩⟩ = a := X.proj_eq_iff.mpr y.2
      have hcongr : ∀ {a₁ a₂ : A} (h : a₁ = a₂) {z₁ : X.fiber a₁} {z₂ : X.fiber a₂},
          z₁.1 = z₂.1 →
            Classical.choice (hfiber_equiv a₁) z₁ = Classical.choice (hfiber_equiv a₂) z₂ := by
        rintro a₁ _ rfl z₁ z₂ hz
        cases Subtype.ext hz
        rfl
      dsimp only [toTriv, ofTriv]
      refine Prod.ext hp ?_
      exact (hcongr hp rfl).trans ((Classical.choice (hfiber_equiv a)).apply_symm_apply k) },
    fun _ ↦ rfl⟩

/-! ### 5. Strong and Weak Divisibility (§3) and Sharpness Benchmarks -/

/-- Every strongly `n`-divisible set is weakly `n`-divisible (witnessed by the trivial bundle). -/
theorem IsStronglyDivisible.isWeaklyDivisible {n : ℕ} {A : Type u}
    (h : IsStronglyDivisible n A) : IsWeaklyDivisible n A := by
  obtain ⟨B, ⟨e⟩⟩ := h
  exact ⟨B, SockBundle.trivial n B, ⟨e.trans (SockBundle.trivialTotalEquiv n B).symm⟩⟩

/-- If multiplication by `n` equals repeated addition of `n`, then strong and weak divisibility
by `n` coincide. -/
theorem mulEqRepeatedAdd_imp_strongIffWeakDivisible {n : ℕ} :
    MulEqRepeatedAdd.{u} n → StrongIffWeakDivisible.{u} n := by
  intro hmul A
  refine ⟨IsStronglyDivisible.isWeaklyDivisible, ?_⟩
  rintro ⟨B, X, ⟨e⟩⟩
  obtain ⟨eX⟩ := hmul X
  exact ⟨B, ⟨e.trans eX⟩⟩

/-- `SockDivision n` implies equivalence of strong and weak divisibility by `n`. -/
theorem sockDivision_imp_strongIffWeakDivisible {n : ℕ} :
    SockDivision.{u} n → StrongIffWeakDivisible.{u} n :=
  fun hdiv ↦ mulEqRepeatedAdd_imp_strongIffWeakDivisible (sockDivision_imp_mulEqRepeatedAdd hdiv)

/-- Positive benchmark: countable choice for disjoint families of size `1` holds unconditionally. -/
theorem countableChoiceForSize_one : CountableChoiceForSize.{u} 1 := by
  intro U A hdisj hcard
  exact (sockDivision_imp_countableChoiceForSize (le_refl 1) sockDivision_one) A hdisj hcard

/-- Negative sharpness benchmark: sock division fails at `n = 0`. -/
theorem not_sockDivision_zero : ¬ SockDivision.{u} 0 := by
  intro h
  have e0 : (PUnit.{u + 1} × Fin 0) ≃ (PEmpty.{u + 1} × Fin 0) :=
    { toFun := fun x ↦ Fin.elim0 x.2
      invFun := fun y ↦ Fin.elim0 y.2
      left_inv := fun x ↦ Fin.elim0 x.2
      right_inv := fun y ↦ Fin.elim0 y.2 }
  have e : (SockBundle.trivial 0 PUnit.{u + 1}).TotalSpace ≃
      (SockBundle.trivial 0 PEmpty.{u + 1}).TotalSpace :=
    (SockBundle.trivialTotalEquiv 0 PUnit.{u + 1}).trans
      (e0.trans (SockBundle.trivialTotalEquiv 0 PEmpty.{u + 1}).symm)
  obtain ⟨e'⟩ := h (SockBundle.trivial 0 PUnit.{u + 1}) (SockBundle.trivial 0 PEmpty.{u + 1}) ⟨e⟩
  exact PEmpty.elim (e' PUnit.unit)

/-- Negative sharpness benchmark: countable choice for disjoint families of size `0` fails. -/
theorem not_countableChoiceForSize_zero : ¬ CountableChoiceForSize.{u} 0 := by
  intro h
  let A : ℕ → Set PEmpty.{u + 1} := fun _ ↦ ∅
  have hdisj : Pairwise (Disjoint on A) := fun _ _ _ ↦ disjoint_bot_left
  have hcard : ∀ i : ℕ, Nonempty (A i ≃ Fin 0) := fun _ ↦
    ⟨{ toFun := fun x ↦ PEmpty.elim x.1
       invFun := fun k ↦ Fin.elim0 k
       left_inv := fun x ↦ PEmpty.elim x.1
       right_inv := fun k ↦ Fin.elim0 k }⟩
  obtain ⟨f⟩ := h A hdisj hcard
  exact PEmpty.elim (f 0).1

end Papers.arxiv_2309_11634

end
