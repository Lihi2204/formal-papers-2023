module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Nagy, Csaba Tóth, "On a
   probabilistic problem on finite semigroups", arXiv:2310.10281,
   https://arxiv.org/abs/2310.10281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10281.Constructions

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# Classification of Medial and Right Commutative Semigroups with Index-Two Right Regular Kernel

This module formalizes the main theorems and corollaries of Section 3 of Attila Nagy and Csaba
Tóth, *"On a probabilistic problem on finite semigroups"* (`arXiv:2310.10281`):

- **Theorem 3.5**: `medial_natCard_rightRegKernel_eq_two_iff` proves that a
  semigroup $S$ is medial with $\lvert S / \theta_S \rvert = 2$ if and only if $S$ is isomorphic
  to a semigroup given by Construction 3.1, Construction 3.2, Construction 3.3, or
  Construction 3.4.
- **Corollary 3.6**: `rightCommutative_natCard_rightRegKernel_eq_two_iff`
  proves that a semigroup $S$ is right commutative with $\lvert S / \theta_S \rvert = 2$ if and
  only if $S$ is isomorphic to a semigroup given by Construction 3.1, Construction 3.2, or
  Construction 3.3.
- **Theorem 3.7**: `finite_medial_rightRegProb_eq_half_iff` proves that a
  finite semigroup $S$ is medial with $\lvert S / \theta_S \rvert = 2$ and
  $P_{\theta_S}(S) = \frac{1}{2}$ if and only if $S$ is isomorphic to a semigroup from
  Constructions 3.1–3.4 with $\lvert A \rvert = \lvert B \rvert < \infty$.
- **Corollary 3.8**: `finite_rightCommutative_rightRegProb_eq_half_iff` proves the analogous
  characterization for finite right commutative semigroups with $\lvert S / \theta_S \rvert = 2$
  and $P_{\theta_S}(S) = \frac{1}{2}$ via Constructions 3.1–3.3 with
  $\lvert A \rvert = \lvert B \rvert < \infty$.

## Main declarations

- `IsIsoConstr1`, `IsIsoConstr2`, `IsIsoConstr3`, `IsIsoConstr4`.
- `IsIsoConstr1EqualFinite`, `IsIsoConstr2EqualFinite`, `IsIsoConstr3EqualFinite`,
  `IsIsoConstr4EqualFinite`.
- `medial_natCard_rightRegKernel_eq_two_iff`.
- `rightCommutative_natCard_rightRegKernel_eq_two_iff`.
- `finite_medial_rightRegProb_eq_half_iff`.
- `finite_rightCommutative_rightRegProb_eq_half_iff`.

## Source correspondence

- `main.tex` (`arXiv:2310.10281`):
  - : `medial_natCard_rightRegKernel_eq_two_iff`.
  - : `rightCommutative_natCard_rightRegKernel_eq_two_iff`.
  - : `finite_medial_rightRegProb_eq_half_iff`.
  - Unlabelled final corollary (`main.tex:443`):
    `finite_rightCommutative_rightRegProb_eq_half_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_10281

universe u

/-! ### Isomorphism predicates for Constructions 3.1–3.4 -/

section IsoPredicates

/-- `S` is isomorphic to a semigroup produced by Construction 3.1. -/
def IsIsoConstr1 (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : SemilatticeTwoClassAlg A B), Nonempty (S ≃* Constr1Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.2. -/
def IsIsoConstr2 (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : ZeroTwoClassAlg A B), Nonempty (S ≃* Constr2Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.3. -/
def IsIsoConstr3 (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Nonempty B)
    (c : GroupTwoClassAlg A B), Nonempty (S ≃* Constr3Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.4. -/
def IsIsoConstr4 (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : RightZeroTwoClassAlg A B), Nonempty (S ≃* Constr4Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.1 with `|A| = |B| < ∞`. -/
def IsIsoConstr1EqualFinite (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : SemilatticeTwoClassAlg A B),
    Finite A ∧ Finite B ∧ Nat.card A = Nat.card B ∧ Nonempty (S ≃* Constr1Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.2 with `|A| = |B| < ∞`. -/
def IsIsoConstr2EqualFinite (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : ZeroTwoClassAlg A B),
    Finite A ∧ Finite B ∧ Nat.card A = Nat.card B ∧ Nonempty (S ≃* Constr2Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.3 with `|A| = |B| < ∞`. -/
def IsIsoConstr3EqualFinite (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Nonempty B)
    (c : GroupTwoClassAlg A B),
    Finite A ∧ Finite B ∧ Nat.card A = Nat.card B ∧ Nonempty (S ≃* Constr3Semigroup c)

/-- `S` is isomorphic to a semigroup produced by Construction 3.4 with `|A| = |B| < ∞`. -/
def IsIsoConstr4EqualFinite (S : Type u) [Semigroup S] : Prop :=
  ∃ (A B : Type u) (_ : Semigroup A) (_ : Nonempty A) (_ : Semigroup B) (_ : Nonempty B)
    (c : RightZeroTwoClassAlg A B),
    Finite A ∧ Finite B ∧ Nat.card A = Nat.card B ∧ Nonempty (S ≃* Constr4Semigroup c)

end IsoPredicates

/-! ### Invariance under semigroup isomorphism (`MulEquiv`) -/

section Transport

private lemma isMedial_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hT : IsMedial T) : IsMedial S := by
  intro a x y b
  apply e.injective
  simp only [map_mul]
  exact hT (e a) (e x) (e y) (e b)

private lemma isRightCommutative_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hT : IsRightCommutative T) : IsRightCommutative S := by
  intro a x y
  apply e.injective
  simp only [map_mul]
  exact hT (e a) (e x) (e y)

private def rightRegKernelQuotientEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : (rightRegKernel S).Quotient ≃* (rightRegKernel T).Quotient where
  toFun q :=
    Con.liftOn q (fun a ↦ (e a : (rightRegKernel T).Quotient)) fun a b hab ↦ by
      rw [rightRegKernel_iff] at hab
      rw [Con.eq, rightRegKernel_iff]
      intro t
      have hs := congrArg e (hab (e.symm t))
      simpa only [map_mul, e.apply_symm_apply] using hs
  invFun q :=
    Con.liftOn q (fun b ↦ (e.symm b : (rightRegKernel S).Quotient)) fun a b hab ↦ by
      rw [rightRegKernel_iff] at hab
      rw [Con.eq, rightRegKernel_iff]
      intro s
      apply e.injective
      simpa only [map_mul, e.apply_symm_apply] using hab (e s)
  left_inv q := by
    induction q using Con.induction_on with
    | H a => simp [Con.liftOn_coe]
  right_inv q := by
    induction q using Con.induction_on with
    | H b => simp [Con.liftOn_coe]
  map_mul' q₁ q₂ := by
    induction q₁ using Con.induction_on with
    | H a =>
      induction q₂ using Con.induction_on with
      | H b => simp [← Con.coe_mul, Con.liftOn_coe]

private lemma natCard_rightRegKernel_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) :
    Nat.card (rightRegKernel S).Quotient = Nat.card (rightRegKernel T).Quotient :=
  Nat.card_congr (rightRegKernelQuotientEquiv e).toEquiv

private lemma rightRegProb_eq_half_of_equal_classes {S T : Type*} [Semigroup S] [Fintype S]
    [Semigroup T] (e : S ≃* T) (h2 : Nat.card (rightRegKernel T).Quotient = 2)
    (qA qB : (rightRegKernel T).Quotient) (hqne : qA ≠ qB)
    (hcardEq : Nat.card {y : T // (y : (rightRegKernel T).Quotient) = qA} =
      Nat.card {y : T // (y : (rightRegKernel T).Quotient) = qB}) :
    rightRegProb S = 1 / 2 := by
  classical
  have h2S : Nat.card (rightRegKernel S).Quotient = 2 :=
    (natCard_rightRegKernel_of_mulEquiv e).trans h2
  rw [rightRegProb_eq_half_iff_of_card_eq_two S h2S]
  have : Finite (rightRegKernel T).Quotient := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype (rightRegKernel T).Quotient := Fintype.ofFinite _
  have hfT : (Finset.univ : Finset (rightRegKernel T).Quotient).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact h2
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp hfT
  have hallT : ∀ q : (rightRegKernel T).Quotient, q = qA ∨ q = qB := by
    intro q
    have hq : q ∈ (Finset.univ : Finset (rightRegKernel T).Quotient) := Finset.mem_univ q
    have hqA : qA ∈ (Finset.univ : Finset (rightRegKernel T).Quotient) := Finset.mem_univ qA
    have hqB : qB ∈ (Finset.univ : Finset (rightRegKernel T).Quotient) := Finset.mem_univ qB
    rw [huniv] at hq hqA hqB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hqA hqB
    rcases hq with rfl | rfl <;> rcases hqA with hA | hA <;> rcases hqB with hB | hB <;>
      simp_all
  let φ := rightRegKernelQuotientEquiv e
  have hfiber : ∀ p : (rightRegKernel S).Quotient,
      Nat.card {x : S // (x : (rightRegKernel S).Quotient) = p} =
      Nat.card {y : T // (y : (rightRegKernel T).Quotient) = φ p} := by
    intro p
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨e x.1, by
          have hx : φ (x.1 : (rightRegKernel S).Quotient) =
              (e x.1 : (rightRegKernel T).Quotient) := rfl
          exact hx.symm.trans (congrArg φ x.2)⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          apply φ.injective
          have hy : φ (e.symm y.1 : (rightRegKernel S).Quotient) =
              (y.1 : (rightRegKernel T).Quotient) := by
            simp [φ, rightRegKernelQuotientEquiv, Con.liftOn_coe]
          exact hy.trans y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  intro p₁ p₂
  rw [hfiber p₁, hfiber p₂]
  rcases hallT (φ p₁) with h₁ | h₁ <;> rcases hallT (φ p₂) with h₂' | h₂' <;>
    simp [h₁, h₂', hcardEq]

end Transport

/-! ### Decomposition of a semigroup with `|S / θ_S| = 2` into two classes -/

section TwoClassDecomposition

private structure TwoClassPartition (S : Type u) [Semigroup S] where
  qA : (rightRegKernel S).Quotient
  qB : (rightRegKernel S).Quotient
  q_ne : qA ≠ qB
  q_exhaustive : ∀ q : (rightRegKernel S).Quotient, q = qA ∨ q = qB

private abbrev TwoClassPartition.ClassA {S : Type u} [Semigroup S] (P : TwoClassPartition S) :
    Type u :=
  {x : S // (x : (rightRegKernel S).Quotient) = P.qA}

private abbrev TwoClassPartition.ClassB {S : Type u} [Semigroup S] (P : TwoClassPartition S) :
    Type u :=
  {x : S // (x : (rightRegKernel S).Quotient) = P.qB}

private instance {S : Type u} [Semigroup S] (P : TwoClassPartition S) : Nonempty P.ClassA :=
  let ⟨a, ha⟩ := Quotient.exists_rep P.qA
  ⟨⟨a, ha⟩⟩

private instance {S : Type u} [Semigroup S] (P : TwoClassPartition S) : Nonempty P.ClassB :=
  let ⟨b, hb⟩ := Quotient.exists_rep P.qB
  ⟨⟨b, hb⟩⟩

private noncomputable def TwoClassPartition.sumEquiv {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) : S ≃ P.ClassA ⊕ P.ClassB :=
  let _ := Classical.decEq (rightRegKernel S).Quotient
  { toFun := fun x ↦
      if hx : (x : (rightRegKernel S).Quotient) = P.qA then
        Sum.inl ⟨x, hx⟩
      else
        Sum.inr ⟨x, (P.q_exhaustive _).resolve_left hx⟩
    invFun := fun
      | Sum.inl a => a.1
      | Sum.inr b => b.1
    left_inv := fun x ↦ by
      dsimp only
      split_ifs <;> rfl
    right_inv := fun s ↦ by
      rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
      · simp [ha]
      · have hne : (b : (rightRegKernel S).Quotient) ≠ P.qA := by
          rw [hb]
          exact P.q_ne.symm
        simp [hne] }

private lemma TwoClassPartition.sumEquiv_eq_inl {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (x : S) (hx : (x : (rightRegKernel S).Quotient) = P.qA) :
    P.sumEquiv x = Sum.inl ⟨x, hx⟩ := by
  apply P.sumEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

private lemma TwoClassPartition.sumEquiv_eq_inr {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (x : S) (hx : (x : (rightRegKernel S).Quotient) = P.qB) :
    P.sumEquiv x = Sum.inr ⟨x, hx⟩ := by
  apply P.sumEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  rfl

private lemma TwoClassPartition.eq_of_sumEquiv_eq_inl {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) {x : S} {a : P.ClassA} (h : P.sumEquiv x = Sum.inl a) :
    x = a.1 :=
  (P.sumEquiv.symm_apply_apply x).symm.trans (congrArg P.sumEquiv.symm h)

private lemma TwoClassPartition.eq_of_sumEquiv_eq_inr {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) {x : S} {b : P.ClassB} (h : P.sumEquiv x = Sum.inr b) :
    x = b.1 :=
  (P.sumEquiv.symm_apply_apply x).symm.trans (congrArg P.sumEquiv.symm h)

private lemma TwoClassPartition.classA_closed_of_mul {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qA * P.qA = P.qA) (a₁ a₂ : P.ClassA) :
    ((a₁.1 * a₂.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
  rw [Con.coe_mul, a₁.2, a₂.2, hmul]

private lemma TwoClassPartition.classB_closed_of_mul {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qB * P.qB = P.qB) (b₁ b₂ : P.ClassB) :
    ((b₁.1 * b₂.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
  rw [Con.coe_mul, b₁.2, b₂.2, hmul]

@[instance_reducible]
private def TwoClassPartition.semigroupClassA {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qA * P.qA = P.qA) : Semigroup P.ClassA where
  mul x y := ⟨x.1 * y.1, P.classA_closed_of_mul hmul x y⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

@[instance_reducible]
private def TwoClassPartition.semigroupClassB {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qB * P.qB = P.qB) : Semigroup P.ClassB where
  mul x y := ⟨x.1 * y.1, P.classB_closed_of_mul hmul x y⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

private noncomputable def TwoClassPartition.retractOfClassA {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qA * P.qA = P.qA) :
    Σ' (I : @TwoSidedIdeal P.ClassA (P.semigroupClassA hmul).toMul)
      (φ : @MulHom P.ClassA I (P.semigroupClassA hmul).toMul _),
      @IsLeftZeroSemigroup I _ ∧
        @IsZeroSemigroup (@ReesQuotient P.ClassA (P.semigroupClassA hmul) I) _ ∧
        (∀ e : I, φ e = e) := by
  have hret := thetaClass_retract_of_mul_closed P.qA (fun a b ha hb ↦ by
    rw [Con.coe_mul, ha, hb, hmul])
  exact ⟨Classical.choose hret,
    Classical.choose (Classical.choose_spec hret).2.2,
    (Classical.choose_spec hret).1,
    (Classical.choose_spec hret).2.1,
    Classical.choose_spec (Classical.choose_spec hret).2.2⟩

private noncomputable def TwoClassPartition.retractOfClassB {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (hmul : P.qB * P.qB = P.qB) :
    Σ' (I : @TwoSidedIdeal P.ClassB (P.semigroupClassB hmul).toMul)
      (φ : @MulHom P.ClassB I (P.semigroupClassB hmul).toMul _),
      @IsLeftZeroSemigroup I _ ∧
        @IsZeroSemigroup (@ReesQuotient P.ClassB (P.semigroupClassB hmul) I) _ ∧
        (∀ e : I, φ e = e) := by
  have hret := thetaClass_retract_of_mul_closed P.qB (fun a b ha hb ↦ by
    rw [Con.coe_mul, ha, hb, hmul])
  exact ⟨Classical.choose hret,
    Classical.choose (Classical.choose_spec hret).2.2,
    (Classical.choose_spec hret).1,
    (Classical.choose_spec hret).2.1,
    Classical.choose_spec (Classical.choose_spec hret).2.2⟩

private lemma TwoClassPartition.mul_eq_of_mem_classA {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (s : S) (a₁ a₂ : P.ClassA) : s * a₁.1 = s * a₂.1 :=
  ((rightRegKernel S).eq.mp (a₁.2.trans a₂.2.symm)) s

private lemma TwoClassPartition.mul_eq_of_mem_classB {S : Type u} [Semigroup S]
    (P : TwoClassPartition S) (s : S) (b₁ b₂ : P.ClassB) : s * b₁.1 = s * b₂.1 :=
  ((rightRegKernel S).eq.mp (b₁.2.trans b₂.2.symm)) s

/-! ### Four cases of the converse proof of Theorem 3.5 -/

private noncomputable def buildCase1 {S : Type u} [Semigroup S] (hmed : IsMedial S)
    (P : TwoClassPartition S)
    (hAA : P.qA * P.qA = P.qA) (hAB : P.qA * P.qB = P.qB)
    (hBA : P.qB * P.qA = P.qB) (hBB : P.qB * P.qB = P.qB) :
    Σ' (instA : Semigroup P.ClassA) (instB : Semigroup P.ClassB)
      (c : @SemilatticeTwoClassAlg P.ClassA P.ClassB instA instB),
      Nonempty (S ≃* @Constr1Semigroup P.ClassA P.ClassB instA instB c) := by
  let instA : Semigroup P.ClassA := P.semigroupClassA hAA
  let instB : Semigroup P.ClassB := P.semigroupClassB hBB
  obtain ⟨IA, φA, hIA_lz, hIA_z, hφA⟩ := P.retractOfClassA hAA
  obtain ⟨IB, φB, hIB_lz, hIB_z, hφB⟩ := P.retractOfClassB hBB
  let a₀ : P.ClassA := Classical.arbitrary P.ClassA
  let b₀ : P.ClassB := Classical.arbitrary P.ClassB
  have hprodA : ∀ a₁ a₂ : P.ClassA, a₁ * a₂ = (φA a₁ : P.ClassA) :=
    (retract_leftZero_extension_props IA hIA_lz hIA_z φA hφA).2.2
  have hprodB : ∀ b₁ b₂ : P.ClassB, b₁ * b₂ = (φB b₁ : P.ClassB) :=
    (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.2
  have hα_memB : ∀ a : P.ClassA, ((a.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro a
    rw [Con.coe_mul, a.2, b₀.2, hAB]
  let α₀ : P.ClassA → P.ClassB := fun a ↦ ⟨a.1 * b₀.1, hα_memB a⟩
  have hα_idem : ∀ a : P.ClassA, α₀ a * α₀ a = α₀ a := by
    intro a
    apply Subtype.ext
    change (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * b₀.1
    have hmem : (((b₀.1 * a.1) * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, Con.coe_mul, b₀.2, a.2, hBA, hBB]
    calc
      (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * ((b₀.1 * a.1) * b₀.1) := by simp only [mul_assoc]
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨_, hmem⟩ b₀
  have hα_in_IB : ∀ a : P.ClassA, α₀ a ∈ IB := by
    intro a
    have hid := (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.1
    have hmem : α₀ a ∈ {e : P.ClassB | IsIdempotentElem e} := hα_idem a
    rw [hid] at hmem
    exact hmem
  let α : P.ClassA →ₙ* IB :=
    { toFun := fun a ↦ ⟨α₀ a, hα_in_IB a⟩
      map_mul' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change (a₁.1 * a₂.1) * b₀.1 = (a₁.1 * b₀.1) * (a₂.1 * b₀.1)
        have hmem : ((b₀.1 * (a₂.1 * b₀.1) : S) : (rightRegKernel S).Quotient) = P.qB := by
          rw [Con.coe_mul, Con.coe_mul, b₀.2, a₂.2, hAB, hBB]
        calc
          (a₁.1 * a₂.1) * b₀.1 = a₁.1 * (a₂.1 * b₀.1) := mul_assoc _ _ _
          _ = a₁.1 * (b₀.1 * (a₂.1 * b₀.1)) :=
              P.mul_eq_of_mem_classB a₁.1 ⟨a₂.1 * b₀.1, hα_memB a₂⟩ ⟨_, hmem⟩
          _ = (a₁.1 * b₀.1) * (a₂.1 * b₀.1) := by simp only [mul_assoc] }
  have hβ_memB : ∀ b : P.ClassB, ((b.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro b
    rw [Con.coe_mul, b.2, a₀.2, hBA]
  let e₀ : IA := ⟨Classical.choose IA.nonempty, Classical.choose_spec IA.nonempty⟩
  let β : P.ClassB →ₙ* P.ClassB :=
    { toFun := fun b ↦ ⟨b.1 * a₀.1, hβ_memB b⟩
      map_mul' := fun b₁ b₂ ↦ by
        apply Subtype.ext
        change (b₁.1 * b₂.1) * a₀.1 = (b₁.1 * a₀.1) * (b₂.1 * a₀.1)
        have hee : e₀.1.1 * e₀.1.1 = e₀.1.1 :=
          congrArg Subtype.val (congrArg Subtype.val (hIA_lz e₀ e₀))
        calc
          (b₁.1 * b₂.1) * a₀.1 = (b₁.1 * b₂.1) * e₀.1.1 :=
              P.mul_eq_of_mem_classA (b₁.1 * b₂.1) a₀ e₀.1
          _ = (b₁.1 * b₂.1) * (e₀.1.1 * e₀.1.1) := by rw [hee]
          _ = (((b₁.1 * b₂.1) * e₀.1.1) * e₀.1.1) := (mul_assoc _ _ _).symm
          _ = (((b₁.1 * e₀.1.1) * b₂.1) * e₀.1.1) := by
              have hm := hmed b₁.1 b₂.1 e₀.1.1 e₀.1.1
              simpa only [mul_assoc] using hm
          _ = (b₁.1 * e₀.1.1) * (b₂.1 * e₀.1.1) := mul_assoc _ _ _
          _ = (b₁.1 * a₀.1) * (b₂.1 * a₀.1) := by
              rw [P.mul_eq_of_mem_classA b₁.1 e₀.1 a₀, P.mul_eq_of_mem_classA b₂.1 e₀.1 a₀] }
  have hβ_fix : ∀ f : IB, β f = f := by
    intro f
    have hffB : f.1 * f.1 = f.1 := congrArg Subtype.val (hIB_lz f f)
    have hff : f.1.1 * f.1.1 = f.1.1 := congrArg Subtype.val hffB
    have hβ_idem : β f.1 * β f.1 = β f.1 := by
      calc
        β f.1 * β f.1 = β (f.1 * f.1) := (β.map_mul f.1 f.1).symm
        _ = β f.1 := congrArg β hffB
    have hβ_in_IB : β f.1 ∈ IB := by
      have hid := (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.1
      have hmem : β f.1 ∈ {e : P.ClassB | IsIdempotentElem e} := hβ_idem
      rw [hid] at hmem
      exact hmem
    have hlz_βf : (⟨β f.1, hβ_in_IB⟩ : IB) * f = ⟨β f.1, hβ_in_IB⟩ :=
      hIB_lz ⟨β f.1, hβ_in_IB⟩ f
    have hmul_eq : (f.1.1 * a₀.1) * f.1.1 = f.1.1 * a₀.1 :=
      congrArg Subtype.val (congrArg Subtype.val hlz_βf)
    have hmem : ((a₀.1 * f.1.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, a₀.2, f.1.2, hAB]
    apply Subtype.ext
    change f.1.1 * a₀.1 = f.1.1
    calc
      f.1.1 * a₀.1 = (f.1.1 * a₀.1) * f.1.1 := hmul_eq.symm
      _ = f.1.1 * (a₀.1 * f.1.1) := mul_assoc _ _ _
      _ = f.1.1 * f.1.1 := P.mul_eq_of_mem_classB f.1.1 ⟨a₀.1 * f.1.1, hmem⟩ f.1
      _ = f.1.1 := hff
  have heq1 : ∀ a : P.ClassA, α (φA a) = α a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    change (φA a : P.ClassA).1 * b₀.1 = a.1 * b₀.1
    have hφa : (φA a : P.ClassA).1 = a.1 * a.1 := (congrArg Subtype.val (hprodA a a)).symm
    calc
      (φA a : P.ClassA).1 * b₀.1 = (a.1 * a.1) * b₀.1 := by rw [hφa]
      _ = a.1 * (a.1 * b₀.1) := mul_assoc _ _ _
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨a.1 * b₀.1, hα_memB a⟩ b₀
  have heq2 : ∀ b : P.ClassB, β (β b) = β b := by
    intro b
    apply Subtype.ext
    change (b.1 * a₀.1) * a₀.1 = b.1 * a₀.1
    have hmem : ((a₀.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qA :=
      P.classA_closed_of_mul hAA a₀ a₀
    calc
      (b.1 * a₀.1) * a₀.1 = b.1 * (a₀.1 * a₀.1) := mul_assoc _ _ _
      _ = b.1 * a₀.1 := P.mul_eq_of_mem_classA b.1 ⟨a₀.1 * a₀.1, hmem⟩ a₀
  have heq3 : ∀ b : P.ClassB, φB (β b) = φB b := by
    intro b
    apply Subtype.ext
    apply Subtype.ext
    have hφβ : (φB (β b) : P.ClassB).1 = (β b).1 * b₀.1 :=
      (congrArg Subtype.val (hprodB (β b) b₀)).symm
    have hφb : (φB b : P.ClassB).1 = b.1 * b₀.1 :=
      (congrArg Subtype.val (hprodB b b₀)).symm
    have hmem : ((a₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hα_memB a₀
    calc
      (φB (β b) : P.ClassB).1 = (β b).1 * b₀.1 := hφβ
      _ = (b.1 * a₀.1) * b₀.1 := rfl
      _ = b.1 * (a₀.1 * b₀.1) := mul_assoc _ _ _
      _ = b.1 * b₀.1 := P.mul_eq_of_mem_classB b.1 ⟨a₀.1 * b₀.1, hmem⟩ b₀
      _ = (φB b : P.ClassB).1 := hφb.symm
  let c : @SemilatticeTwoClassAlg P.ClassA P.ClassB instA instB :=
    { idealA := IA
      leftZeroA := hIA_lz
      zeroQuotA := hIA_z
      retractA := φA
      retractA_fix := hφA
      idealB := IB
      leftZeroB := hIB_lz
      zeroQuotB := hIB_z
      retractB := φB
      retractB_fix := hφB
      alpha := α
      beta := β
      beta_fix := hβ_fix
      eq_one := heq1
      eq_two := heq2
      eq_three := heq3 }
  let e : S ≃* @Constr1Semigroup P.ClassA P.ClassB instA instB c :=
    { toEquiv := P.sumEquiv.trans (Constr1Semigroup.equivSum c).symm
      map_mul' := fun x y ↦ by
        apply Constr1Semigroup.ext
        rcases hxy_x : P.sumEquiv x with a | b <;> rcases hxy_y : P.sumEquiv y with a' | b'
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qA :=
            P.classA_closed_of_mul hAA a a'
          have hsum := P.sumEquiv_eq_inl (a.1 * a'.1) hmem
          change ((Constr1Semigroup.equivSum c).symm (P.sumEquiv (a.1 * a'.1))).toSum =
            ((Constr1Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr1Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inl (hprodA a a')
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, a.2, b'.2, hAB]
          have hsum := P.sumEquiv_eq_inr (a.1 * b'.1) hmem
          change ((Constr1Semigroup.equivSum c).symm (P.sumEquiv (a.1 * b'.1))).toSum =
            ((Constr1Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr1Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classB a.1 b' b₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, b.2, a'.2, hBA]
          have hsum := P.sumEquiv_eq_inr (b.1 * a'.1) hmem
          change ((Constr1Semigroup.equivSum c).symm (P.sumEquiv (b.1 * a'.1))).toSum =
            ((Constr1Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr1Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classA b.1 a' a₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB :=
            P.classB_closed_of_mul hBB b b'
          have hsum := P.sumEquiv_eq_inr (b.1 * b'.1) hmem
          change ((Constr1Semigroup.equivSum c).symm (P.sumEquiv (b.1 * b'.1))).toSum =
            ((Constr1Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr1Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (hprodB b b') }
  exact ⟨instA, instB, c, ⟨e⟩⟩

private noncomputable def buildCase2 {S : Type u} [Semigroup S]
    (P : TwoClassPartition S)
    (hAA : P.qA * P.qA = P.qB) (hAB : P.qA * P.qB = P.qB)
    (hBA : P.qB * P.qA = P.qB) (hBB : P.qB * P.qB = P.qB) :
    Σ' (instB : Semigroup P.ClassB) (c : @ZeroTwoClassAlg P.ClassA P.ClassB instB),
      Nonempty (S ≃* @Constr2Semigroup P.ClassA P.ClassB instB c) := by
  let instB : Semigroup P.ClassB := P.semigroupClassB hBB
  obtain ⟨IB, φB, hIB_lz, hIB_z, hφB⟩ := P.retractOfClassB hBB
  let a₀ : P.ClassA := Classical.arbitrary P.ClassA
  let b₀ : P.ClassB := Classical.arbitrary P.ClassB
  have hprodB : ∀ b₁ b₂ : P.ClassB, b₁ * b₂ = (φB b₁ : P.ClassB) :=
    (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.2
  have hα_mem : ∀ a : P.ClassA, ((a.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro a
    rw [Con.coe_mul, a.2, a₀.2, hAA]
  let α : P.ClassA → P.ClassB := fun a ↦ ⟨a.1 * a₀.1, hα_mem a⟩
  have hβ_mem : ∀ a : P.ClassA, ((a.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro a
    rw [Con.coe_mul, a.2, b₀.2, hAB]
  let β₀ : P.ClassA → P.ClassB := fun a ↦ ⟨a.1 * b₀.1, hβ_mem a⟩
  have hβ_idem : ∀ a : P.ClassA, β₀ a * β₀ a = β₀ a := by
    intro a
    apply Subtype.ext
    change (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * b₀.1
    have hmem : (((b₀.1 * a.1) * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, Con.coe_mul, b₀.2, a.2, hBA, hBB]
    calc
      (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * ((b₀.1 * a.1) * b₀.1) := by simp only [mul_assoc]
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨_, hmem⟩ b₀
  have hβ_in_IB : ∀ a : P.ClassA, β₀ a ∈ IB := by
    intro a
    have hid := (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.1
    have hmem : β₀ a ∈ {e : P.ClassB | IsIdempotentElem e} := hβ_idem a
    rw [hid] at hmem
    exact hmem
  let β : P.ClassA → IB := fun a ↦ ⟨β₀ a, hβ_in_IB a⟩
  have hγ_mem : ∀ b : P.ClassB, ((b.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro b
    rw [Con.coe_mul, b.2, a₀.2, hBA]
  let γ : P.ClassB →ₙ* P.ClassB :=
    { toFun := fun b ↦ ⟨b.1 * a₀.1, hγ_mem b⟩
      map_mul' := fun b₁ b₂ ↦ by
        apply Subtype.ext
        change (b₁.1 * b₂.1) * a₀.1 = (b₁.1 * a₀.1) * (b₂.1 * a₀.1)
        have hmem : ((a₀.1 * (b₂.1 * a₀.1) : S) : (rightRegKernel S).Quotient) = P.qB := by
          rw [Con.coe_mul, Con.coe_mul, a₀.2, b₂.2, hBA, hAB]
        calc
          (b₁.1 * b₂.1) * a₀.1 = b₁.1 * (b₂.1 * a₀.1) := mul_assoc _ _ _
          _ = b₁.1 * (a₀.1 * (b₂.1 * a₀.1)) :=
              P.mul_eq_of_mem_classB b₁.1 ⟨b₂.1 * a₀.1, hγ_mem b₂⟩ ⟨_, hmem⟩
          _ = (b₁.1 * a₀.1) * (b₂.1 * a₀.1) := by simp only [mul_assoc] }
  have hγ_fix : ∀ f : IB, γ f = f := by
    intro f
    have hffB : f.1 * f.1 = f.1 := congrArg Subtype.val (hIB_lz f f)
    have hff : f.1.1 * f.1.1 = f.1.1 := congrArg Subtype.val hffB
    have hγ_idem : γ f.1 * γ f.1 = γ f.1 := by
      calc
        γ f.1 * γ f.1 = γ (f.1 * f.1) := (γ.map_mul f.1 f.1).symm
        _ = γ f.1 := congrArg γ hffB
    have hγ_in_IB : γ f.1 ∈ IB := by
      have hid := (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.1
      have hmem : γ f.1 ∈ {e : P.ClassB | IsIdempotentElem e} := hγ_idem
      rw [hid] at hmem
      exact hmem
    have hlz_γf : (⟨γ f.1, hγ_in_IB⟩ : IB) * f = ⟨γ f.1, hγ_in_IB⟩ :=
      hIB_lz ⟨γ f.1, hγ_in_IB⟩ f
    have hmul_eq : (f.1.1 * a₀.1) * f.1.1 = f.1.1 * a₀.1 :=
      congrArg Subtype.val (congrArg Subtype.val hlz_γf)
    have hmem : ((a₀.1 * f.1.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, a₀.2, f.1.2, hAB]
    apply Subtype.ext
    change f.1.1 * a₀.1 = f.1.1
    calc
      f.1.1 * a₀.1 = (f.1.1 * a₀.1) * f.1.1 := hmul_eq.symm
      _ = f.1.1 * (a₀.1 * f.1.1) := mul_assoc _ _ _
      _ = f.1.1 * f.1.1 := P.mul_eq_of_mem_classB f.1.1 ⟨a₀.1 * f.1.1, hmem⟩ f.1
      _ = f.1.1 := hff
  have hnontriv : (∃ a : P.ClassA, α a ≠ (β a : P.ClassB)) ∨
      (∃ b : P.ClassB, γ b ≠ (φB b : P.ClassB)) := by
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨hαβ, hγφ⟩
    have hker : rightRegKernel S a₀.1 b₀.1 := by
      rw [rightRegKernel_iff]
      intro s
      rcases P.q_exhaustive (s : (rightRegKernel S).Quotient) with hsA | hsB
      · exact congrArg Subtype.val (hαβ ⟨s, hsA⟩)
      · have h1 : s * a₀.1 = (φB ⟨s, hsB⟩ : P.ClassB).1 :=
          congrArg Subtype.val (hγφ ⟨s, hsB⟩)
        have h2 : (φB ⟨s, hsB⟩ : P.ClassB).1 = s * b₀.1 :=
          (congrArg Subtype.val (hprodB ⟨s, hsB⟩ b₀)).symm
        exact h1.trans h2
    exact P.q_ne (a₀.2.symm.trans (((rightRegKernel S).eq.mpr hker).trans b₀.2))
  have heq1_l : ∀ a : P.ClassA, φB (α a) = β a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    have hφα : (φB (α a) : P.ClassB).1 = (α a).1 * b₀.1 :=
      (congrArg Subtype.val (hprodB (α a) b₀)).symm
    have hmem : ((a₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hβ_mem a₀
    calc
      (φB (α a) : P.ClassB).1 = (α a).1 * b₀.1 := hφα
      _ = (a.1 * a₀.1) * b₀.1 := rfl
      _ = a.1 * (a₀.1 * b₀.1) := mul_assoc _ _ _
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨a₀.1 * b₀.1, hmem⟩ b₀
  have heq1_r : ∀ a : P.ClassA, γ (α a) = (β a : P.ClassB) := by
    intro a
    apply Subtype.ext
    change (a.1 * a₀.1) * a₀.1 = a.1 * b₀.1
    have hmem : ((a₀.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hα_mem a₀
    calc
      (a.1 * a₀.1) * a₀.1 = a.1 * (a₀.1 * a₀.1) := mul_assoc _ _ _
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨a₀.1 * a₀.1, hmem⟩ b₀
  have heq2_l : ∀ b : P.ClassB, φB (γ b) = φB b := by
    intro b
    apply Subtype.ext
    apply Subtype.ext
    have hφγ : (φB (γ b) : P.ClassB).1 = (γ b).1 * b₀.1 :=
      (congrArg Subtype.val (hprodB (γ b) b₀)).symm
    have hφb : (φB b : P.ClassB).1 = b.1 * b₀.1 :=
      (congrArg Subtype.val (hprodB b b₀)).symm
    have hmem : ((a₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hβ_mem a₀
    calc
      (φB (γ b) : P.ClassB).1 = (γ b).1 * b₀.1 := hφγ
      _ = (b.1 * a₀.1) * b₀.1 := rfl
      _ = b.1 * (a₀.1 * b₀.1) := mul_assoc _ _ _
      _ = b.1 * b₀.1 := P.mul_eq_of_mem_classB b.1 ⟨a₀.1 * b₀.1, hmem⟩ b₀
      _ = (φB b : P.ClassB).1 := hφb.symm
  have heq2_r : ∀ b : P.ClassB, γ (γ b) = (φB b : P.ClassB) := by
    intro b
    apply Subtype.ext
    have hφb : (φB b : P.ClassB).1 = b.1 * b₀.1 :=
      (congrArg Subtype.val (hprodB b b₀)).symm
    have hmem : ((a₀.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hα_mem a₀
    calc
      (γ (γ b)).1 = (b.1 * a₀.1) * a₀.1 := rfl
      _ = b.1 * (a₀.1 * a₀.1) := mul_assoc _ _ _
      _ = b.1 * b₀.1 := P.mul_eq_of_mem_classB b.1 ⟨a₀.1 * a₀.1, hmem⟩ b₀
      _ = (φB b : P.ClassB).1 := hφb.symm
  let c : @ZeroTwoClassAlg P.ClassA P.ClassB instB :=
    { idealB := IB
      leftZeroB := hIB_lz
      zeroQuotB := hIB_z
      retractB := φB
      retractB_fix := hφB
      alpha := α
      beta := β
      gamma := γ
      gamma_fix := hγ_fix
      nontriv := hnontriv
      eq_one_left := heq1_l
      eq_one_right := heq1_r
      eq_two_left := heq2_l
      eq_two_right := heq2_r }
  let e : S ≃* @Constr2Semigroup P.ClassA P.ClassB instB c :=
    { toEquiv := P.sumEquiv.trans (Constr2Semigroup.equivSum c).symm
      map_mul' := fun x y ↦ by
        apply Constr2Semigroup.ext
        rcases hxy_x : P.sumEquiv x with a | b <;> rcases hxy_y : P.sumEquiv y with a' | b'
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, a.2, a'.2, hAA]
          have hsum := P.sumEquiv_eq_inr (a.1 * a'.1) hmem
          change ((Constr2Semigroup.equivSum c).symm (P.sumEquiv (a.1 * a'.1))).toSum =
            ((Constr2Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr2Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classA a.1 a' a₀))
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, a.2, b'.2, hAB]
          have hsum := P.sumEquiv_eq_inr (a.1 * b'.1) hmem
          change ((Constr2Semigroup.equivSum c).symm (P.sumEquiv (a.1 * b'.1))).toSum =
            ((Constr2Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr2Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classB a.1 b' b₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, b.2, a'.2, hBA]
          have hsum := P.sumEquiv_eq_inr (b.1 * a'.1) hmem
          change ((Constr2Semigroup.equivSum c).symm (P.sumEquiv (b.1 * a'.1))).toSum =
            ((Constr2Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr2Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classA b.1 a' a₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB :=
            P.classB_closed_of_mul hBB b b'
          have hsum := P.sumEquiv_eq_inr (b.1 * b'.1) hmem
          change ((Constr2Semigroup.equivSum c).symm (P.sumEquiv (b.1 * b'.1))).toSum =
            ((Constr2Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr2Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (hprodB b b') }
  exact ⟨instB, c, ⟨e⟩⟩

private noncomputable def buildCase3 {S : Type u} [Semigroup S]
    (P : TwoClassPartition S)
    (hAA : P.qA * P.qA = P.qA) (hAB : P.qA * P.qB = P.qB)
    (hBA : P.qB * P.qA = P.qB) (hBB : P.qB * P.qB = P.qA) :
    Σ' (instA : Semigroup P.ClassA) (c : @GroupTwoClassAlg P.ClassA P.ClassB instA),
      Nonempty (S ≃* @Constr3Semigroup P.ClassA P.ClassB instA c) := by
  let instA : Semigroup P.ClassA := P.semigroupClassA hAA
  obtain ⟨IA, φA, hIA_lz, hIA_z, hφA⟩ := P.retractOfClassA hAA
  let a₀ : P.ClassA := Classical.arbitrary P.ClassA
  let b₀ : P.ClassB := Classical.arbitrary P.ClassB
  have hprodA : ∀ a₁ a₂ : P.ClassA, a₁ * a₂ = (φA a₁ : P.ClassA) :=
    (retract_leftZero_extension_props IA hIA_lz hIA_z φA hφA).2.2
  have hα_mem : ∀ a : P.ClassA, ((a.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro a
    rw [Con.coe_mul, a.2, b₀.2, hAB]
  let α : P.ClassA → P.ClassB := fun a ↦ ⟨a.1 * b₀.1, hα_mem a⟩
  have hγ_mem : ∀ b : P.ClassB, ((b.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
    intro b
    rw [Con.coe_mul, b.2, b₀.2, hBB]
  let γ₀ : P.ClassB → P.ClassA := fun b ↦ ⟨b.1 * b₀.1, hγ_mem b⟩
  have hγ_idem : ∀ b : P.ClassB, γ₀ b * γ₀ b = γ₀ b := by
    intro b
    apply Subtype.ext
    change (b.1 * b₀.1) * (b.1 * b₀.1) = b.1 * b₀.1
    have hmem : (((b₀.1 * b.1) * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, Con.coe_mul, b₀.2, b.2, hBB, hAB]
    calc
      (b.1 * b₀.1) * (b.1 * b₀.1) = b.1 * ((b₀.1 * b.1) * b₀.1) := by simp only [mul_assoc]
      _ = b.1 * b₀.1 := P.mul_eq_of_mem_classB b.1 ⟨_, hmem⟩ b₀
  have hγ_in_IA : ∀ b : P.ClassB, γ₀ b ∈ IA := by
    intro b
    have hid := (retract_leftZero_extension_props IA hIA_lz hIA_z φA hφA).2.1
    have hmem : γ₀ b ∈ {e : P.ClassA | IsIdempotentElem e} := hγ_idem b
    rw [hid] at hmem
    exact hmem
  let γ : P.ClassB → IA := fun b ↦ ⟨γ₀ b, hγ_in_IA b⟩
  have heq1 : ∀ a : P.ClassA, α (φA a) = α a := by
    intro a
    apply Subtype.ext
    change (φA a : P.ClassA).1 * b₀.1 = a.1 * b₀.1
    have hφa : (φA a : P.ClassA).1 = a.1 * a.1 := (congrArg Subtype.val (hprodA a a)).symm
    calc
      (φA a : P.ClassA).1 * b₀.1 = (a.1 * a.1) * b₀.1 := by rw [hφa]
      _ = a.1 * (a.1 * b₀.1) := mul_assoc _ _ _
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨a.1 * b₀.1, hα_mem a⟩ b₀
  have heq2 : ∀ a : P.ClassA, γ (α a) = φA a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    have hφa : (φA a : P.ClassA).1 = a.1 * a₀.1 := (congrArg Subtype.val (hprodA a a₀)).symm
    have hmem : ((b₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := hγ_mem b₀
    calc
      ((γ (α a) : P.ClassA)).1 = (a.1 * b₀.1) * b₀.1 := rfl
      _ = a.1 * (b₀.1 * b₀.1) := mul_assoc _ _ _
      _ = a.1 * a₀.1 := P.mul_eq_of_mem_classA a.1 ⟨b₀.1 * b₀.1, hmem⟩ a₀
      _ = (φA a : P.ClassA).1 := hφa.symm
  let c : @GroupTwoClassAlg P.ClassA P.ClassB instA :=
    { idealA := IA
      leftZeroA := hIA_lz
      zeroQuotA := hIA_z
      retractA := φA
      retractA_fix := hφA
      alpha := α
      gamma := γ
      eq_one := heq1
      eq_two := heq2 }
  have hβ_eq : ∀ b : P.ClassB, (c.beta b).1 = b.1 * a₀.1 := by
    intro b
    change (b.1 * b₀.1) * b₀.1 = b.1 * a₀.1
    have hmem : ((b₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := hγ_mem b₀
    calc
      (b.1 * b₀.1) * b₀.1 = b.1 * (b₀.1 * b₀.1) := mul_assoc _ _ _
      _ = b.1 * a₀.1 := P.mul_eq_of_mem_classA b.1 ⟨b₀.1 * b₀.1, hmem⟩ a₀
  let e : S ≃* @Constr3Semigroup P.ClassA P.ClassB instA c :=
    { toEquiv := P.sumEquiv.trans (Constr3Semigroup.equivSum c).symm
      map_mul' := fun x y ↦ by
        apply Constr3Semigroup.ext
        rcases hxy_x : P.sumEquiv x with a | b <;> rcases hxy_y : P.sumEquiv y with a' | b'
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qA :=
            P.classA_closed_of_mul hAA a a'
          have hsum := P.sumEquiv_eq_inl (a.1 * a'.1) hmem
          change ((Constr3Semigroup.equivSum c).symm (P.sumEquiv (a.1 * a'.1))).toSum =
            ((Constr3Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr3Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inl (hprodA a a')
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, a.2, b'.2, hAB]
          have hsum := P.sumEquiv_eq_inr (a.1 * b'.1) hmem
          change ((Constr3Semigroup.equivSum c).symm (P.sumEquiv (a.1 * b'.1))).toSum =
            ((Constr3Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr3Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classB a.1 b' b₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, b.2, a'.2, hBA]
          have hsum := P.sumEquiv_eq_inr (b.1 * a'.1) hmem
          change ((Constr3Semigroup.equivSum c).symm (P.sumEquiv (b.1 * a'.1))).toSum =
            ((Constr3Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr3Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext
            ((P.mul_eq_of_mem_classA b.1 a' a₀).trans (hβ_eq b).symm))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
            rw [Con.coe_mul, b.2, b'.2, hBB]
          have hsum := P.sumEquiv_eq_inl (b.1 * b'.1) hmem
          change ((Constr3Semigroup.equivSum c).symm (P.sumEquiv (b.1 * b'.1))).toSum =
            ((Constr3Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr3Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inl (Subtype.ext (P.mul_eq_of_mem_classB b.1 b' b₀)) }
  exact ⟨instA, c, ⟨e⟩⟩

private noncomputable def buildCase4 {S : Type u} [Semigroup S]
    (P : TwoClassPartition S)
    (hAA : P.qA * P.qA = P.qA) (hAB : P.qA * P.qB = P.qB)
    (hBA : P.qB * P.qA = P.qA) (hBB : P.qB * P.qB = P.qB) :
    Σ' (instA : Semigroup P.ClassA) (instB : Semigroup P.ClassB)
      (c : @RightZeroTwoClassAlg P.ClassA P.ClassB instA instB),
      Nonempty (S ≃* @Constr4Semigroup P.ClassA P.ClassB instA instB c) := by
  let instA : Semigroup P.ClassA := P.semigroupClassA hAA
  let instB : Semigroup P.ClassB := P.semigroupClassB hBB
  obtain ⟨IA, φA, hIA_lz, hIA_z, hφA⟩ := P.retractOfClassA hAA
  obtain ⟨IB, φB, hIB_lz, hIB_z, hφB⟩ := P.retractOfClassB hBB
  let a₀ : P.ClassA := Classical.arbitrary P.ClassA
  let b₀ : P.ClassB := Classical.arbitrary P.ClassB
  have hprodA : ∀ a₁ a₂ : P.ClassA, a₁ * a₂ = (φA a₁ : P.ClassA) :=
    (retract_leftZero_extension_props IA hIA_lz hIA_z φA hφA).2.2
  have hprodB : ∀ b₁ b₂ : P.ClassB, b₁ * b₂ = (φB b₁ : P.ClassB) :=
    (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.2
  have hα_memB : ∀ a : P.ClassA, ((a.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
    intro a
    rw [Con.coe_mul, a.2, b₀.2, hAB]
  let α₀ : P.ClassA → P.ClassB := fun a ↦ ⟨a.1 * b₀.1, hα_memB a⟩
  have hα_idem : ∀ a : P.ClassA, α₀ a * α₀ a = α₀ a := by
    intro a
    apply Subtype.ext
    change (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * b₀.1
    have hmem : (((b₀.1 * a.1) * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
      rw [Con.coe_mul, Con.coe_mul, b₀.2, a.2, hBA, hAB]
    calc
      (a.1 * b₀.1) * (a.1 * b₀.1) = a.1 * ((b₀.1 * a.1) * b₀.1) := by simp only [mul_assoc]
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨_, hmem⟩ b₀
  have hα_in_IB : ∀ a : P.ClassA, α₀ a ∈ IB := by
    intro a
    have hid := (retract_leftZero_extension_props IB hIB_lz hIB_z φB hφB).2.1
    have hmem : α₀ a ∈ {e : P.ClassB | IsIdempotentElem e} := hα_idem a
    rw [hid] at hmem
    exact hmem
  let α : P.ClassA →ₙ* IB :=
    { toFun := fun a ↦ ⟨α₀ a, hα_in_IB a⟩
      map_mul' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change (a₁.1 * a₂.1) * b₀.1 = (a₁.1 * b₀.1) * (a₂.1 * b₀.1)
        have hmem : ((b₀.1 * (a₂.1 * b₀.1) : S) : (rightRegKernel S).Quotient) = P.qB := by
          rw [Con.coe_mul, Con.coe_mul, b₀.2, a₂.2, hAB, hBB]
        calc
          (a₁.1 * a₂.1) * b₀.1 = a₁.1 * (a₂.1 * b₀.1) := mul_assoc _ _ _
          _ = a₁.1 * (b₀.1 * (a₂.1 * b₀.1)) :=
              P.mul_eq_of_mem_classB a₁.1 ⟨a₂.1 * b₀.1, hα_memB a₂⟩ ⟨_, hmem⟩
          _ = (a₁.1 * b₀.1) * (a₂.1 * b₀.1) := by simp only [mul_assoc] }
  have hβ_memA : ∀ b : P.ClassB, ((b.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
    intro b
    rw [Con.coe_mul, b.2, a₀.2, hBA]
  let β₀ : P.ClassB → P.ClassA := fun b ↦ ⟨b.1 * a₀.1, hβ_memA b⟩
  have hβ_idem : ∀ b : P.ClassB, β₀ b * β₀ b = β₀ b := by
    intro b
    apply Subtype.ext
    change (b.1 * a₀.1) * (b.1 * a₀.1) = b.1 * a₀.1
    have hmem : (((a₀.1 * b.1) * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
      rw [Con.coe_mul, Con.coe_mul, a₀.2, b.2, hAB, hBA]
    calc
      (b.1 * a₀.1) * (b.1 * a₀.1) = b.1 * ((a₀.1 * b.1) * a₀.1) := by simp only [mul_assoc]
      _ = b.1 * a₀.1 := P.mul_eq_of_mem_classA b.1 ⟨_, hmem⟩ a₀
  have hβ_in_IA : ∀ b : P.ClassB, β₀ b ∈ IA := by
    intro b
    have hid := (retract_leftZero_extension_props IA hIA_lz hIA_z φA hφA).2.1
    have hmem : β₀ b ∈ {e : P.ClassA | IsIdempotentElem e} := hβ_idem b
    rw [hid] at hmem
    exact hmem
  let β : P.ClassB →ₙ* IA :=
    { toFun := fun b ↦ ⟨β₀ b, hβ_in_IA b⟩
      map_mul' := fun b₁ b₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change (b₁.1 * b₂.1) * a₀.1 = (b₁.1 * a₀.1) * (b₂.1 * a₀.1)
        have hmem : ((a₀.1 * (b₂.1 * a₀.1) : S) : (rightRegKernel S).Quotient) = P.qA := by
          rw [Con.coe_mul, Con.coe_mul, a₀.2, b₂.2, hBA, hAA]
        calc
          (b₁.1 * b₂.1) * a₀.1 = b₁.1 * (b₂.1 * a₀.1) := mul_assoc _ _ _
          _ = b₁.1 * (a₀.1 * (b₂.1 * a₀.1)) :=
              P.mul_eq_of_mem_classA b₁.1 ⟨b₂.1 * a₀.1, hβ_memA b₂⟩ ⟨_, hmem⟩
          _ = (b₁.1 * a₀.1) * (b₂.1 * a₀.1) := by simp only [mul_assoc] }
  have heq1_l : ∀ a : P.ClassA, α (φA a) = α a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    change (φA a : P.ClassA).1 * b₀.1 = a.1 * b₀.1
    have hφa : (φA a : P.ClassA).1 = a.1 * a.1 := (congrArg Subtype.val (hprodA a a)).symm
    calc
      (φA a : P.ClassA).1 * b₀.1 = (a.1 * a.1) * b₀.1 := by rw [hφa]
      _ = a.1 * (a.1 * b₀.1) := mul_assoc _ _ _
      _ = a.1 * b₀.1 := P.mul_eq_of_mem_classB a.1 ⟨a.1 * b₀.1, hα_memB a⟩ b₀
  have heq1_r : ∀ a : P.ClassA, φB (α a) = α a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    have hφα : (φB (α a) : P.ClassB).1 = (α a).1 * b₀.1 :=
      (congrArg Subtype.val (hprodB (α a) b₀)).symm
    have hmem : ((b₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB :=
      P.classB_closed_of_mul hBB b₀ b₀
    exact hφα.trans ((mul_assoc a.1 b₀.1 b₀.1).trans
      (P.mul_eq_of_mem_classB a.1 ⟨b₀.1 * b₀.1, hmem⟩ b₀))
  have heq2_l : ∀ b : P.ClassB, β (φB b) = β b := by
    intro b
    apply Subtype.ext
    apply Subtype.ext
    change (φB b : P.ClassB).1 * a₀.1 = b.1 * a₀.1
    have hφb : (φB b : P.ClassB).1 = b.1 * b.1 := (congrArg Subtype.val (hprodB b b)).symm
    calc
      (φB b : P.ClassB).1 * a₀.1 = (b.1 * b.1) * a₀.1 := by rw [hφb]
      _ = b.1 * (b.1 * a₀.1) := mul_assoc _ _ _
      _ = b.1 * a₀.1 := P.mul_eq_of_mem_classA b.1 ⟨b.1 * a₀.1, hβ_memA b⟩ a₀
  have heq2_r : ∀ b : P.ClassB, φA (β b) = β b := by
    intro b
    apply Subtype.ext
    apply Subtype.ext
    have hφβ : (φA (β b) : P.ClassA).1 = (β b).1 * a₀.1 :=
      (congrArg Subtype.val (hprodA (β b) a₀)).symm
    have hmem : ((a₀.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qA :=
      P.classA_closed_of_mul hAA a₀ a₀
    exact hφβ.trans ((mul_assoc b.1 a₀.1 a₀.1).trans
      (P.mul_eq_of_mem_classA b.1 ⟨a₀.1 * a₀.1, hmem⟩ a₀))
  have heq3 : ∀ b : P.ClassB, α (β b) = φB b := by
    intro b
    apply Subtype.ext
    apply Subtype.ext
    have hφb : (φB b : P.ClassB).1 = b.1 * b₀.1 := (congrArg Subtype.val (hprodB b b₀)).symm
    have hmem : ((a₀.1 * b₀.1 : S) : (rightRegKernel S).Quotient) = P.qB := hα_memB a₀
    exact ((mul_assoc b.1 a₀.1 b₀.1).trans
      (P.mul_eq_of_mem_classB b.1 ⟨a₀.1 * b₀.1, hmem⟩ b₀)).trans hφb.symm
  have heq4 : ∀ a : P.ClassA, β (α a) = φA a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    have hφa : (φA a : P.ClassA).1 = a.1 * a₀.1 := (congrArg Subtype.val (hprodA a a₀)).symm
    have hmem : ((b₀.1 * a₀.1 : S) : (rightRegKernel S).Quotient) = P.qA := hβ_memA b₀
    exact ((mul_assoc a.1 b₀.1 a₀.1).trans
      (P.mul_eq_of_mem_classA a.1 ⟨b₀.1 * a₀.1, hmem⟩ a₀)).trans hφa.symm
  let c : @RightZeroTwoClassAlg P.ClassA P.ClassB instA instB :=
    { idealA := IA
      leftZeroA := hIA_lz
      zeroQuotA := hIA_z
      retractA := φA
      retractA_fix := hφA
      idealB := IB
      leftZeroB := hIB_lz
      zeroQuotB := hIB_z
      retractB := φB
      retractB_fix := hφB
      alpha := α
      beta := β
      eq_one_left := heq1_l
      eq_one_right := heq1_r
      eq_two_left := heq2_l
      eq_two_right := heq2_r
      eq_three := heq3
      eq_four := heq4 }
  let e : S ≃* @Constr4Semigroup P.ClassA P.ClassB instA instB c :=
    { toEquiv := P.sumEquiv.trans (Constr4Semigroup.equivSum c).symm
      map_mul' := fun x y ↦ by
        apply Constr4Semigroup.ext
        rcases hxy_x : P.sumEquiv x with a | b <;> rcases hxy_y : P.sumEquiv y with a' | b'
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qA :=
            P.classA_closed_of_mul hAA a a'
          have hsum := P.sumEquiv_eq_inl (a.1 * a'.1) hmem
          change ((Constr4Semigroup.equivSum c).symm (P.sumEquiv (a.1 * a'.1))).toSum =
            ((Constr4Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr4Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inl (hprodA a a')
        · have hx := P.eq_of_sumEquiv_eq_inl hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((a.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB := by
            rw [Con.coe_mul, a.2, b'.2, hAB]
          have hsum := P.sumEquiv_eq_inr (a.1 * b'.1) hmem
          change ((Constr4Semigroup.equivSum c).symm (P.sumEquiv (a.1 * b'.1))).toSum =
            ((Constr4Semigroup.equivSum c).symm (P.sumEquiv a.1) *
              (Constr4Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (Subtype.ext (P.mul_eq_of_mem_classB a.1 b' b₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inl hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * a'.1 : S) : (rightRegKernel S).Quotient) = P.qA := by
            rw [Con.coe_mul, b.2, a'.2, hBA]
          have hsum := P.sumEquiv_eq_inl (b.1 * a'.1) hmem
          change ((Constr4Semigroup.equivSum c).symm (P.sumEquiv (b.1 * a'.1))).toSum =
            ((Constr4Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr4Semigroup.equivSum c).symm (P.sumEquiv a'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inl (Subtype.ext (P.mul_eq_of_mem_classA b.1 a' a₀))
        · have hx := P.eq_of_sumEquiv_eq_inr hxy_x
          have hy := P.eq_of_sumEquiv_eq_inr hxy_y
          subst hx; subst hy
          have hmem : ((b.1 * b'.1 : S) : (rightRegKernel S).Quotient) = P.qB :=
            P.classB_closed_of_mul hBB b b'
          have hsum := P.sumEquiv_eq_inr (b.1 * b'.1) hmem
          change ((Constr4Semigroup.equivSum c).symm (P.sumEquiv (b.1 * b'.1))).toSum =
            ((Constr4Semigroup.equivSum c).symm (P.sumEquiv b.1) *
              (Constr4Semigroup.equivSum c).symm (P.sumEquiv b'.1)).toSum
          rw [hxy_x, hxy_y, hsum]
          exact congrArg Sum.inr (hprodB b b') }
  exact ⟨instA, instB, c, ⟨e⟩⟩

private lemma partition_of_twoElem_equiv {S : Type u} {Q : Type*} [Semigroup S] [Semigroup Q]
    (e : (rightRegKernel S).Quotient ≃* Q) (a b : Q) (hab : a ≠ b)
    (hall : ∀ x : Q, x = a ∨ x = b) :
    ∃ (P : TwoClassPartition S),
      P.qA = e.symm a ∧ P.qB = e.symm b := by
  refine ⟨{
    qA := e.symm a
    qB := e.symm b
    q_ne := fun h ↦
      hab ((e.apply_symm_apply a).symm.trans ((congrArg e h).trans (e.apply_symm_apply b)))
    q_exhaustive := fun q ↦ by
      rcases hall (e q) with hq | hq
      · exact Or.inl (e.injective (hq.trans (e.apply_symm_apply a).symm))
      · exact Or.inr (e.injective (hq.trans (e.apply_symm_apply b).symm)) }, rfl, rfl⟩

private lemma partition_of_semilattice_equiv {S : Type u} [Semigroup S]
    (e : (rightRegKernel S).Quotient ≃* TwoElemSemilattice) :
    ∃ (P : TwoClassPartition S),
      P.qA * P.qA = P.qA ∧ P.qA * P.qB = P.qB ∧ P.qB * P.qA = P.qB ∧ P.qB * P.qB = P.qB := by
  obtain ⟨P, hA, hB⟩ := partition_of_twoElem_equiv e TwoElemSemilattice.one TwoElemSemilattice.zero
    (by decide) (fun x ↦ by cases x <;> simp)
  refine ⟨P, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hA, hB]; apply e.injective; simp; rfl

private lemma partition_of_zero_equiv {S : Type u} [Semigroup S]
    (e : (rightRegKernel S).Quotient ≃* TwoElemZeroSemigroup) :
    ∃ (P : TwoClassPartition S),
      P.qA * P.qA = P.qB ∧ P.qA * P.qB = P.qB ∧ P.qB * P.qA = P.qB ∧ P.qB * P.qB = P.qB := by
  obtain ⟨P, hA, hB⟩ := partition_of_twoElem_equiv e TwoElemZeroSemigroup.nonZero
    TwoElemZeroSemigroup.zero (by decide) (fun x ↦ by cases x <;> simp)
  refine ⟨P, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hA, hB]; apply e.injective; simp; rfl

private lemma partition_of_group_equiv {S : Type u} [Semigroup S]
    (e : (rightRegKernel S).Quotient ≃* TwoElemGroup) :
    ∃ (P : TwoClassPartition S),
      P.qA * P.qA = P.qA ∧ P.qA * P.qB = P.qB ∧ P.qB * P.qA = P.qB ∧ P.qB * P.qB = P.qA := by
  obtain ⟨P, hA, hB⟩ := partition_of_twoElem_equiv e TwoElemGroup.one TwoElemGroup.inv
    (by decide) (fun x ↦ by cases x <;> simp)
  refine ⟨P, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hA, hB]; apply e.injective; simp; rfl

private lemma partition_of_rightZero_equiv {S : Type u} [Semigroup S]
    (e : (rightRegKernel S).Quotient ≃* TwoElemRightZeroSemigroup) :
    ∃ (P : TwoClassPartition S),
      P.qA * P.qA = P.qA ∧ P.qA * P.qB = P.qB ∧ P.qB * P.qA = P.qA ∧ P.qB * P.qB = P.qB := by
  obtain ⟨P, hA, hB⟩ := partition_of_twoElem_equiv e TwoElemRightZeroSemigroup.fst
    TwoElemRightZeroSemigroup.snd (by decide) (fun x ↦ by cases x <;> simp)
  refine ⟨P, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hA, hB]; apply e.injective; simp; rfl

end TwoClassDecomposition

/-! ### Main Theorems and Corollaries (Section 3) -/

section MainTheorems

/-- **Theorem 3.5**: A semigroup `S` is a medial semigroup such that the index of
`θ_S` is `2` if and only if `S` is isomorphic to one of the semigroups defined in Construction 3.1,
Construction 3.2, Construction 3.3, and Construction 3.4. -/
theorem medial_natCard_rightRegKernel_eq_two_iff (S : Type u) [Semigroup S] :
    (IsMedial S ∧ Nat.card (rightRegKernel S).Quotient = 2) ↔
      IsIsoConstr1 S ∨ IsIsoConstr2 S ∨ IsIsoConstr3 S ∨ IsIsoConstr4 S := by
  constructor
  · rintro ⟨hmed, h2⟩
    have hlc : IsLeftCommutative (rightRegKernel S).Quotient :=
      (isMedial_iff_quotient_isLeftCommutative S).mp hmed
    rcases two_elem_isLeftCommutative_classification _ h2 hlc with
      heq | heq | heq | heq
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_semilattice_equiv e
      obtain ⟨instA, instB, c, he⟩ := buildCase1 hmed P hAA hAB hBA hBB
      exact Or.inl ⟨P.ClassA, P.ClassB, instA, inferInstance, instB, inferInstance, c, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_zero_equiv e
      obtain ⟨instB, c, he⟩ := buildCase2 P hAA hAB hBA hBB
      exact Or.inr <| Or.inl ⟨P.ClassA, P.ClassB, inferInstance, instB, inferInstance, c, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_group_equiv e
      obtain ⟨instA, c, he⟩ := buildCase3 P hAA hAB hBA hBB
      exact Or.inr <| Or.inr <| Or.inl
        ⟨P.ClassA, P.ClassB, instA, inferInstance, inferInstance, c, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_rightZero_equiv e
      obtain ⟨instA, instB, c, he⟩ := buildCase4 P hAA hAB hBA hBB
      exact Or.inr <| Or.inr <| Or.inr
        ⟨P.ClassA, P.ClassB, instA, inferInstance, instB, inferInstance, c, he⟩
  · rintro (⟨A, B, _, _, _, _, c, ⟨e⟩⟩ |
            ⟨A, B, _, _, _, c, ⟨e⟩⟩ |
            ⟨A, B, _, _, _, c, ⟨e⟩⟩ |
            ⟨A, B, _, _, _, _, c, ⟨e⟩⟩)
    · exact ⟨isMedial_of_mulEquiv e (constr1_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr1_natCard_rightRegKernel_eq_two c)⟩
    · exact ⟨isMedial_of_mulEquiv e (constr2_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr2_natCard_rightRegKernel_eq_two c)⟩
    · exact ⟨isMedial_of_mulEquiv e (constr3_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr3_natCard_rightRegKernel_eq_two c)⟩
    · exact ⟨isMedial_of_mulEquiv e (constr4_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr4_natCard_rightRegKernel_eq_two c)⟩

/-- **Corollary 3.6**: A semigroup `S` is a right commutative semigroup such
that the index of `θ_S` is `2` if and only if `S` is isomorphic to one of the semigroups defined
in Construction 3.1, Construction 3.2, and Construction 3.3. -/
theorem rightCommutative_natCard_rightRegKernel_eq_two_iff (S : Type u) [Semigroup S] :
    (IsRightCommutative S ∧ Nat.card (rightRegKernel S).Quotient = 2) ↔
      IsIsoConstr1 S ∨ IsIsoConstr2 S ∨ IsIsoConstr3 S := by
  constructor
  · rintro ⟨hrc, h2⟩
    have hcomm : ∀ x y : (rightRegKernel S).Quotient, x * y = y * x :=
      (isRightCommutative_iff_quotient_comm S).mp hrc
    have hlc : IsLeftCommutative (rightRegKernel S).Quotient :=
      (isMedial_iff_quotient_isLeftCommutative S).mp hrc.isMedial
    rcases two_elem_isLeftCommutative_classification _ h2 hlc with
      heq | heq | heq | heq
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_semilattice_equiv e
      obtain ⟨instA, instB, c, he⟩ := buildCase1 hrc.isMedial P hAA hAB hBA hBB
      exact Or.inl ⟨P.ClassA, P.ClassB, instA, inferInstance, instB, inferInstance, c, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_zero_equiv e
      obtain ⟨instB, c, he⟩ := buildCase2 P hAA hAB hBA hBB
      exact Or.inr <| Or.inl ⟨P.ClassA, P.ClassB, inferInstance, instB, inferInstance, c, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_group_equiv e
      obtain ⟨instA, c, he⟩ := buildCase3 P hAA hAB hBA hBB
      exact Or.inr <| Or.inr
        ⟨P.ClassA, P.ClassB, instA, inferInstance, inferInstance, c, he⟩
    · exfalso
      obtain ⟨e⟩ := heq
      have hc := congrArg e (hcomm (e.symm .fst) (e.symm .snd))
      simp at hc
  · rintro (⟨A, B, _, _, _, _, c, ⟨e⟩⟩ |
            ⟨A, B, _, _, _, c, ⟨e⟩⟩ |
            ⟨A, B, _, _, _, c, ⟨e⟩⟩)
    · exact ⟨isRightCommutative_of_mulEquiv e (constr1_isRightCommutative c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr1_natCard_rightRegKernel_eq_two c)⟩
    · exact ⟨isRightCommutative_of_mulEquiv e (constr2_isRightCommutative c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr2_natCard_rightRegKernel_eq_two c)⟩
    · exact ⟨isRightCommutative_of_mulEquiv e (constr3_isRightCommutative c),
        (natCard_rightRegKernel_of_mulEquiv e).trans (constr3_natCard_rightRegKernel_eq_two c)⟩

/-- **Theorem 3.7**: `S` is a finite medial semigroup such that the index of
`θ_S` is `2` and `P_{θ_S}(S) = 1 / 2` if and only if `S` is isomorphic to one of the semigroups
defined in Construction 3.1, Construction 3.2, Construction 3.3, and Construction 3.4
satisfying the condition `|A| = |B| < ∞` in each of the four cases. -/
theorem finite_medial_rightRegProb_eq_half_iff (S : Type u) [Semigroup S] [Fintype S] :
    (IsMedial S ∧ Nat.card (rightRegKernel S).Quotient = 2 ∧ rightRegProb S = 1 / 2) ↔
      IsIsoConstr1EqualFinite S ∨ IsIsoConstr2EqualFinite S ∨
        IsIsoConstr3EqualFinite S ∨ IsIsoConstr4EqualFinite S := by
  constructor
  · rintro ⟨hmed, h2, hprob⟩
    have heqCards := (rightRegProb_eq_half_iff_of_card_eq_two S h2).mp hprob
    have hlc : IsLeftCommutative (rightRegKernel S).Quotient :=
      (isMedial_iff_quotient_isLeftCommutative S).mp hmed
    rcases two_elem_isLeftCommutative_classification _ h2 hlc with
      heq | heq | heq | heq
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_semilattice_equiv e
      obtain ⟨instA, instB, c, he⟩ := buildCase1 hmed P hAA hAB hBA hBB
      exact Or.inl ⟨P.ClassA, P.ClassB, instA, inferInstance, instB, inferInstance, c,
        inferInstance, inferInstance, heqCards P.qA P.qB, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_zero_equiv e
      obtain ⟨instB, c, he⟩ := buildCase2 P hAA hAB hBA hBB
      exact Or.inr <| Or.inl ⟨P.ClassA, P.ClassB, inferInstance, instB, inferInstance, c,
        inferInstance, inferInstance, heqCards P.qA P.qB, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_group_equiv e
      obtain ⟨instA, c, he⟩ := buildCase3 P hAA hAB hBA hBB
      exact Or.inr <| Or.inr <| Or.inl ⟨P.ClassA, P.ClassB, instA, inferInstance, inferInstance, c,
        inferInstance, inferInstance, heqCards P.qA P.qB, he⟩
    · obtain ⟨e⟩ := heq
      obtain ⟨P, hAA, hAB, hBA, hBB⟩ := partition_of_rightZero_equiv e
      obtain ⟨instA, instB, c, he⟩ := buildCase4 P hAA hAB hBA hBB
      exact Or.inr <| Or.inr <| Or.inr ⟨P.ClassA, P.ClassB, instA, inferInstance, instB,
        inferInstance, c, inferInstance, inferInstance, heqCards P.qA P.qB, he⟩
  · rintro (⟨A, B, _, hneA, _, hneB, c, _, _, hAB, ⟨e⟩⟩ |
            ⟨A, B, hneA, _, hneB, c, _, _, hAB, ⟨e⟩⟩ |
            ⟨A, B, _, hneA, hneB, c, _, _, hAB, ⟨e⟩⟩ |
            ⟨A, B, _, hneA, _, hneB, c, _, _, hAB, ⟨e⟩⟩)
    · have := hneA; have := hneB
      obtain ⟨a₀⟩ := hneA; obtain ⟨b₀⟩ := hneB
      have h2T := constr1_natCard_rightRegKernel_eq_two c
      have hcc := constr1_class_cards c a₀ b₀
      have hqne : (Constr1Semigroup.inl (c := c) a₀ :
            (rightRegKernel (Constr1Semigroup c)).Quotient) ≠
          (Constr1Semigroup.inr (c := c) b₀ :
            (rightRegKernel (Constr1Semigroup c)).Quotient) := by
        rw [ne_eq, Con.eq, constr1_rightRegKernel_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      exact ⟨isMedial_of_mulEquiv e (constr1_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans h2T,
        rightRegProb_eq_half_of_equal_classes e h2T _ _ hqne (hcc.1.trans (hAB.trans hcc.2.symm))⟩
    · have := hneA; have := hneB
      obtain ⟨a₀⟩ := hneA; obtain ⟨b₀⟩ := hneB
      have h2T := constr2_natCard_rightRegKernel_eq_two c
      have hcc := constr2_class_cards c a₀ b₀
      have hqne : (Constr2Semigroup.inl (c := c) a₀ :
            (rightRegKernel (Constr2Semigroup c)).Quotient) ≠
          (Constr2Semigroup.inr (c := c) b₀ :
            (rightRegKernel (Constr2Semigroup c)).Quotient) := by
        rw [ne_eq, Con.eq, constr2_rightRegKernel_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      exact ⟨isMedial_of_mulEquiv e (constr2_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans h2T,
        rightRegProb_eq_half_of_equal_classes e h2T _ _ hqne (hcc.1.trans (hAB.trans hcc.2.symm))⟩
    · have := hneA; have := hneB
      obtain ⟨a₀⟩ := hneA; obtain ⟨b₀⟩ := hneB
      have h2T := constr3_natCard_rightRegKernel_eq_two c
      have hcc := constr3_class_cards c a₀ b₀
      have hqne : (Constr3Semigroup.inl (c := c) a₀ :
            (rightRegKernel (Constr3Semigroup c)).Quotient) ≠
          (Constr3Semigroup.inr (c := c) b₀ :
            (rightRegKernel (Constr3Semigroup c)).Quotient) := by
        rw [ne_eq, Con.eq, constr3_rightRegKernel_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      exact ⟨isMedial_of_mulEquiv e (constr3_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans h2T,
        rightRegProb_eq_half_of_equal_classes e h2T _ _ hqne (hcc.1.trans (hAB.trans hcc.2.symm))⟩
    · have := hneA; have := hneB
      obtain ⟨a₀⟩ := hneA; obtain ⟨b₀⟩ := hneB
      have h2T := constr4_natCard_rightRegKernel_eq_two c
      have hcc := constr4_class_cards c a₀ b₀
      have hqne : (Constr4Semigroup.inl (c := c) a₀ :
            (rightRegKernel (Constr4Semigroup c)).Quotient) ≠
          (Constr4Semigroup.inr (c := c) b₀ :
            (rightRegKernel (Constr4Semigroup c)).Quotient) := by
        rw [ne_eq, Con.eq, constr4_rightRegKernel_iff]
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
      exact ⟨isMedial_of_mulEquiv e (constr4_isMedial c),
        (natCard_rightRegKernel_of_mulEquiv e).trans h2T,
        rightRegProb_eq_half_of_equal_classes e h2T _ _ hqne (hcc.1.trans (hAB.trans hcc.2.symm))⟩

/-- **Corollary 3.8** (final corollary of Section 3, `main.tex:443`): `S` is a finite right
commutative semigroup such that the index of `θ_S` equals `2` and `P_{θ_S}(S) = 1 / 2` if and
only if `S` is isomorphic to one of the semigroups defined in Construction 3.1, Construction 3.2,
and Construction 3.3 satisfying the condition `|A| = |B| < ∞` in each of the three cases. -/
theorem finite_rightCommutative_rightRegProb_eq_half_iff (S : Type u) [Semigroup S] [Fintype S] :
    (IsRightCommutative S ∧ Nat.card (rightRegKernel S).Quotient = 2 ∧
      rightRegProb S = 1 / 2) ↔
      IsIsoConstr1EqualFinite S ∨ IsIsoConstr2EqualFinite S ∨ IsIsoConstr3EqualFinite S := by
  constructor
  · rintro ⟨hrc, h2, hprob⟩
    have hmed := (finite_medial_rightRegProb_eq_half_iff S).mp ⟨hrc.isMedial, h2, hprob⟩
    rcases hmed with h1 | h2' | h3 | ⟨A, B, _, hneA, _, hneB, c, _, _, _, ⟨e⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr h3)
    · exfalso
      have := hneA; have := hneB
      have hrc' : IsRightCommutative (Constr4Semigroup c) :=
        isRightCommutative_of_mulEquiv e.symm hrc
      have hcomm : ∀ x y : (rightRegKernel (Constr4Semigroup c)).Quotient, x * y = y * x :=
        (isRightCommutative_iff_quotient_comm (Constr4Semigroup c)).mp hrc'
      obtain ⟨qequiv⟩ := constr4_quotient_mulEquiv_twoElemRightZeroSemigroup c
      have hc := congrArg qequiv (hcomm (qequiv.symm .fst) (qequiv.symm .snd))
      simp at hc
  · rintro (h1 | h2' | h3)
    · rcases h1 with ⟨A, B, instA, hneA, instB, hneB, c, hfinA, hfinB, hAB, he⟩
      have hrc := (rightCommutative_natCard_rightRegKernel_eq_two_iff S).mpr
        (Or.inl ⟨A, B, instA, hneA, instB, hneB, c, he⟩)
      have hp := (finite_medial_rightRegProb_eq_half_iff S).mpr
        (Or.inl ⟨A, B, instA, hneA, instB, hneB, c, hfinA, hfinB, hAB, he⟩)
      exact ⟨hrc.1, hp.2.1, hp.2.2⟩
    · rcases h2' with ⟨A, B, hneA, instB, hneB, c, hfinA, hfinB, hAB, he⟩
      have hrc := (rightCommutative_natCard_rightRegKernel_eq_two_iff S).mpr
        (Or.inr (Or.inl ⟨A, B, hneA, instB, hneB, c, he⟩))
      have hp := (finite_medial_rightRegProb_eq_half_iff S).mpr
        (Or.inr (Or.inl ⟨A, B, hneA, instB, hneB, c, hfinA, hfinB, hAB, he⟩))
      exact ⟨hrc.1, hp.2.1, hp.2.2⟩
    · rcases h3 with ⟨A, B, instA, hneA, hneB, c, hfinA, hfinB, hAB, he⟩
      have hrc := (rightCommutative_natCard_rightRegKernel_eq_two_iff S).mpr
        (Or.inr (Or.inr ⟨A, B, instA, hneA, hneB, c, he⟩))
      have hp := (finite_medial_rightRegProb_eq_half_iff S).mpr
        (Or.inr (Or.inr (Or.inl ⟨A, B, instA, hneA, hneB, c, hfinA, hfinB, hAB, he⟩)))
      exact ⟨hrc.1, hp.2.1, hp.2.2⟩

end MainTheorems

end Papers.arxiv_2310_10281
