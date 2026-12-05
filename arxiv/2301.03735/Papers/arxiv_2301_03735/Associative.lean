module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.Annihilators
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
public import PaperLib.Algebra.NonAssoc.SpecialUniversalEnvelope
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

/-!
# Multipliers and Weak Multipliers of Associative Algebras

This module formalizes Section 5 of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`):

- **Proposition 5.1 (`isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot`,
  `isLinearMap_and_isMultiplier_of_biAnnihilator_eq_bot`)**: for an associative algebra $A$ with
  $A_0 = \{0\}$, $M(A) = M'(A) = LM(A) = LM'(A)$.
- **Lemma 5.2 (`leftCenter`, `rightCenter`, `algCenter`)**: $Z_l(A)$, $Z_r(A)$, and $Z(A)$ are
  non-unital subalgebras containing $\mathrm{Ann}_l(A)$, $\mathrm{Ann}_r(A)$, and $A_0$,
  respectively, and $\mathrm{Ann}_l(A)$, $\mathrm{Ann}_r(A)$ are scalar-invariant two-sided
  ideals.
- **Lemma 5.3 (`leftMul_multiplier_tfae`, `rightMul_multiplier_tfae`)**: $l_a$ (resp. $r_a$) is a
  multiplier iff it is a weak multiplier iff $a \in Z_l(A)$ (resp. $a \in Z_r(A)$).
- **Lemma 5.4 (`mem_algCenter_of_isRightIdentity`, `leftAnnihilator_eq_bot_of_isRightIdentity`,
  `mem_algCenter_of_isLeftIdentity`, `rightAnnihilator_eq_bot_of_isLeftIdentity`)**.
- **Theorem 5.5 (`eq_mulLeft_of_isLeftIdentity`, `leftCenterQuotEquivLinearMultiplier`,
  `eq_mulRight_of_isRightIdentity`, `rightCenterQuotEquivLinearMultiplier`,
  `algCenterEquivLinearMultiplier`, `centerEquivLinearMultiplier`)**: when $A$ has a left
  (resp. right) identity, every weak multiplier is $l_a$ ($a \in Z_l(A)$) and
  $\overline{Z_l}(A) \simeq_{na} LM(A)$ (resp. $\overline{Z_r}(A) \simeq_{na} LM(A)$); when $A$
  is unital, $Z(A) \simeq LM(A)$.

## Main declarations

- `Papers.arxiv_2301_03735.isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot`,
  `Papers.arxiv_2301_03735.isLinearMap_and_isMultiplier_of_biAnnihilator_eq_bot`
- `Papers.arxiv_2301_03735.leftCenter`, `Papers.arxiv_2301_03735.rightCenter`,
  `Papers.arxiv_2301_03735.algCenter`
- `Papers.arxiv_2301_03735.leftMul_multiplier_tfae`,
  `Papers.arxiv_2301_03735.rightMul_multiplier_tfae`
- `Papers.arxiv_2301_03735.leftCenterQuotEquivLinearMultiplier`,
  `Papers.arxiv_2301_03735.rightCenterQuotEquivLinearMultiplier`,
  `Papers.arxiv_2301_03735.algCenterEquivLinearMultiplier`,
  `Papers.arxiv_2301_03735.centerEquivLinearMultiplier`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 5, Proposition 5.1: `isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot`,
    `isLinearMap_and_isMultiplier_of_biAnnihilator_eq_bot`
  - Section 5, Lemma 5.2: `leftCenter`, `rightCenter`, `algCenter`,
    `leftAnnihilator_le_leftCenter`, `rightAnnihilator_le_rightCenter`,
    `biAnnihilator_le_algCenter`
  - Section 5, Lemma 5.3: `leftMul_multiplier_tfae`, `rightMul_multiplier_tfae`
  - Section 5, Lemma 5.4: `mem_algCenter_of_isRightIdentity`,
    `leftAnnihilator_eq_bot_of_isRightIdentity`, `mem_algCenter_of_isLeftIdentity`,
    `rightAnnihilator_eq_bot_of_isLeftIdentity`
  - Section 5, Theorem 5.5: `eq_mulLeft_of_isLeftIdentity`,
    `leftCenterQuotEquivLinearMultiplier`, `eq_mulRight_of_isRightIdentity`,
    `rightCenterQuotEquivLinearMultiplier`, `algCenterEquivLinearMultiplier`,
    `centerEquivLinearMultiplier`

## Formalization Notes

None for Section 5.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03735

section Associative

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Proposition 5.1 (multiplier equality): In an associative algebra $A$ with $A_0 = \{0\}$, every
weak multiplier is a multiplier. -/
theorem isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot
    (h0 : biAnnihilator K A = ⊥) {T : A → A} (hT : IsWeakMultiplier T) :
    IsMultiplier T := by
  rw [isMultiplier_iff_isWeakMultiplier_and_map_mul]
  refine ⟨hT, fun x y ↦ ?_⟩
  have hmem : T (x * y) - x * T y ∈ biAnnihilator K A := by
    rw [mem_biAnnihilator]
    constructor
    · intro z
      rw [sub_mul, ← hT (x * y) z, mul_assoc, hT y z, ← mul_assoc, sub_self]
    · intro z
      rw [mul_sub, hT z (x * y), ← mul_assoc, ← hT z x, mul_assoc, hT x y, ← mul_assoc, sub_self]
  rw [h0, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- Proposition 5.1 (full equality $M(A) = M'(A) = LM(A) = LM'(A)$): In an associative algebra with
$A_0 = \{0\}$, every weak multiplier is a $K$-linear multiplier. -/
theorem isLinearMap_and_isMultiplier_of_biAnnihilator_eq_bot
    (h0 : biAnnihilator K A = ⊥) {T : A → A} (hT : IsWeakMultiplier T) :
    IsLinearMap K T ∧ IsMultiplier T :=
  ⟨isLinearMap_of_biAnnihilator_eq_bot hT h0,
    isMultiplier_of_isWeakMultiplier_of_biAnnihilator_eq_bot h0 hT⟩

end Associative

section AnnihilatorIdeals

variable (A : Type*) [NonUnitalRing A]

/-- In an associative algebra, $\mathrm{Ann}_l(A)$ is a two-sided ideal. -/
def leftAnnihilatorIdeal : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∀ x : A, a * x = 0} (fun x ↦ zero_mul x)
    (fun ha hb x ↦ by rw [add_mul, ha x, hb x, add_zero])
    (fun ha x ↦ by rw [neg_mul, ha x, neg_zero])
    (fun {a b} hb x ↦ by rw [mul_assoc, hb x, mul_zero])
    (fun {a b} ha x ↦ by rw [mul_assoc, ha (b * x)])

/-- In an associative algebra, $\mathrm{Ann}_r(A)$ is a two-sided ideal. -/
def rightAnnihilatorIdeal : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | ∀ x : A, x * a = 0} (fun x ↦ mul_zero x)
    (fun ha hb x ↦ by rw [mul_add, ha x, hb x, add_zero])
    (fun ha x ↦ by rw [mul_neg, ha x, neg_zero])
    (fun {a b} hb x ↦ by rw [← mul_assoc, hb (x * a)])
    (fun {a b} ha x ↦ by rw [← mul_assoc, ha x, zero_mul])

variable {A}

@[simp, grind =]
theorem mem_leftAnnihilatorIdeal {a : A} :
    a ∈ leftAnnihilatorIdeal A ↔ ∀ x : A, a * x = 0 := by
  simp [leftAnnihilatorIdeal]

@[simp, grind =]
theorem mem_rightAnnihilatorIdeal {a : A} :
    a ∈ rightAnnihilatorIdeal A ↔ ∀ x : A, x * a = 0 := by
  simp [rightAnnihilatorIdeal]

instance instIsSMulInvariantLeftAnnihilatorIdeal (K : Type*) [CommRing K] [Module K A]
    [IsScalarTower K A A] : (leftAnnihilatorIdeal A).IsSMulInvariant K :=
  ⟨fun c _ ha x ↦ by
    rw [mem_leftAnnihilatorIdeal] at ha
    rw [sub_zero, smul_mul_assoc, ha x, smul_zero]⟩

instance instIsSMulInvariantRightAnnihilatorIdeal (K : Type*) [CommRing K] [Module K A]
    [SMulCommClass K A A] : (rightAnnihilatorIdeal A).IsSMulInvariant K :=
  ⟨fun c _ ha x ↦ by
    rw [mem_rightAnnihilatorIdeal] at ha
    rw [sub_zero, mul_smul_comm, ha x, smul_zero]⟩

end AnnihilatorIdeals

section AssociativeCenters

variable {K A : Type*} [CommRing K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

variable (K A)

/-- The left center $Z_l(A) = \{a \in A \mid \forall x, y \in A,\, xay = axy\}$ of an associative
algebra $A$, bundled as a non-unital subalgebra (Lemma 5.2). -/
def leftCenter : NonUnitalSubalgebra K A where
  carrier := {a | ∀ x y : A, x * a * y = a * x * y}
  add_mem' ha hb x y := by rw [mul_add, add_mul, add_mul, add_mul, ha x y, hb x y]
  zero_mem' x y := by simp
  smul_mem' c a ha x y := by rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ha]
  mul_mem' {a b} ha hb x y := by
    calc
      x * (a * b) * y = (x * a) * (b * y) := by simp only [mul_assoc]
      _ = (a * x) * (b * y) := by rw [ha x (b * y)]
      _ = a * (x * b * y) := by simp only [mul_assoc]
      _ = a * (b * x * y) := by rw [hb x y]
      _ = (a * b) * x * y := by simp only [mul_assoc]

/-- The right center $Z_r(A) = \{a \in A \mid \forall x, y \in A,\, xay = xya\}$ of an associative
algebra $A$, bundled as a non-unital subalgebra (Lemma 5.2). -/
def rightCenter : NonUnitalSubalgebra K A where
  carrier := {a | ∀ x y : A, x * a * y = x * y * a}
  add_mem' ha hb x y := by rw [mul_add, add_mul, mul_add, ha x y, hb x y]
  zero_mem' x y := by simp
  smul_mem' c a ha x y := by rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, ha]
  mul_mem' {a b} ha hb x y := by
    calc
      x * (a * b) * y = (x * a) * b * y := by simp only [mul_assoc]
      _ = (x * a) * y * b := hb (x * a) y
      _ = (x * y * a) * b := by rw [ha x y]
      _ = x * y * (a * b) := by simp only [mul_assoc]

/-- The center $Z(A) = \{a \in A \mid \forall x \in A,\, ax = xa\}$ of an associative algebra $A$,
bundled as a non-unital subalgebra (Lemma 5.2). -/
def algCenter : NonUnitalSubalgebra K A where
  carrier := {a | ∀ x : A, a * x = x * a}
  add_mem' ha hb x := by rw [add_mul, mul_add, ha x, hb x]
  zero_mem' x := by simp
  smul_mem' c a ha x := by rw [smul_mul_assoc, mul_smul_comm, ha x]
  mul_mem' {a b} ha hb x := by
    calc
      a * b * x = a * (b * x) := mul_assoc a b x
      _ = a * (x * b) := by rw [hb x]
      _ = a * x * b := (mul_assoc a x b).symm
      _ = x * a * b := by rw [ha x]
      _ = x * (a * b) := mul_assoc x a b

variable {K A}

@[simp, grind =]
theorem mem_leftCenter {a : A} : a ∈ leftCenter K A ↔ ∀ x y : A, x * a * y = a * x * y := Iff.rfl

@[simp, grind =]
theorem mem_rightCenter {a : A} : a ∈ rightCenter K A ↔ ∀ x y : A, x * a * y = x * y * a := Iff.rfl

@[simp, grind =]
theorem mem_algCenter {a : A} : a ∈ algCenter K A ↔ ∀ x : A, a * x = x * a := Iff.rfl

/-- Lemma 5.2: $\mathrm{Ann}_l(A) \subseteq Z_l(A)$. -/
theorem leftAnnihilator_le_leftCenter : leftAnnihilator K A ≤ (leftCenter K A).toSubmodule := by
  intro a ha x y
  rw [mem_leftAnnihilator] at ha
  rw [mul_assoc, ha y, mul_zero, ha x, zero_mul]

/-- Lemma 5.2: $\mathrm{Ann}_r(A) \subseteq Z_r(A)$. -/
theorem rightAnnihilator_le_rightCenter :
    rightAnnihilator K A ≤ (rightCenter K A).toSubmodule := by
  intro a ha x y
  rw [mem_rightAnnihilator] at ha
  rw [ha x, zero_mul, ha (x * y)]

/-- Lemma 5.2: $A_0 \subseteq Z(A)$. -/
theorem biAnnihilator_le_algCenter : biAnnihilator K A ≤ (algCenter K A).toSubmodule := by
  intro a ha x
  rw [ha.1 x, ha.2 x]

/-- Lemma 5.3 (left): For $a \in A$, the following are equivalent:
(i) $l_a$ is a multiplier, (ii) $l_a$ is a weak multiplier, (iii) $a \in Z_l(A)$. -/
theorem leftMul_multiplier_tfae (a : A) :
    List.TFAE [
      IsMultiplier (LinearMap.mulLeft K a),
      IsWeakMultiplier (LinearMap.mulLeft K a),
      a ∈ leftCenter K A
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.isWeakMultiplier
  tfae_have 2 → 3 := fun h x y ↦ by
    have hxy := h x y
    simp only [LinearMap.mulLeft_apply] at hxy
    rw [mul_assoc, hxy, mul_assoc]
  tfae_have 3 → 1 := fun h x y ↦ by
    simp only [LinearMap.mulLeft_apply]
    constructor
    · rw [← mul_assoc, h x y, mul_assoc]
    · rw [mul_assoc]
  tfae_finish

/-- Lemma 5.3 (right): For $a \in A$, the following are equivalent:
(i) $r_a$ is a multiplier, (ii) $r_a$ is a weak multiplier, (iii) $a \in Z_r(A)$. -/
theorem rightMul_multiplier_tfae (a : A) :
    List.TFAE [
      IsMultiplier (LinearMap.mulRight K a),
      IsWeakMultiplier (LinearMap.mulRight K a),
      a ∈ rightCenter K A
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.isWeakMultiplier
  tfae_have 2 → 3 := fun h x y ↦ by
    have hxy := h x y
    simp only [LinearMap.mulRight_apply] at hxy
    exact hxy.symm.trans (mul_assoc x y a).symm
  tfae_have 3 → 1 := fun h x y ↦ by
    simp only [LinearMap.mulRight_apply]
    constructor
    · rw [mul_assoc]
    · exact (h x y).symm
  tfae_finish

/-- Lemma 5.3 (left weak multiplier): $l_a$ is a weak multiplier iff $a \in Z_l(A)$. -/
theorem isWeakMultiplier_mulLeft_iff (a : A) :
    IsWeakMultiplier (LinearMap.mulLeft K a) ↔ a ∈ leftCenter K A :=
  (leftMul_multiplier_tfae (K := K) a).out 2 3

/-- Lemma 5.3 (left multiplier): $l_a$ is a multiplier iff $a \in Z_l(A)$. -/
theorem isMultiplier_mulLeft_iff (a : A) :
    IsMultiplier (LinearMap.mulLeft K a) ↔ a ∈ leftCenter K A :=
  (leftMul_multiplier_tfae (K := K) a).out 1 3

/-- Lemma 5.3 (right weak multiplier): $r_a$ is a weak multiplier iff $a \in Z_r(A)$. -/
theorem isWeakMultiplier_mulRight_iff (a : A) :
    IsWeakMultiplier (LinearMap.mulRight K a) ↔ a ∈ rightCenter K A :=
  (rightMul_multiplier_tfae (K := K) a).out 2 3

/-- Lemma 5.3 (right multiplier): $r_a$ is a multiplier iff $a \in Z_r(A)$. -/
theorem isMultiplier_mulRight_iff (a : A) :
    IsMultiplier (LinearMap.mulRight K a) ↔ a ∈ rightCenter K A :=
  (rightMul_multiplier_tfae (K := K) a).out 1 3

/-- Lemma 5.4 (right identity): If $A$ has a right identity $e$, every left central element is
central and $\mathrm{Ann}_l(A) = \{0\}$. -/
theorem mem_algCenter_of_isRightIdentity {e : A} (he : ∀ x : A, x * e = x)
    {a : A} (ha : a ∈ leftCenter K A) : a ∈ algCenter K A := fun x ↦ by
  calc
    a * x = a * x * e := (he (a * x)).symm
    _ = x * a * e := (ha x e).symm
    _ = x * a := he (x * a)

omit [SMulCommClass K A A] in
/-- Lemma 5.4 (right identity annihilator): If $A$ has a right identity $e$, then
$\mathrm{Ann}_l(A) = \{0\}$. -/
theorem leftAnnihilator_eq_bot_of_isRightIdentity {e : A} (he : ∀ x : A, x * e = x) :
    leftAnnihilator K A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot, ← he a]
  exact ha e

/-- Lemma 5.4 (left identity): If $A$ has a left identity $e$, every right central element is
central and $\mathrm{Ann}_r(A) = \{0\}$. -/
theorem mem_algCenter_of_isLeftIdentity {e : A} (he : ∀ x : A, e * x = x)
    {a : A} (ha : a ∈ rightCenter K A) : a ∈ algCenter K A := fun x ↦ by
  calc
    a * x = e * a * x := by rw [he a]
    _ = e * x * a := ha e x
    _ = x * a := by rw [he x]

omit [IsScalarTower K A A] in
/-- Lemma 5.4 (left identity annihilator): If $A$ has a left identity $e$, then
$\mathrm{Ann}_r(A) = \{0\}$. -/
theorem rightAnnihilator_eq_bot_of_isLeftIdentity {e : A} (he : ∀ x : A, e * x = x) :
    rightAnnihilator K A = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot, ← he a]
  exact ha e

/-- Theorem 5.5 (left identity, map characterization): If $A$ has a left identity $e$, then every
weak multiplier $T$ of $A$ equals $l_{T(e)}$ with $T(e) \in Z_l(A)$, and is therefore a linear
multiplier. -/
theorem eq_mulLeft_of_isLeftIdentity {e : A} (he : ∀ x : A, e * x = x)
    {T : A → A} (hT : IsWeakMultiplier T) :
    T (e) ∈ leftCenter K A ∧ (∀ x : A, T x = T e * x) ∧ IsLinearMap K T ∧ IsMultiplier T := by
  have hTe : ∀ x : A, T x = T e * x := fun x ↦ by rw [← he (T x), hT e x]
  have heq : T = LinearMap.mulLeft K (T e) := funext hTe
  have hmem : T e ∈ leftCenter K A :=
    (isWeakMultiplier_mulLeft_iff (K := K) (T e)).mp (heq ▸ hT)
  have hM : IsMultiplier T := by rw [heq]; exact (isMultiplier_mulLeft_iff (K := K) (T e)).mpr hmem
  have hL : IsLinearMap K T := by rw [heq]; exact (LinearMap.mulLeft K (T e)).isLinear
  exact ⟨hmem, hTe, hL, hM⟩

/-- Theorem 5.5 (right identity, map characterization): If $A$ has a right identity $e$, then every
weak multiplier $T$ of $A$ equals $r_{T(e)}$ with $T(e) \in Z_r(A)$, and is therefore a linear
multiplier. -/
theorem eq_mulRight_of_isRightIdentity {e : A} (he : ∀ x : A, x * e = x)
    {T : A → A} (hT : IsWeakMultiplier T) :
    T (e) ∈ rightCenter K A ∧ (∀ x : A, T x = x * T e) ∧ IsLinearMap K T ∧ IsMultiplier T := by
  have hTe : ∀ x : A, T x = x * T e := fun x ↦ by rw [← he (T x), ← hT x e]
  have heq : T = LinearMap.mulRight K (T e) := funext hTe
  have hmem : T e ∈ rightCenter K A :=
    (isWeakMultiplier_mulRight_iff (K := K) (T e)).mp (heq ▸ hT)
  have hM : IsMultiplier T := by rw [heq]; exact (isMultiplier_mulRight_iff (K := K) (T e)).mpr hmem
  have hL : IsLinearMap K T := by rw [heq]; exact (LinearMap.mulRight K (T e)).isLinear
  exact ⟨hmem, hTe, hL, hM⟩

section CenterIdeals

variable (K A)

/-- The two-sided ideal $\mathrm{Ann}_l(A)$ restricted inside $Z_l(A)$. -/
def leftAnnihilatorInLeftCenter : TwoSidedIdeal (leftCenter K A) :=
  TwoSidedIdeal.mk' {a : leftCenter K A | ∀ x : A, (a : A) * x = 0}
    (fun x ↦ zero_mul x)
    (fun ha hb x ↦ by change ((_ + _ : A) * x = 0); rw [add_mul, ha x, hb x, add_zero])
    (fun ha x ↦ by change ((-(_ : A)) * x = 0); rw [neg_mul, ha x, neg_zero])
    (fun {a b} hb x ↦ by change (((a : A) * (b : A)) * x = 0); rw [mul_assoc, hb x, mul_zero])
    (fun {a b} ha x ↦ by change (((a : A) * (b : A)) * x = 0); rw [mul_assoc, ha ((b : A) * x)])

variable {K A}

@[simp, grind =]
theorem mem_leftAnnihilatorInLeftCenter {a : leftCenter K A} :
    a ∈ leftAnnihilatorInLeftCenter K A ↔ ∀ x : A, (a : A) * x = 0 := by
  simp [leftAnnihilatorInLeftCenter]

/-- `leftAnnihilatorInLeftCenter K A` is `K`-scalar-invariant. -/
instance instIsSMulInvariantLeftAnnihilatorInLeftCenter :
    (leftAnnihilatorInLeftCenter K A).IsSMulInvariant K :=
  ⟨fun c _ ha x ↦ by
    rw [mem_leftAnnihilatorInLeftCenter] at ha
    change (c • (_ : A) - 0) * x = 0
    rw [sub_zero, smul_mul_assoc, ha x, smul_zero]⟩

variable (K A) in
/-- The non-unital algebra homomorphism $\phi : Z_l(A) \to LM(A)$ sending $a \mapsto l_a$. -/
def leftCenterToLinearMultiplier :
    leftCenter K A →ₙₐ[K] linearMultiplierSubalgebra K A where
  toFun a := ⟨LinearMap.mulLeft K (a : A),
    (isMultiplier_mulLeft_iff (K := K) (a : A)).mpr a.2⟩
  map_mul' a b := by
    apply Subtype.ext; apply LinearMap.ext; intro x; simp [LinearMap.mulLeft_apply]
  map_zero' := by apply Subtype.ext; apply LinearMap.ext; intro x; simp
  map_add' a b := by apply Subtype.ext; apply LinearMap.ext; intro x; simp [add_mul]
  map_smul' c a := by apply Subtype.ext; apply LinearMap.ext; intro x; simp [smul_mul_assoc]

@[simp, grind =]
theorem leftCenterToLinearMultiplier_apply (a : leftCenter K A) (x : A) :
    (leftCenterToLinearMultiplier K A a : Module.End K A) x = (a : A) * x := rfl

/-- Theorem 5.5 (left identity isomorphism): When $A$ has a left identity $e$, $\phi : Z_l(A) \to
LM(A)$ induces an algebra isomorphism $\overline{\phi} : Z_l(A)/\mathrm{Ann}_l(A) \simeq_{na}
LM(A)$. -/
noncomputable def leftCenterQuotEquivLinearMultiplier {e : A} (he : ∀ x : A, e * x = x) :
    (leftCenter K A ⧸ leftAnnihilatorInLeftCenter K A) ≃ₙₐ[K] linearMultiplierSubalgebra K A :=
  let liftHom : (leftCenter K A ⧸ leftAnnihilatorInLeftCenter K A) →ₙₐ[K]
      linearMultiplierSubalgebra K A :=
    TwoSidedIdeal.Quotient.liftNonUnitalAlgHom (leftAnnihilatorInLeftCenter K A)
      (leftCenterToLinearMultiplier K A) fun a ha ↦ by
        rw [mem_leftAnnihilatorInLeftCenter] at ha
        apply Subtype.ext; apply LinearMap.ext; intro x; exact ha x
  have hbij : Function.Bijective liftHom := by
    constructor
    · intro q₁ q₂ hq
      rcases TwoSidedIdeal.Quotient.mk_surjective _ q₁ with ⟨a, rfl⟩
      rcases TwoSidedIdeal.Quotient.mk_surjective _ q₂ with ⟨b, rfl⟩
      change TwoSidedIdeal.Quotient.mk _ a = TwoSidedIdeal.Quotient.mk _ b
      rw [TwoSidedIdeal.Quotient.eq, mem_leftAnnihilatorInLeftCenter]
      intro x
      change ((a : A) - (b : A)) * x = 0
      rw [sub_mul, sub_eq_zero]
      have hx := LinearMap.congr_fun (congrArg Subtype.val hq) x
      dsimp only [liftHom] at hx
      rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk,
        TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk] at hx
      exact hx
    · intro T
      have hTe := eq_mulLeft_of_isLeftIdentity (K := K) he T.2.isWeakMultiplier
      refine ⟨TwoSidedIdeal.Quotient.mk _ ⟨T.1 e, hTe.1⟩, ?_⟩
      apply Subtype.ext; apply LinearMap.ext; intro x
      dsimp only [liftHom]
      rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk]
      exact (hTe.2.1 x).symm
  let eqv := Equiv.ofBijective liftHom hbij
  { toFun := liftHom, invFun := eqv.symm, left_inv := eqv.left_inv, right_inv := eqv.right_inv,
    map_mul' := map_mul liftHom, map_add' := map_add liftHom, map_smul' := map_smul liftHom }

@[simp, grind =]
theorem leftCenterQuotEquivLinearMultiplier_mk {e : A} (he : ∀ x : A, e * x = x)
    (a : leftCenter K A) (x : A) :
    (leftCenterQuotEquivLinearMultiplier (K := K) he
      (TwoSidedIdeal.Quotient.mk (leftAnnihilatorInLeftCenter K A) a) : Module.End K A) x =
      (a : A) * x := by
  change (TwoSidedIdeal.Quotient.liftNonUnitalAlgHom (leftAnnihilatorInLeftCenter K A)
    (leftCenterToLinearMultiplier K A) _ (TwoSidedIdeal.Quotient.mk _ a) : Module.End K A) x = _
  rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk]; rfl

variable (K A) in
/-- The two-sided ideal $\mathrm{Ann}_r(A)$ restricted inside $Z_r(A)$. -/
def rightAnnihilatorInRightCenter : TwoSidedIdeal (rightCenter K A) :=
  TwoSidedIdeal.mk' {a : rightCenter K A | ∀ x : A, x * (a : A) = 0}
    (fun x ↦ mul_zero x)
    (fun ha hb x ↦ by change x * (_ + _ : A) = 0; rw [mul_add, ha x, hb x, add_zero])
    (fun ha x ↦ by change x * (-(_ : A)) = 0; rw [mul_neg, ha x, neg_zero])
    (fun {a b} hb x ↦ by change x * ((a : A) * (b : A)) = 0; rw [← mul_assoc, hb (x * (a : A))])
    (fun {a b} ha x ↦ by change x * ((a : A) * (b : A)) = 0; rw [← mul_assoc, ha x, zero_mul])

@[simp, grind =]
theorem mem_rightAnnihilatorInRightCenter {a : rightCenter K A} :
    a ∈ rightAnnihilatorInRightCenter K A ↔ ∀ x : A, x * (a : A) = 0 := by
  simp [rightAnnihilatorInRightCenter]

/-- `rightAnnihilatorInRightCenter K A` is `K`-scalar-invariant. -/
instance instIsSMulInvariantRightAnnihilatorInRightCenter :
    (rightAnnihilatorInRightCenter K A).IsSMulInvariant K :=
  ⟨fun c _ ha x ↦ by
    rw [mem_rightAnnihilatorInRightCenter] at ha
    change x * (c • (_ : A) - 0) = 0
    rw [sub_zero, mul_smul_comm, ha x, smul_zero]⟩

variable (K A) in
/-- The non-unital algebra homomorphism $\psi : Z_r(A) \to LM(A)$ sending $a \mapsto r_a$. -/
def rightCenterToLinearMultiplier :
    rightCenter K A →ₙₐ[K] linearMultiplierSubalgebra K A where
  toFun a := ⟨LinearMap.mulRight K (a : A),
    (isMultiplier_mulRight_iff (K := K) (a : A)).mpr a.2⟩
  map_mul' a b := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change x * ((a : A) * (b : A)) = (x * (b : A)) * (a : A)
    rw [← mul_assoc, a.2 x (b : A)]
  map_zero' := by apply Subtype.ext; apply LinearMap.ext; intro x; simp
  map_add' a b := by apply Subtype.ext; apply LinearMap.ext; intro x; simp [mul_add]
  map_smul' c a := by apply Subtype.ext; apply LinearMap.ext; intro x; simp [mul_smul_comm]

@[simp, grind =]
theorem rightCenterToLinearMultiplier_apply (a : rightCenter K A) (x : A) :
    (rightCenterToLinearMultiplier K A a : Module.End K A) x = x * (a : A) := rfl

/-- Theorem 5.5 (right identity isomorphism): When $A$ has a right identity $e$, $\psi : Z_r(A) \to
LM(A)$ induces an algebra isomorphism $\overline{\psi} : Z_r(A)/\mathrm{Ann}_r(A) \simeq_{na}
LM(A)$. -/
noncomputable def rightCenterQuotEquivLinearMultiplier {e : A} (he : ∀ x : A, x * e = x) :
    (rightCenter K A ⧸ rightAnnihilatorInRightCenter K A) ≃ₙₐ[K]
      linearMultiplierSubalgebra K A :=
  let liftHom : (rightCenter K A ⧸ rightAnnihilatorInRightCenter K A) →ₙₐ[K]
      linearMultiplierSubalgebra K A :=
    TwoSidedIdeal.Quotient.liftNonUnitalAlgHom (rightAnnihilatorInRightCenter K A)
      (rightCenterToLinearMultiplier K A) fun a ha ↦ by
        rw [mem_rightAnnihilatorInRightCenter] at ha
        apply Subtype.ext; apply LinearMap.ext; intro x; exact ha x
  have hbij : Function.Bijective liftHom := by
    constructor
    · intro q₁ q₂ hq
      rcases TwoSidedIdeal.Quotient.mk_surjective _ q₁ with ⟨a, rfl⟩
      rcases TwoSidedIdeal.Quotient.mk_surjective _ q₂ with ⟨b, rfl⟩
      change TwoSidedIdeal.Quotient.mk _ a = TwoSidedIdeal.Quotient.mk _ b
      rw [TwoSidedIdeal.Quotient.eq, mem_rightAnnihilatorInRightCenter]
      intro x
      change x * ((a : A) - (b : A)) = 0
      rw [mul_sub, sub_eq_zero]
      have hx := LinearMap.congr_fun (congrArg Subtype.val hq) x
      dsimp only [liftHom] at hx
      rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk,
        TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk] at hx
      exact hx
    · intro T
      have hTe := eq_mulRight_of_isRightIdentity (K := K) he T.2.isWeakMultiplier
      refine ⟨TwoSidedIdeal.Quotient.mk _ ⟨T.1 e, hTe.1⟩, ?_⟩
      apply Subtype.ext; apply LinearMap.ext; intro x
      dsimp only [liftHom]
      rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk]
      exact (hTe.2.1 x).symm
  let eqv := Equiv.ofBijective liftHom hbij
  { toFun := liftHom, invFun := eqv.symm, left_inv := eqv.left_inv, right_inv := eqv.right_inv,
    map_mul' := map_mul liftHom, map_add' := map_add liftHom, map_smul' := map_smul liftHom }

@[simp, grind =]
theorem rightCenterQuotEquivLinearMultiplier_mk {e : A} (he : ∀ x : A, x * e = x)
    (a : rightCenter K A) (x : A) :
    (rightCenterQuotEquivLinearMultiplier (K := K) he
      (TwoSidedIdeal.Quotient.mk (rightAnnihilatorInRightCenter K A) a) : Module.End K A) x =
      x * (a : A) := by
  change (TwoSidedIdeal.Quotient.liftNonUnitalAlgHom (rightAnnihilatorInRightCenter K A)
    (rightCenterToLinearMultiplier K A) _ (TwoSidedIdeal.Quotient.mk _ a) : Module.End K A) x = _
  rw [TwoSidedIdeal.Quotient.liftNonUnitalAlgHom_mk]; rfl

/-- Theorem 5.5 (unital case): If $A$ has a two-sided identity $e$, then $Z(A) \simeq_{na} LM(A)$
via $a \mapsto l_a$. -/
noncomputable def algCenterEquivLinearMultiplier {e : A}
    (hle : ∀ x : A, e * x = x) (hre : ∀ x : A, x * e = x) :
    algCenter K A ≃ₙₐ[K] linearMultiplierSubalgebra K A :=
  let toHom : algCenter K A →ₙₐ[K] linearMultiplierSubalgebra K A :=
    { toFun := fun a ↦ ⟨LinearMap.mulLeft K (a : A),
        (isMultiplier_mulLeft_iff (K := K) (a : A)).mpr (fun x y ↦ by rw [a.2 x])⟩
      map_mul' := fun a b ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro x; simp [LinearMap.mulLeft_apply]
      map_zero' := by apply Subtype.ext; apply LinearMap.ext; intro x; simp
      map_add' := fun a b ↦ by apply Subtype.ext; apply LinearMap.ext; intro x; simp [add_mul]
      map_smul' := fun c a ↦ by
        apply Subtype.ext; apply LinearMap.ext; intro x; simp [smul_mul_assoc] }
  have hbij : Function.Bijective toHom := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h : (a : A) * e = (b : A) * e := LinearMap.congr_fun (congrArg Subtype.val hab) e
      simpa [hre] using h
    · intro T
      have hTe := eq_mulLeft_of_isLeftIdentity (K := K) hle T.2.isWeakMultiplier
      have hZc : T.1 e ∈ algCenter K A := mem_algCenter_of_isRightIdentity hre hTe.1
      refine ⟨⟨T.1 e, hZc⟩, ?_⟩
      apply Subtype.ext; apply LinearMap.ext; intro x
      exact (hTe.2.1 x).symm
  let eqv := Equiv.ofBijective toHom hbij
  { toFun := toHom, invFun := eqv.symm, left_inv := eqv.left_inv, right_inv := eqv.right_inv,
    map_mul' := map_mul toHom, map_add' := map_add toHom, map_smul' := map_smul toHom }

@[simp, grind =]
theorem algCenterEquivLinearMultiplier_apply {e : A}
    (hle : ∀ x : A, e * x = x) (hre : ∀ x : A, x * e = x)
    (a : algCenter K A) (x : A) :
    (algCenterEquivLinearMultiplier (K := K) hle hre a : Module.End K A) x = (a : A) * x := rfl

end CenterIdeals

end AssociativeCenters

section UnitalCenter

variable (K A : Type*) [CommRing K] [Ring A] [Algebra K A]

/-- Theorem 5.5 (unital `Algebra K A` version): For any unital associative $K$-algebra $A$,
`Subalgebra.center K A ≃ₐ[K] linearMultiplierSubalgebra K A` via $a \mapsto l_a$. -/
noncomputable def centerEquivLinearMultiplier :
    Subalgebra.center K A ≃ₐ[K] linearMultiplierSubalgebra K A where
  toFun a :=
    ⟨LinearMap.mulLeft K (a : A),
      (isMultiplier_mulLeft_iff (K := K) (a : A)).mpr fun x y ↦ by
        rw [(Subalgebra.mem_center_iff.mp a.2) x]⟩
  invFun T :=
    ⟨T.1 1, Subalgebra.mem_center_iff.mpr fun x ↦ by
      have hTe :=
        eq_mulLeft_of_isLeftIdentity (K := K) (fun y ↦ one_mul y) T.2.isWeakMultiplier
      exact (mem_algCenter_of_isRightIdentity (fun y ↦ mul_one y) hTe.1 x).symm⟩
  left_inv a := Subtype.ext (by simp [LinearMap.mulLeft_apply])
  right_inv T := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    have hTe := eq_mulLeft_of_isLeftIdentity (K := K) (fun y ↦ one_mul y) T.2.isWeakMultiplier
    exact (hTe.2.1 x).symm
  map_mul' a b := by
    apply Subtype.ext; apply LinearMap.ext; intro x; simp [LinearMap.mulLeft_apply]
  map_add' a b := by
    apply Subtype.ext; apply LinearMap.ext; intro x; simp [LinearMap.mulLeft_apply, add_mul]
  commutes' c := by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change LinearMap.mulLeft K (algebraMap K A c) x =
      (algebraMap K (linearMultiplierSubalgebra K A) c : Module.End K A) x
    rw [LinearMap.mulLeft_apply, ← Algebra.smul_def]
    rfl

@[simp, grind =]
theorem centerEquivLinearMultiplier_apply (a : Subalgebra.center K A) (x : A) :
    (centerEquivLinearMultiplier K A a : Module.End K A) x = (a : A) * x := rfl

end UnitalCenter

end Papers.arxiv_2301_03735
