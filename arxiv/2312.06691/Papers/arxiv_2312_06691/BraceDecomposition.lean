module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06691.BraceFunctoriality

/-!
# Brace Decompositions, Cycle Bases, and Adjoint Equivariance

This module formalizes Proposition 2 (`\label{p2}`, Eq. 13), the order-$6$ counterexample and sharp
repaired uniqueness theorem, cycle bases, the Corollary of Proposition 2, and Proposition 3
(`\label{p3}`) from Section 2 of Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups
never act as Frobenius groups* (`arXiv:2312.06691v1`, `main.tex` lines 413–458).

## Main declarations

- `Papers.«arxiv-2312.06691».brace_circ_eq_expLeft_circ_expRight`: Eq. (13)
  $b \circ a = {}^b a \circ b^a$ in Proposition 2 (`\label{p2}`).
- `Papers.«arxiv-2312.06691».Order6TrivialBrace`,
  `Papers.«arxiv-2312.06691».Order6NonabelianBrace`,
  `Papers.«arxiv-2312.06691».not_nonempty_leftBraceEquiv_order6`: order-$6$ counterexample showing
  that a brace $A = I \oplus J$ decomposed into complementary right ideals is not uniquely
  determined by the sub-braces $I$ and $J$ alone without their mutual exponential actions.
- `Papers.«arxiv-2312.06691».leftBraceEquivOfComplActions`,
  `Papers.«arxiv-2312.06691».leftBraceEquivOfComplActions_unique`: sharp repaired Proposition 2
  when mutual exponential actions are specified.
- `Papers.«arxiv-2312.06691».IsCycleBase`,
  `Papers.«arxiv-2312.06691».isCycleBase_range_retractionMap`: cycle bases and the cycle base
  $\sigma X \subseteq A(X)$.
- `Papers.«arxiv-2312.06691».sigma_eq_self_of_isIdeal_compl`,
  `Papers.«arxiv-2312.06691».sigma_eq_circ_conj_of_isIdeal_compl`,
  `Papers.«arxiv-2312.06691».leftBraceEquivOfTwoSidedIdealCompl`: Corollary of Proposition 2 for
  $A = I \oplus J$ with an ideal $I$ and a right ideal $J$.
- `Papers.«arxiv-2312.06691».retractionMap_permGroup_smul`,
  `Papers.«arxiv-2312.06691».retractionMap_structuralAdjoint_smul`: Proposition 3 (`\label{p3}`),
  equivariance of $\sigma : X \to A(X)$ under $G(X) \simeq A(X)^\circ$.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Proposition 2, Eq. (13), Order-6 Counterexample, and Repaired Uniqueness -/

section Proposition2

section Eq13

variable {A : Type*} [LeftBrace A]

/-- Eq. (13) (`main.tex` lines 419–428): in every brace $A$, $b \circ a = {}^b a \circ b^a$, where
$b^a = \sigma_a^{-1}(b)$ and ${}^b a = b^a \cdot a$. -/
theorem brace_circ_eq_expLeft_circ_expRight (a b : A) :
    circ b a = circ (expLeft A b a) (expRight A b a) := by
  calc circ b a = expRight A b a + a := rfl
    _ = a + expRight A b a := add_comm _ _
    _ = (YangBaxter.CycleSet.sigma (expRight A b a)).symm
          (YangBaxter.CycleSet.sigma (expRight A b a) a) + expRight A b a := by
        rw [Equiv.symm_apply_apply]
    _ = circ (expLeft A b a) (expRight A b a) := rfl

/-- When $J$ is a right ideal of $A$ and $b \in J$, $b^a = \sigma_a^{-1}(b) \in J$ for all
$a \in A$ (`main.tex` line 427). -/
theorem expRight_mem_of_isRightIdeal {J : AddSubgroup A} (hJ : IsRightIdealAddSubgroup J)
    (a : A) {b : A} (hb : b ∈ J) : expRight A b a ∈ J :=
  hJ.sigma_symm_mem a hb

/-- When $I$ is a right ideal of $A$ and $a \in I$, ${}^b a = b^a \cdot a \in I$ for all $b \in A$
(`main.tex` line 427). -/
theorem expLeft_mem_of_isRightIdeal {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I)
    (b : A) {a : A} (ha : a ∈ I) : expLeft A b a ∈ I :=
  hI.sigma_mem (expRight A b a) ha

end Eq13

section Order6Counterexample

/-- Canonical `LeftBrace` structure on `↥(IsRightIdealAddSubgroup.toSubbrace I hI)`. -/
@[instance_reducible]
def IsRightIdealAddSubgroup.toSubbraceLeftBrace {A : Type*} [LeftBrace A]
    {I : AddSubgroup A} (hI : IsRightIdealAddSubgroup I) :
    LeftBrace (IsRightIdealAddSubgroup.toSubbrace I hI) where
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  mul_add_add_self a b c := Subtype.ext (LeftBrace.mul_add_add_self a.1 b.1 c.1)

/-- Underlying carrier `ZMod 3 × ZMod 2` for the order-$6$ trivial brace in the Proposition 2
counterexample (`README.md#formalization-notes`). -/
@[ext] structure Order6TrivialBrace where
  /-- Construct an element from `ZMod 3 × ZMod 2`. -/
  mk ::
  /-- First coordinate in `ZMod 3`. -/
  fst : ZMod 3
  /-- Second coordinate in `ZMod 2`. -/
  snd : ZMod 2
  deriving DecidableEq

/-- Canonical equivalence `Order6TrivialBrace ≃ ZMod 3 × ZMod 2`. -/
def Order6TrivialBrace.equivProd : Order6TrivialBrace ≃ ZMod 3 × ZMod 2 where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOrder6TrivialBrace : Fintype Order6TrivialBrace :=
  Fintype.ofEquiv (ZMod 3 × ZMod 2) Order6TrivialBrace.equivProd.symm

/-- Additive abelian group structure on `Order6TrivialBrace`. -/
@[instance_reducible]
def addCommGroupOrder6TrivialBrace : AddCommGroup Order6TrivialBrace where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Trivial `LeftBrace` structure on `Order6TrivialBrace` (abelian adjoint group $C_3 \times C_2$).
-/
instance instLeftBraceOrder6TrivialBrace : LeftBrace Order6TrivialBrace :=
  @leftBraceOfCircleGroup Order6TrivialBrace addCommGroupOrder6TrivialBrace
    (fun a b ↦ ⟨a.fst + b.fst, a.snd + b.snd⟩) (fun a ↦ ⟨-a.fst, -a.snd⟩)
    (by intro a b c; ext <;> exact add_assoc _ _ _)
    (by intro a; ext <;> exact zero_add _)
    (by intro a; ext <;> exact add_zero _)
    (by intro a; ext <;> exact neg_add_cancel _)
    (by intro a; ext <;> exact add_neg_cancel _)
    (by intro a b c; ext
        · change (a.fst + b.fst) + c.fst = (a.fst + c.fst - c.fst) + (b.fst + c.fst); ring
        · change (a.snd + b.snd) + c.snd = (a.snd + c.snd - c.snd) + (b.snd + c.snd); ring)

/-- Underlying carrier `ZMod 3 × ZMod 2` for the order-$6$ non-abelian brace in the Proposition 2
counterexample (`README.md#formalization-notes`). -/
@[ext] structure Order6NonabelianBrace where
  /-- Construct an element from `ZMod 3 × ZMod 2`. -/
  mk ::
  /-- First coordinate in `ZMod 3`. -/
  fst : ZMod 3
  /-- Second coordinate in `ZMod 2`. -/
  snd : ZMod 2
  deriving DecidableEq

/-- Canonical equivalence `Order6NonabelianBrace ≃ ZMod 3 × ZMod 2`. -/
def Order6NonabelianBrace.equivProd : Order6NonabelianBrace ≃ ZMod 3 × ZMod 2 where
  toFun a := (a.fst, a.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOrder6NonabelianBrace : Fintype Order6NonabelianBrace :=
  Fintype.ofEquiv (ZMod 3 × ZMod 2) Order6NonabelianBrace.equivProd.symm

/-- Additive abelian group structure on `Order6NonabelianBrace`. -/
@[instance_reducible]
def addCommGroupOrder6NonabelianBrace : AddCommGroup Order6NonabelianBrace where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul z a := ⟨z • a.fst, z • a.snd⟩
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Circle operation $(x_1, y_1) \circ (x_2, y_2) = ((-1)^{y_2} x_1 + x_2, y_1 + y_2)$ on
`Order6NonabelianBrace`. -/
def order6NonabelianCirc (a b : Order6NonabelianBrace) : Order6NonabelianBrace :=
  ⟨(if b.snd = 0 then a.fst else -a.fst) + b.fst, a.snd + b.snd⟩

/-- Adjoint inverse $(x, y)' = (-(-1)^y x, -y)$ on `Order6NonabelianBrace`. -/
def order6NonabelianInv (a : Order6NonabelianBrace) : Order6NonabelianBrace :=
  ⟨if a.snd = 0 then -a.fst else a.fst, -a.snd⟩

/-- Non-trivial `LeftBrace` structure on `Order6NonabelianBrace` with circle operation
`order6NonabelianCirc` (adjoint group $S_3$). -/
instance instLeftBraceOrder6NonabelianBrace : LeftBrace Order6NonabelianBrace :=
  @leftBraceOfCircleGroup Order6NonabelianBrace addCommGroupOrder6NonabelianBrace
    order6NonabelianCirc order6NonabelianInv
    (by rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
        ext <;> (fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
          fin_cases x₃ <;> fin_cases y₃ <;> decide))
    (by rintro ⟨x, y⟩; ext <;> (fin_cases x <;> fin_cases y <;> decide))
    (by rintro ⟨x, y⟩; ext <;> (fin_cases x <;> fin_cases y <;> decide))
    (by rintro ⟨x, y⟩; ext <;> (fin_cases x <;> fin_cases y <;> decide))
    (by rintro ⟨x, y⟩; ext <;> (fin_cases x <;> fin_cases y <;> decide))
    (by rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩
        ext <;> (fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
          fin_cases x₃ <;> fin_cases y₃ <;> decide))

/-- The order-$3$ right ideal $I_1 = \mathbb{Z}/3\mathbb{Z} \times \{0\}$ of `Order6TrivialBrace`.
-/
def order6TrivialIdealI : AddSubgroup Order6TrivialBrace where
  carrier := {a | a.snd = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.snd + b.snd = 0
    rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change -a.snd = 0
    rw [ha, neg_zero]

/-- The order-$2$ right ideal $J_1 = \{0\} \times \mathbb{Z}/2\mathbb{Z}$ of `Order6TrivialBrace`.
-/
def order6TrivialIdealJ : AddSubgroup Order6TrivialBrace where
  carrier := {a | a.fst = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.fst + b.fst = 0
    rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change -a.fst = 0
    rw [ha, neg_zero]

/-- The order-$3$ right ideal $I_2 = \mathbb{Z}/3\mathbb{Z} \times \{0\}$ of
`Order6NonabelianBrace`. -/
def order6NonabelianIdealI : AddSubgroup Order6NonabelianBrace where
  carrier := {a | a.snd = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.snd + b.snd = 0
    rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change -a.snd = 0
    rw [ha, neg_zero]

/-- The order-$2$ right ideal $J_2 = \{0\} \times \mathbb{Z}/2\mathbb{Z}$ of
`Order6NonabelianBrace`. -/
def order6NonabelianIdealJ : AddSubgroup Order6NonabelianBrace where
  carrier := {a | a.fst = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.fst + b.fst = 0
    rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change -a.fst = 0
    rw [ha, neg_zero]

/-- `order6TrivialIdealI` is a right ideal of `Order6TrivialBrace`. -/
theorem isRightIdeal_order6TrivialIdealI : IsRightIdealAddSubgroup order6TrivialIdealI := by
  intro a ha b
  rw [juxt_eq_circ_sub, circ_leftBraceOfCircleGroup]
  change (a.snd + b.snd - a.snd) - b.snd = 0
  change a.snd = 0 at ha
  rw [ha]
  simp

/-- `order6TrivialIdealJ` is a right ideal of `Order6TrivialBrace`. -/
theorem isRightIdeal_order6TrivialIdealJ : IsRightIdealAddSubgroup order6TrivialIdealJ := by
  intro a ha b
  rw [juxt_eq_circ_sub, circ_leftBraceOfCircleGroup]
  change (a.fst + b.fst - a.fst) - b.fst = 0
  change a.fst = 0 at ha
  rw [ha]
  simp

/-- `order6NonabelianIdealI` is a right ideal of `Order6NonabelianBrace`. -/
theorem isRightIdeal_order6NonabelianIdealI : IsRightIdealAddSubgroup order6NonabelianIdealI := by
  rintro ⟨x, y⟩ hy ⟨u, v⟩
  rw [juxt_eq_circ_sub, circ_leftBraceOfCircleGroup]
  change (order6NonabelianCirc ⟨x, y⟩ ⟨u, v⟩ - ⟨x, y⟩ - ⟨u, v⟩).snd = 0
  change y = 0 at hy
  subst hy
  fin_cases x <;> fin_cases u <;> fin_cases v <;> decide

/-- `order6NonabelianIdealJ` is a right ideal of `Order6NonabelianBrace`. -/
theorem isRightIdeal_order6NonabelianIdealJ : IsRightIdealAddSubgroup order6NonabelianIdealJ := by
  rintro ⟨x, y⟩ hx ⟨u, v⟩
  rw [juxt_eq_circ_sub, circ_leftBraceOfCircleGroup]
  change (order6NonabelianCirc ⟨x, y⟩ ⟨u, v⟩ - ⟨x, y⟩ - ⟨u, v⟩).fst = 0
  change x = 0 at hx
  subst hx
  fin_cases y <;> fin_cases u <;> fin_cases v <;> decide

/-- Both `Order6TrivialBrace` and `Order6NonabelianBrace` decompose into complementary right ideals
$I_k \oplus J_k$ with $I_1 \simeq I_2$ (order $3$) and $J_1 \simeq J_2$ (order $2$), yet they are
not isomorphic as braces (`README.md#formalization-notes`). -/
theorem not_nonempty_leftBraceEquiv_order6 :
    IsCompl order6TrivialIdealI order6TrivialIdealJ ∧
      IsCompl order6NonabelianIdealI order6NonabelianIdealJ ∧
      Nonempty (@LeftBraceEquiv
        (IsRightIdealAddSubgroup.toSubbrace order6TrivialIdealI isRightIdeal_order6TrivialIdealI)
        (IsRightIdealAddSubgroup.toSubbrace order6NonabelianIdealI
          isRightIdeal_order6NonabelianIdealI)
        (IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6TrivialIdealI)
        (IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6NonabelianIdealI)) ∧
      Nonempty (@LeftBraceEquiv
        (IsRightIdealAddSubgroup.toSubbrace order6TrivialIdealJ isRightIdeal_order6TrivialIdealJ)
        (IsRightIdealAddSubgroup.toSubbrace order6NonabelianIdealJ
          isRightIdeal_order6NonabelianIdealJ)
        (IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6TrivialIdealJ)
        (IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6NonabelianIdealJ)) ∧
      IsEmpty (LeftBraceEquiv Order6TrivialBrace Order6NonabelianBrace) := by
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace order6TrivialIdealI
      isRightIdeal_order6TrivialIdealI) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6TrivialIdealI
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace order6TrivialIdealJ
      isRightIdeal_order6TrivialIdealJ) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6TrivialIdealJ
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace order6NonabelianIdealI
      isRightIdeal_order6NonabelianIdealI) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6NonabelianIdealI
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace order6NonabelianIdealJ
      isRightIdeal_order6NonabelianIdealJ) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace isRightIdeal_order6NonabelianIdealJ
  have hc1 : IsCompl order6TrivialIdealI order6TrivialIdealJ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨(AddSubgroup.eq_bot_iff_forall _).mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro ⟨x, y⟩ hxy
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.mp hxy
      change y = 0 at h1
      change x = 0 at h2
      exact Order6TrivialBrace.ext h2 h1
    · rintro ⟨x, y⟩ _
      have hx : (⟨x, 0⟩ : Order6TrivialBrace) ∈ order6TrivialIdealI := rfl
      have hy : (⟨0, y⟩ : Order6TrivialBrace) ∈ order6TrivialIdealJ := rfl
      have heq : (⟨x, 0⟩ : Order6TrivialBrace) + ⟨0, y⟩ = ⟨x, y⟩ := by
        ext
        · exact add_zero x
        · exact zero_add y
      exact heq ▸ AddSubgroup.add_mem_sup hx hy
  have hc2 : IsCompl order6NonabelianIdealI order6NonabelianIdealJ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨(AddSubgroup.eq_bot_iff_forall _).mpr ?_, eq_top_iff.mpr ?_⟩
    · rintro ⟨x, y⟩ hxy
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.mp hxy
      change y = 0 at h1
      change x = 0 at h2
      exact Order6NonabelianBrace.ext h2 h1
    · rintro ⟨x, y⟩ _
      have hx : (⟨x, 0⟩ : Order6NonabelianBrace) ∈ order6NonabelianIdealI := rfl
      have hy : (⟨0, y⟩ : Order6NonabelianBrace) ∈ order6NonabelianIdealJ := rfl
      have heq : (⟨x, 0⟩ : Order6NonabelianBrace) + ⟨0, y⟩ = ⟨x, y⟩ := by
        ext
        · exact add_zero x
        · exact zero_add y
      exact heq ▸ AddSubgroup.add_mem_sup hx hy
  refine ⟨hc1, hc2, ?_, ?_, ?_⟩
  · refine ⟨
      { toFun := fun a ↦ ⟨⟨a.1.fst, 0⟩, rfl⟩
        invFun := fun b ↦ ⟨⟨b.1.fst, 0⟩, rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
          change y = 0 at hy
          exact Subtype.ext (Order6TrivialBrace.ext rfl hy.symm)
        right_inv := fun ⟨⟨x, y⟩, hy⟩ ↦ by
          change y = 0 at hy
          exact Subtype.ext (Order6NonabelianBrace.ext rfl hy.symm)
        map_add' := fun _ _ ↦ rfl
        map_mul' := by
          rintro ⟨⟨x₁, y₁⟩, hy₁⟩ ⟨⟨x₂, y₂⟩, hy₂⟩
          change y₁ = 0 at hy₁
          change y₂ = 0 at hy₂
          subst hy₁ hy₂
          apply Subtype.ext
          change (⟨((⟨x₁, 0⟩ : Order6TrivialBrace) * ⟨x₂, 0⟩).fst, 0⟩ : Order6NonabelianBrace) =
            (⟨x₁, 0⟩ : Order6NonabelianBrace) * ⟨x₂, 0⟩
          rw [← circ_eq_mul_swap, ← circ_eq_mul_swap,
            circ_leftBraceOfCircleGroup, circ_leftBraceOfCircleGroup]
          ext <;> (fin_cases x₁ <;> fin_cases x₂ <;> decide) }⟩
  · refine ⟨
      { toFun := fun a ↦ ⟨⟨0, a.1.snd⟩, rfl⟩
        invFun := fun b ↦ ⟨⟨0, b.1.snd⟩, rfl⟩
        left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
          change x = 0 at hx
          exact Subtype.ext (Order6TrivialBrace.ext hx.symm rfl)
        right_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
          change x = 0 at hx
          exact Subtype.ext (Order6NonabelianBrace.ext hx.symm rfl)
        map_add' := fun _ _ ↦ rfl
        map_mul' := by
          rintro ⟨⟨x₁, y₁⟩, hx₁⟩ ⟨⟨x₂, y₂⟩, hx₂⟩
          change x₁ = 0 at hx₁
          change x₂ = 0 at hx₂
          subst hx₁ hx₂
          apply Subtype.ext
          change (⟨0, ((⟨0, y₁⟩ : Order6TrivialBrace) * ⟨0, y₂⟩).snd⟩ : Order6NonabelianBrace) =
            (⟨0, y₁⟩ : Order6NonabelianBrace) * ⟨0, y₂⟩
          rw [← circ_eq_mul_swap, ← circ_eq_mul_swap,
            circ_leftBraceOfCircleGroup, circ_leftBraceOfCircleGroup]
          ext <;> (fin_cases y₁ <;> fin_cases y₂ <;> decide) }⟩
  · refine ⟨fun e ↦ ?_⟩
    have hcomm : ∀ x y : Order6NonabelianBrace, circ x y = circ y x := by
      intro x y
      have hmul : e.symm y * e.symm x = e.symm x * e.symm y := by
        rw [← circ_eq_mul_swap, ← circ_eq_mul_swap,
          circ_leftBraceOfCircleGroup, circ_leftBraceOfCircleGroup]
        ext <;> exact add_comm _ _
      have hpre := congr_arg e (show circ (e.symm x) (e.symm y) = circ (e.symm y) (e.symm x) by
        rw [circ_eq_mul_swap, circ_eq_mul_swap]; exact hmul)
      simpa only [LeftBraceEquiv.map_circ, LeftBraceEquiv.apply_symm_apply] using hpre
    have hneq := hcomm ⟨1, 0⟩ ⟨0, 1⟩
    rw [circ_leftBraceOfCircleGroup, circ_leftBraceOfCircleGroup] at hneq
    exact absurd (congrArg Order6NonabelianBrace.fst hneq) (by decide)

end Order6Counterexample

section RepairedUniqueness

/-- Internal direct-sum decomposition $A = I \oplus J$ into complementary additive subgroups
induces $I \times J \simeq+ A$. -/
noncomputable def addEquivOfIsCompl {A : Type*} [AddCommGroup A]
    {I J : AddSubgroup A} (hc : IsCompl I J) : I × J ≃+ A := by
  classical
  have hex : ∀ x : A, ∃ p : I × J, p.1.1 + p.2.1 = x := fun x ↦ by
    have hmem : x ∈ I ⊔ J := hc.sup_eq_top ▸ AddSubgroup.mem_top x
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hmem
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  have hinj : Function.Injective (fun p : I × J ↦ p.1.1 + p.2.1) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hdiff : a₁.1 - a₂.1 = b₂.1 - b₁.1 :=
      sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
    have hmemI : a₁.1 - a₂.1 ∈ I := I.sub_mem a₁.2 a₂.2
    have hmemJ : a₁.1 - a₂.1 ∈ J := hdiff ▸ J.sub_mem b₂.2 b₁.2
    have h0 : a₁.1 - a₂.1 = 0 := by
      rw [← AddSubgroup.mem_bot, ← hc.inf_eq_bot]
      exact AddSubgroup.mem_inf.mpr ⟨hmemI, hmemJ⟩
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
      (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans h0)).symm)
  exact
    { toFun := fun p ↦ p.1.1 + p.2.1
      invFun := fun x ↦ Classical.choose (hex x)
      left_inv := fun p ↦ hinj (Classical.choose_spec (hex (p.1.1 + p.2.1)))
      right_inv := fun x ↦ Classical.choose_spec (hex x)
      map_add' := fun p q ↦ by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel }

/-- Underlying additive isomorphism $A_1 \simeq+ A_2$ induced by $e_I : I_1 \simeq I_2$ and
$e_J : J_1 \simeq J_2$ on complementary right ideals. -/
noncomputable def leftBraceEquivOfComplActionsAddEquiv
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hIR₁ : IsRightIdealAddSubgroup I₁)
    (hJR₁ : IsRightIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hIR₂ : IsRightIdealAddSubgroup I₂)
    (hJR₂ : IsRightIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂)) : A₁ ≃+ A₂ :=
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂
  (addEquivOfIsCompl hc₁).symm.trans
    ((AddEquiv.prodCongr
      { toFun := fun a ↦ ⟨(eI ⟨a.1, a.2⟩).1, (eI ⟨a.1, a.2⟩).2⟩
        invFun := fun a ↦ ⟨(eI.symm ⟨a.1, a.2⟩).1, (eI.symm ⟨a.1, a.2⟩).2⟩
        left_inv := fun a ↦ Subtype.ext (congrArg Subtype.val (eI.symm_apply_apply ⟨a.1, a.2⟩))
        right_inv := fun a ↦ Subtype.ext (congrArg Subtype.val (eI.apply_symm_apply ⟨a.1, a.2⟩))
        map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val
          (eI.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) }
      { toFun := fun b ↦ ⟨(eJ ⟨b.1, b.2⟩).1, (eJ ⟨b.1, b.2⟩).2⟩
        invFun := fun b ↦ ⟨(eJ.symm ⟨b.1, b.2⟩).1, (eJ.symm ⟨b.1, b.2⟩).2⟩
        left_inv := fun b ↦ Subtype.ext (congrArg Subtype.val (eJ.symm_apply_apply ⟨b.1, b.2⟩))
        right_inv := fun b ↦ Subtype.ext (congrArg Subtype.val (eJ.apply_symm_apply ⟨b.1, b.2⟩))
        map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val
          (eJ.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) }).trans (addEquivOfIsCompl hc₂))

/-- Evaluation of `leftBraceEquivOfComplActionsAddEquiv` on $a + b$. -/
theorem leftBraceEquivOfComplActionsAddEquiv_apply_add
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hIR₁ : IsRightIdealAddSubgroup I₁)
    (hJR₁ : IsRightIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hIR₂ : IsRightIdealAddSubgroup I₂)
    (hJR₂ : IsRightIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂))
    (a : I₁) (b : J₁) :
    leftBraceEquivOfComplActionsAddEquiv hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ (a.1 + b.1) =
      (eI ⟨a.1, a.2⟩).1 + (eJ ⟨b.1, b.2⟩).1 := by
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂
  have hab : addEquivOfIsCompl hc₁ (a, b) = a.1 + b.1 := rfl
  have hsymm : (addEquivOfIsCompl hc₁).symm (a.1 + b.1) = (a, b) :=
    (addEquivOfIsCompl hc₁).symm_apply_eq.mpr hab.symm
  calc leftBraceEquivOfComplActionsAddEquiv hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ (a.1 + b.1)
      = (addEquivOfIsCompl hc₂)
          ((AddEquiv.prodCongr
            { toFun := fun a ↦ ⟨(eI ⟨a.1, a.2⟩).1, (eI ⟨a.1, a.2⟩).2⟩
              invFun := fun a ↦ ⟨(eI.symm ⟨a.1, a.2⟩).1, (eI.symm ⟨a.1, a.2⟩).2⟩
              left_inv := fun a ↦ Subtype.ext (congrArg Subtype.val
                (eI.symm_apply_apply ⟨a.1, a.2⟩))
              right_inv := fun a ↦ Subtype.ext (congrArg Subtype.val
                (eI.apply_symm_apply ⟨a.1, a.2⟩))
              map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val
                (eI.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) }
            { toFun := fun b ↦ ⟨(eJ ⟨b.1, b.2⟩).1, (eJ ⟨b.1, b.2⟩).2⟩
              invFun := fun b ↦ ⟨(eJ.symm ⟨b.1, b.2⟩).1, (eJ.symm ⟨b.1, b.2⟩).2⟩
              left_inv := fun b ↦ Subtype.ext (congrArg Subtype.val
                (eJ.symm_apply_apply ⟨b.1, b.2⟩))
              right_inv := fun b ↦ Subtype.ext (congrArg Subtype.val
                (eJ.apply_symm_apply ⟨b.1, b.2⟩))
              map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val
                (eJ.map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)) })
            ((addEquivOfIsCompl hc₁).symm (a.1 + b.1))) := rfl
    _ = (eI ⟨a.1, a.2⟩).1 + (eJ ⟨b.1, b.2⟩).1 := by
          rw [hsymm]
          rfl

/-- Sharp repaired Proposition 2 (`\label{p2}`, `main.tex` lines 415–428): let
$A_1 = I_1 \oplus J_1$ and $A_2 = I_2 \oplus J_2$ be internal direct-sum decompositions of braces
into right ideals. Any brace isomorphisms $e_I : I_1 \simeq I_2$ and $e_J : J_1 \simeq J_2$
intertwining the mutual exponential actions $(a, b) \mapsto b^a$ and $(b, a) \mapsto {}^b a$ extend
uniquely to a brace isomorphism $A_1 \simeq A_2$. -/
noncomputable def leftBraceEquivOfComplActions
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hIR₁ : IsRightIdealAddSubgroup I₁)
    (hJR₁ : IsRightIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hIR₂ : IsRightIdealAddSubgroup I₂)
    (hJR₂ : IsRightIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂))
    (hactR : ∀ (a : I₁) (b : J₁),
      (eJ ⟨expRight A₁ b.1 a.1, expRight_mem_of_isRightIdeal hJR₁ a.1 b.2⟩).1 =
        expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
    (hactL : ∀ (a : I₁) (b : J₁),
      (eI ⟨expLeft A₁ b.1 a.1, expLeft_mem_of_isRightIdeal hIR₁ b.1 a.2⟩).1 =
        expLeft A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1) :
    LeftBraceEquiv A₁ A₂ := by
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂
  let _ : LeftBrace (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂) :=
    IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂
  let eAdd : A₁ ≃+ A₂ := leftBraceEquivOfComplActionsAddEquiv hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ
  have heAdd_add_decomp : ∀ (a : I₁) (b : J₁),
      eAdd (a.1 + b.1) = (eI ⟨a.1, a.2⟩).1 + (eJ ⟨b.1, b.2⟩).1 :=
    leftBraceEquivOfComplActionsAddEquiv_apply_add hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ
  have heI_sigma_J : ∀ (a : I₁) (w : J₁),
      (eI ⟨YangBaxter.CycleSet.sigma w.1 a.1, hIR₁.sigma_mem w.1 a.2⟩).1 =
        YangBaxter.CycleSet.sigma (eJ ⟨w.1, w.2⟩).1 (eI ⟨a.1, a.2⟩).1 := by
    intro a w
    let b : J₁ := ⟨YangBaxter.CycleSet.sigma a.1 w.1, hJR₁.sigma_mem a.1 w.2⟩
    have hb_exp : expRight A₁ b.1 a.1 = w.1 :=
      (YangBaxter.CycleSet.sigma a.1).symm_apply_apply w.1
    have hwb : (eJ ⟨w.1, w.2⟩).1 = expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1 := by
      have hr := hactR a b
      have hw_eq : (⟨expRight A₁ b.1 a.1, expRight_mem_of_isRightIdeal hJR₁ a.1 b.2⟩ :
          IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁) = ⟨w.1, w.2⟩ := Subtype.ext hb_exp
      rw [hw_eq] at hr
      exact hr
    have hl := hactL a b
    have hsig_eq : (⟨expLeft A₁ b.1 a.1, expLeft_mem_of_isRightIdeal hIR₁ b.1 a.2⟩ :
        IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁) =
        ⟨YangBaxter.CycleSet.sigma w.1 a.1, hIR₁.sigma_mem w.1 a.2⟩ := by
      apply Subtype.ext
      change YangBaxter.CycleSet.sigma (expRight A₁ b.1 a.1) a.1 =
        YangBaxter.CycleSet.sigma w.1 a.1
      rw [hb_exp]
    rw [hsig_eq] at hl
    exact hl.trans (congrArg (fun z ↦ YangBaxter.CycleSet.sigma z (eI ⟨a.1, a.2⟩).1) hwb.symm)
  have heI_expRight_J : ∀ (u : I₁) (v : J₁),
      (eI ⟨expRight A₁ u.1 v.1, expRight_mem_of_isRightIdeal hIR₁ v.1 u.2⟩).1 =
        expRight A₂ (eI ⟨u.1, u.2⟩).1 (eJ ⟨v.1, v.2⟩).1 := by
    intro u v
    apply (YangBaxter.CycleSet.sigma (eJ ⟨v.1, v.2⟩).1).injective
    have hinv : (YangBaxter.CycleSet.sigma (eJ ⟨v.1, v.2⟩).1)
        (expRight A₂ (eI ⟨u.1, u.2⟩).1 (eJ ⟨v.1, v.2⟩).1) = (eI ⟨u.1, u.2⟩).1 :=
      (YangBaxter.CycleSet.sigma (eJ ⟨v.1, v.2⟩).1).apply_symm_apply (eI ⟨u.1, u.2⟩).1
    rw [hinv]
    have h1 := heI_sigma_J ⟨expRight A₁ u.1 v.1, expRight_mem_of_isRightIdeal hIR₁ v.1 u.2⟩ v
    have h2 : (⟨YangBaxter.CycleSet.sigma v.1 (expRight A₁ u.1 v.1),
        hIR₁.sigma_mem v.1 (expRight_mem_of_isRightIdeal hIR₁ v.1 u.2)⟩ :
        IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁) = ⟨u.1, u.2⟩ :=
      Subtype.ext ((YangBaxter.CycleSet.sigma v.1).apply_symm_apply u.1)
    rw [h2] at h1
    exact h1.symm
  have heAdd_circ_IJ : ∀ (u : I₁) (v : J₁),
      eAdd (circ u.1 v.1) = circ (eI ⟨u.1, u.2⟩).1 (eJ ⟨v.1, v.2⟩).1 := by
    intro u v
    have h1 : circ u.1 v.1 =
        (⟨expRight A₁ u.1 v.1, expRight_mem_of_isRightIdeal hIR₁ v.1 u.2⟩ : I₁).1 + v.1 := rfl
    rw [h1, heAdd_add_decomp, heI_expRight_J u v]
    rfl
  have heAdd_circ : ∀ x y : A₁, eAdd (circ x y) = circ (eAdd x) (eAdd y) := by
    intro x y
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (addEquivOfIsCompl hc₁).surjective x
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := (addEquivOfIsCompl hc₁).surjective y
    let u₁ : I₁ := ⟨YangBaxter.CycleSet.sigma b₁.1 a₁.1, hIR₁.sigma_mem b₁.1 a₁.2⟩
    let u₂ : I₁ := ⟨YangBaxter.CycleSet.sigma b₂.1 a₂.1, hIR₁.sigma_mem b₂.1 a₂.2⟩
    have hx_nf : addEquivOfIsCompl hc₁ (a₁, b₁) = circ u₁.1 b₁.1 := by
      change a₁.1 + b₁.1 = (YangBaxter.CycleSet.sigma b₁.1).symm u₁.1 + b₁.1
      rw [Equiv.symm_apply_apply]
    have hy_nf : addEquivOfIsCompl hc₁ (a₂, b₂) = circ u₂.1 b₂.1 := by
      change a₂.1 + b₂.1 = (YangBaxter.CycleSet.sigma b₂.1).symm u₂.1 + b₂.1
      rw [Equiv.symm_apply_apply]
    rw [hx_nf, hy_nf, heAdd_circ_IJ u₁ b₁, heAdd_circ_IJ u₂ b₂]
    let uL : IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁ :=
      ⟨expLeft A₁ b₁.1 u₂.1, expLeft_mem_of_isRightIdeal hIR₁ b₁.1 u₂.2⟩
    let vR : IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁ :=
      ⟨expRight A₁ b₁.1 u₂.1, expRight_mem_of_isRightIdeal hJR₁ u₂.1 b₁.2⟩
    let u₁Sub : IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁ := ⟨u₁.1, u₁.2⟩
    let b₂Sub : IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁ := ⟨b₂.1, b₂.2⟩
    have hprod_nf : circ (circ u₁.1 b₁.1) (circ u₂.1 b₂.1) =
        circ (uL * u₁Sub).1 (b₂Sub * vR).1 := by
      rw [circ_assoc, ← circ_assoc b₁.1 u₂.1 b₂.1,
        brace_circ_eq_expLeft_circ_expRight u₂.1 b₁.1, circ_assoc, ← circ_assoc u₁.1,
        circ_eq_mul_swap u₁.1 (expLeft A₁ b₁.1 u₂.1),
        circ_eq_mul_swap (expRight A₁ b₁.1 u₂.1) b₂.1]
      rfl
    rw [hprod_nf,
      heAdd_circ_IJ ⟨(uL * u₁Sub).1, (uL * u₁Sub).2⟩ ⟨(b₂Sub * vR).1, (b₂Sub * vR).2⟩]
    have hmI : (eI (uL * u₁Sub)).1 = circ (eI ⟨u₁.1, u₁.2⟩).1 (eI uL).1 := by
      rw [map_mul]
      exact (circ_eq_mul_swap (eI ⟨u₁.1, u₁.2⟩).1 (eI uL).1).symm
    have hmJ : (eJ (b₂Sub * vR)).1 = circ (eJ vR).1 (eJ ⟨b₂.1, b₂.2⟩).1 := by
      rw [map_mul]
      exact (circ_eq_mul_swap (eJ vR).1 (eJ ⟨b₂.1, b₂.2⟩).1).symm
    have huL : (eI uL).1 = expLeft A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1 := hactL u₂ b₁
    have hvR : (eJ vR).1 = expRight A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1 := hactR u₂ b₁
    calc circ (eI (uL * u₁Sub)).1 (eJ (b₂Sub * vR)).1
        = circ (circ (eI ⟨u₁.1, u₁.2⟩).1 (expLeft A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1))
            (circ (expRight A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1) (eJ ⟨b₂.1, b₂.2⟩).1) := by
          rw [hmI, hmJ, huL, hvR]
      _ = circ (eI ⟨u₁.1, u₁.2⟩).1
            (circ (circ (expLeft A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1)
              (expRight A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1))
              (eJ ⟨b₂.1, b₂.2⟩).1) := by
          rw [circ_assoc, ← circ_assoc (expLeft A₂ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1)]
      _ = circ (eI ⟨u₁.1, u₁.2⟩).1
            (circ (circ (eJ ⟨b₁.1, b₁.2⟩).1 (eI ⟨u₂.1, u₂.2⟩).1) (eJ ⟨b₂.1, b₂.2⟩).1) := by
          rw [← brace_circ_eq_expLeft_circ_expRight (eI ⟨u₂.1, u₂.2⟩).1 (eJ ⟨b₁.1, b₁.2⟩).1]
      _ = circ (circ (eI ⟨u₁.1, u₁.2⟩).1 (eJ ⟨b₁.1, b₁.2⟩).1)
            (circ (eI ⟨u₂.1, u₂.2⟩).1 (eJ ⟨b₂.1, b₂.2⟩).1) := by
          rw [circ_assoc (eJ ⟨b₁.1, b₁.2⟩).1, ← circ_assoc (eI ⟨u₁.1, u₁.2⟩).1]
  exact
    { toAddEquiv := eAdd
      map_mul' := fun x y ↦ by
        change eAdd (x * y) = eAdd x * eAdd y
        rw [← circ_eq_mul_swap y x, heAdd_circ, circ_eq_mul_swap] }

/-- Evaluation of `leftBraceEquivOfComplActions` on $a + b$ ($a \in I_1$, $b \in J_1$). -/
theorem leftBraceEquivOfComplActions_apply_add
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hIR₁ : IsRightIdealAddSubgroup I₁)
    (hJR₁ : IsRightIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hIR₂ : IsRightIdealAddSubgroup I₂)
    (hJR₂ : IsRightIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂))
    (hactR : ∀ (a : I₁) (b : J₁),
      (eJ ⟨expRight A₁ b.1 a.1, expRight_mem_of_isRightIdeal hJR₁ a.1 b.2⟩).1 =
        expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
    (hactL : ∀ (a : I₁) (b : J₁),
      (eI ⟨expLeft A₁ b.1 a.1, expLeft_mem_of_isRightIdeal hIR₁ b.1 a.2⟩).1 =
        expLeft A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
    (a : I₁) (b : J₁) :
    leftBraceEquivOfComplActions hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ hactR hactL (a.1 + b.1) =
      (eI ⟨a.1, a.2⟩).1 + (eJ ⟨b.1, b.2⟩).1 :=
  leftBraceEquivOfComplActionsAddEquiv_apply_add hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ a b

/-- Uniqueness of the brace isomorphism `leftBraceEquivOfComplActions` restricting to $e_I$ on
$I_1$ and $e_J$ on $J_1$. -/
theorem leftBraceEquivOfComplActions_unique
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hIR₁ : IsRightIdealAddSubgroup I₁)
    (hJR₁ : IsRightIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hIR₂ : IsRightIdealAddSubgroup I₂)
    (hJR₂ : IsRightIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hIR₁)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hIR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hIR₂))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJR₁)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJR₂)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₁)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJR₂))
    (hactR : ∀ (a : I₁) (b : J₁),
      (eJ ⟨expRight A₁ b.1 a.1, expRight_mem_of_isRightIdeal hJR₁ a.1 b.2⟩).1 =
        expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
    (hactL : ∀ (a : I₁) (b : J₁),
      (eI ⟨expLeft A₁ b.1 a.1, expLeft_mem_of_isRightIdeal hIR₁ b.1 a.2⟩).1 =
        expLeft A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
    (e : LeftBraceEquiv A₁ A₂)
    (heI : ∀ a : I₁, e a.1 = (eI ⟨a.1, a.2⟩).1)
    (heJ : ∀ b : J₁, e b.1 = (eJ ⟨b.1, b.2⟩).1) :
    e = leftBraceEquivOfComplActions hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ hactR hactL := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := (addEquivOfIsCompl hc₁).surjective x
  change e (a.1 + b.1) =
    leftBraceEquivOfComplActions hIR₁ hJR₁ hc₁ hIR₂ hJR₂ hc₂ eI eJ hactR hactL (a.1 + b.1)
  rw [map_add, heI a, heJ b, leftBraceEquivOfComplActions_apply_add]

end RepairedUniqueness

end Proposition2

/-! ### 2. Cycle Bases, Corollary of Proposition 2, and Proposition 3 -/

section CycleBaseAndProposition3

/-- A subset $X$ of a brace $A$ is a **cycle base** (`main.tex` lines 430–432) if $X$ is a
sub-cycle set of $A$, is $A^\circ$-invariant ($\sigma_a(x) \in X$ for all $a \in A, x \in X$), and
generates $A$ as an additive group. -/
def IsCycleBase {A : Type*} [LeftBrace A] (X : Set A) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, YangBaxter.CycleSet.sigma x y ∈ X) ∧
    (∀ a : A, ∀ x ∈ X, YangBaxter.CycleSet.sigma a x ∈ X) ∧
    AddSubgroup.closure X = ⊤

/-- Definitional equality for `IsCycleBase`. -/
lemma isCycleBase_def {A : Type*} [LeftBrace A] (X : Set A) :
    IsCycleBase X =
      ((∀ x ∈ X, ∀ y ∈ X, YangBaxter.CycleSet.sigma x y ∈ X) ∧
        (∀ a : A, ∀ x ∈ X, YangBaxter.CycleSet.sigma a x ∈ X) ∧
        AddSubgroup.closure X = ⊤) := rfl

/-- Proposition 3 (`\label{p3}`, `main.tex` lines 447–458): for any non-degenerate cycle set $X$,
the retraction map $\sigma : X \to A(X)$ (`retractionMap`) is equivariant with respect to the
action of the permutation group $G(X)$ on $X$ and on $A(X)$ (via $G(X) \simeq A(X)^\circ$). -/
theorem retractionMap_permGroup_smul (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X]
    (g : YangBaxter.CycleSet.permGroup X) (x : X) :
    YangBaxter.CycleSet.sigma (((structuralAdjointEquivPermGroup X).symm g).unop)
      (retractionMap x) = retractionMap (g • x) := by
  have hg_perm : (g : Equiv.Perm X) ∈
      Subgroup.closure (Set.range (YangBaxter.CycleSet.sigma : X → Equiv.Perm X)) := g.2
  have hstep : ∀ (k : Equiv.Perm X),
      k ∈ Subgroup.closure (Set.range (YangBaxter.CycleSet.sigma : X → Equiv.Perm X)) →
      ∀ z : X, ∃ hk : k ∈ YangBaxter.CycleSet.permGroup X,
        YangBaxter.CycleSet.sigma
          (((structuralAdjointEquivPermGroup X).symm ⟨k, hk⟩).unop)
          (retractionMap z) = retractionMap (k z) := by
    intro k hk
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hk
    · rintro _ ⟨y, rfl⟩ z
      refine ⟨YangBaxter.CycleSet.sigma_mem_permGroup y, ?_⟩
      have hy_eq : ((structuralAdjointEquivPermGroup X).symm
          ⟨YangBaxter.CycleSet.sigma y, YangBaxter.CycleSet.sigma_mem_permGroup y⟩).unop =
          retractionMap y := by
        apply MulOpposite.op_injective
        rw [MulOpposite.op_unop]
        apply (structuralAdjointEquivPermGroup X).injective
        rw [MulEquiv.apply_symm_apply, retractionMap_apply,
          structuralAdjointEquivPermGroup_op_mk]
        exact Subtype.ext (envelopingSigma_ofX y).symm
      rw [hy_eq]
      exact (retractionMap.map_sigma y z).symm
    · intro z
      refine ⟨one_mem _, ?_⟩
      rw [show (⟨1, one_mem _⟩ : YangBaxter.CycleSet.permGroup X) = 1 from Subtype.ext rfl,
        map_one, MulOpposite.unop_one, LeftBrace.one_eq_zero, sigma_zero_left,
        Equiv.Perm.coe_one, id_eq]
    · intro k₁ k₂ _ _ ih₁ ih₂ z
      obtain ⟨hk₂', h₂⟩ := ih₂ z
      obtain ⟨hk₁', h₁⟩ := ih₁ (k₂ z)
      refine ⟨mul_mem hk₁' hk₂', ?_⟩
      rw [show (⟨k₁ * k₂, mul_mem hk₁' hk₂'⟩ : YangBaxter.CycleSet.permGroup X) =
          ⟨k₁, hk₁'⟩ * ⟨k₂, hk₂'⟩ from Subtype.ext rfl,
        map_mul, MulOpposite.unop_mul, ← circ_eq_mul_swap, sigma_circ, h₂, h₁,
        Equiv.Perm.coe_mul, Function.comp_apply]
    · intro k₁ _ ih₁ z
      obtain ⟨hk₁', h₁⟩ := ih₁ (k₁⁻¹ z)
      refine ⟨inv_mem hk₁', ?_⟩
      rw [show (⟨k₁⁻¹, inv_mem hk₁'⟩ : YangBaxter.CycleSet.permGroup X) =
          (⟨k₁, hk₁'⟩)⁻¹ from Subtype.ext rfl,
        map_inv, MulOpposite.unop_inv, ← adjInv_eq_inv, ← sigma_adjInv_apply]
      apply (YangBaxter.CycleSet.sigma
        (((structuralAdjointEquivPermGroup X).symm ⟨k₁, hk₁'⟩).unop)).injective
      rw [Equiv.apply_symm_apply, h₁, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  obtain ⟨_, hres⟩ := hstep g.1 hg_perm x
  exact hres

/-- Adjoint-group form of Proposition 3 (`\label{p3}`): for every $q \in A(X)^\circ$ and $x \in X$,
$q.\mathrm{unop} \cdot \sigma(x) = \sigma(G(q)(x))$. -/
theorem retractionMap_structuralAdjoint_smul (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X]
    (q : MulOpposite (StructuralBrace X)) (x : X) :
    YangBaxter.CycleSet.sigma q.unop (retractionMap x) =
      retractionMap ((structuralAdjointEquivPermGroup X q) • x) := by
  have h := retractionMap_permGroup_smul X (structuralAdjointEquivPermGroup X q) x
  rwa [MulEquiv.symm_apply_apply] at h

/-- The retraction $\sigma X \subseteq A(X)$ of any non-degenerate cycle set $X$ is a cycle base
of $A(X)$ (`main.tex` lines 432–433). -/
theorem isCycleBase_range_retractionMap (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    IsCycleBase (Set.range (retractionMap (X := X))) := by
  refine ⟨?_, ?_, addSubgroup_closure_range_retractionMap X⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨YangBaxter.CycleSet.sigma x y, retractionMap.map_sigma x y⟩
  · rintro q _ ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := (structuralAdjointEquivPermGroup X).symm.surjective (MulOpposite.op q)
    have hq : q = ((structuralAdjointEquivPermGroup X).symm g).unop := by
      rw [hg, MulOpposite.unop_op]
    rw [hq, retractionMap_permGroup_smul]
    exact ⟨g • x, rfl⟩

section CorollaryProposition2

variable {A : Type*} [LeftBrace A]

/-- Corollary of Proposition 2, first identity (`main.tex` lines 436–444): if $A = I \oplus J$
with a two-sided ideal $I$ and a right ideal $J$, then $a \cdot b = b$ for all $a \in I$ and
$b \in J$. -/
theorem sigma_eq_self_of_isIdeal_compl {I J : AddSubgroup A}
    (hI : IsTwoSidedIdealAddSubgroup I) (hJ : IsRightIdealAddSubgroup J) (hc : IsCompl I J)
    {a b : A} (ha : a ∈ I) (hb : b ∈ J) :
    YangBaxter.CycleSet.sigma a b = b := by
  obtain ⟨hIR, hN⟩ := isTwoSidedIdealAddSubgroup_iff_normal.mp hI
  let ab : A := YangBaxter.CycleSet.sigma a b
  have hab_J : ab ∈ J := hJ.sigma_mem a hb
  have hab_expR : expRight A ab a = b := (YangBaxter.CycleSet.sigma a).symm_apply_apply b
  have hab_expL : expLeft A ab a = YangBaxter.CycleSet.sigma b a := by
    change YangBaxter.CycleSet.sigma (expRight A ab a) a = YangBaxter.CycleSet.sigma b a
    rw [hab_expR]
  have h13 : circ ab a = circ (YangBaxter.CycleSet.sigma b a) b := by
    have h := brace_circ_eq_expLeft_circ_expRight a ab
    rwa [hab_expL, hab_expR] at h
  have hconj : circ ab (adjInv b) =
      circ (YangBaxter.CycleSet.sigma b a) (circ b (circ (adjInv a) (adjInv b))) := by
    calc circ ab (adjInv b)
        = circ (circ ab (circ a (adjInv a))) (adjInv b) := by
            rw [circ_adjInv_cancel, circ_zero_right]
      _ = circ (circ (circ ab a) (adjInv a)) (adjInv b) := by
            rw [← circ_assoc ab a (adjInv a)]
      _ = circ (circ (circ (YangBaxter.CycleSet.sigma b a) b) (adjInv a)) (adjInv b) := by
            rw [h13]
      _ = circ (YangBaxter.CycleSet.sigma b a) (circ b (circ (adjInv a) (adjInv b))) := by
            rw [circ_assoc, circ_assoc]
  have hmem_J : circ ab (adjInv b) ∈ J := hJ.circ_mem hab_J (hJ.adjInv_mem hb)
  have hmem_I : circ ab (adjInv b) ∈ I := by
    rw [hconj]
    have hconj_sub : b⁻¹ * a⁻¹ * b ∈ hIR.toLeftIdealSubgroup I :=
      hN.conj_mem' _ ((hIR.toLeftIdealSubgroup I).inv_mem ha) b
    have hconj_eq : circ b (circ (adjInv a) (adjInv b)) = b⁻¹ * a⁻¹ * b := by
      rw [circ_eq_mul_swap, circ_eq_mul_swap, adjInv_eq_inv, adjInv_eq_inv]
    exact hIR.circ_mem (hIR.sigma_mem b ha) (hconj_eq ▸ hconj_sub)
  have hbot : circ ab (adjInv b) = 0 := by
    rw [← AddSubgroup.mem_bot, ← hc.inf_eq_bot]
    exact AddSubgroup.mem_inf.mpr ⟨hmem_I, hmem_J⟩
  calc ab = circ (circ ab (adjInv b)) b := by
          rw [circ_assoc, adjInv_circ_cancel, circ_zero_right]
    _ = circ 0 b := by rw [hbot]
    _ = b := circ_zero_left b

/-- Corollary of Proposition 2, second identity (`main.tex` lines 436–444): if $A = I \oplus J$
with a two-sided ideal $I$ and a right ideal $J$, then $b \cdot a = b \circ a \circ b'$ for all
$a \in I$ and $b \in J$. -/
theorem sigma_eq_circ_conj_of_isIdeal_compl {I J : AddSubgroup A}
    (hI : IsTwoSidedIdealAddSubgroup I) (hJ : IsRightIdealAddSubgroup J) (hc : IsCompl I J)
    {a b : A} (ha : a ∈ I) (hb : b ∈ J) :
    YangBaxter.CycleSet.sigma b a = circ (circ b a) (adjInv b) := by
  have hab : YangBaxter.CycleSet.sigma a b = b :=
    sigma_eq_self_of_isIdeal_compl hI hJ hc ha hb
  have hab_expR : expRight A b a = b := by
    change (YangBaxter.CycleSet.sigma a).symm b = b
    exact (YangBaxter.CycleSet.sigma a).symm_apply_eq.mpr hab.symm
  have hab_expL : expLeft A b a = YangBaxter.CycleSet.sigma b a := by
    change YangBaxter.CycleSet.sigma (expRight A b a) a = YangBaxter.CycleSet.sigma b a
    rw [hab_expR]
  have h13 : circ b a = circ (YangBaxter.CycleSet.sigma b a) b := by
    have h := brace_circ_eq_expLeft_circ_expRight a b
    rwa [hab_expL, hab_expR] at h
  calc YangBaxter.CycleSet.sigma b a
      = circ (circ (YangBaxter.CycleSet.sigma b a) b) (adjInv b) := by
          rw [circ_assoc, circ_adjInv_cancel, circ_zero_right]
    _ = circ (circ b a) (adjInv b) := by rw [← h13]

/-- Direct-product specialization of Proposition 2: if $A_1 = I_1 \oplus J_1$ and
$A_2 = I_2 \oplus J_2$ are internal direct-sum decompositions into **two-sided** ideals, then any
brace isomorphisms $e_I : I_1 \simeq I_2$ and $e_J : J_1 \simeq J_2$ extend uniquely to a brace
isomorphism $A_1 \simeq A_2$. -/
noncomputable def leftBraceEquivOfTwoSidedIdealCompl
    {A₁ A₂ : Type*} [LeftBrace A₁] [LeftBrace A₂]
    {I₁ J₁ : AddSubgroup A₁} (hI₁ : IsTwoSidedIdealAddSubgroup I₁)
    (hJ₁ : IsTwoSidedIdealAddSubgroup J₁) (hc₁ : IsCompl I₁ J₁)
    {I₂ J₂ : AddSubgroup A₂} (hI₂ : IsTwoSidedIdealAddSubgroup I₂)
    (hJ₂ : IsTwoSidedIdealAddSubgroup J₂) (hc₂ : IsCompl I₂ J₂)
    (eI : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace I₁ hI₁.1)
      (IsRightIdealAddSubgroup.toSubbrace I₂ hI₂.1)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hI₁.1)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hI₂.1))
    (eJ : @LeftBraceEquiv (IsRightIdealAddSubgroup.toSubbrace J₁ hJ₁.1)
      (IsRightIdealAddSubgroup.toSubbrace J₂ hJ₂.1)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJ₁.1)
      (IsRightIdealAddSubgroup.toSubbraceLeftBrace hJ₂.1)) :
    LeftBraceEquiv A₁ A₂ :=
  leftBraceEquivOfComplActions hI₁.1 hJ₁.1 hc₁ hI₂.1 hJ₂.1 hc₂ eI eJ
    (fun a b ↦ by
      have hb₁ : expRight A₁ b.1 a.1 = b.1 :=
        (YangBaxter.CycleSet.sigma a.1).symm_apply_eq.mpr
          (sigma_eq_self_of_isIdeal_compl hI₁ hJ₁.1 hc₁ a.2 b.2).symm
      have hb₂ : expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1 = (eJ ⟨b.1, b.2⟩).1 :=
        (YangBaxter.CycleSet.sigma (eI ⟨a.1, a.2⟩).1).symm_apply_eq.mpr
          (sigma_eq_self_of_isIdeal_compl hI₂ hJ₂.1 hc₂ (eI ⟨a.1, a.2⟩).2 (eJ ⟨b.1, b.2⟩).2).symm
      have hsub : (⟨expRight A₁ b.1 a.1, expRight_mem_of_isRightIdeal hJ₁.1 a.1 b.2⟩ :
          IsRightIdealAddSubgroup.toSubbrace J₁ hJ₁.1) = ⟨b.1, b.2⟩ := Subtype.ext hb₁
      rw [hsub, hb₂])
    (fun a b ↦ by
      have hb₁ : expRight A₁ b.1 a.1 = b.1 :=
        (YangBaxter.CycleSet.sigma a.1).symm_apply_eq.mpr
          (sigma_eq_self_of_isIdeal_compl hI₁ hJ₁.1 hc₁ a.2 b.2).symm
      have hb₂ : expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1 = (eJ ⟨b.1, b.2⟩).1 :=
        (YangBaxter.CycleSet.sigma (eI ⟨a.1, a.2⟩).1).symm_apply_eq.mpr
          (sigma_eq_self_of_isIdeal_compl hI₂ hJ₂.1 hc₂ (eI ⟨a.1, a.2⟩).2 (eJ ⟨b.1, b.2⟩).2).symm
      have ha₁ : expLeft A₁ b.1 a.1 = a.1 := by
        change YangBaxter.CycleSet.sigma (expRight A₁ b.1 a.1) a.1 = a.1
        rw [hb₁]
        exact sigma_eq_self_of_isIdeal_compl hJ₁ hI₁.1 hc₁.symm b.2 a.2
      have ha₂ : expLeft A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1 = (eI ⟨a.1, a.2⟩).1 := by
        change YangBaxter.CycleSet.sigma (expRight A₂ (eJ ⟨b.1, b.2⟩).1 (eI ⟨a.1, a.2⟩).1)
          (eI ⟨a.1, a.2⟩).1 = (eI ⟨a.1, a.2⟩).1
        rw [hb₂]
        exact sigma_eq_self_of_isIdeal_compl hJ₂ hI₂.1 hc₂.symm (eJ ⟨b.1, b.2⟩).2 (eI ⟨a.1, a.2⟩).2
      have hsub : (⟨expLeft A₁ b.1 a.1, expLeft_mem_of_isRightIdeal hI₁.1 b.1 a.2⟩ :
          IsRightIdealAddSubgroup.toSubbrace I₁ hI₁.1) = ⟨a.1, a.2⟩ := Subtype.ext ha₁
      rw [hsub, ha₂])

end CorollaryProposition2

end CycleBaseAndProposition3

end Papers.arxiv_2312_06691
