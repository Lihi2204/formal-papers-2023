module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.Defs

/-!
# Connection Between Quantum-Wajsberg Algebras and Quantum-MV Algebras

This module formalizes Section 5 (*Connection with quantum-MV algebras*) of Lavinia Corina Ciungu,
*Quantum-Wajsberg algebras* (`arXiv:2303.16481`, `main.tex`)
inside `namespace Papers.arxiv_2303_16481`, reusing `IsAntisymmLE`, `SatisfiesPmv`, `SatisfiesPq`,
`SatisfiesPom`, `SatisfiesOM`, `SatisfiesMAn`, and `IsMCapComm` from
`Papers.arxiv_2303_16481.Defs` and the equivalences in `PaperLib.Logic.QuantumAlgebra`.
(Section 6 meanders and domain benchmarks live in `MeandersAndBenchmarks`, and finite models live
in `FiniteExamples`.)

## Main declarations (all in `namespace Papers.arxiv_2303_16481`)

- Prop. 5.5 & Thm. 5.6:
  `involutiveBE_isSupComm_of_satisfiesQW1_of_isAntisymmLE`,
  `involutiveBE_qw_and_isAntisymmLE_iff_isSupComm`, `qw_isAntisymmLE_iff_isSupComm`.
- Rems. 5.4: `satisfiesPom_iff_mCup_mOdot`,
  `satisfiesPmv_iff_satisfiesQW1`, `satisfiesPq_iff_satisfiesQW2`,
  `satisfiesPom_iff_satisfiesOM`, `satisfiesPq_iff_satisfiesPom`,
  `pqmv_iff_satisfiesPmv_and_satisfiesPq`, `pqmv_iff_satisfiesPmv_and_satisfiesPom`,
  `isMCapComm_of_satisfiesPmv_of_satisfiesMAn`, `pqmv_and_satisfiesMAn_iff_isMCapComm`,
  `leftQMV_satisfiesMAn_iff_isMCapComm`, `leftQMV_toLeftMVAlgebraOfSatisfiesMAn`.
- Prop. 5.10: `qw_isMCapComm_of_isSelfDistributive`,
  `qw_toLeftMVAlgebraOfIsSelfDistributive`.
- Prop. 5.11 & Prop. 5.12:
  `qmv_mOdot_mCup_mCompl_left` through `qmv_mOdot_mCap_mCompl_mCap`,
  `qmv_mOplus_leMM_mOplus_right`, `qmv_mOdot_leMM_mOdot_right`.
- Thms. 5.13–5.15 (`\label{qmv-100}`–`\label{qmv-120}`):
  `qmv_isMCapComm_iff_leM_imp_leMM`, `qmv_toLeftMVAlgebraOfLeMImpLeMM`,
  `qmv_isMCapComm_iff_mCap_mCup_and_mCup_mOdot`, `qmv_toLeftMVAlgebraOfMCapMCup`,
  `qmv_isMCapComm_of_mOdot_distrib`, `qmv_toLeftMVAlgebraOfMOdotDistrib`.
- Rem. 5.16: `leftMV_toLattice`, `leftMV_toLattice_le_iff`,
  `leftMV_toLattice_max`, `leftMV_toLattice_min`, `leftMV_toBoundedOrder`,
  `leftMV_toBoundedOrder_top`, `leftMV_toBoundedOrder_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16481

/-! ### Antisymmetry and Join-Commutativity in Involutive BE Algebras -/

section InvolutiveBEAntisymm

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Prop. 5.5: `(QW1)` and `(An)` imply join-commutativity. -/
theorem involutiveBE_isSupComm_of_satisfiesQW1_of_isAntisymmLE {X : Type*} [InvolutiveBEAlgebra X]
    (hqw1 : InvolutiveBEAlgebra.SatisfiesQW1 X) (han : IsAntisymmLE X) :
    BEAlgebra.IsSupComm X := by
  rw [isSupComm_iff]
  have hstep (a b : X) : imp (cup a b) (cup b a) = 1 := by
    calc imp (cup a b) (cup b a)
        = imp (cup a b) (imp (imp b a) a) := by rw [cup_def b a]
      _ = imp (imp b a) (imp (cup a b) a) := imp_left_comm _ _ _
      _ = imp (imp b a) (imp (bCompl a) (bCompl (cup a b))) := by rw [bCompl_imp_bCompl]
      _ = imp (imp b a) (imp (bCompl a) (cap (bCompl a) (bCompl b))) := by rw [bCompl_cup]
      _ = imp (imp b a) (imp (bCompl a) (bCompl b)) := by rw [satisfiesQW1_iff.mp hqw1]
      _ = imp (imp b a) (imp b a) := by rw [bCompl_imp_bCompl]
      _ = 1 := BEAlgebra.imp_self _
  intro x y
  exact isAntisymmLE_iff.mp han (cup x y) (cup y x) (hstep x y) (hstep y x)

/-- Thm. 5.6: in any involutive BE algebra, `(QW) ∧ (An) ↔ (∨-comm)`. -/
theorem involutiveBE_qw_and_isAntisymmLE_iff_isSupComm {X : Type*} [A : InvolutiveBEAlgebra X] :
    ((∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ∧
      IsAntisymmLE X) ↔ BEAlgebra.IsSupComm X := by
  refine ⟨fun ⟨hqw, han⟩ ↦ ?_, fun hcomm ↦ ?_⟩
  · exact involutiveBE_isSupComm_of_satisfiesQW1_of_isAntisymmLE
      (qw_iff_satisfiesQW1_and_satisfiesQW2.mp hqw).1 han
  · refine ⟨?_, isAntisymmLE_iff.mpr fun x y hxy hyx ↦ @BCKAlgebra.bckImp_antisymm X
      (BEAlgebra.toBCKAlgebraOfIsSupComm hcomm) x y hxy hyx⟩
    let LM : LeftMVAlgebra X :=
      { toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
        mCap_comm := fun x y ↦ by
          rw [← @InvolutiveLeftMBEAlgebra.mCap_def X A.toInvolutiveLeftMBEAlgebra,
            ← @InvolutiveLeftMBEAlgebra.mCap_def X A.toInvolutiveLeftMBEAlgebra,
            toInvolutiveLeftMBEAlgebra_mCap, toInvolutiveLeftMBEAlgebra_mCap,
            cap_eq_bCompl_cup_bCompl, isSupComm_iff.mp hcomm (bCompl x) (bCompl y),
            ← cap_eq_bCompl_cup_bCompl] }
    let Q : QuantumWajsbergAlgebra X :=
      (@LeftMVAlgebra.toLeftQuantumMVAlgebra X LM).toQuantumWajsbergAlgebra
    have hQ : Q.toInvolutiveBEAlgebra = A :=
      toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra A
    intro x y z; have h := Q.imp_cap_cap x y z; rwa [hQ] at h

/-- Thm. 5.6: a quantum-Wajsberg algebra satisfies `(An)` iff `(∨-comm)`. -/
theorem qw_isAntisymmLE_iff_isSupComm {X : Type*} [A : QuantumWajsbergAlgebra X] :
    IsAntisymmLE X ↔ BEAlgebra.IsSupComm X := by
  rw [← involutiveBE_qw_and_isAntisymmLE_iff_isSupComm]
  exact ⟨fun han ↦ ⟨A.imp_cap_cap, han⟩, And.right⟩

end InvolutiveBEAntisymm

/-! ### Multiplicative Axiom Decompositions on `InvolutiveLeftMBEAlgebra` -/

section MultiplicativeDecompositions

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Rems. 5.4: `(Pom)` iff $x \sqcup_m (x \odot y) = x$. -/
theorem satisfiesPom_iff_mCup_mOdot {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    SatisfiesPom X ↔ ∀ x y : X, mCup x (mOdot x y) = x := by
  rw [satisfiesPom_iff]; refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [mCup_eq_mOplus_mOdot, mOplus_comm, mOdot_comm x (mCompl (mOdot x y))]

section Equivalences

variable {X : Type*} [A : InvolutiveLeftMBEAlgebra X]

/-- Rems. 5.4: equivalence `(Pmv) ↔ (QW1)`. -/
theorem satisfiesPmv_iff_satisfiesQW1 :
    SatisfiesPmv X ↔ @InvolutiveBEAlgebra.SatisfiesQW1 X A.toInvolutiveBEAlgebra := by
  rw [satisfiesPmv_iff, @satisfiesQW1_iff X A.toInvolutiveBEAlgebra]
  refine ⟨fun hp x y ↦ ?_, fun hq x y ↦ ?_⟩
  · rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp,
      mCompl_inj, mCompl_mCap]
    exact hp x (mCompl y)
  · have h := hq x (mCompl y)
    rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp,
      mCompl_inj, mCompl_mCap, mCompl_mCompl] at h
    exact h

/-- Rems. 5.4: equivalence `(Pq) ↔ (QW2)`. -/
theorem satisfiesPq_iff_satisfiesQW2 :
    SatisfiesPq X ↔ @InvolutiveBEAlgebra.SatisfiesQW2 X A.toInvolutiveBEAlgebra := by
  rw [satisfiesPq_iff, @satisfiesQW2_iff X A.toInvolutiveBEAlgebra]
  refine ⟨fun hp x y z ↦ ?_, fun hq x y z ↦ ?_⟩
  · rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cap,
      toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp]
    apply mCompl_injective
    rw [mCompl_mCompl, mCompl_mCap, mCompl_mCap, mCompl_mCap, mCompl_mCompl, mCompl_mCompl]
    exact hp x (mCompl y) (mCompl z)
  · have h := congrArg mCompl (hq x (mCompl y) (mCompl z))
    simp only [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_imp, mCompl_mCap,
      mCompl_mCompl] at h
    exact h

/-- Rems. 5.4: equivalence `(Pom) ↔ (OM)`. -/
theorem satisfiesPom_iff_satisfiesOM : SatisfiesPom X ↔ SatisfiesOM X := by
  rw [satisfiesPom_iff_mCup_mOdot, satisfiesOM_iff]
  refine ⟨fun hp x y ↦ ?_, fun ho x y ↦ ?_⟩
  · rw [toInvolutiveBEAlgebra_imp]; apply mCompl_injective
    rw [mCompl_mCap, mCompl_mCompl, mOdot_comm y (mCompl x)]; exact hp (mCompl x) y
  · apply mCompl_injective
    have h := ho (mCompl x) y
    rw [toInvolutiveBEAlgebra_imp, mCompl_mCompl, mOdot_comm y x] at h
    rw [mCompl_mCup, h]

/-- Rems. 5.4: equivalence `(Pq) ↔ (Pom)`. -/
theorem satisfiesPq_iff_satisfiesPom : SatisfiesPq X ↔ SatisfiesPom X := by
  refine ⟨fun hp ↦ ?_, fun hpom ↦ ?_⟩
  · rw [satisfiesPom_iff_mCup_mOdot]; intro x y
    have h := satisfiesPq_iff.mp hp x 1 y
    have hc1 (w : X) : mCup 1 w = 1 := by
      rw [mCup_eq_mOplus_mOdot, one_mOdot, mCompl_mOplus_self]
    rw [hc1, mOdot_one] at h; exact h.symm
  · rw [satisfiesPq_iff]; intro x y z
    let _ : InvolutiveBEAlgebra X := A.toInvolutiveBEAlgebra
    have hom (u v : X) : leQ u (imp v u) := by
      rw [toInvolutiveBEAlgebra_leQ_iff, leMM_iff]
      exact (satisfiesOM_iff.mp (satisfiesPom_iff_satisfiesOM.mp hpom) u v).symm
    have h_cup_cap (u v : X) : cup u (cap v u) = u := by
      apply bCompl_injective; rw [bCompl_cup, bCompl_cap, cup_def]
      exact ((leQ_iff _ _).mp (hom (bCompl u) (imp (bCompl v) (bCompl u)))).symm
    have h_compl_leQ {u v : X} (h : leQ u v) : leQ (bCompl v) (bCompl u) := by
      have hv : v = cup v u := by rw [(leQ_iff u v).mp h, h_cup_cap]
      rw [leQ_iff, ← bCompl_cup, ← hv]
    have h_imp_left {u v : X} (h : leQ u v) (w : X) : leQ (imp v w) (imp u w) := by
      rw [leQ_iff]
      calc imp v w = cap (imp v w) (imp (imp v u) (imp v w)) := (leQ_iff _ _).mp (hom _ _)
        _ = cap (imp v w) (imp (cap u v) w) := by rw [cap_imp]
        _ = cap (imp v w) (imp u w) := by rw [← (leQ_iff u v).mp h]
    have h_odot_leQ : leQ (mOdot x y) x := by
      have h0 : leQ (bCompl x) (imp x (bCompl y)) := by
        rw [← bCompl_imp_bCompl (bCompl y) x, bCompl_bCompl]; exact hom _ _
      have h1 := h_compl_leQ h0
      rwa [bCompl_bCompl, ← odot_def, toInvolutiveBEAlgebra_odot] at h1
    let u : X := mCup (mOdot x y) (mOdot x z)
    have hu_leMM : leMM u x := by
      rw [← toInvolutiveBEAlgebra_leQ_iff A u x]
      have h1 : leQ (cup (mOdot x y) (mOdot x z)) (cup x (mOdot x z)) := by
        rw [cup_def, cup_def]; exact h_imp_left (h_imp_left h_odot_leQ (mOdot x z)) (mOdot x z)
      rwa [toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_cup,
        satisfiesPom_iff_mCup_mOdot.mp hpom x z] at h1
    have hcup_rhs : mCup y (mCup z (mCompl x)) = mOplus u (mCompl x) := by
      have hzx : mCup z (mCompl x) = mOplus (mOdot x z) (mCompl x) := by
        rw [mCup_eq_mOplus_mOdot, mCompl_mCompl, mOdot_comm z x]
      have hczx : mCompl (mCup z (mCompl x)) = mOdot (mCompl (mOdot x z)) x := by
        rw [hzx, mOplus_def, mCompl_mCompl, mCompl_mCompl]
      calc mCup y (mCup z (mCompl x))
          = mOplus (mOdot y (mCompl (mCup z (mCompl x)))) (mCup z (mCompl x)) :=
            mCup_eq_mOplus_mOdot _ _
        _ = mOplus (mOdot (mOdot x y) (mCompl (mOdot x z))) (mOplus (mOdot x z) (mCompl x)) := by
            rw [hczx, hzx, ← mOdot_assoc, mOdot_comm y (mCompl (mOdot x z)), mOdot_assoc,
              mOdot_comm (mCompl (mOdot x z)), mOdot_comm y x]
        _ = mOplus (mOplus (mOdot (mOdot x y) (mCompl (mOdot x z))) (mOdot x z)) (mCompl x) :=
            (mOplus_assoc _ _ _).symm
        _ = mOplus u (mCompl x) := by rw [← mCup_eq_mOplus_mOdot]
    calc mOdot x (mCup y (mCup z (mCompl x)))
        = mOdot x (mOplus u (mCompl x)) := by rw [hcup_rhs]
      _ = mCap u x := by rw [mCap_def, mOplus_def, mCompl_mCompl, mOdot_comm x]
      _ = u := (leMM_iff.mp hu_leMM).symm

/-- Rems. 5.4: equivalence `(Pqmv) ↔ (Pmv) ∧ (Pq)`. -/
theorem pqmv_iff_satisfiesPmv_and_satisfiesPq :
    (∀ x y z : X,
      mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) =
        mCup (mOdot x y) (mOdot x z)) ↔
      SatisfiesPmv X ∧ SatisfiesPq X := by
  rw [satisfiesPmv_iff_satisfiesQW1, satisfiesPq_iff_satisfiesQW2,
    ← @qw_iff_satisfiesQW1_and_satisfiesQW2 X A.toInvolutiveBEAlgebra,
    @qw_iff_pqmv X A.toInvolutiveBEAlgebra]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  simp only [toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_bCompl]

/-- Rems. 5.4: equivalence `(Pqmv) ↔ (Pmv) ∧ (Pom)`. -/
theorem pqmv_iff_satisfiesPmv_and_satisfiesPom :
    (∀ x y z : X,
      mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) =
        mCup (mOdot x y) (mOdot x z)) ↔
      SatisfiesPmv X ∧ SatisfiesPom X := by
  rw [pqmv_iff_satisfiesPmv_and_satisfiesPq, satisfiesPq_iff_satisfiesPom]

private lemma satisfiesMAn_iff_isAntisymmLE :
    SatisfiesMAn X ↔ @IsAntisymmLE X A.toInvolutiveBEAlgebra.toBEAlgebra := by
  rw [satisfiesMAn_iff, @isAntisymmLE_iff X A.toInvolutiveBEAlgebra.toBEAlgebra]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  simp only [← @le_iff_imp_eq_one X A.toInvolutiveBEAlgebra.toBEAlgebra,
    toInvolutiveBEAlgebra_le_iff, leM_iff]

private lemma isMCapComm_iff_isSupComm :
    IsMCapComm X ↔ @BEAlgebra.IsSupComm X A.toInvolutiveBEAlgebra.toBEAlgebra := by
  rw [isMCapComm_iff, @isSupComm_iff X A.toInvolutiveBEAlgebra.toBEAlgebra]
  refine ⟨fun hc x y ↦ ?_, fun hs x y ↦ mCompl_injective ?_⟩
  · rw [toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_cup]; apply mCompl_injective
    rw [mCompl_mCup, mCompl_mCup]; exact hc (mCompl x) (mCompl y)
  · rw [mCompl_mCap, mCompl_mCap, ← toInvolutiveBEAlgebra_cup A, ← toInvolutiveBEAlgebra_cup A]
    exact hs (mCompl x) (mCompl y)

/-- Rems. 5.4: `(Pmv)` and `(m-An)` imply commutativity of `mCap`. -/
theorem isMCapComm_of_satisfiesPmv_of_satisfiesMAn
    (hpmv : SatisfiesPmv X) (hman : SatisfiesMAn X) : IsMCapComm X :=
  isMCapComm_iff_isSupComm.mpr <|
    @involutiveBE_isSupComm_of_satisfiesQW1_of_isAntisymmLE X A.toInvolutiveBEAlgebra
      (satisfiesPmv_iff_satisfiesQW1.mp hpmv) (satisfiesMAn_iff_isAntisymmLE.mp hman)

/-- Rems. 5.4: `(Pqmv) ∧ (m-An)` iff commutativity of `mCap`. -/
theorem pqmv_and_satisfiesMAn_iff_isMCapComm :
    ((∀ x y z : X,
      mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) =
        mCup (mOdot x y) (mOdot x z)) ∧ SatisfiesMAn X) ↔ IsMCapComm X := by
  rw [isMCapComm_iff_isSupComm, satisfiesMAn_iff_isAntisymmLE,
    ← @involutiveBE_qw_and_isAntisymmLE_iff_isSupComm X A.toInvolutiveBEAlgebra,
    @qw_iff_pqmv X A.toInvolutiveBEAlgebra]
  refine and_congr_left' (forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_)
  simp only [toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_bCompl]

end Equivalences

/-- Rems. 5.4: a left-QMV algebra satisfies `(m-An)` iff `IsMCapComm`. -/
theorem leftQMV_satisfiesMAn_iff_isMCapComm {X : Type*} [A : LeftQuantumMVAlgebra X] :
    SatisfiesMAn X ↔ IsMCapComm X := by
  rw [← pqmv_and_satisfiesMAn_iff_isMCapComm]
  exact ⟨fun h ↦ ⟨A.mOdot_mCup_mCup, h⟩, And.right⟩

/-- Rems. 5.4: promote a left-QMV algebra with `(m-An)` to `LeftMVAlgebra`. -/
@[expose, instance_reducible] def leftQMV_toLeftMVAlgebraOfSatisfiesMAn
    {X : Type*} [A : LeftQuantumMVAlgebra X] (h : SatisfiesMAn X) : LeftMVAlgebra X :=
  { toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
    mCap_comm := isMCapComm_iff.mp (leftQMV_satisfiesMAn_iff_isMCapComm.mp h) }

end MultiplicativeDecompositions

/-! ### Self-Distributive Quantum-Wajsberg Algebras and Quantum-MV Identities -/

section QuantumMVIdentitiesAndCriteria

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Prop. 5.10: self-distributive QW algebras satisfy `IsMCapComm`. -/
theorem qw_isMCapComm_of_isSelfDistributive {X : Type*}
    [A : QuantumWajsbergAlgebra X] (h : BEAlgebra.IsSelfDistributive X) :
    @IsMCapComm X A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra := by
  rw [@isMCapComm_iff X A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra]; intro x y
  rw [toInvolutiveLeftMBEAlgebra_mCap, toInvolutiveLeftMBEAlgebra_mCap]
  exact cap_comm_of_isSelfDistributive h x y

/-- Prop. 5.10: promote a self-distributive QW algebra to `LeftMVAlgebra`. -/
@[expose, instance_reducible] def qw_toLeftMVAlgebraOfIsSelfDistributive
    {X : Type*} [A : QuantumWajsbergAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) : LeftMVAlgebra X :=
  { toInvolutiveLeftMBEAlgebra := A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra
    mCap_comm := (@isMCapComm_iff X
      A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra).mp
      (qw_isMCapComm_of_isSelfDistributive h) }

section LeftQuantumMVProperties

variable {X : Type*} [A : LeftQuantumMVAlgebra X]

/-- Prop. 5.11(1): $x \odot (x^* \sqcup_m y) = x \odot y$. -/
theorem qmv_mOdot_mCup_mCompl_left (x y : X) : mOdot x (mCup (mCompl x) y) = mOdot x y :=
  satisfiesPmv_iff.mp (pqmv_iff_satisfiesPmv_and_satisfiesPq.mp A.mOdot_mCup_mCup).1 x y

/-- Prop. 5.11(1): $x \odot (y \sqcup_m x^*) = x \odot y$. -/
theorem qmv_mOdot_mCup_mCompl_right (x y : X) : mOdot x (mCup y (mCompl x)) = mOdot x y := by
  have h := satisfiesPq_iff.mp (pqmv_iff_satisfiesPmv_and_satisfiesPq.mp A.mOdot_mCup_mCup).2 x 0 y
  have hc0 (w : X) : mCup 0 w = w := by rw [mCup_eq_mOplus_mOdot, zero_mOdot, zero_mOplus]
  rwa [hc0, mOdot_zero, hc0] at h

/-- Prop. 5.11(2): $x \odot y \le_{mm} x$. -/
theorem qmv_mOdot_leMM_left (x y : X) : leMM (mOdot x y) x := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.bCompl_imp_cap_left X Q x (mCompl y)
  rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_imp,
    mCompl_mCompl, mCompl_mCompl] at h
  exact leMM_iff.mpr h.symm

/-- Prop. 5.11(2): $x \le_{mm} x \oplus y$. -/
theorem qmv_leMM_mOplus_left (x y : X) : leMM x (mOplus x y) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.leQ_bCompl_imp X Q x y
  rwa [← @oplus_def X Q.toInvolutiveBEAlgebra, toInvolutiveBEAlgebra_leQ_iff,
    toInvolutiveBEAlgebra_oplus] at h

/-- Prop. 5.11(3): $x \odot y = 1 \iff x = 1 \wedge y = 1$. -/
theorem qmv_mOdot_eq_one_iff (x y : X) : mOdot x y = 1 ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : leMM 1 x := h ▸ qmv_mOdot_leMM_left x y
    rw [leMM_iff, mCap_def, mCompl_one, zero_mOdot, mCompl_zero, one_mOdot] at hle
    exact ⟨hle.symm, by rw [← hle, one_mOdot] at h; exact h⟩
  · rintro ⟨rfl, rfl⟩; exact one_mOdot 1

/-- Prop. 5.11(3): $x \oplus y = 0 \iff x = 0 \wedge y = 0$. -/
theorem qmv_mOplus_eq_zero_iff (x y : X) : mOplus x y = 0 ↔ x = 0 ∧ y = 0 := by
  conv_lhs => rw [mOplus_def, ← mCompl_one]
  rw [mCompl_inj, qmv_mOdot_eq_one_iff]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨mCompl_injective (hx.trans mCompl_zero.symm),
      mCompl_injective (hy.trans mCompl_zero.symm)⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨mCompl_zero, mCompl_zero⟩⟩

/-- Prop. 5.11(4): $x \sqcup_m (x \odot y) = x$. -/
theorem qmv_mCup_mOdot_self (x y : X) : mCup x (mOdot x y) = x :=
  satisfiesPom_iff_mCup_mOdot.mp
    (pqmv_iff_satisfiesPmv_and_satisfiesPom.mp A.mOdot_mCup_mCup).2 x y

/-- Prop. 5.11(4): $x \sqcap_m (x \oplus y) = x$. -/
theorem qmv_mCap_mOplus_self (x y : X) : mCap x (mOplus x y) = x :=
  (leMM_iff.mp (qmv_leMM_mOplus_left x y)).symm

/-- Prop. 5.11(5):
$x \odot (y \sqcup_m (z \sqcup_m x^*)) = (x \odot y) \sqcup_m (x \odot z)$. -/
theorem qmv_mOdot_mCup_mCup_mCompl (x y z : X) :
    mOdot x (mCup y (mCup z (mCompl x))) = mCup (mOdot x y) (mOdot x z) :=
  satisfiesPq_iff.mp (pqmv_iff_satisfiesPmv_and_satisfiesPq.mp A.mOdot_mCup_mCup).2 x y z

/-- Prop. 5.11(6): $(x \oplus y) \oplus (x \odot y) = x \oplus y$. -/
theorem qmv_mOplus_mOplus_mOdot (x y : X) : mOplus (mOplus x y) (mOdot x y) = mOplus x y := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.bCompl_bCompl_imp_imp X Q x y
  rwa [← @oplus_def X Q.toInvolutiveBEAlgebra, ← @odot_def X Q.toInvolutiveBEAlgebra,
    ← @oplus_def X Q.toInvolutiveBEAlgebra, toInvolutiveBEAlgebra_oplus,
    toInvolutiveBEAlgebra_oplus, toInvolutiveBEAlgebra_odot] at h

/-- Prop. 5.11(6): $(x \odot y) \odot (x \oplus y) = x \odot y$. -/
theorem qmv_mOdot_mOdot_mOplus (x y : X) : mOdot (mOdot x y) (mOplus x y) = mOdot x y := by
  apply mCompl_injective
  have h := qmv_mOplus_mOplus_mOdot (mCompl x) (mCompl y)
  simpa only [mOplus_def, mCompl_mCompl] using h

/-- Prop. 5.11(7): $(x^* \oplus y) \sqcup_m (y^* \oplus x) = 1$. -/
theorem qmv_mCup_mOplus_mCompl (x y : X) :
    mCup (mOplus (mCompl x) y) (mOplus (mCompl y) x) = 1 := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h : @cup X Q.toBEAlgebra (@imp X Q.toBEAlgebra x y) (@imp X Q.toBEAlgebra y x) =
      @One.one X Q.toOne := @QuantumWajsbergAlgebra.imp_cup_imp X Q x y
  rw [toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp,
    toInvolutiveBEAlgebra_one] at h
  rw [mOplus_def, mOplus_def, mCompl_mCompl, mCompl_mCompl]; exact h

/-- Prop. 5.11(7): $(x \odot y^*) \sqcap_m (y \odot x^*) = 0$. -/
theorem qmv_mCap_mOdot_mCompl (x y : X) : mCap (mOdot x (mCompl y)) (mOdot y (mCompl x)) = 0 := by
  apply mCompl_injective; rw [mCompl_mCap, mCompl_zero]
  simpa only [mOplus_def, mCompl_mCompl] using qmv_mCup_mOplus_mCompl x y

/-- Prop. 5.11(8):
$(z \sqcap_m x)^* \oplus (y \sqcap_m x) = (z \sqcap_m x)^* \oplus y$. -/
theorem qmv_mOplus_mCompl_mCap_mCap (x y z : X) :
    mOplus (mCompl (mCap z x)) (mCap y x) = mOplus (mCompl (mCap z x)) y := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.cap_imp_cap X Q x y z
  rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_imp,
    toInvolutiveBEAlgebra_imp] at h
  simpa only [mOplus_def, mCompl_mCompl] using h

/-- Prop. 5.11(8):
$(z \sqcap_m x) \odot (y \sqcap_m x)^* = (z \sqcap_m x) \odot y^*$. -/
theorem qmv_mOdot_mCap_mCompl_mCap (x y z : X) :
    mOdot (mCap z x) (mCompl (mCap y x)) = mOdot (mCap z x) (mCompl y) := by
  apply mCompl_injective
  simpa only [mOplus_def, mCompl_mCompl] using qmv_mOplus_mCompl_mCap_mCap x y z

/-- Prop. 5.12(1): $x \le_{mm} y \implies x \oplus z \le_{mm} y \oplus z$. -/
theorem qmv_mOplus_leMM_mOplus_right {x y : X} (h : leMM x y) (z : X) :
    leMM (mOplus x z) (mOplus y z) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have hc := @QuantumWajsbergAlgebra.bCompl_leQ_bCompl X Q _ _
    ((toInvolutiveBEAlgebra_leQ_iff A.toInvolutiveLeftMBEAlgebra x y).mpr h)
  have hi := @QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_left X Q _ _ hc z
  rwa [← @oplus_def X Q.toInvolutiveBEAlgebra, ← @oplus_def X Q.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_leQ_iff, toInvolutiveBEAlgebra_oplus, toInvolutiveBEAlgebra_oplus] at hi

/-- Prop. 5.12(2): $x \le_{mm} y \implies x \odot z \le_{mm} y \odot z$. -/
theorem qmv_mOdot_leMM_mOdot_right {x y : X} (h : leMM x y) (z : X) :
    leMM (mOdot x z) (mOdot y z) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have ho := @QuantumWajsbergAlgebra.odot_leQ_odot_right X Q _ _
    ((toInvolutiveBEAlgebra_leQ_iff A.toInvolutiveLeftMBEAlgebra x y).mpr h) z
  rwa [toInvolutiveBEAlgebra_leQ_iff, toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_odot] at ho

/-- Thm. 5.13: `IsMCapComm X` iff $x \le_m y \implies x \le_{mm} y$. -/
theorem qmv_isMCapComm_iff_leM_imp_leMM : IsMCapComm X ↔ ∀ x y : X, leM x y → leMM x y := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  refine ⟨fun hc x y hle ↦ ?_, fun h ↦ isMCapComm_iff.mpr fun x y ↦ ?_⟩
  · have hQ : @LE.le X Q.toLE x y :=
      (toInvolutiveBEAlgebra_le_iff A.toInvolutiveLeftMBEAlgebra x y).mpr hle
    have hcap : mCap y x = x := by
      rw [← toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra]
      exact (@QuantumWajsbergAlgebra.le_iff_cap_eq X Q x y).mp hQ
    rw [leMM_iff, isMCapComm_iff.mp hc x y, hcap]
  · have hstep (a b : X) : leM (mCap a b) (mCap b a) := by
      let _ : QuantumWajsbergAlgebra X := Q
      rw [← toInvolutiveBEAlgebra_le_iff A.toInvolutiveLeftMBEAlgebra,
        ← toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra,
        ← toInvolutiveBEAlgebra_cap A.toInvolutiveLeftMBEAlgebra, le_iff_imp_eq_one]
      calc imp (cap a b) (cap b a)
          = imp (bCompl (cap b a)) (bCompl (cap a b)) := by rw [bCompl_imp_bCompl]
        _ = imp (bCompl (cap b a)) (imp (imp (bCompl a) (bCompl b)) (bCompl b)) := by
            rw [bCompl_cap a b, cup_def]
        _ = imp (imp (bCompl a) (bCompl b)) (imp (bCompl (cap b a)) (bCompl b)) :=
            imp_left_comm _ _ _
        _ = imp (imp b a) (imp b (cap b a)) := by rw [bCompl_imp_bCompl, bCompl_imp_bCompl]
        _ = imp (imp b a) (imp b a) := by rw [QuantumWajsbergAlgebra.imp_cap_left]
        _ = 1 := BEAlgebra.imp_self _
    have h1 : @leQ X Q.toInvolutiveBEAlgebra (mCap x y) (mCap y x) :=
      (toInvolutiveBEAlgebra_leQ_iff A.toInvolutiveLeftMBEAlgebra _ _).mpr (h _ _ (hstep x y))
    have h2 : @leQ X Q.toInvolutiveBEAlgebra (mCap y x) (mCap x y) :=
      (toInvolutiveBEAlgebra_leQ_iff A.toInvolutiveLeftMBEAlgebra _ _).mpr (h _ _ (hstep y x))
    exact @InvolutiveBEAlgebra.leQ_antisymm X Q.toInvolutiveBEAlgebra _ _ h1 h2

/-- Thm. 5.13: promote $x \le_m y \implies x \le_{mm} y$ to `LeftMVAlgebra`. -/
@[expose, instance_reducible] def qmv_toLeftMVAlgebraOfLeMImpLeMM
    (h : ∀ x y : X, leM x y → leMM x y) : LeftMVAlgebra X :=
  { toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
    mCap_comm := isMCapComm_iff.mp (qmv_isMCapComm_iff_leM_imp_leMM.mpr h) }

/-- Thm. 5.14: `IsMCapComm X` iff $x \sqcap_m (x \sqcup_m y) = x$ and
$(y^* \sqcup_m x) \odot y = x \odot y$. -/
theorem qmv_isMCapComm_iff_mCap_mCup_and_mCup_mOdot :
    IsMCapComm X ↔
      (∀ x y : X, mCap x (mCup x y) = x) ∧
        (∀ x y : X, mOdot (mCup (mCompl y) x) y = mOdot x y) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  refine ⟨fun hc ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hcomm : mCup x y = mCup y x := by
      apply mCompl_injective; rw [mCompl_mCup, mCompl_mCup]
      exact isMCapComm_iff.mp hc (mCompl x) (mCompl y)
    have hcap := @QuantumWajsbergAlgebra.cap_cup_left X Q x y
    rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cup] at hcap; rwa [hcomm]
  · rw [mOdot_comm, qmv_mOdot_mCup_mCompl_left, mOdot_comm]
  · have himp (a b : X) :
        @imp X Q.toBEAlgebra (@cup X Q.toBEAlgebra b a) b = @imp X Q.toBEAlgebra a b := by
      rw [toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_imp, toInvolutiveBEAlgebra_cup]
      apply congrArg mCompl; have h := h₂ a (mCompl b); rwa [mCompl_mCompl] at h
    have hcup_absorb (a b : X) :
        @cup X Q.toBEAlgebra (@cup X Q.toBEAlgebra b a) b = @cup X Q.toBEAlgebra a b := by
      rw [@cup_def X Q.toBEAlgebra, himp a b, ← @cup_def X Q.toBEAlgebra]
    have hleQ (a b : X) :
        @leQ X Q.toInvolutiveBEAlgebra (@cup X Q.toBEAlgebra a b) (@cup X Q.toBEAlgebra b a) := by
      rw [← hcup_absorb b a, toInvolutiveBEAlgebra_leQ_iff, leMM_iff,
        toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_cup]
      exact (h₁ (mCup a b) a).symm
    refine isMCapComm_iff.mpr fun x y ↦ mCompl_injective ?_
    rw [mCompl_mCap, mCompl_mCap, ← toInvolutiveBEAlgebra_cup A.toInvolutiveLeftMBEAlgebra,
      ← toInvolutiveBEAlgebra_cup A.toInvolutiveLeftMBEAlgebra]
    exact @InvolutiveBEAlgebra.leQ_antisymm X Q.toInvolutiveBEAlgebra _ _
      (hleQ (mCompl x) (mCompl y)) (hleQ (mCompl y) (mCompl x))

/-- Thm. 5.14: promote absorption and $(y^* \sqcup_m x) \odot y = x \odot y$ to
`LeftMVAlgebra`. -/
@[expose, instance_reducible] def qmv_toLeftMVAlgebraOfMCapMCup
    (h₁ : ∀ x y : X, mCap x (mCup x y) = x)
    (h₂ : ∀ x y : X, mOdot (mCup (mCompl y) x) y = mOdot x y) : LeftMVAlgebra X :=
  { toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
    mCap_comm := isMCapComm_iff.mp (qmv_isMCapComm_iff_mCap_mCup_and_mCup_mOdot.mpr ⟨h₁, h₂⟩) }

/-- Thm. 5.15:
$x \odot (y \odot z) = (x \odot y^*)^* \odot (x \odot z)$ implies `IsMCapComm X`. -/
theorem qmv_isMCapComm_of_mOdot_distrib
    (h : ∀ x y z : X, mOdot x (mOdot y z) = mOdot (mCompl (mOdot x (mCompl y))) (mOdot x z)) :
    IsMCapComm X := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have hsd : @BEAlgebra.IsSelfDistributive X Q.toBEAlgebra := by
    rw [@BEAlgebra.isSelfDistributive_iff X Q.toBEAlgebra]; intro x y z
    simp only [toInvolutiveBEAlgebra_imp, mCompl_mCompl]
    exact congrArg mCompl (h x y (mCompl z))
  have hc := @qw_isMCapComm_of_isSelfDistributive X Q hsd
  have hL : Q.toLeftQuantumMVAlgebra = A :=
    (QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra X).right_inv A
  rwa [hL] at hc

/-- Thm. 5.15: promote
$x \odot (y \odot z) = (x \odot y^*)^* \odot (x \odot z)$ to `LeftMVAlgebra`. -/
@[expose, instance_reducible] def qmv_toLeftMVAlgebraOfMOdotDistrib
    (h : ∀ x y z : X, mOdot x (mOdot y z) = mOdot (mCompl (mOdot x (mCompl y))) (mOdot x z)) :
    LeftMVAlgebra X :=
  { toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
    mCap_comm := isMCapComm_iff.mp (qmv_isMCapComm_of_mOdot_distrib h) }

end LeftQuantumMVProperties

/-! ### Bounded Lattice Structure on `LeftMVAlgebra` -/

section LeftMVLattice

/-- Rem. 5.16: canonical lattice structure on `LeftMVAlgebra`. -/
@[expose, instance_reducible] def leftMV_toLattice (X : Type*) [A : LeftMVAlgebra X] :
    Lattice X :=
  let Q : QuantumWajsbergAlgebra X := A.toLeftQuantumMVAlgebra.toQuantumWajsbergAlgebra
  have hleQ {u v : X} : leMM u v ↔ @leQ X Q.toInvolutiveBEAlgebra u v :=
    (toInvolutiveBEAlgebra_leQ_iff _ u v).symm
  have hmCup_comm (x y : X) : mCup x y = mCup y x := by
    apply mCompl_injective; rw [mCompl_mCup, mCompl_mCup]; exact A.mCap_comm (mCompl x) (mCompl y)
  have hle_inf {z x y : X} (hzx : leMM z x) (hzy : leMM z y) : leMM z (mCap x y) := by
    have hccc := @QuantumWajsbergAlgebra.cap_cap_cap X Q z x y
    rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_cap,
      toInvolutiveBEAlgebra_cap] at hccc
    rw [leMM_iff]
    calc z = mCap z y := leMM_iff.mp hzy
      _ = mCap (mCap z x) y := by rw [← leMM_iff.mp hzx]
      _ = mCap (mCap z x) (mCap x y) := hccc.symm
      _ = mCap z (mCap x y) := by rw [← leMM_iff.mp hzx]
  have hcompl {u v : X} (h : leMM u v) : leMM (mCompl v) (mCompl u) := by
    have hc := @QuantumWajsbergAlgebra.bCompl_leQ_bCompl X Q _ _ (hleQ.mp h)
    rwa [toInvolutiveBEAlgebra_leQ_iff, toInvolutiveBEAlgebra_bCompl,
      toInvolutiveBEAlgebra_bCompl] at hc
  { le := leMM, sup := mCup, inf := mCap
    le_refl := fun x ↦ hleQ.mpr (@leQ_refl X Q.toInvolutiveBEAlgebra x)
    le_trans := fun _ _ _ hxy hyz ↦
      hleQ.mpr (@QuantumWajsbergAlgebra.leQ_trans X Q _ _ _ (hleQ.mp hxy) (hleQ.mp hyz))
    le_antisymm := fun _ _ hxy hyx ↦
      @InvolutiveBEAlgebra.leQ_antisymm X Q.toInvolutiveBEAlgebra _ _ (hleQ.mp hxy) (hleQ.mp hyx)
    le_sup_left := fun x y ↦ by
      rw [hmCup_comm, hleQ, ← toInvolutiveBEAlgebra_cup]
      exact @QuantumWajsbergAlgebra.right_leQ_cup X Q y x
    le_sup_right := fun x y ↦ by
      rw [hleQ, ← toInvolutiveBEAlgebra_cup]; exact @QuantumWajsbergAlgebra.right_leQ_cup X Q x y
    sup_le := fun _ _ _ hxz hyz ↦ by
      have hd := hcompl (hle_inf (hcompl hxz) (hcompl hyz))
      rwa [← mCompl_mCup, mCompl_mCompl, mCompl_mCompl] at hd
    inf_le_left := fun x y ↦ by
      rw [show mCap x y = mCap y x from A.mCap_comm x y, hleQ, ← toInvolutiveBEAlgebra_cap]
      exact @QuantumWajsbergAlgebra.cap_leQ_right X Q y x
    inf_le_right := fun x y ↦ by
      rw [hleQ, ← toInvolutiveBEAlgebra_cap]
      exact @QuantumWajsbergAlgebra.cap_leQ_right X Q x y
    le_inf := fun _ _ _ ↦ hle_inf }

@[scoped simp] theorem leftMV_toLattice_le_iff {X : Type*} [LeftMVAlgebra X] (x y : X) :
    @LE.le X (leftMV_toLattice X).toLE x y ↔ leMM x y := Iff.rfl
@[scoped simp] theorem leftMV_toLattice_max {X : Type*} [LeftMVAlgebra X] (x y : X) :
    @Max.max X (leftMV_toLattice X).toMax x y = mCup x y := rfl
@[scoped simp] theorem leftMV_toLattice_min {X : Type*} [LeftMVAlgebra X] (x y : X) :
    @Min.min X (leftMV_toLattice X).toMin x y = mCap x y := rfl

/-- Rem. 5.16: canonical bounded order $(0, 1)$ on `leftMV_toLattice X`. -/
@[expose, instance_reducible] def leftMV_toBoundedOrder (X : Type*) [LeftMVAlgebra X] :
    @BoundedOrder X (leftMV_toLattice X).toLE :=
  let _ : LE X := (leftMV_toLattice X).toLE
  { top := 1
    le_top := fun x ↦ by
      rw [leftMV_toLattice_le_iff]; simp only [leMM_iff, mCap_def, mOdot_one, mCompl_mCompl]
    bot := 0
    bot_le := fun x ↦ by
      rw [leftMV_toLattice_le_iff, leMM_iff, mCap_def, mCompl_zero, one_mOdot, mCompl_mOdot_self] }

@[scoped simp] theorem leftMV_toBoundedOrder_top {X : Type*} [LeftMVAlgebra X] :
    @Top.top X (leftMV_toBoundedOrder X).toTop = 1 := rfl
@[scoped simp] theorem leftMV_toBoundedOrder_bot {X : Type*} [LeftMVAlgebra X] :
    @Bot.bot X (leftMV_toBoundedOrder X).toBot = 0 := rfl

end LeftMVLattice

end QuantumMVIdentitiesAndCriteria

end Papers.arxiv_2303_16481

end
