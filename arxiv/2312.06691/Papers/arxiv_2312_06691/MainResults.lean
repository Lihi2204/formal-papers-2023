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

public import Papers.arxiv_2312_06691.BraceDecomposition

/-!
# Main Theorems: Cycle Set Permutation Groups, Frobenius Actions, and Ramírez's Conjecture

This module formalizes Section 3 of Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups
never act as Frobenius groups* (`arXiv:2312.06691v1`, `main.tex` lines 460–581):

- **Theorem 1 (`\label{t1}`)**: For any finite cycle set $X$, the permutation group $G(X)$ does
  not act as a Frobenius group on $X$ (`not_isFrobeniusAction_permGroup`).
- **Coverings, fundamental group $\pi_1(X, x)$, and universal covering $\widetilde{X}$**:
  definition of coverings of non-degenerate indecomposable cycle sets (`IsCycleSetCovering`), the
  fundamental group $\pi_1(X, x) = \{a \in G(X) \mid a(x) = x\}$ (`fundamentalGroup`), and the
  universal covering $p : \widetilde{X} \twoheadrightarrow X$ (`UniversalCoveringCycleSet`,
  `universalCoveringProj`, `trivial_fundamentalGroup_universalCovering`,
  `isCycleSetCovering_universalCoveringProj`).
- **Proposition 4 (`\label{p4}`)**: For odd $n \ge 3$, the dihedral group $D_{2n}$ is a Frobenius
  group (`isFrobeniusGroup_dihedralGroup_of_odd`).
- **Theorem 2 (`\label{t2}`)**: For odd $n \ge 3$, every indecomposable cycle set $X$ with
  permutation group isomorphic to $D_{2n}$ has cardinality $2n$
  (`natCard_eq_two_mul_of_dihedral_indecomposable`), settling Ramírez's conjecture in the odd
  case.
- **Remark on Ramírez–Vendramin Question 3.16 (`[RaV]`)**: formal `Prop` formulation of the
  open question (`RamirezVendraminQuestion316`) and conditional derivation of Theorem 1 from it
  (`not_isFrobeniusAction_permGroup_of_ramirezVendraminQuestion316`).

## Main declarations

- `Papers.«arxiv-2312.06691».not_isFrobeniusAction_permGroup`: Theorem 1 (`\label{t1}`).
- `Papers.«arxiv-2312.06691».IsCycleSetCovering`,
  `Papers.«arxiv-2312.06691».fundamentalGroup`,
  `Papers.«arxiv-2312.06691».UniversalCoveringCycleSet`,
  `Papers.«arxiv-2312.06691».universalCoveringProj`,
  `Papers.«arxiv-2312.06691».trivial_fundamentalGroup_universalCovering`,
  `Papers.«arxiv-2312.06691».isCycleSetCovering_universalCoveringProj`: coverings, $\pi_1(X, x)$,
  and universal covering $\widetilde{X}$.
- `Papers.«arxiv-2312.06691».isFrobeniusGroup_dihedralGroup_of_odd`: Proposition 4 (`\label{p4}`).
- `Papers.«arxiv-2312.06691».natCard_eq_two_mul_of_dihedral_indecomposable`: Theorem 2
  (`\label{t2}`).
- `Papers.«arxiv-2312.06691».RamirezVendraminQuestion316`,
  `Papers.«arxiv-2312.06691».not_isFrobeniusAction_permGroup_of_ramirezVendraminQuestion316`:
  conditional Remark on `[RaV]` Question 3.16.

## Source correspondence

- Theorem 1 (`main.tex` lines 483–512, `\label{t1}`): `not_isFrobeniusAction_permGroup`.
- Coverings and universal covering (`main.tex` lines 514–531): `IsCycleSetCovering`,
  `fundamentalGroup`, `UniversalCoveringCycleSet`, `universalCoveringProj`,
  `trivial_fundamentalGroup_universalCovering`, `universalCoveringAdjointEquiv`,
  `isCycleSetCovering_universalCoveringProj`.
- Proposition 4 (`main.tex` lines 542–554, `\label{p4}`): `isFrobeniusGroup_dihedralGroup_of_odd`.
- Theorem 2 (`main.tex` lines 557–571, `\label{t2}`):
  `natCard_eq_two_mul_of_dihedral_indecomposable`.
- Remark (`main.tex` lines 573–580, `[RaV]` Question 3.16): `RamirezVendraminQuestion316`,
  `not_isFrobeniusAction_permGroup_of_ramirezVendraminQuestion316`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Theorem 1: Permutation Groups of Finite Cycle Sets Never Act as Frobenius Groups -/

section Theorem1

private lemma subgroup_eq_of_normal_coprime_card {G : Type*} [Group G] [Finite G]
    {K I : Subgroup G} (hK : K.Normal) (hcardK : Nat.card K = Nat.card I)
    (hcop : Nat.Coprime (Nat.card I) K.index) : I = K := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (G ⧸ K) := QuotientGroup.fintype K
  have hle : I ≤ K := by
    intro g hg
    let q : G ⧸ K := QuotientGroup.mk g
    have hqm : q ^ Nat.card I = 1 := by
      have hgm : (⟨g, hg⟩ : I) ^ Nat.card I = 1 := by
        rw [Nat.card_eq_fintype_card, pow_card_eq_one]
      have hval : g ^ Nat.card I = 1 := congrArg Subtype.val hgm
      change QuotientGroup.mk (g ^ Nat.card I) = 1
      rw [hval, QuotientGroup.mk_one]
    have hqn : q ^ K.index = 1 := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, pow_card_eq_one]
    have hbez : q ^ ((Nat.gcd (Nat.card I) K.index : ℕ) : ℤ) = 1 := by
      rw [Nat.gcd_eq_gcd_ab (Nat.card I) K.index, zpow_add, zpow_mul, zpow_mul,
        zpow_natCast, zpow_natCast, hqm, hqn, one_zpow, one_zpow, mul_one]
    rw [hcop.gcd_eq_one, Nat.cast_one, zpow_one] at hbez
    exact (QuotientGroup.eq_one_iff g).mp hbez
  exact Subgroup.eq_of_le_of_card_ge hle hcardK.le

/-- Theorem 1 (`\label{t1}`, `main.tex` lines 483–512): for any finite cycle set $X$, the
permutation group $G(X)$ (`YangBaxter.CycleSet.permGroup X`) does not act as a Frobenius group
on $X$. -/
theorem not_isFrobeniusAction_permGroup (X : Type*) [YangBaxter.CycleSet X] [Finite X] :
    ¬ IsFrobeniusAction (YangBaxter.CycleSet.permGroup X) X := by
  intro hF
  let _ : YangBaxter.CycleSet.IsNondegenerate X := isNondegenerate_of_finite X
  let e : MulOpposite (StructuralBrace X) ≃* YangBaxter.CycleSet.permGroup X :=
    structuralAdjointEquivPermGroup X
  let actOp : MulAction (MulOpposite (StructuralBrace X)) X :=
    MulAction.compHom X e.toMonoidHom
  have hfaithOp : @FaithfulSMul (MulOpposite (StructuralBrace X)) X actOp.toSMul :=
    { eq_of_smul_eq_smul := fun h ↦ e.injective (eq_of_smul_eq_smul fun x ↦ h x) }
  have hFOp : @IsFrobeniusAction (MulOpposite (StructuralBrace X)) X _ actOp :=
    hF.map e.symm (Equiv.refl X) fun g x ↦ by
      change g • x = e (e.symm g) • x
      rw [e.apply_symm_apply]
  let opEquiv : StructuralBrace X ≃ MulOpposite (StructuralBrace X) :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Finite (MulOpposite (StructuralBrace X)) :=
    @IsFrobeniusAction.finite_group _ _ _ actOp hfaithOp inferInstance hFOp
  let _ : Finite (StructuralBrace X) :=
    Finite.of_equiv (MulOpposite (StructuralBrace X)) opEquiv.symm
  let x₀ : X := hFOp.nonempty.some
  let K_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    @IsFrobeniusAction.kernel (MulOpposite (StructuralBrace X)) X _
      actOp hfaithOp inferInstance hFOp
  let H_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    @MulAction.stabilizer (MulOpposite (StructuralBrace X)) X _ actOp x₀
  have hK_norm : K_op.Normal :=
    @IsFrobeniusAction.kernel_normal _ _ _ actOp hfaithOp inferInstance hFOp
  have hKH : K_op.IsComplement' H_op :=
    @IsFrobeniusAction.kernel_isComplement'_stabilizer _ _ _ actOp hfaithOp inferInstance hFOp x₀
  let m : ℕ := Nat.card K_op
  let n : ℕ := Nat.card H_op
  have hcop_nm : Nat.Coprime n m :=
    @IsFrobeniusAction.coprime_natCard_stabilizer_kernel _ _ _ actOp hfaithOp inferInstance hFOp x₀
  have hcop : Nat.Coprime m n := hcop_nm.symm
  have hcard_op : Nat.card (MulOpposite (StructuralBrace X)) = m * n := hKH.card_mul_card.symm
  have hcard : Nat.card (StructuralBrace X) = m * n :=
    (Nat.card_congr opEquiv).trans hcard_op
  let I : AddSubgroup (StructuralBrace X) := AddSubgroup.torsionBy (StructuralBrace X) (m : ℤ)
  let J : AddSubgroup (StructuralBrace X) := AddSubgroup.torsionBy (StructuralBrace X) (n : ℤ)
  have hIR : IsRightIdealAddSubgroup I :=
    isRightIdealAddSubgroup_torsionBy (StructuralBrace X) (m : ℤ)
  have hJR : IsRightIdealAddSubgroup J :=
    isRightIdealAddSubgroup_torsionBy (StructuralBrace X) (n : ℤ)
  have hc : IsCompl I J := isCompl_torsionBy_of_coprime (StructuralBrace X) hcard hcop
  obtain ⟨hcardI, hcardJ⟩ := natCard_torsionBy_of_coprime (StructuralBrace X) hcard hcop
  let I_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    { carrier := {q | q.unop ∈ I}
      mul_mem' := fun {a b} ha hb ↦ (hIR.toLeftIdealSubgroup I).mul_mem hb ha
      one_mem' := (hIR.toLeftIdealSubgroup I).one_mem
      inv_mem' := fun {a} ha ↦ (hIR.toLeftIdealSubgroup I).inv_mem ha }
  let J_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    { carrier := {q | q.unop ∈ J}
      mul_mem' := fun {a b} ha hb ↦ (hJR.toLeftIdealSubgroup J).mul_mem hb ha
      one_mem' := (hJR.toLeftIdealSubgroup J).one_mem
      inv_mem' := fun {a} ha ↦ (hJR.toLeftIdealSubgroup J).inv_mem ha }
  have hcardI_op : Nat.card I_op = m := by
    let eI : I_op ≃ I :=
      { toFun := fun q ↦ ⟨q.1.unop, q.2⟩
        invFun := fun a ↦ ⟨MulOpposite.op a.1, a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr eI).trans hcardI
  have hcardJ_op : Nat.card J_op = n := by
    let eJ : J_op ≃ J :=
      { toFun := fun q ↦ ⟨q.1.unop, q.2⟩
        invFun := fun a ↦ ⟨MulOpposite.op a.1, a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr eJ).trans hcardJ
  have hK_index : K_op.index = n := by
    have hmul : m * K_op.index = m * n := by
      rw [mul_comm, Subgroup.index_mul_card, hcard_op]
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K_op)) hmul
  have hI_eq_K : I_op = K_op :=
    subgroup_eq_of_normal_coprime_card hK_norm hcardI_op.symm
      (hcardI_op.symm ▸ hK_index.symm ▸ hcop)
  have hI_norm : (hIR.toLeftIdealSubgroup I).Normal := by
    refine ⟨fun a ha g ↦ ?_⟩
    have hmem : MulOpposite.op g⁻¹ * MulOpposite.op a * (MulOpposite.op g⁻¹)⁻¹ ∈ I_op := by
      rw [hI_eq_K]
      exact hK_norm.conj_mem (MulOpposite.op a) (hI_eq_K ▸ ha) (MulOpposite.op g⁻¹)
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      inv_inv, ← mul_assoc] at hmem
    exact hmem
  have hI : IsTwoSidedIdealAddSubgroup I :=
    isTwoSidedIdealAddSubgroup_iff_normal.mpr ⟨hIR, hI_norm⟩
  have hKJ_op : K_op.IsComplement' J_op := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hcard_op, hcardJ_op]
    · rw [← hI_eq_K, disjoint_iff, Subgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨hqI, hqJ⟩ := Subgroup.mem_inf.mp hq
      have h0 : q.unop = 0 := by
        rw [← AddSubgroup.mem_bot, ← hc.inf_eq_bot]
        exact AddSubgroup.mem_inf.mpr ⟨hqI, hqJ⟩
      exact MulOpposite.unop_injective h0
  obtain ⟨x, hx_stab, _⟩ :=
    @IsFrobeniusAction.existsUnique_fixedPoint_of_isComplement' _ _ _ actOp hfaithOp inferInstance
      hFOp J_op hKJ_op
  have hJ_fix : ∀ b ∈ J, (e (MulOpposite.op b)) • x = x := by
    intro b hb
    have hmem : MulOpposite.op b ∈
        @MulAction.stabilizer (MulOpposite (StructuralBrace X)) X _ actOp x :=
      hx_stab ▸ hb
    exact hmem
  obtain ⟨k, hk, h, hh, hkh_eq⟩ :=
    AddSubgroup.mem_sup.mp (hc.sup_eq_top ▸ AddSubgroup.mem_top (retractionMap x))
  have hsig_h_fix : YangBaxter.CycleSet.sigma h (retractionMap x) = retractionMap x := by
    have h1 := retractionMap_structuralAdjoint_smul X (MulOpposite.op h) x
    have hsmul : (e (MulOpposite.op h)) • x = x := hJ_fix h hh
    rw [hsmul] at h1
    exact h1
  have hsig_hk : YangBaxter.CycleSet.sigma h k = k := by
    have hadd : YangBaxter.CycleSet.sigma h k + YangBaxter.CycleSet.sigma h h = k + h := by
      calc YangBaxter.CycleSet.sigma h k + YangBaxter.CycleSet.sigma h h
          = YangBaxter.CycleSet.sigma h (k + h) := by
              rw [LeftBrace.sigma_apply]
              exact ((LeftBrace.lambdaAddEquiv h⁻¹).map_add k h).symm
        _ = YangBaxter.CycleSet.sigma h (retractionMap x) := by rw [hkh_eq]
        _ = retractionMap x := hsig_h_fix
        _ = k + h := hkh_eq.symm
    have hdiff : YangBaxter.CycleSet.sigma h k - k = h - YangBaxter.CycleSet.sigma h h :=
      sub_eq_sub_iff_add_eq_add.mpr (hadd.trans (add_comm _ _))
    have h0 : YangBaxter.CycleSet.sigma h k - k = 0 := by
      rw [← AddSubgroup.mem_bot, ← hc.inf_eq_bot]
      exact AddSubgroup.mem_inf.mpr
        ⟨I.sub_mem (hIR.sigma_mem h hk) hk, hdiff ▸ J.sub_mem hh (hJR.sigma_mem h hh)⟩
    exact sub_eq_zero.mp h0
  have hcomm_kh : circ h k = circ k h := by
    have hconj := sigma_eq_circ_conj_of_isIdeal_compl hI hJR hc hk hh
    rw [hsig_hk] at hconj
    calc circ h k
        = circ (circ (circ h k) (adjInv h)) h := by
            rw [circ_assoc, adjInv_circ_cancel, circ_zero_right]
      _ = circ k h := by rw [← hconj]
  have hk_zero : k = 0 := by
    by_cases hh0 : h = 0
    · have hsigx_mem_I : retractionMap x ∈ I := by
        rw [← hkh_eq, hh0, add_zero]
        exact hk
      have hrange_le_I : AddSubgroup.closure (Set.range (retractionMap (X := X))) ≤ I := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨y, rfl⟩
        have := hF.isPretransitive
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (YangBaxter.CycleSet.permGroup X) x y
        obtain ⟨q, rfl⟩ := e.surjective g
        have hact_eq : retractionMap ((e q) • x) =
            YangBaxter.CycleSet.sigma q.unop (retractionMap x) :=
          (retractionMap_structuralAdjoint_smul X q x).symm
        rw [hact_eq]
        exact hIR.sigma_mem q.unop hsigx_mem_I
      rw [addSubgroup_closure_range_retractionMap] at hrange_le_I
      have hI_top : I = ⊤ := top_le_iff.mp hrange_le_I
      have hI_op_top : I_op = ⊤ := by
        rw [eq_top_iff]
        intro q _
        change q.unop ∈ I
        rw [hI_top]
        trivial
      have hK_top : K_op = ⊤ := hI_eq_K.symm.trans hI_op_top
      exact absurd hK_top
        (@IsFrobeniusAction.kernel_ne_top _ _ _ actOp hfaithOp inferInstance hFOp)
    · have hmul_comm :
          MulOpposite.op h * MulOpposite.op k = MulOpposite.op k * MulOpposite.op h := by
        apply MulOpposite.unop_injective
        change k * h = h * k
        rw [← circ_eq_mul_swap, ← circ_eq_mul_swap, hcomm_kh]
      have hfix_kx : (e (MulOpposite.op h)) • ((e (MulOpposite.op k)) • x) =
          (e (MulOpposite.op k)) • x := by
        rw [← mul_smul, ← map_mul, hmul_comm, map_mul, mul_smul, hJ_fix h hh]
      have hne1 : MulOpposite.op h ≠ 1 := fun h1 ↦ hh0 (congrArg MulOpposite.unop h1)
      have hkx_eq : (e (MulOpposite.op k)) • x = x :=
        hFOp.eq_of_smul_eq_self (G := MulOpposite (StructuralBrace X)) (X := X)
          hne1 hfix_kx (hJ_fix h hh)
      have hk_mem_K : MulOpposite.op k ∈ K_op := hI_eq_K ▸ hk
      rcases (hFOp.mem_kernel_iff).mp hk_mem_K with hk1 | hfree
      · exact congrArg MulOpposite.unop hk1
      · exact absurd hkx_eq (hfree x)
  have hsigx_mem_J : retractionMap x ∈ J := by
    rw [← hkh_eq, hk_zero, zero_add]
    exact hh
  have hrange_le_J : AddSubgroup.closure (Set.range (retractionMap (X := X))) ≤ J := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    have := hF.isPretransitive
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (YangBaxter.CycleSet.permGroup X) x y
    obtain ⟨q, rfl⟩ := e.surjective g
    obtain ⟨a, ha, b, hb, hq_eq⟩ :=
      AddSubgroup.mem_sup.mp (hc.sup_eq_top ▸ AddSubgroup.mem_top q.unop)
    let a' : StructuralBrace X := YangBaxter.CycleSet.sigma b a
    have ha' : a' ∈ I := hIR.sigma_mem b ha
    have hq_circ : q.unop = circ a' b := by
      change q.unop = (YangBaxter.CycleSet.sigma b).symm (YangBaxter.CycleSet.sigma b a) + b
      rw [Equiv.symm_apply_apply, hq_eq]
    have hact_eq : retractionMap ((e q) • x) =
        YangBaxter.CycleSet.sigma q.unop (retractionMap x) :=
      (retractionMap_structuralAdjoint_smul X q x).symm
    rw [hact_eq, hq_circ, sigma_circ,
      sigma_eq_self_of_isIdeal_compl hI hJR hc ha' (hJR.sigma_mem b hsigx_mem_J)]
    exact hJR.sigma_mem b hsigx_mem_J
  rw [addSubgroup_closure_range_retractionMap] at hrange_le_J
  have hJ_top : J = ⊤ := top_le_iff.mp hrange_le_J
  have hcard_eq : Nat.card (StructuralBrace X) = n := by
    have hJ_card : Nat.card J = Nat.card (StructuralBrace X) := by
      rw [hJ_top]
      exact Nat.card_congr (Equiv.Set.univ (StructuralBrace X))
    exact hJ_card.symm.trans hcardJ
  rw [hcard] at hcard_eq
  have hm_eq_one : m = 1 :=
    (Nat.mul_left_inj (Nat.card_pos (α := H_op)).ne').mp (hcard_eq.trans (one_mul n).symm)
  have hK_card_X : m = Nat.card X :=
    @IsFrobeniusAction.natCard_kernel _ _ _ actOp hfaithOp inferInstance hFOp
  have hnt_X : Nontrivial X :=
    @IsFrobeniusAction.nontrivial_carrier _ _ _ actOp hfaithOp hFOp
  have h1lt : 1 < Nat.card X := Finite.one_lt_card
  omega

end Theorem1

/-! ### 2. Coverings, Fundamental Group $\pi_1(X, x)$, and Universal Covering $\widetilde{X}$ -/

section UniversalCovering

/-- A morphism $f : Y \to X$ of non-degenerate indecomposable cycle sets is a **covering**
(`main.tex` lines 514–518, `[Ind]`) if $f$ is surjective and the induced brace morphism
$A(f) : A(Y) \to A(X)$ (`structuralBraceMap`) is bijective. -/
def IsCycleSetCovering {Y X : Type*} [YangBaxter.CycleSet Y]
    [YangBaxter.CycleSet.IsNondegenerate Y] [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (f : YangBaxter.CycleSetHom Y X) : Prop :=
  YangBaxter.CycleSet.IsIndecomposable Y ∧
    YangBaxter.CycleSet.IsIndecomposable X ∧
    ∃ hf : Function.Surjective f, Function.Bijective (structuralBraceMap hf)

/-- The **fundamental group** $\pi_1(X, x) := \{a \in G(X) \mid a(x) = x\}$ of a cycle set $X$ at a
basepoint $x \in X$ (`main.tex` lines 518–520). -/
def fundamentalGroup (X : Type*) [YangBaxter.CycleSet X] (x : X) :
    Subgroup (YangBaxter.CycleSet.permGroup X) :=
  MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) x

/-- Definitional equality for `fundamentalGroup`. -/
lemma fundamentalGroup_def (X : Type*) [YangBaxter.CycleSet X] (x : X) :
    fundamentalGroup X x = MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) x := rfl

/-- Membership in $\pi_1(X, x)$ (`main.tex` line 520). -/
@[simp, grind =] lemma mem_fundamentalGroup_iff {X : Type*} [YangBaxter.CycleSet X] {x : X}
    {g : YangBaxter.CycleSet.permGroup X} :
    g ∈ fundamentalGroup X x ↔ g • x = x := Iff.rfl

/-- Carrier type of the **universal covering** $\widetilde{X}$ (`main.tex` lines 521–526) of a
non-degenerate indecomposable cycle set $X$ at basepoint $x_0 \in X$, realized on the permutation
group $G(X)$ (`YangBaxter.CycleSet.permGroup X`) with cycle set operation
$g \cdot h := \sigma_{g(x_0)} \circ h$. -/
structure UniversalCoveringCycleSet (X : Type*) [YangBaxter.CycleSet X] (x₀ : X) where
  /-- Underlying permutation in $G(X)$. -/
  perm : YangBaxter.CycleSet.permGroup X

/-- Extensionality for `UniversalCoveringCycleSet`. -/
@[ext] lemma UniversalCoveringCycleSet.ext {X : Type*} [YangBaxter.CycleSet X] {x₀ : X}
    {g h : UniversalCoveringCycleSet X x₀} (hperm : g.perm = h.perm) : g = h := by
  cases g; cases h; cases hperm; rfl

/-- Canonical bijection between `UniversalCoveringCycleSet X x₀` and $G(X)$ (`main.tex` lines
524–526). -/
def UniversalCoveringCycleSet.equivPermGroup (X : Type*) [YangBaxter.CycleSet X] (x₀ : X) :
    UniversalCoveringCycleSet X x₀ ≃ YangBaxter.CycleSet.permGroup X where
  toFun g := g.perm
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Left multiplication action $\sigma_{g(x_0)} \circ -$ on the universal covering
$\widetilde{X}$. -/
def universalCoveringLeftPerm {X : Type*} [YangBaxter.CycleSet X] (x₀ : X)
    (g : UniversalCoveringCycleSet X x₀) : Equiv.Perm (UniversalCoveringCycleSet X x₀) where
  toFun h := ⟨⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
    YangBaxter.CycleSet.sigma_mem_permGroup (g.perm • x₀)⟩ * h.perm⟩
  invFun h := ⟨(⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
    YangBaxter.CycleSet.sigma_mem_permGroup (g.perm • x₀)⟩)⁻¹ * h.perm⟩
  left_inv h := UniversalCoveringCycleSet.ext (inv_mul_cancel_left _ h.perm)
  right_inv h := UniversalCoveringCycleSet.ext (mul_inv_cancel_left _ h.perm)

private lemma sigma_cycle_comp_sigma {X : Type*} [YangBaxter.CycleSet X] (u v : X) :
    YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma u v) * YangBaxter.CycleSet.sigma u =
      YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma v u) * YangBaxter.CycleSet.sigma v := by
  ext w
  exact YangBaxter.CycleSet.cycle_eq u v w

/-- Canonical cycle set structure on the universal covering $\widetilde{X}$ (`main.tex` lines
521–526). -/
instance instCycleSetUniversalCovering (X : Type*) [YangBaxter.CycleSet X] (x₀ : X) :
    YangBaxter.CycleSet (UniversalCoveringCycleSet X x₀) where
  sigma g := universalCoveringLeftPerm x₀ g
  cycle_eq g h k := by
    apply UniversalCoveringCycleSet.ext
    change (⟨YangBaxter.CycleSet.sigma
        ((⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
          YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * h.perm) • x₀),
      YangBaxter.CycleSet.sigma_mem_permGroup _⟩ *
      (⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
        YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * k.perm)) =
      (⟨YangBaxter.CycleSet.sigma
        ((⟨YangBaxter.CycleSet.sigma (h.perm • x₀),
          YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * g.perm) • x₀),
      YangBaxter.CycleSet.sigma_mem_permGroup _⟩ *
      (⟨YangBaxter.CycleSet.sigma (h.perm • x₀),
        YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * k.perm))
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    apply Subtype.ext
    push_cast
    exact sigma_cycle_comp_sigma (g.perm • x₀) (h.perm • x₀)

/-- If $X$ is non-degenerate, its universal covering $\widetilde{X}$ is non-degenerate. -/
instance instIsNondegenerateUniversalCovering (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x₀ : X) :
    YangBaxter.CycleSet.IsNondegenerate (UniversalCoveringCycleSet X x₀) where
  bijective_sqMap := by
    have hbijX := YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap (X := X)
    let eSq := Equiv.ofBijective (YangBaxter.CycleSet.sqMap X) hbijX
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ hsq
      rw [YangBaxter.CycleSet.sqMap_apply, YangBaxter.CycleSet.sqMap_apply] at hsq
      have hmul_eq : (⟨YangBaxter.CycleSet.sigma (g₁.perm • x₀),
          YangBaxter.CycleSet.sigma_mem_permGroup _⟩ : YangBaxter.CycleSet.permGroup X) *
          g₁.perm =
          ⟨YangBaxter.CycleSet.sigma (g₂.perm • x₀),
            YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * g₂.perm :=
        congrArg UniversalCoveringCycleSet.perm hsq
      have hval : (YangBaxter.CycleSet.sigma (g₁.perm • x₀) : Equiv.Perm X) (g₁.perm • x₀) =
          (YangBaxter.CycleSet.sigma (g₂.perm • x₀) : Equiv.Perm X) (g₂.perm • x₀) :=
        congrArg (fun p : YangBaxter.CycleSet.permGroup X ↦ p • x₀) hmul_eq
      have hx_eq : g₁.perm • x₀ = g₂.perm • x₀ := hbijX.1 hval
      rw [hx_eq] at hmul_eq
      exact UniversalCoveringCycleSet.ext (mul_left_cancel hmul_eq)
    · intro h
      let u : X := eSq.symm (h.perm • x₀)
      have hu : YangBaxter.CycleSet.sigma u u = h.perm • x₀ := eSq.apply_symm_apply (h.perm • x₀)
      let g : UniversalCoveringCycleSet X x₀ :=
        ⟨(⟨YangBaxter.CycleSet.sigma u, YangBaxter.CycleSet.sigma_mem_permGroup u⟩)⁻¹ * h.perm⟩
      have hgx : g.perm • x₀ = u := by
        change (YangBaxter.CycleSet.sigma u).symm (h.perm • x₀) = u
        rw [← hu, Equiv.symm_apply_apply]
      refine ⟨g, UniversalCoveringCycleSet.ext ?_⟩
      change (⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
        YangBaxter.CycleSet.sigma_mem_permGroup _⟩ * g.perm) = h.perm
      simp only [hgx]
      exact mul_inv_cancel_left _ h.perm

/-- The universal covering projection $p : \widetilde{X} \to X$, $p(g) := g(x_0)$ (`main.tex`
lines 521–522). -/
def universalCoveringProj (X : Type*) [YangBaxter.CycleSet X] (x₀ : X) :
    YangBaxter.CycleSetHom (UniversalCoveringCycleSet X x₀) X where
  toFun g := g.perm • x₀
  map_sigma' _ h := mul_smul _ h.perm x₀

/-- When $X$ is indecomposable, the universal covering projection $p : \widetilde{X} \to X$ is
surjective. -/
theorem universalCoveringProj_surjective {X : Type*} [YangBaxter.CycleSet X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    Function.Surjective (universalCoveringProj X x₀) := by
  intro y
  have := hx.2
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (YangBaxter.CycleSet.permGroup X) x₀ y
  exact ⟨⟨g⟩, hg⟩

/-- Canonical isomorphism $G(X) \simeq^* G(\widetilde{X})$ identifying $a \in G(X)$ with left
multiplication $h \mapsto a \cdot h$ on $\widetilde{X}$ (`main.tex` lines 523–525). -/
noncomputable def permGroupEquivUniversalCoveringPermGroup {X : Type*} [YangBaxter.CycleSet X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    YangBaxter.CycleSet.permGroup X ≃*
      YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀) := by
  let leftMul : YangBaxter.CycleSet.permGroup X →*
      Equiv.Perm (UniversalCoveringCycleSet X x₀) :=
    { toFun := fun a ↦
        { toFun := fun h ↦ ⟨a * h.perm⟩
          invFun := fun h ↦ ⟨a⁻¹ * h.perm⟩
          left_inv := fun h ↦ UniversalCoveringCycleSet.ext (inv_mul_cancel_left a h.perm)
          right_inv := fun h ↦ UniversalCoveringCycleSet.ext (mul_inv_cancel_left a h.perm) }
      map_one' := Equiv.ext fun h ↦ UniversalCoveringCycleSet.ext (one_mul h.perm)
      map_mul' := fun a b ↦ Equiv.ext fun h ↦ UniversalCoveringCycleSet.ext (mul_assoc a b h.perm) }
  have hmem : ∀ a : YangBaxter.CycleSet.permGroup X,
      leftMul a ∈ YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀) := by
    intro a
    refine Subgroup.closure_induction
      (p := fun k hk ↦
        leftMul ⟨k, hk⟩ ∈ YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀))
      ?_ ?_ ?_ ?_ a.2
    · rintro _ ⟨y, rfl⟩
      obtain ⟨g, hg⟩ := universalCoveringProj_surjective hx x₀ y
      have hgen : leftMul ⟨YangBaxter.CycleSet.sigma y, YangBaxter.CycleSet.sigma_mem_permGroup y⟩ =
          YangBaxter.CycleSet.sigma g := by
        refine Equiv.ext fun h ↦ UniversalCoveringCycleSet.ext ?_
        change (⟨YangBaxter.CycleSet.sigma y, YangBaxter.CycleSet.sigma_mem_permGroup y⟩ :
          YangBaxter.CycleSet.permGroup X) * h.perm =
          ⟨YangBaxter.CycleSet.sigma (g.perm • x₀), YangBaxter.CycleSet.sigma_mem_permGroup _⟩ *
            h.perm
        change g.perm • x₀ = y at hg
        rw [hg]
      rw [hgen]
      exact YangBaxter.CycleSet.sigma_mem_permGroup g
    · rw [show (⟨1, one_mem _⟩ : YangBaxter.CycleSet.permGroup X) = 1 from Subtype.ext rfl,
        map_one]
      exact one_mem _
    · intro k₁ k₂ hk₁ hk₂ ih₁ ih₂
      rw [show (⟨k₁ * k₂, mul_mem hk₁ hk₂⟩ : YangBaxter.CycleSet.permGroup X) =
          ⟨k₁, hk₁⟩ * ⟨k₂, hk₂⟩ from Subtype.ext rfl, map_mul]
      exact mul_mem ih₁ ih₂
    · intro k₁ hk₁ ih₁
      rw [show (⟨k₁⁻¹, inv_mem hk₁⟩ : YangBaxter.CycleSet.permGroup X) =
          (⟨k₁, hk₁⟩)⁻¹ from Subtype.ext rfl, map_inv]
      exact inv_mem ih₁
  have hle : YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀) ≤
      (leftMul.codRestrict _ hmem).range.map (Subgroup.subtype _) := by
    rw (occs := .pos [1]) [YangBaxter.CycleSet.permGroup_def]
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    refine ⟨⟨YangBaxter.CycleSet.sigma g, YangBaxter.CycleSet.sigma_mem_permGroup g⟩,
      ⟨⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
        YangBaxter.CycleSet.sigma_mem_permGroup (g.perm • x₀)⟩, rfl⟩, rfl⟩
  refine MulEquiv.ofBijective (leftMul.codRestrict _ hmem) ⟨?_, ?_⟩
  · intro a b hab
    have h1 := Equiv.congr_fun (congrArg Subtype.val hab) ⟨1⟩
    have h2 : a * 1 = b * 1 := congrArg UniversalCoveringCycleSet.perm h1
    simpa only [mul_one] using h2
  · intro p
    obtain ⟨q, ⟨a, ha⟩, hqp⟩ := hle p.2
    exact ⟨a, Subtype.ext ((congrArg Subtype.val ha).trans hqp)⟩

/-- The universal covering $\widetilde{X}$ of an indecomposable cycle set $X$ is indecomposable,
and $G(\widetilde{X})$ acts simply transitively on $\widetilde{X}$, i.e. $\widetilde{X}$ has
trivial fundamental group $\pi_1(\widetilde{X}, 1) = \{1\}$ (`main.tex` lines 521–523). -/
theorem isIndecomposable_universalCovering {X : Type*} [YangBaxter.CycleSet X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    YangBaxter.CycleSet.IsIndecomposable (UniversalCoveringCycleSet X x₀) := by
  let e := permGroupEquivUniversalCoveringPermGroup hx x₀
  refine ⟨⟨⟨1⟩⟩, ⟨fun g h ↦ ?_⟩⟩
  refine ⟨e (h.perm * g.perm⁻¹), ?_⟩
  apply UniversalCoveringCycleSet.ext
  change (h.perm * g.perm⁻¹) * g.perm = h.perm
  exact inv_mul_cancel_right h.perm g.perm

/-- Triviality of the fundamental group $\pi_1(\widetilde{X}, 1) = \{1\}$ of the universal covering
(`main.tex` lines 521–523). -/
theorem trivial_fundamentalGroup_universalCovering {X : Type*} [YangBaxter.CycleSet X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    fundamentalGroup (UniversalCoveringCycleSet X x₀) ⟨1⟩ = ⊥ := by
  let e := permGroupEquivUniversalCoveringPermGroup hx x₀
  refine (Subgroup.eq_bot_iff_forall _).mpr fun p hp ↦ ?_
  obtain ⟨a, rfl⟩ := e.surjective p
  have h1 : a * 1 = 1 := congrArg UniversalCoveringCycleSet.perm hp
  rw [mul_one] at h1
  rw [h1, map_one]

/-- Canonical isomorphism $A(\widetilde{X})^\circ \simeq^* A(X)^\circ$ induced by $G(\widetilde{X})
\simeq^* G(X)$ (`main.tex` lines 523–525). -/
noncomputable def universalCoveringAdjointEquiv {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    MulOpposite (StructuralBrace (UniversalCoveringCycleSet X x₀)) ≃*
      MulOpposite (StructuralBrace X) :=
  (structuralAdjointEquivPermGroup (UniversalCoveringCycleSet X x₀)).trans
    ((permGroupEquivUniversalCoveringPermGroup hx x₀).symm.trans
      (structuralAdjointEquivPermGroup X).symm)

/-- The universal covering projection $p : \widetilde{X} \twoheadrightarrow X$ is a covering of
non-degenerate indecomposable cycle sets (`main.tex` lines 517–524): $A(p) : A(\widetilde{X}) \to
A(X)$ is a brace isomorphism. -/
theorem isCycleSetCovering_universalCoveringProj {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X]
    (hx : YangBaxter.CycleSet.IsIndecomposable X) (x₀ : X) :
    IsCycleSetCovering (universalCoveringProj X x₀) := by
  refine ⟨isIndecomposable_universalCovering hx x₀, hx, universalCoveringProj_surjective hx x₀, ?_⟩
  let hf := universalCoveringProj_surjective hx x₀
  refine ⟨?_, structuralBraceMap_surjective hf⟩
  have hmul_inj : Function.Injective (structuralBraceMap hf :
      StructuralBrace (UniversalCoveringCycleSet X x₀) → StructuralBrace X) := by
    intro a b hab
    let eAdj := universalCoveringAdjointEquiv hx x₀
    have hcomm_gen : ∀ g : UniversalCoveringCycleSet X x₀,
        eAdj (MulOpposite.op (retractionMap g)) =
          MulOpposite.op (structuralBraceMap hf (retractionMap g)) := by
      intro g
      apply (structuralAdjointEquivPermGroup X).injective
      dsimp only [eAdj, universalCoveringAdjointEquiv]
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
      have hleft : ((permGroupEquivUniversalCoveringPermGroup hx x₀).symm
          (structuralAdjointEquivPermGroup (UniversalCoveringCycleSet X x₀)
            (MulOpposite.op (retractionMap g)))) =
          ⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
            YangBaxter.CycleSet.sigma_mem_permGroup (g.perm • x₀)⟩ := by
        apply (permGroupEquivUniversalCoveringPermGroup hx x₀).injective
        rw [MulEquiv.apply_symm_apply]
        refine Subtype.ext (Equiv.ext fun h ↦ ?_)
        have hstep1 := Equiv.congr_fun
          (congrArg Subtype.val
            (structuralAdjointEquivPermGroup_op_mk (X := UniversalCoveringCycleSet X x₀)
              (EnvelopingBrace.ofX g))) h
        exact hstep1.trans (Equiv.congr_fun (envelopingSigma_ofX g) h)
      have hright : structuralAdjointEquivPermGroup X
          (MulOpposite.op (structuralBraceMap hf (retractionMap g))) =
          ⟨YangBaxter.CycleSet.sigma (g.perm • x₀),
            YangBaxter.CycleSet.sigma_mem_permGroup (g.perm • x₀)⟩ := by
        rw [structuralBraceMap_retractionMap]
        refine Subtype.ext (Equiv.ext fun y ↦ ?_)
        have hstep2 := Equiv.congr_fun
          (congrArg Subtype.val
            (structuralAdjointEquivPermGroup_op_mk (X := X)
              (EnvelopingBrace.ofX (g.perm • x₀)))) y
        exact hstep2.trans (Equiv.congr_fun (envelopingSigma_ofX (g.perm • x₀)) y)
      exact hleft.trans hright.symm
    let fOp : MulOpposite (StructuralBrace (UniversalCoveringCycleSet X x₀)) →*
        MulOpposite (StructuralBrace X) :=
      { toFun := fun q ↦ MulOpposite.op (structuralBraceMap hf q.unop)
        map_one' := by
          apply MulOpposite.unop_injective
          change structuralBraceMap hf 1 = 1
          exact map_one (structuralBraceMap hf)
        map_mul' := fun q₁ q₂ ↦ by
          apply MulOpposite.unop_injective
          change structuralBraceMap hf (q₂.unop * q₁.unop) =
            structuralBraceMap hf q₂.unop * structuralBraceMap hf q₁.unop
          exact map_mul (structuralBraceMap hf) q₂.unop q₁.unop }
    have hcomm_all : ∀ q : MulOpposite (StructuralBrace (UniversalCoveringCycleSet X x₀)),
        eAdj q = fOp q := by
      intro q
      let eDom := structuralAdjointEquivPermGroup (UniversalCoveringCycleSet X x₀)
      have hcomm_perm : ∀ (k : Equiv.Perm (UniversalCoveringCycleSet X x₀))
          (hk : k ∈ YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀)),
          eAdj (eDom.symm ⟨k, hk⟩) = fOp (eDom.symm ⟨k, hk⟩) := by
        intro k hk
        refine Subgroup.closure_induction
          (p := fun k hk ↦ eAdj (eDom.symm ⟨k, hk⟩) = fOp (eDom.symm ⟨k, hk⟩))
          ?_ ?_ ?_ ?_ hk
        · rintro _ ⟨g, rfl⟩
          have hg_eq : eDom.symm ⟨YangBaxter.CycleSet.sigma g,
              YangBaxter.CycleSet.sigma_mem_permGroup g⟩ =
              MulOpposite.op (retractionMap g) := by
            apply eDom.injective
            rw [MulEquiv.apply_symm_apply, retractionMap_apply,
              structuralAdjointEquivPermGroup_op_mk]
            exact Subtype.ext (envelopingSigma_ofX g).symm
          rw [hg_eq]
          exact hcomm_gen g
        · rw [show (⟨1, one_mem _⟩ :
              YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀)) = 1 from
              Subtype.ext rfl, map_one, map_one, map_one]
        · intro k₁ k₂ hk₁ hk₂ ih₁ ih₂
          rw [show (⟨k₁ * k₂, mul_mem hk₁ hk₂⟩ :
              YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀)) =
              ⟨k₁, hk₁⟩ * ⟨k₂, hk₂⟩ from Subtype.ext rfl,
            map_mul, map_mul, map_mul, ih₁, ih₂]
        · intro k₁ hk₁ ih₁
          rw [show (⟨k₁⁻¹, inv_mem hk₁⟩ :
              YangBaxter.CycleSet.permGroup (UniversalCoveringCycleSet X x₀)) =
              (⟨k₁, hk₁⟩)⁻¹ from Subtype.ext rfl,
            map_inv, map_inv, map_inv, ih₁]
      have h := hcomm_perm (eDom q).1 (eDom q).2
      rwa [Subtype.coe_eta, eDom.symm_apply_apply] at h
    have hop_eq : eAdj (MulOpposite.op a) = eAdj (MulOpposite.op b) := by
      rw [hcomm_all, hcomm_all]
      exact congrArg MulOpposite.op hab
    exact MulOpposite.op_injective (eAdj.injective hop_eq)
  exact hmul_inj

end UniversalCovering

/-! ### 3. Proposition 4, Theorem 2 (Odd Ramírez Conjecture), and Conditional Remark -/

section DihedralAndRamirez

/-- Proposition 4 (`\label{p4}`, `main.tex` lines 542–554): for odd $n \ge 3$, the dihedral group
$D_{2n}$ (`DihedralGroup n`) is a Frobenius group. -/
theorem isFrobeniusGroup_dihedralGroup_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    IsFrobeniusGroup (DihedralGroup n) :=
  isFrobeniusGroup_dihedralGroup hn hn3

/-- Theorem 2 (`\label{t2}`, `main.tex` lines 557–571): for odd $n \ge 3$, every indecomposable
cycle set $X$ whose permutation group $G(X)$ (`YangBaxter.CycleSet.permGroup X`) is isomorphic to
$D_{2n}$ (`DihedralGroup n`) has cardinality $2n$ (and hence has trivial fundamental group). -/
theorem natCard_eq_two_mul_of_dihedral_indecomposable {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (X : Type*) [YangBaxter.CycleSet X] (hx : YangBaxter.CycleSet.IsIndecomposable X)
    (e : YangBaxter.CycleSet.permGroup X ≃* DihedralGroup n) :
    Nat.card X = 2 * n := by
  have := hx.1
  have := hx.2
  obtain ⟨hfin, hcases⟩ :=
    natCard_eq_two_mul_or_isFrobeniusAction_of_mulEquiv_dihedralGroup (X := X) hn hn3 e
  rcases hcases with h2n | ⟨_, hF⟩
  · exact h2n
  · exact absurd hF (not_isFrobeniusAction_permGroup X)

/-- Open question of Ramírez and Vendramin (`[RaV]` Question 3.16, `main.tex` lines 573–576):
every finite cycle set $X$ having an element $x \in X$ whose left multiplication permutation
$\sigma(x)$ contains a cycle of length coprime to $|X|$ is decomposable (`¬ IsIndecomposable X`).
-/
def RamirezVendraminQuestion316 : Prop :=
  ∀ (X : Type) [YangBaxter.CycleSet X] [Fintype X] [DecidableEq X] (x : X) (c : Equiv.Perm X),
    c ∈ (YangBaxter.CycleSet.sigma x).cycleFactorsFinset →
    Nat.Coprime c.support.card (Nat.card X) →
    ¬ YangBaxter.CycleSet.IsIndecomposable X

/-- Definitional equality for `RamirezVendraminQuestion316`. -/
lemma ramirezVendraminQuestion316_def :
    RamirezVendraminQuestion316 =
      (∀ (X : Type) [YangBaxter.CycleSet X] [Fintype X] [DecidableEq X] (x : X)
        (c : Equiv.Perm X),
        c ∈ (YangBaxter.CycleSet.sigma x).cycleFactorsFinset →
        Nat.Coprime c.support.card (Nat.card X) →
        ¬ YangBaxter.CycleSet.IsIndecomposable X) := rfl

/-- Remark (`main.tex` lines 573–580): under an affirmative answer to Ramírez–Vendramin
Question 3.16 (`RamirezVendraminQuestion316`), for every finite cycle set $X$, the permutation
group $G(X)$ (`YangBaxter.CycleSet.permGroup X`) cannot act as a Frobenius group on $X$. -/
theorem not_isFrobeniusAction_permGroup_of_ramirezVendraminQuestion316
    (hRV : RamirezVendraminQuestion316) (X : Type*) [YangBaxter.CycleSet X] [Finite X] :
    ¬ IsFrobeniusAction (YangBaxter.CycleSet.permGroup X) X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : YangBaxter.CycleSet.IsNondegenerate X := isNondegenerate_of_finite X
  intro hF
  let e : MulOpposite (StructuralBrace X) ≃* YangBaxter.CycleSet.permGroup X :=
    structuralAdjointEquivPermGroup X
  let actOp : MulAction (MulOpposite (StructuralBrace X)) X :=
    MulAction.compHom X e.toMonoidHom
  have hfaithOp : @FaithfulSMul (MulOpposite (StructuralBrace X)) X actOp.toSMul :=
    { eq_of_smul_eq_smul := fun h ↦ e.injective (eq_of_smul_eq_smul fun x ↦ h x) }
  have hFOp : @IsFrobeniusAction (MulOpposite (StructuralBrace X)) X _ actOp :=
    hF.map e.symm (Equiv.refl X) fun g x ↦ by
      change g • x = e (e.symm g) • x
      rw [e.apply_symm_apply]
  let opEquiv : StructuralBrace X ≃ MulOpposite (StructuralBrace X) :=
    { toFun := MulOpposite.op
      invFun := MulOpposite.unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Finite (MulOpposite (StructuralBrace X)) :=
    @IsFrobeniusAction.finite_group _ _ _ actOp hfaithOp inferInstance hFOp
  let _ : Finite (StructuralBrace X) :=
    Finite.of_equiv (MulOpposite (StructuralBrace X)) opEquiv.symm
  let x₀ : X := hFOp.nonempty.some
  let K_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    @IsFrobeniusAction.kernel (MulOpposite (StructuralBrace X)) X _
      actOp hfaithOp inferInstance hFOp
  let H_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    @MulAction.stabilizer (MulOpposite (StructuralBrace X)) X _ actOp x₀
  have hK_norm : K_op.Normal :=
    @IsFrobeniusAction.kernel_normal _ _ _ actOp hfaithOp inferInstance hFOp
  have hKH : K_op.IsComplement' H_op :=
    @IsFrobeniusAction.kernel_isComplement'_stabilizer _ _ _ actOp hfaithOp inferInstance hFOp x₀
  let m : ℕ := Nat.card K_op
  let n : ℕ := Nat.card H_op
  have hcop_nm : Nat.Coprime n m :=
    @IsFrobeniusAction.coprime_natCard_stabilizer_kernel _ _ _ actOp hfaithOp inferInstance hFOp x₀
  have hcop : Nat.Coprime m n := hcop_nm.symm
  have hcard_op : Nat.card (MulOpposite (StructuralBrace X)) = m * n := hKH.card_mul_card.symm
  have hcard : Nat.card (StructuralBrace X) = m * n :=
    (Nat.card_congr opEquiv).trans hcard_op
  let I : AddSubgroup (StructuralBrace X) := AddSubgroup.torsionBy (StructuralBrace X) (m : ℤ)
  have hIR : IsRightIdealAddSubgroup I :=
    isRightIdealAddSubgroup_torsionBy (StructuralBrace X) (m : ℤ)
  obtain ⟨hcardI, _⟩ := natCard_torsionBy_of_coprime (StructuralBrace X) hcard hcop
  let I_op : Subgroup (MulOpposite (StructuralBrace X)) :=
    { carrier := {q | q.unop ∈ I}
      mul_mem' := fun {a b} ha hb ↦ (hIR.toLeftIdealSubgroup I).mul_mem hb ha
      one_mem' := (hIR.toLeftIdealSubgroup I).one_mem
      inv_mem' := fun {a} ha ↦ (hIR.toLeftIdealSubgroup I).inv_mem ha }
  have hcardI_op : Nat.card I_op = m := by
    let eI : I_op ≃ I :=
      { toFun := fun q ↦ ⟨q.1.unop, q.2⟩
        invFun := fun a ↦ ⟨MulOpposite.op a.1, a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr eI).trans hcardI
  have hK_index : K_op.index = n := by
    have hmul : m * K_op.index = m * n := by
      rw [mul_comm, Subgroup.index_mul_card, hcard_op]
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K_op)) hmul
  have hI_eq_K : I_op = K_op :=
    subgroup_eq_of_normal_coprime_card hK_norm hcardI_op.symm
      (hcardI_op.symm ▸ hK_index.symm ▸ hcop)
  have hex_x : ∃ x : X, retractionMap x ∉ I := by
    by_contra hall
    push Not at hall
    have hrange_le : AddSubgroup.closure (Set.range (retractionMap (X := X))) ≤ I := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact hall x
    rw [addSubgroup_closure_range_retractionMap] at hrange_le
    have hI_top : I = ⊤ := top_le_iff.mp hrange_le
    have hI_op_top : I_op = ⊤ := by
      rw [eq_top_iff]
      intro q _
      change q.unop ∈ I
      rw [hI_top]
      trivial
    exact (@IsFrobeniusAction.kernel_ne_top _ _ _ actOp hfaithOp inferInstance hFOp)
      (hI_eq_K.symm.trans hI_op_top)
  obtain ⟨x, hx_not_I⟩ := hex_x
  have hop_not_K : MulOpposite.op (retractionMap x) ∉ K_op := by
    rw [← hI_eq_K]
    exact hx_not_I
  have hsig_x_eq : e (MulOpposite.op (retractionMap x)) =
      ⟨YangBaxter.CycleSet.sigma x, YangBaxter.CycleSet.sigma_mem_permGroup x⟩ := by
    rw [retractionMap_apply, structuralAdjointEquivPermGroup_op_mk]
    exact Subtype.ext (envelopingSigma_ofX x)
  have hgx_not_K : (⟨YangBaxter.CycleSet.sigma x, YangBaxter.CycleSet.sigma_mem_permGroup x⟩ :
      YangBaxter.CycleSet.permGroup X) ∉ hF.kernel := by
    intro hmem
    apply hop_not_K
    rw [hFOp.mem_kernel_iff]
    rcases hF.mem_kernel_iff.mp hmem with h1 | hfree
    · exact Or.inl (e.injective (hsig_x_eq.trans (h1.trans (map_one e).symm)))
    · exact Or.inr fun y ↦ by
        change (e (MulOpposite.op (retractionMap x))) • y ≠ y
        rw [hsig_x_eq]
        exact hfree y
  have hnot_or : ¬ ((⟨YangBaxter.CycleSet.sigma x, YangBaxter.CycleSet.sigma_mem_permGroup x⟩ :
      YangBaxter.CycleSet.permGroup X) = 1 ∨ ∀ y : X, YangBaxter.CycleSet.sigma x y ≠ y) :=
    fun h ↦ hgx_not_K (hF.mem_kernel_iff.mpr h)
  rw [not_or] at hnot_or
  obtain ⟨hg_ne1, hnot_free⟩ := hnot_or
  have hsig_ne1 : YangBaxter.CycleSet.sigma x ≠ 1 := fun h1 ↦ hg_ne1 (Subtype.ext h1)
  push Not at hnot_free
  obtain ⟨y, hfix⟩ := hnot_free
  let g : YangBaxter.CycleSet.permGroup X :=
    ⟨YangBaxter.CycleSet.sigma x, YangBaxter.CycleSet.sigma_mem_permGroup x⟩
  have hg_stab : g ∈ MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) y := hfix
  have hcop_stab : Nat.Coprime (Nat.card (MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) y))
      (Nat.card X) := by
    rw [← hF.natCard_kernel]
    exact hF.coprime_natCard_stabilizer_kernel y
  have hord_dvd_stab : orderOf g ∣
      Nat.card (MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) y) := by
    have h1 : orderOf (⟨g, hg_stab⟩ : MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) y) ∣
        Nat.card (MulAction.stabilizer (YangBaxter.CycleSet.permGroup X) y) :=
      orderOf_dvd_natCard _
    rwa [Subgroup.orderOf_mk] at h1
  have hord_eq : orderOf (YangBaxter.CycleSet.sigma x) = orderOf g :=
    (Subgroup.orderOf_mk _ _).symm
  have hord_cop : Nat.Coprime (orderOf (YangBaxter.CycleSet.sigma x)) (Nat.card X) :=
    hcop_stab.coprime_dvd_left (hord_eq ▸ hord_dvd_stab)
  obtain ⟨c, hc_mem⟩ := Finset.nonempty_iff_ne_empty.mpr
    (mt Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hsig_ne1)
  obtain ⟨hc_cyc, hc_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem
  have hpow_supp : ∀ (k : ℕ) (z : X), z ∈ c.support → (c ^ k) z ∈ c.support := by
    intro k
    induction k with
    | zero => intro _ hz; exact hz
    | succ k ih =>
      intro z hz
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Equiv.Perm.apply_mem_support.mpr (ih z hz)
  have hpow_eq : ∀ (k : ℕ) (z : X), z ∈ c.support →
      (YangBaxter.CycleSet.sigma x ^ k) z = (c ^ k) z := by
    intro k
    induction k with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih z hz,
        hc_eq ((c ^ k) z) (hpow_supp k z hz)]
  have hcpow : c ^ orderOf (YangBaxter.CycleSet.sigma x) = 1 := by
    ext z
    by_cases hz : z ∈ c.support
    · rw [← hpow_eq _ z hz, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    · have hfix_c : c z = z := Equiv.Perm.notMem_support.mp hz
      have hfix_pow : ∀ k : ℕ, (c ^ k) z = z := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_c]
      rw [hfix_pow, Equiv.Perm.one_apply]
  have hsupp_dvd : c.support.card ∣ orderOf (YangBaxter.CycleSet.sigma x) := by
    rw [← hc_cyc.orderOf]
    exact orderOf_dvd_of_pow_eq_one hcpow
  let eFin : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let permMul : Equiv.Perm X ≃* Equiv.Perm (Fin (Fintype.card X)) :=
    { toEquiv := Equiv.permCongr eFin
      map_mul' := fun p q ↦ Equiv.ext fun i ↦ by
        change eFin ((p * q) (eFin.symm i)) = eFin (p (eFin.symm (eFin (q (eFin.symm i)))))
        rw [Equiv.symm_apply_apply]
        rfl }
  have hpermMul_apply : ∀ (p : Equiv.Perm X) (i : Fin (Fintype.card X)),
      permMul p i = eFin (p (eFin.symm i)) := fun _ _ ↦ rfl
  let instCSFin : YangBaxter.CycleSet (Fin (Fintype.card X)) :=
    { sigma := fun i ↦ permMul (YangBaxter.CycleSet.sigma (eFin.symm i))
      cycle_eq := fun i j k ↦ by
        simp only [hpermMul_apply, Equiv.symm_apply_apply]
        exact congrArg eFin
          (YangBaxter.CycleSet.cycle_eq (eFin.symm i) (eFin.symm j) (eFin.symm k)) }
  let cFin : Equiv.Perm (Fin (Fintype.card X)) := permMul c
  have hcFin_cyc : cFin.IsCycle := by
    obtain ⟨x₀, hx₀, hcyc⟩ := hc_cyc
    refine ⟨eFin x₀, fun h ↦ hx₀ (eFin.injective ?_), fun j hj ↦ ?_⟩
    · change eFin (c (eFin.symm (eFin x₀))) = eFin x₀ at h
      rwa [Equiv.symm_apply_apply] at h
    · have hj' : c (eFin.symm j) ≠ eFin.symm j := by
        intro hfix_c
        apply hj
        simp only [cFin, hpermMul_apply, hfix_c, Equiv.apply_symm_apply]
      obtain ⟨k, hk⟩ := hcyc hj'
      refine ⟨k, ?_⟩
      have hpow_zpow : ∀ (m : ℤ) (z : X), (permMul c ^ m) (eFin z) = eFin ((c ^ m) z) := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hpermMul_apply, Equiv.symm_apply_apply]
          exact ih (c z)
        | pred m ih =>
          intro z
          rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            ← map_inv, hpermMul_apply, Equiv.symm_apply_apply]
          exact ih (c⁻¹ z)
      calc (cFin ^ k) (eFin x₀) = eFin ((c ^ k) x₀) := hpow_zpow k x₀
        _ = eFin (eFin.symm j) := congrArg eFin hk
        _ = j := eFin.apply_symm_apply j
  have hcFin_mem :
      cFin ∈ (@YangBaxter.CycleSet.sigma (Fin (Fintype.card X)) instCSFin
        (eFin x)).cycleFactorsFinset := by
    rw [Equiv.Perm.mem_cycleFactorsFinset_iff]
    refine ⟨hcFin_cyc, fun j hj ↦ ?_⟩
    have hsupp : eFin.symm j ∈ c.support := by
      rw [Equiv.Perm.mem_support] at hj ⊢
      intro hfix_c
      apply hj
      simp only [cFin, hpermMul_apply, hfix_c, Equiv.apply_symm_apply]
    change eFin (c (eFin.symm j)) =
      eFin (YangBaxter.CycleSet.sigma (eFin.symm (eFin x)) (eFin.symm j))
    rw [Equiv.symm_apply_apply]
    exact congrArg eFin (hc_eq (eFin.symm j) hsupp)
  have hsuppFin : cFin.support.card = c.support.card := by
    have hmap : cFin.support = c.support.map eFin.toEmbedding := by
      ext j
      simp only [cFin, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mem_support,
        hpermMul_apply]
      constructor
      · intro hj
        refine ⟨eFin.symm j, fun hfix_c ↦ hj ?_, eFin.apply_symm_apply j⟩
        rw [hfix_c, Equiv.apply_symm_apply]
      · rintro ⟨z, hz, rfl⟩ hfix_c
        rw [Equiv.symm_apply_apply] at hfix_c
        exact hz (eFin.injective hfix_c)
    rw [hmap, Finset.card_map]
  have hcardFin : Nat.card (Fin (Fintype.card X)) = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hindFin : @YangBaxter.CycleSet.IsIndecomposable (Fin (Fintype.card X)) instCSFin := by
    have hne := hF.nonempty
    have := hF.isPretransitive
    refine ⟨⟨eFin hne.some⟩, ⟨fun i j ↦ ?_⟩⟩
    obtain ⟨g₀, hg₀⟩ :=
      MulAction.exists_smul_eq (YangBaxter.CycleSet.permGroup X) (eFin.symm i) (eFin.symm j)
    let phi : YangBaxter.CycleSet.permGroup X →*
        @YangBaxter.CycleSet.permGroup (Fin (Fintype.card X)) instCSFin :=
      { toFun := fun q ↦
          ⟨permMul q.1, by
            refine Subgroup.closure_induction
              (p := fun k _ ↦ permMul k ∈
                @YangBaxter.CycleSet.permGroup (Fin (Fintype.card X)) instCSFin)
              ?_ ?_ ?_ ?_ q.2
            · rintro _ ⟨z, rfl⟩
              have hgen : permMul (YangBaxter.CycleSet.sigma z) =
                  @YangBaxter.CycleSet.sigma (Fin (Fintype.card X)) instCSFin (eFin z) :=
                Equiv.ext fun w ↦ by
                  change eFin (YangBaxter.CycleSet.sigma z (eFin.symm w)) =
                    eFin (YangBaxter.CycleSet.sigma (eFin.symm (eFin z)) (eFin.symm w))
                  rw [Equiv.symm_apply_apply]
              rw [hgen]
              exact @YangBaxter.CycleSet.sigma_mem_permGroup (Fin (Fintype.card X)) instCSFin
                (eFin z)
            · rw [map_one]; exact one_mem _
            · intro k₁ k₂ _ _ ih₁ ih₂; rw [map_mul]; exact mul_mem ih₁ ih₂
            · intro k₁ _ ih₁; rw [map_inv]; exact inv_mem ih₁⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    refine ⟨phi g₀, ?_⟩
    change eFin (g₀ • eFin.symm i) = j
    rw [hg₀, Equiv.apply_symm_apply]
  exact @hRV (Fin (Fintype.card X)) instCSFin inferInstance inferInstance (eFin x) cFin hcFin_mem
    (by rw [hsuppFin, hcardFin]; exact hord_cop.coprime_dvd_left hsupp_dvd) hindFin

end DihedralAndRamirez

end Papers.arxiv_2312_06691
