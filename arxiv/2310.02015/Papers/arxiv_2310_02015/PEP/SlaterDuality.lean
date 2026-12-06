module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2310_02015.PEP.Lifting

import PaperLib.Optimization.Conic.PartialSlater

/-!
# Performance Estimation Problems: Slater's Condition and Strong Duality

Formalization of Remark "No duality gap" (Section 4.1, lines 356–362) of Baptiste Goujaud,
Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order
Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

We define the refined SDP primal Slater condition `PepHasPrimalSlater` (existence of a primal
feasible `(F, G)` with `G.toMatrix.PosDef` and non-strict affine inequality constraints), prove
dual attainment and zero duality gap via mixed polyhedral–semidefinite strong duality
(`ProperCone.HasPartialDualSlater`), and extend the equality `pepPrimalOptVal = pepDualOptVal`
unconditionally in `EReal`.

## Main declarations

- `Papers.arxiv_2310_02015.PepHasPrimalSlater`,
  `Papers.arxiv_2310_02015.pepHasPrimalSlater_def`,
  `Papers.arxiv_2310_02015.pepHasPrimalSlater_iff`,
  `Papers.arxiv_2310_02015.pepHasPrimalSlater_iff_posDef_and_primalFeasible`,
  `Papers.arxiv_2310_02015.PepHasPrimalSlater.exists_primalFeasible`:
  refined primal Slater feasibility predicate and API.
- `Papers.arxiv_2310_02015.pep_strong_duality_of_slater`:
  dual attainment and zero duality gap under `PepHasPrimalSlater` and `pepPrimalOptVal < ⊤`.
- `Papers.arxiv_2310_02015.pepPrimalOptVal_eq_pepDualOptVal_of_slater`:
  unconditional zero duality gap in `EReal` under `PepHasPrimalSlater`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`, Section 4.1):

- Remark (No duality gap, lines 356–362): `PepHasPrimalSlater`,
  `pep_strong_duality_of_slater`, `pepPrimalOptVal_eq_pepDualOptVal_of_slater`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Strong duality under Slater's condition -/

section StrongDuality

variable {p n κ ι : Type*} [Fintype p] [Fintype n]

/-- Refined primal Slater condition for a PEP (Section 4.1, Remark "No duality gap",
lines 356–362): existence of a primal feasible `(F, G)` with positive definite `G.toMatrix`
(`G ≻ 0`) satisfying the affine initialization, class, and algorithm inequalities. -/
@[nolint defsWithUnderscore]
def PepHasPrimalSlater
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) : Prop :=
  ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
    G.toMatrix.PosDef ∧ pepEval vI MI F G ≤ Rsq ∧
      (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0)

/-- Definitional equality for `PepHasPrimalSlater`. -/
lemma pepHasPrimalSlater_def
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) :
    PepHasPrimalSlater vI MI vF MF vA MA Rsq =
      (∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
        G.toMatrix.PosDef ∧ pepEval vI MI F G ≤ Rsq ∧
          (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0)) := by
  unfold PepHasPrimalSlater
  rfl

/-- Characterization of `PepHasPrimalSlater`. -/
@[grind =] lemma pepHasPrimalSlater_iff
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} :
    PepHasPrimalSlater vI MI vF MF vA MA Rsq ↔
      ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
        G.toMatrix.PosDef ∧ pepEval vI MI F G ≤ Rsq ∧
          (∀ k, pepEval (vF k) (MF k) F G ≤ 0) ∧ (∀ l, pepEval (vA l) (MA l) F G ≤ 0) := by
  unfold PepHasPrimalSlater
  rfl

/-- Characterization of `PepHasPrimalSlater` as `G.toMatrix.PosDef` together with
`pepPrimalFeasible`. -/
lemma pepHasPrimalSlater_iff_posDef_and_primalFeasible
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} :
    PepHasPrimalSlater vI MI vF MF vA MA Rsq ↔
      ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
        G.toMatrix.PosDef ∧ pepPrimalFeasible vI MI vF MF vA MA Rsq F G := by
  simp only [pepHasPrimalSlater_iff, pepPrimalFeasible_iff, ProperCone.mem_psdCone_iff]
  exact ⟨fun ⟨F, G, hG, hI, hF, hA⟩ ↦ ⟨F, G, hG, hG.posSemidef, hI, hF, hA⟩,
    fun ⟨F, G, hG, _, hI, hF, hA⟩ ↦ ⟨F, G, hG, hI, hF, hA⟩⟩

/-- Primal Slater feasibility implies existence of a primal feasible point. -/
theorem PepHasPrimalSlater.exists_primalFeasible
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} (h : PepHasPrimalSlater vI MI vF MF vA MA Rsq) :
    ∃ F G, pepPrimalFeasible vI MI vF MF vA MA Rsq F G := by
  obtain ⟨F, G, hG, hI, hF, hA⟩ := h
  exact ⟨F, G, pepPrimalFeasible_iff.mpr ⟨ProperCone.mem_psdCone_iff.mpr hG.posSemidef, hI, hF, hA⟩⟩

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma toLp_fst {α β : Type*} (a : α) (b : β) :
    (WithLp.toLp 2 (a, b)).fst = a := rfl

private lemma toLp_snd {α β : Type*} (a : α) (b : β) :
    (WithLp.toLp 2 (a, b)).snd = b := rfl

private noncomputable def pepDualOp [Fintype κ] [Fintype ι]
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n) :
    WithLp 2 (EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ ι) × Matrix.SymmFrobenius n) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ p × Matrix.SymmFrobenius n) :=
  let L : WithLp 2 (EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ ι) × Matrix.SymmFrobenius n) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ p × Matrix.SymmFrobenius n) :=
    { toFun z :=
        let τ := z.fst.ofLp (.inl (.inl ()))
        let lamF k := z.fst.ofLp (.inl (.inr k))
        let lamA l := z.fst.ofLp (.inr l)
        WithLp.toLp 2
          (τ • vI + (∑ k, lamF k • vF k) + (∑ l, lamA l • vA l),
           τ • MI + (∑ k, lamF k • MF k) + (∑ l, lamA l • MA l) - z.snd)
      map_add' x y := by
        refine prodLp_ext ?_ ?_
        · simp only [toLp_fst, WithLp.add_fst, WithLp.ofLp_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib]
          abel
        · simp only [toLp_snd, WithLp.add_snd, WithLp.add_fst, WithLp.ofLp_add, Pi.add_apply,
            add_smul, Finset.sum_add_distrib]
          abel
      map_smul' r x := by
        refine prodLp_ext ?_ ?_
        · simp only [RingHom.id_apply, toLp_fst, WithLp.smul_fst, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]
        · simp only [RingHom.id_apply, toLp_snd, WithLp.smul_snd, WithLp.smul_fst,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, smul_sub,
            Finset.smul_sum] }
  { toLinearMap := L, cont := LinearMap.continuous_of_finiteDimensional L }

private lemma pepDualOp_apply [Fintype κ] [Fintype ι]
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (z : WithLp 2 (EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ ι) × Matrix.SymmFrobenius n)) :
    pepDualOp vI MI vF MF vA MA z =
      WithLp.toLp 2
        (z.fst.ofLp (.inl (.inl ())) • vI + (∑ k, z.fst.ofLp (.inl (.inr k)) • vF k) +
          (∑ l, z.fst.ofLp (.inr l) • vA l),
         z.fst.ofLp (.inl (.inl ())) • MI + (∑ k, z.fst.ofLp (.inl (.inr k)) • MF k) +
          (∑ l, z.fst.ofLp (.inr l) • MA l) - z.snd) := rfl

private lemma pepDualOp_adjoint [Fintype κ] [Fintype ι]
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (y : WithLp 2 (EuclideanSpace ℝ p × Matrix.SymmFrobenius n)) :
    (pepDualOp vI MI vF MF vA MA).adjoint y =
      WithLp.toLp 2
        (WithLp.toLp 2 (Sum.elim
          (Sum.elim (fun _ ↦ pepEval vI MI y.fst y.snd)
            (fun k ↦ pepEval (vF k) (MF k) y.fst y.snd))
          (fun l ↦ pepEval (vA l) (MA l) y.fst y.snd)),
         -y.snd) := by
  refine ext_inner_left ℝ fun z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, pepDualOp_apply, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
  conv_rhs => rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial, pepEval_def, inner_neg_right]
  have hF : ∑ a₂, (inner ℝ y.fst (vF a₂) + inner ℝ y.snd (MF a₂)) * z.fst.ofLp (.inl (.inr a₂)) =
      (∑ k, z.fst.ofLp (.inl (.inr k)) * inner ℝ (vF k) y.fst) +
        (∑ k, z.fst.ofLp (.inl (.inr k)) * inner ℝ (MF k) y.snd) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm y.fst (vF k), real_inner_comm y.snd (MF k)]
    ring
  have hA : ∑ a₂, (inner ℝ y.fst (vA a₂) + inner ℝ y.snd (MA a₂)) * z.fst.ofLp (.inr a₂) =
      (∑ l, z.fst.ofLp (.inr l) * inner ℝ (vA l) y.fst) +
        (∑ l, z.fst.ofLp (.inr l) * inner ℝ (MA l) y.snd) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm y.fst (vA l), real_inner_comm y.snd (MA l)]
    ring
  change z.fst.ofLp (.inl (.inl ())) * inner ℝ vI y.fst +
      (∑ k, z.fst.ofLp (.inl (.inr k)) * inner ℝ (vF k) y.fst) +
      (∑ l, z.fst.ofLp (.inr l) * inner ℝ (vA l) y.fst) +
    (z.fst.ofLp (.inl (.inl ())) * inner ℝ MI y.snd +
      (∑ k, z.fst.ofLp (.inl (.inr k)) * inner ℝ (MF k) y.snd) +
      (∑ l, z.fst.ofLp (.inr l) * inner ℝ (MA l) y.snd) - inner ℝ z.snd y.snd) =
    (inner ℝ y.fst vI + inner ℝ y.snd MI) * z.fst.ofLp (.inl (.inl ())) +
      (∑ a₂, (inner ℝ y.fst (vF a₂) + inner ℝ y.snd (MF a₂)) * z.fst.ofLp (.inl (.inr a₂))) +
      (∑ a₂, (inner ℝ y.fst (vA a₂) + inner ℝ y.snd (MA a₂)) * z.fst.ofLp (.inr a₂)) +
      -inner ℝ z.snd y.snd
  rw [hF, hA, real_inner_comm y.fst vI, real_inner_comm y.snd MI]
  ring

/-- **PEP strong duality and dual attainment under Slater's condition**: when `PepHasPrimalSlater`
holds (`G.toMatrix.PosDef` with non-strict affine feasibility) and `pepPrimalOptVal < ⊤`, there
exist dual feasible multipliers `(τ, lamF, lamA)` whose dual objective `(τ * Rsq : EReal)` attains
`pepPrimalOptVal`, implying zero duality gap `pepPrimalOptVal = pepDualOptVal`. -/
theorem pep_strong_duality_of_slater [Fintype κ] [Fintype ι]
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ}
    (hSlater : PepHasPrimalSlater vI MI vF MF vA MA Rsq)
    (hfin : pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq < ⊤) :
    ∃ (τ : ℝ) (lamF : κ → ℝ) (lamA : ι → ℝ),
      pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA ∧
        (τ * Rsq : EReal) = pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq ∧
        pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq =
          pepDualOptVal vP MP vI MI vF MF vA MA Rsq := by
  let m := (Unit ⊕ κ) ⊕ ι
  let A := pepDualOp vI MI vF MF vA MA
  let cVec : EuclideanSpace ℝ m :=
    WithLp.toLp 2 (Sum.elim (Sum.elim (fun _ ↦ Rsq) (fun _ ↦ 0)) (fun _ ↦ 0))
  let c : WithLp 2 (EuclideanSpace ℝ m × Matrix.SymmFrobenius n) := WithLp.toLp 2 (cVec, 0)
  let b : WithLp 2 (EuclideanSpace ℝ p × Matrix.SymmFrobenius n) := WithLp.toLp 2 (vP, MP)
  let K : ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ m × Matrix.SymmFrobenius n)) :=
    (ProperCone.nonnegOrthant m).prodLp (ProperCone.psdCone n)
  have hAdj : ∀ y, A.adjoint y =
      WithLp.toLp 2
        (WithLp.toLp 2 (Sum.elim
          (Sum.elim (fun _ ↦ pepEval vI MI y.fst y.snd)
            (fun k ↦ pepEval (vF k) (MF k) y.fst y.snd))
          (fun l ↦ pepEval (vA l) (MA l) y.fst y.snd)),
         -y.snd) := fun y ↦ pepDualOp_adjoint vI MI vF MF vA MA y
  have hPD : ProperCone.HasPartialDualSlater m n A c := by
    rw [ProperCone.hasPartialDualSlater_iff]
    obtain ⟨F₀, G₀, hG₀, hI₀, hF₀, hA₀⟩ := hSlater
    refine ⟨WithLp.toLp 2 (F₀, G₀), ?_, ?_⟩
    · intro idx
      rcases idx with (⟨⟨⟩⟩ | k) | l
      · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inl, sub_nonneg]
        exact hI₀
      · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inl, Sum.elim_inr, zero_sub, Left.nonneg_neg_iff]
        exact hF₀ k
      · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inr, zero_sub, Left.nonneg_neg_iff]
        exact hA₀ l
    · simpa [c, hAdj, toLp_snd] using hG₀
  have hdual_le_pep : K.dualOptVal A b c ≤ pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq := by
    rw [ProperCone.dualOptVal_le_iff]
    intro y hy
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp,
      (ProperCone.isSelfDual_nonnegOrthant m).innerDual_eq, ProperCone.innerDual_psdCone,
      ProperCone.mem_prodLp_iff] at hy
    have hfeas : pepPrimalFeasible vI MI vF MF vA MA Rsq y.fst y.snd := by
      rw [pepPrimalFeasible_iff]
      refine ⟨?_, ?_, fun k ↦ ?_, fun l ↦ ?_⟩
      · simpa [c, hAdj, toLp_snd] using hy.2
      · have h := hy.1 (.inl (.inl ()))
        simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inl, sub_nonneg] at h
        exact h
      · have h := hy.1 (.inl (.inr k))
        simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inl, Sum.elim_inr, zero_sub, Left.nonneg_neg_iff] at h
        exact h
      · have h := hy.1 (.inr l)
        simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
          Sum.elim_inr, zero_sub, Left.nonneg_neg_iff] at h
        exact h
    have hinner : inner ℝ b y = pepEval vP MP y.fst y.snd := by
      rw [WithLp.prod_inner_apply]
      simp [b, pepEval_def, real_inner_comm]
    rw [hinner]
    exact le_pepPrimalOptVal_of_feasible hfeas
  have hpep_le_dual : pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq ≤ K.dualOptVal A b c := by
    rw [pepPrimalOptVal_le_iff]
    intro F G hfeas
    rw [pepPrimalFeasible_iff] at hfeas
    let y : WithLp 2 (EuclideanSpace ℝ p × Matrix.SymmFrobenius n) := WithLp.toLp 2 (F, G)
    have hy : y ∈ K.dualFeasible A c := by
      rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp,
        (ProperCone.isSelfDual_nonnegOrthant m).innerDual_eq, ProperCone.innerDual_psdCone,
        ProperCone.mem_prodLp_iff]
      refine ⟨fun idx ↦ ?_, ?_⟩
      · rcases idx with (⟨⟨⟩⟩ | k) | l
        · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
            Sum.elim_inl, sub_nonneg]
          exact hfeas.2.1
        · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
            Sum.elim_inl, Sum.elim_inr, zero_sub, Left.nonneg_neg_iff]
          exact hfeas.2.2.1 k
        · simp only [c, cVec, hAdj, WithLp.ofLp_sub, WithLp.sub_fst, toLp_fst, Pi.sub_apply,
            Sum.elim_inr, zero_sub, Left.nonneg_neg_iff]
          exact hfeas.2.2.2 l
      · simpa [c, hAdj, y, toLp_snd] using hfeas.1
    have hinner : inner ℝ b y = pepEval vP MP F G := by
      rw [WithLp.prod_inner_apply]
      simp [b, y, pepEval_def, real_inner_comm]
    rw [← hinner]
    exact ProperCone.le_dualOptVal_of_mem hy
  have hopt_eq : K.dualOptVal A b c = pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq :=
    le_antisymm hdual_le_pep hpep_le_dual
  obtain ⟨x, hx_opt, hx_val⟩ := hPD.exists_isPrimalOptimal_of_dualOptVal_lt_top (hopt_eq ▸ hfin)
  have hx_feas := hx_opt.1
  let τ : ℝ := x.fst.ofLp (.inl (.inl ()))
  let lamF : κ → ℝ := fun k ↦ x.fst.ofLp (.inl (.inr k))
  let lamA : ι → ℝ := fun l ↦ x.fst.ofLp (.inr l)
  have hAx : A x = b := hx_feas.2
  have hvec : vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l = 0 := by
    have h1 : τ • vI + (∑ k, lamF k • vF k) + (∑ l, lamA l • vA l) = vP :=
      congrArg WithLp.fst hAx
    rw [← h1]
    abel
  have hmat : -(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) ∈ ProperCone.psdCone n := by
    have h2 : τ • MI + (∑ k, lamF k • MF k) + (∑ l, lamA l • MA l) - x.snd = MP :=
      congrArg WithLp.snd hAx
    have hS : -(MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l) = x.snd := by
      rw [← h2]
      abel
    rw [hS]
    exact hx_feas.1.2
  have hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA :=
    pepDualFeasible_iff.mpr
      ⟨hx_feas.1.1 (.inl (.inl ())), fun k ↦ hx_feas.1.1 (.inl (.inr k)),
        fun l ↦ hx_feas.1.1 (.inr l), hvec, hmat⟩
  have hcx : inner ℝ c x = τ * Rsq := by
    rw [WithLp.prod_inner_apply]
    simp only [c, inner_zero_left, add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp [m, cVec]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [mul_comm]
  have hval_eq : (τ * Rsq : EReal) = pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq := by
    rw [← EReal.coe_mul, ← hcx, hx_val, hopt_eq]
  have hweak := pepPrimalOptVal_le_pepDualOptVal vP MP vI MI vF MF vA MA Rsq
  have hdual_le := pepDualOptVal_le_of_feasible (Rsq := Rsq) hdual
  exact ⟨τ, lamF, lamA, hdual, hval_eq,
    le_antisymm hweak (hdual_le.trans_eq hval_eq)⟩

/-- Unconditional zero duality gap under `PepHasPrimalSlater` in `EReal` (including the
unbounded case `pepPrimalOptVal = ⊤`). -/
theorem pepPrimalOptVal_eq_pepDualOptVal_of_slater [Fintype κ] [Fintype ι]
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ}
    (hSlater : PepHasPrimalSlater vI MI vF MF vA MA Rsq) :
    pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq =
      pepDualOptVal vP MP vI MI vF MF vA MA Rsq := by
  rcases eq_top_or_lt_top (pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq) with htop | hfin
  · exact le_antisymm (pepPrimalOptVal_le_pepDualOptVal vP MP vI MI vF MF vA MA Rsq)
      (htop ▸ le_top)
  · obtain ⟨_, _, _, _, _, heq⟩ := pep_strong_duality_of_slater hSlater hfin
    exact heq

end StrongDuality

end Papers.arxiv_2310_02015
