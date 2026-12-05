module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_02015/README.md.
-/

public import Papers.arxiv_2310_02015.PEP.Lifting

import PaperLib.Optimization.Conic.Duality

/-!
# Performance Estimation Problems: Slater's Condition and Strong Duality

Formalization of Remark "No duality gap" (Section 4.1, lines 356–362) of Baptiste Goujaud,
Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in First-Order
Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

We define the strict primal Slater condition `PepHasPrimalSlater` (existence of a feasible `(F, G)`
with `G.toMatrix.PosDef` and strict inequality constraints), prove dual attainment and zero duality
gap via finite-dimensional conic separation and self-duality of `ProperCone.psdCone n`, and extend
the equality `pepPrimalOptVal = pepDualOptVal` unconditionally in `EReal`.

## Main declarations

- `Papers.arxiv_2310_02015.PepHasPrimalSlater`,
  `Papers.arxiv_2310_02015.pepHasPrimalSlater_def`,
  `Papers.arxiv_2310_02015.pepHasPrimalSlater_iff`,
  `Papers.arxiv_2310_02015.PepHasPrimalSlater.exists_primalFeasible`:
  strict primal Slater feasibility predicate and API.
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

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Strong duality under Slater's condition -/

section StrongDuality

variable {p n κ ι : Type*} [Fintype p] [Fintype n]

/-- Strict primal Slater condition for a PEP: existence of `(F, G)` with positive definite
`G.toMatrix` strictly satisfying the initialization, class, and algorithm inequalities. -/
def PepHasPrimalSlater
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) : Prop :=
  ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
    G.toMatrix.PosDef ∧ pepEval vI MI F G < Rsq ∧
      (∀ k, pepEval (vF k) (MF k) F G < 0) ∧ (∀ l, pepEval (vA l) (MA l) F G < 0)

/-- Definitional equality for `PepHasPrimalSlater`. -/
lemma pepHasPrimalSlater_def
    (vI : EuclideanSpace ℝ p) (MI : Matrix.SymmFrobenius n)
    (vF : κ → EuclideanSpace ℝ p) (MF : κ → Matrix.SymmFrobenius n)
    (vA : ι → EuclideanSpace ℝ p) (MA : ι → Matrix.SymmFrobenius n)
    (Rsq : ℝ) :
    PepHasPrimalSlater vI MI vF MF vA MA Rsq =
      (∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
        G.toMatrix.PosDef ∧ pepEval vI MI F G < Rsq ∧
          (∀ k, pepEval (vF k) (MF k) F G < 0) ∧ (∀ l, pepEval (vA l) (MA l) F G < 0)) := rfl

/-- Characterization of `PepHasPrimalSlater`. -/
@[simp, grind =] lemma pepHasPrimalSlater_iff
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} :
    PepHasPrimalSlater vI MI vF MF vA MA Rsq ↔
      ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n),
        G.toMatrix.PosDef ∧ pepEval vI MI F G < Rsq ∧
          (∀ k, pepEval (vF k) (MF k) F G < 0) ∧ (∀ l, pepEval (vA l) (MA l) F G < 0) := .rfl

/-- Primal Slater strict feasibility implies existence of a primal feasible point. -/
theorem PepHasPrimalSlater.exists_primalFeasible
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq : ℝ} (h : PepHasPrimalSlater vI MI vF MF vA MA Rsq) :
    ∃ F G, pepPrimalFeasible vI MI vF MF vA MA Rsq F G := by
  obtain ⟨F, G, hG, hI, hF, hA⟩ := h
  exact ⟨F, G, ProperCone.mem_psdCone_iff.mpr hG.posSemidef, hI.le,
    fun k ↦ (hF k).le, fun l ↦ (hA l).le⟩

private lemma nonneg_of_forall_nonneg_add_mul_nonneg {a b : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ a + b * s) : 0 ≤ b := by
  by_contra hb; push Not at hb
  let s : ℝ := (|a| + 1) / (-b)
  have hs : 0 ≤ s := div_nonneg (by positivity) (by linarith)
  have hmul : b * s = -(|a| + 1) := by
    have hnb : b ≠ 0 := hb.ne
    dsimp [s]
    field_simp
  linarith [h s hs, le_abs_self a]

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private noncomputable def mkSepVec {κ ι : Type*} (a : ℝ) (b : κ → ℝ) (c : ι → ℝ) (d : ℝ) :
    EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ (ι ⊕ Unit)) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim (fun _ ↦ a) b) (Sum.elim c (fun _ ↦ d)))

private lemma inner_mkSepVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (v : EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ (ι ⊕ Unit))) (a : ℝ) (b : κ → ℝ) (c : ι → ℝ) (d : ℝ) :
    inner ℝ v (mkSepVec a b c d) =
      v.ofLp (.inl (.inl ())) * a + (∑ k, v.ofLp (.inl (.inr k)) * b k) +
        (∑ l, v.ofLp (.inr (.inl l)) * c l) + v.ofLp (.inr (.inr ())) * d := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mkSepVec, WithLp.ofLp_toLp, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial,
    mul_comm (v.ofLp _)]
  ring

private lemma pep_slater_separator [Fintype κ] [Fintype ι]
    {vP : EuclideanSpace ℝ p} {MP : Matrix.SymmFrobenius n}
    {vI : EuclideanSpace ℝ p} {MI : Matrix.SymmFrobenius n}
    {vF : κ → EuclideanSpace ℝ p} {MF : κ → Matrix.SymmFrobenius n}
    {vA : ι → EuclideanSpace ℝ p} {MA : ι → Matrix.SymmFrobenius n}
    {Rsq pstar : ℝ}
    (hSlater : PepHasPrimalSlater vI MI vF MF vA MA Rsq)
    (hp_le : ∀ F G, pepPrimalFeasible vI MI vF MF vA MA Rsq F G → pepEval vP MP F G ≤ pstar) :
    ∃ (τ₀ : ℝ) (lamF₀ : κ → ℝ) (lamA₀ : ι → ℝ) (μ : ℝ),
      (τ₀ ≠ 0 ∨ (∃ k, lamF₀ k ≠ 0) ∨ (∃ l, lamA₀ l ≠ 0) ∨ μ ≠ 0) ∧
      0 ≤ τ₀ ∧ (∀ k, 0 ≤ lamF₀ k) ∧ (∀ l, 0 ≤ lamA₀ l) ∧ 0 ≤ μ ∧
      ∀ (F : EuclideanSpace ℝ p) {G : Matrix.SymmFrobenius n}, G ∈ ProperCone.psdCone n →
        0 ≤ τ₀ * (pepEval vI MI F G - Rsq) + (∑ k, lamF₀ k * pepEval (vF k) (MF k) F G) +
          (∑ l, lamA₀ l * pepEval (vA l) (MA l) F G) + μ * (pstar - pepEval vP MP F G) := by
  classical
  obtain ⟨F₀, G₀, hG₀, _, _, _⟩ := hSlater
  let W : Set (EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ (ι ⊕ Unit))) :=
    {z | ∃ (F : EuclideanSpace ℝ p) (G : Matrix.SymmFrobenius n)
      (sI : ℝ) (sF : κ → ℝ) (sA : ι → ℝ) (t : ℝ),
      G ∈ ProperCone.psdCone n ∧ 0 ≤ sI ∧ (∀ k, 0 ≤ sF k) ∧ (∀ l, 0 ≤ sA l) ∧ 0 < t ∧
      z = mkSepVec (pepEval vI MI F G - Rsq + sI)
        (fun k ↦ pepEval (vF k) (MF k) F G + sF k)
        (fun l ↦ pepEval (vA l) (MA l) F G + sA l)
        (pstar - pepEval vP MP F G + t)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨F₁, G₁, sI₁, sF₁, sA₁, t₁, hG₁, hsI₁, hsF₁, hsA₁, ht₁, rfl⟩
      _ ⟨F₂, G₂, sI₂, sF₂, sA₂, t₂, hG₂, hsI₂, hsF₂, hsA₂, ht₂, rfl⟩ a b ha hb hab
    have ht : 0 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
    refine ⟨a • F₁ + b • F₂, a • G₁ + b • G₂, a * sI₁ + b * sI₂,
      fun k ↦ a * sF₁ k + b * sF₂ k, fun l ↦ a * sA₁ l + b * sA₂ l, a * t₁ + b * t₂,
      (ProperCone.psdCone n).convex hG₁ hG₂ ha hb hab, by positivity,
      fun k ↦ add_nonneg (mul_nonneg ha (hsF₁ k)) (mul_nonneg hb (hsF₂ k)),
      fun l ↦ add_nonneg (mul_nonneg ha (hsA₁ l)) (mul_nonneg hb (hsA₂ l)), ht, ?_⟩
    ext x
    rcases x with (⟨⟨⟩⟩ | k) | (l | ⟨⟨⟩⟩)
    · simp only [mkSepVec, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp, Sum.elim_inl, pepEval_add_right, pepEval_smul_right]
      linear_combination -Rsq * hab
    · simp only [mkSepVec, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, pepEval_add_right,
        pepEval_smul_right]
      ring
    · simp only [mkSepVec, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp, Sum.elim_inr, Sum.elim_inl, pepEval_add_right,
        pepEval_smul_right]
      ring
    · simp only [mkSepVec, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp, Sum.elim_inr, pepEval_add_right, pepEval_smul_right]
      linear_combination pstar * hab
  have hW_ne : W.Nonempty :=
    ⟨mkSepVec (pepEval vI MI F₀ G₀ - Rsq + 0) (fun k ↦ pepEval (vF k) (MF k) F₀ G₀ + 0)
        (fun l ↦ pepEval (vA l) (MA l) F₀ G₀ + 0) (pstar - pepEval vP MP F₀ G₀ + 1),
      F₀, G₀, 0, 0, 0, 1, ProperCone.mem_psdCone_iff.mpr hG₀.posSemidef, le_rfl,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, zero_lt_one, rfl⟩
  have h0_not_mem : (0 : EuclideanSpace ℝ ((Unit ⊕ κ) ⊕ (ι ⊕ Unit))) ∉ W := by
    rintro ⟨F, G, sI, sF, sA, t, hG, hsI, hsF, hsA, ht, heq⟩
    have hI : pepEval vI MI F G - Rsq + sI = 0 := by
      simpa [mkSepVec] using congrFun (congrArg WithLp.ofLp heq.symm) (.inl (.inl ()))
    have hF : ∀ k, pepEval (vF k) (MF k) F G + sF k = 0 := fun k ↦ by
      simpa [mkSepVec] using congrFun (congrArg WithLp.ofLp heq.symm) (.inl (.inr k))
    have hA : ∀ l, pepEval (vA l) (MA l) F G + sA l = 0 := fun l ↦ by
      simpa [mkSepVec] using congrFun (congrArg WithLp.ofLp heq.symm) (.inr (.inl l))
    have hP : pstar - pepEval vP MP F G + t = 0 := by
      simpa [mkSepVec] using congrFun (congrArg WithLp.ofLp heq.symm) (.inr (.inr ()))
    have hfeas : pepPrimalFeasible vI MI vF MF vA MA Rsq F G :=
      ⟨hG, by linarith, fun k ↦ by linarith [hF k, hsF k], fun l ↦ by linarith [hA l, hsA l]⟩
    linarith [hp_le F G hfeas]
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let τ₀ : ℝ := v.ofLp (.inl (.inl ()))
  let lamF₀ : κ → ℝ := fun k ↦ v.ofLp (.inl (.inr k))
  let lamA₀ : ι → ℝ := fun l ↦ v.ofLp (.inr (.inl l))
  let μ : ℝ := v.ofLp (.inr (.inr ()))
  have hsep : ∀ (F : EuclideanSpace ℝ p) {G : Matrix.SymmFrobenius n}, G ∈ ProperCone.psdCone n →
      ∀ (sI : ℝ) (sF : κ → ℝ) (sA : ι → ℝ) (t : ℝ),
        0 ≤ sI → (∀ k, 0 ≤ sF k) → (∀ l, 0 ≤ sA l) → 0 < t →
        0 ≤ τ₀ * (pepEval vI MI F G - Rsq + sI) +
          (∑ k, lamF₀ k * (pepEval (vF k) (MF k) F G + sF k)) +
          (∑ l, lamA₀ l * (pepEval (vA l) (MA l) F G + sA l)) +
          μ * (pstar - pepEval vP MP F G + t) := by
    intro F G hG sI sF sA t hsI hsF hsA ht
    have hle := hvW _ ⟨F, G, sI, sF, sA, t, hG, hsI, hsF, hsA, ht, rfl⟩
    rwa [inner_mkSepVec] at hle
  have hne : τ₀ ≠ 0 ∨ (∃ k, lamF₀ k ≠ 0) ∨ (∃ l, lamA₀ l ≠ 0) ∨ μ ≠ 0 := by
    by_contra h0; push Not at h0
    apply hv0; ext x
    rcases x with (⟨⟨⟩⟩ | k) | (l | ⟨⟨⟩⟩)
    · exact h0.1
    · exact h0.2.1 k
    · exact h0.2.2.1 l
    · exact h0.2.2.2
  have hτ₀ : 0 ≤ τ₀ := by
    refine nonneg_of_forall_nonneg_add_mul_nonneg (a := τ₀ * (-Rsq) + μ * (pstar + 1)) fun s hs ↦ ?_
    have hle := hsep 0 (ProperCone.psdCone n).zero_mem s 0 0 1 hs
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) zero_lt_one
    simp only [pepEval_zero_right, zero_sub, Pi.zero_apply, add_zero, mul_zero,
      Finset.sum_const_zero, sub_zero] at hle
    linarith
  have hlamF₀ : ∀ k₀, 0 ≤ lamF₀ k₀ := fun k₀ ↦ by
    refine nonneg_of_forall_nonneg_add_mul_nonneg (a := τ₀ * (-Rsq) + μ * (pstar + 1)) fun s hs ↦ ?_
    have hle := hsep 0 (ProperCone.psdCone n).zero_mem 0 (Pi.single k₀ s) 0 1 le_rfl
      (fun k ↦ by by_cases hk : k = k₀ <;> simp [hk, hs]) (fun _ ↦ le_rfl) zero_lt_one
    simp only [pepEval_zero_right, zero_sub, add_zero, zero_add, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ,
      Pi.single_apply, ↓reduceIte] at hle
    linarith
  have hlamA₀ : ∀ l₀, 0 ≤ lamA₀ l₀ := fun l₀ ↦ by
    refine nonneg_of_forall_nonneg_add_mul_nonneg (a := τ₀ * (-Rsq) + μ * (pstar + 1)) fun s hs ↦ ?_
    have hle := hsep 0 (ProperCone.psdCone n).zero_mem 0 0 (Pi.single l₀ s) 1 le_rfl
      (fun _ ↦ le_rfl) (fun l ↦ by by_cases hl : l = l₀ <;> simp [hl, hs]) zero_lt_one
    simp only [pepEval_zero_right, zero_sub, add_zero, zero_add, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ,
      Pi.single_apply, ↓reduceIte] at hle
    linarith
  have hμ : 0 ≤ μ := by
    refine nonneg_of_forall_nonneg_add_mul_nonneg (a := τ₀ * (-Rsq) + μ * (pstar + 1)) fun s hs ↦ ?_
    have hle := hsep 0 (ProperCone.psdCone n).zero_mem 0 0 0 (s + 1) le_rfl
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by linarith)
    simp only [pepEval_zero_right, zero_sub, add_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero] at hle
    linarith
  refine ⟨τ₀, lamF₀, lamA₀, μ, hne, hτ₀, hlamF₀, hlamA₀, hμ, fun F G hG ↦ ?_⟩
  refine nonneg_of_forall_pos_add_mul_nonneg (b := μ) fun t ht ↦ ?_
  have hle := hsep F hG 0 0 0 t le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ht
  simp only [add_zero, Pi.zero_apply] at hle
  linarith

private lemma sum_neg_of_nonpos_of_exists_neg {α : Type*} [Fintype α] {f : α → ℝ}
    (hnonpos : ∀ a, f a ≤ 0) {a₀ : α} (hneg : f a₀ < 0) : ∑ a, f a < 0 := by
  classical
  have hle : ∑ a, f a ≤ f a₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    linarith [Finset.sum_nonpos (s := Finset.univ.erase a₀) fun a _ ↦ hnonpos a]
  linarith

/-- **PEP strong duality and dual attainment under Slater's condition**: when `PepHasPrimalSlater`
holds and `pepPrimalOptVal < ⊤`, there exist dual feasible multipliers `(τ, lamF, lamA)` whose
dual objective `(τ * Rsq : EReal)` attains `pepPrimalOptVal`, implying zero duality gap
`pepPrimalOptVal = pepDualOptVal`. -/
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
  obtain ⟨F₀, G₀, hG₀, hI₀, hF₀, hA₀⟩ := hSlater
  have hG₀_psd : G₀ ∈ ProperCone.psdCone n := ProperCone.mem_psdCone_iff.mpr hG₀.posSemidef
  have hfeas₀ : pepPrimalFeasible vI MI vF MF vA MA Rsq F₀ G₀ :=
    ⟨hG₀_psd, hI₀.le, fun k ↦ (hF₀ k).le, fun l ↦ (hA₀ l).le⟩
  have hbot : ⊥ < pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq :=
    (EReal.bot_lt_coe _).trans_le (le_pepPrimalOptVal_of_feasible hfeas₀)
  let pstar : ℝ := (pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq).toReal
  have hp : pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq = (pstar : EReal) :=
    (EReal.coe_toReal hfin.ne hbot.ne').symm
  have hp_le : ∀ F G, pepPrimalFeasible vI MI vF MF vA MA Rsq F G → pepEval vP MP F G ≤ pstar :=
    fun F G hFG ↦ EReal.coe_le_coe_iff.mp ((le_pepPrimalOptVal_of_feasible hFG).trans_eq hp)
  obtain ⟨τ₀, lamF₀, lamA₀, μ, hne, hτ₀, hlamF₀, hlamA₀, hμ, hsep⟩ :=
    pep_slater_separator ⟨F₀, G₀, hG₀, hI₀, hF₀, hA₀⟩ hp_le
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ fun h0 ↦ ?_
    have hμ0 : μ = 0 := h0.symm
    have h0' := hsep F₀ hG₀_psd
    rw [hμ0, zero_mul, add_zero] at h0'
    have htermI : τ₀ * (pepEval vI MI F₀ G₀ - Rsq) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ₀ (sub_nonpos.mpr hI₀.le)
    have htermF : ∑ k, lamF₀ k * pepEval (vF k) (MF k) F₀ G₀ ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlamF₀ k) (hF₀ k).le
    have htermA : ∑ l, lamA₀ l * pepEval (vA l) (MA l) F₀ G₀ ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlamA₀ l) (hA₀ l).le
    rcases hne with hτne | ⟨k₀, hk₀⟩ | ⟨l₀, hl₀⟩ | hμne
    · have hlt : τ₀ * (pepEval vI MI F₀ G₀ - Rsq) < 0 :=
        mul_neg_of_pos_of_neg (lt_of_le_of_ne hτ₀ hτne.symm) (sub_neg.mpr hI₀)
      linarith
    · have hlt : ∑ k, lamF₀ k * pepEval (vF k) (MF k) F₀ G₀ < 0 :=
        sum_neg_of_nonpos_of_exists_neg
          (fun k ↦ mul_nonpos_of_nonneg_of_nonpos (hlamF₀ k) (hF₀ k).le)
          (mul_neg_of_pos_of_neg (lt_of_le_of_ne (hlamF₀ k₀) hk₀.symm) (hF₀ k₀))
      linarith
    · have hlt : ∑ l, lamA₀ l * pepEval (vA l) (MA l) F₀ G₀ < 0 :=
        sum_neg_of_nonpos_of_exists_neg
          (fun l ↦ mul_nonpos_of_nonneg_of_nonpos (hlamA₀ l) (hA₀ l).le)
          (mul_neg_of_pos_of_neg (lt_of_le_of_ne (hlamA₀ l₀) hl₀.symm) (hA₀ l₀))
      linarith
    · exact hμne hμ0
  let τ : ℝ := μ⁻¹ * τ₀
  let lamF : κ → ℝ := fun k ↦ μ⁻¹ * lamF₀ k
  let lamA : ι → ℝ := fun l ↦ μ⁻¹ * lamA₀ l
  let wF : EuclideanSpace ℝ p := vP - τ • vI - ∑ k, lamF k • vF k - ∑ l, lamA l • vA l
  let wM : Matrix.SymmFrobenius n := MP - τ • MI - ∑ k, lamF k • MF k - ∑ l, lamA l • MA l
  have hlag : ∀ (F : EuclideanSpace ℝ p) {G : Matrix.SymmFrobenius n}, G ∈ ProperCone.psdCone n →
      τ * Rsq + inner ℝ F wF + inner ℝ G wM ≤ pstar := by
    intro F G hG
    rw [← pepLagrangian_eq_rearranged vP MP vI MI vF MF vA MA Rsq F G τ lamF lamA,
      pepLagrangian_def]
    have hmul := mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hsep F hG)
    have hsimp : μ⁻¹ * (τ₀ * (pepEval vI MI F G - Rsq) +
          (∑ k, lamF₀ k * pepEval (vF k) (MF k) F G) +
          (∑ l, lamA₀ l * pepEval (vA l) (MA l) F G) +
          μ * (pstar - pepEval vP MP F G)) =
        τ * (pepEval vI MI F G - Rsq) + (∑ k, lamF k * pepEval (vF k) (MF k) F G) +
          (∑ l, lamA l * pepEval (vA l) (MA l) F G) + (pstar - pepEval vP MP F G) := by
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul,
        τ, lamF, lamA]
    linarith [hsimp ▸ hmul]
  have hwF : wF = 0 := by
    by_contra hwF_ne
    have hpos : 0 < ‖wF‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwF_ne)
    let s : ℝ := (pstar - τ * Rsq + 1) / ‖wF‖ ^ 2
    have hle := hlag (s • wF) (ProperCone.psdCone n).zero_mem
    rw [inner_zero_left, add_zero, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at hle
    have hcancel : s * ‖wF‖ ^ 2 = pstar - τ * Rsq + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hwM : -wM ∈ ProperCone.psdCone n := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    refine nonneg_of_forall_nonneg_add_mul_nonneg (a := pstar - τ * Rsq) fun s hs ↦ ?_
    have hle := hlag 0 ((ProperCone.psdCone n).smul_mem hB hs)
    rw [inner_zero_left, add_zero, inner_smul_left, RCLike.conj_to_real] at hle
    have hneg : inner ℝ (-wM) B * s = -(s * inner ℝ B wM) := by
      rw [inner_neg_left, real_inner_comm]; ring
    linarith
  have hdual : pepDualFeasible vP MP vI MI vF MF vA MA τ lamF lamA :=
    ⟨mul_nonneg (inv_nonneg.mpr hμ_pos.le) hτ₀,
      fun k ↦ mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hlamF₀ k),
      fun l ↦ mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hlamA₀ l), hwF, hwM⟩
  have hτ_le : τ * Rsq ≤ pstar := by
    have h0 := hlag 0 (ProperCone.psdCone n).zero_mem
    rw [inner_zero_left, inner_zero_left, add_zero, add_zero] at h0
    exact h0
  have hweak := pepPrimalOptVal_le_pepDualOptVal vP MP vI MI vF MF vA MA Rsq
  have hdual_le := pepDualOptVal_le_of_feasible (Rsq := Rsq) hdual
  have hval_le : (τ * Rsq : EReal) ≤ pepPrimalOptVal vP MP vI MI vF MF vA MA Rsq :=
    hp ▸ EReal.coe_le_coe_iff.mpr hτ_le
  exact ⟨τ, lamF, lamA, hdual, le_antisymm hval_le (hweak.trans hdual_le),
    le_antisymm hweak (hdual_le.trans hval_le)⟩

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
