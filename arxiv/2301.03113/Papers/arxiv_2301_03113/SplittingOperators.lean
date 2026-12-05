module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
# Consensus Reformulation, Splitting Operators, and Technical Lemmas (arXiv:2301.03113v5)

This module formalizes the finite-sum inclusion reformulation, solution-approximation
characterizations, lifted normal-cone resolvent calculus, Tseng's forward-backward-forward
splitting (FBFS) operator under weak Minty conditions, and the Douglas-Rachford splitting (DRS)
operator on real Hilbert spaces.

## Main declarations

- Finite-sum inclusion and consensus reformulation: `finiteSumOp`, `finiteSumOp_def`,
  `mem_zeroSet_finiteSumOp_iff`, `constVec`, `constVec_def`, `constVec_apply`, `constVec_sub`,
  `norm_constVec_sq`, `consensusSubspace`, `consensusSubspace_def`, `mem_consensusSubspace_iff`,
  `constVec_mem_consensusSubspace`, `mem_consensusSubspace_iff_eq_zero`,
  `isClosed_consensusSubspace`, `convex_consensusSubspace`, `nonempty_consensusSubspace`,
  `mem_convexNormalCone_consensusSubspace_iff`, `liftedB`, `liftedB_def`, `mem_liftedB_iff`,
  `liftedR`, `liftedR_def`, `mem_liftedR_iff`, `mem_zeroSet_finiteSum_iff_lifted`.
- Approximate-solution characterization: `approx_sol_characterization_a`,
  `approx_sol_characterization_b`.
- Lifted resolvent properties: `isSetMonotone_liftedR`, `isMaximalMonotone_liftedR`,
  `resolvent_liftedR_eq`.
- Tseng's FBFS operator and weak Minty properties: `fbfsOp`, `fbfsOp_def`, `fbfsOp_apply`,
  `norm_fbfsOp_sub_le`, `fbfsOp_eq_zero_iff`, `fbfsOp_weakMinty`, `fbfsLambdaMin`,
  `fbfsLambdaMax`, `fbfsLambdaMin_def`, `fbfsLambdaMax_def`, `fbfsLambdaMin_pos`,
  `fbfsLambdaMin_le_fbfsLambdaMax`, `fbfsLambdaMax_mul_lt_one`, `fbfsRhoHat_nonneg`.
- Douglas-Rachford splitting operator: `drOp`, `drOp_def`, `drOp_apply`, `isCocoercive_drOp`,
  `mem_zeroSet_add_iff_drOp`, `resolvent_prodOp_apply`, `drOp_fed_apply`.

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- : `finiteSumOp`, `constVec`, `consensusSubspace`, `liftedB`, `liftedR`,
  `mem_zeroSet_finiteSum_iff_lifted`.
- : `approx_sol_characterization_a`, `approx_sol_characterization_b`.
- : `isSetMonotone_liftedR`, `isMaximalMonotone_liftedR`,
  `resolvent_liftedR_eq`.
- : `fbfsOp`, `norm_fbfsOp_sub_le`, `fbfsOp_eq_zero_iff`,
  `fbfsOp_weakMinty`, `fbfsLambdaMin`, `fbfsLambdaMax`, `fbfsLambdaMin_pos`,
  `fbfsLambdaMin_le_fbfsLambdaMax`, `fbfsLambdaMax_mul_lt_one`, `fbfsRhoHat_nonneg`.
- : `drOp`, `isCocoercive_drOp`, `mem_zeroSet_add_iff_drOp`,
  `resolvent_prodOp_apply`, `drOp_fed_apply`.

## Formalization notes

In  (`ARBC_Method_AcceptedVersion.tex`, lines 1884–1898), the
source statement omits the step-size bounds $\lambda L < 1$ (needed for $x^\star \in
\mathrm{zer}(A+R) \iff S^\lambda x^\star = 0$) and $\lambda L \le 1$ (needed for the weak-Minty
inner-product bound). These conditions are stated explicitly in `fbfsOp_eq_zero_iff` and
`fbfsOp_weakMinty`; see `Papers/arxiv_2301_03113/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_03113

open MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace

/-! ### Finite-Sum Inclusion and Consensus Reformulation -/

section ConsensusReformulation

/-- The finite-sum inclusion operator $\frac{1}{n} \sum_{i=1}^n A_i + B$ on $H$. -/
noncomputable def finiteSumOp {n : ℕ} {H : Type*} [AddCommMonoid H] [SMul ℝ H]
    (A : Fin n → H → Set H) (B : H → Set H) : H → Set H :=
  opAdd (weightedSumOp Finset.univ (fun _ ↦ (n : ℝ)⁻¹) A) B

/-- Definitional unfolding of `finiteSumOp`. -/
theorem finiteSumOp_def {n : ℕ} {H : Type*} [AddCommMonoid H] [SMul ℝ H]
    (A : Fin n → H → Set H) (B : H → Set H) :
    finiteSumOp A B = opAdd (weightedSumOp Finset.univ (fun _ ↦ (n : ℝ)⁻¹) A) B :=
  by rfl

/-- Characterization of the zero set of `finiteSumOp A B` in terms of coordinate selections. -/
theorem mem_zeroSet_finiteSumOp_iff {n : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {A : Fin n → H → Set H} {B : H → Set H} {x : H} :
    x ∈ zeroSet (finiteSumOp A B) ↔
      ∃ (v : Fin n → H) (w : H), (∀ i, v i ∈ A i x) ∧ w ∈ B x ∧
        (n : ℝ)⁻¹ • (∑ i, v i) + w = 0 := by
  rw [mem_zeroSet_iff, finiteSumOp_def, mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, w, hw, heq⟩
    rw [mem_weightedSumOp_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, w, fun i ↦ hv i (Finset.mem_univ i), hw, by rw [Finset.smul_sum]; exact heq⟩
  · rintro ⟨v, w, hv, hw, heq⟩
    refine ⟨(n : ℝ)⁻¹ • (∑ i, v i), ?_, w, hw, heq⟩
    rw [mem_weightedSumOp_iff]
    exact ⟨v, fun i _ ↦ hv i, Finset.smul_sum.symm⟩

/-- The constant vector `(x, ..., x)` in the $L^2$-product space `PiLp 2 (fun _ : Fin n ↦ H)`. -/
def constVec {H : Type*} (n : ℕ) (x : H) : PiLp 2 (fun _ : Fin n ↦ H) :=
  WithLp.toLp 2 (fun _ ↦ x)

/-- Definitional unfolding of `constVec`. -/
theorem constVec_def {H : Type*} (n : ℕ) (x : H) :
    constVec n x = WithLp.toLp 2 (fun _ ↦ x) :=
  by rfl

/-- Coordinate evaluation of `constVec n x`. -/
@[simp, grind =]
theorem constVec_apply {H : Type*} (n : ℕ) (x : H) (i : Fin n) : constVec n x i = x :=
  by rfl

/-- Compatibility of `constVec n` with subtraction. -/
theorem constVec_sub {H : Type*} [AddCommGroup H] (n : ℕ) (x y : H) :
    constVec n (x - y) = constVec n x - constVec n y :=
  by rfl

/-- Squared $L^2$-product norm of `constVec n x`. -/
theorem norm_constVec_sq {H : Type*} [NormedAddCommGroup H] (n : ℕ) (x : H) :
    ‖constVec n x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [constVec_apply]

/-- The consensus subspace $\mathcal{L} = \{x \in H^n \mid \forall i\, j,\, x_i = x_j\}$. -/
def consensusSubspace (H : Type*) (n : ℕ) : Set (PiLp 2 (fun _ : Fin n ↦ H)) :=
  {x | ∀ i j : Fin n, x i = x j}

/-- Definitional unfolding of `consensusSubspace`. -/
theorem consensusSubspace_def (H : Type*) (n : ℕ) :
    consensusSubspace H n = {x | ∀ i j : Fin n, x i = x j} :=
  by rfl

/-- Membership characterization for `consensusSubspace`. -/
@[grind =]
theorem mem_consensusSubspace_iff {H : Type*} {n : ℕ} {x : PiLp 2 (fun _ : Fin n ↦ H)} :
    x ∈ consensusSubspace H n ↔ ∀ i j : Fin n, x i = x j :=
  Iff.rfl

/-- Every constant vector belongs to `consensusSubspace H n`. -/
theorem constVec_mem_consensusSubspace {H : Type*} (n : ℕ) (x : H) :
    constVec n x ∈ consensusSubspace H n :=
  fun _ _ ↦ rfl

/-- When `n ≠ 0`, `x ∈ consensusSubspace H n` iff every coordinate equals `x 0`. -/
theorem mem_consensusSubspace_iff_eq_zero {H : Type*} {n : ℕ} [NeZero n]
    {x : PiLp 2 (fun _ : Fin n ↦ H)} :
    x ∈ consensusSubspace H n ↔ ∀ i : Fin n, x i = x 0 :=
  ⟨fun h i ↦ h i 0, fun h i j ↦ (h i).trans (h j).symm⟩

/-- `consensusSubspace H n` is closed in `PiLp 2 (fun _ : Fin n ↦ H)`. -/
theorem isClosed_consensusSubspace {H : Type*} [TopologicalSpace H] [T2Space H] (n : ℕ) :
    IsClosed (consensusSubspace H n) := by
  have heq : consensusSubspace H n =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : PiLp 2 (fun _ : Fin n ↦ H) | x i = x j} := by
    ext x
    simp only [mem_consensusSubspace_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ H) i)
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ H) j)

/-- `consensusSubspace H n` is convex. -/
theorem convex_consensusSubspace {H : Type*} [AddCommGroup H] [SMul ℝ H] (n : ℕ) :
    Convex ℝ (consensusSubspace H n) := by
  intro x hx y hy a b _ _ _ i j
  rw [mem_consensusSubspace_iff] at hx hy
  have hadd (u v : PiLp 2 (fun _ : Fin n ↦ H)) (k : Fin n) : (u + v) k = u k + v k :=
    congrFun (WithLp.ofLp_add 2 u v) k
  have hsmul (c : ℝ) (u : PiLp 2 (fun _ : Fin n ↦ H)) (k : Fin n) : (c • u) k = c • u k :=
    congrFun (WithLp.ofLp_smul 2 c u) k
  rw [hadd, hadd, hsmul, hsmul, hsmul, hsmul, hx i j, hy i j]

/-- `consensusSubspace H n` is nonempty whenever `H` is nonempty. -/
theorem nonempty_consensusSubspace {H : Type*} [Nonempty H] (n : ℕ) :
    (consensusSubspace H n).Nonempty :=
  let ⟨x⟩ := ‹Nonempty H›
  ⟨constVec n x, constVec_mem_consensusSubspace n x⟩

/-- Normal cone characterization of `consensusSubspace H n` for `n ≠ 0`. -/
theorem mem_convexNormalCone_consensusSubspace_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} [NeZero n] {x s : PiLp 2 (fun _ : Fin n ↦ H)} :
    s ∈ convexNormalCone (consensusSubspace H n) x ↔
      x ∈ consensusSubspace H n ∧ ∑ i : Fin n, s i = 0 := by
  rw [mem_convexNormalCone_iff]
  refine ⟨fun ⟨hx, hs⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hsum⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · let z : H := ∑ i : Fin n, s i
    have hy_mem : x + constVec n z ∈ consensusSubspace H n := by
      intro i j
      simp only [PiLp.add_apply, constVec_apply, hx i j]
    have hineq := hs (x + constVec n z) hy_mem
    rw [add_sub_cancel_left, PiLp.inner_apply] at hineq
    have hsum_in : ∑ i : Fin n, ⟪s i, constVec n z i⟫_ℝ = ‖z‖ ^ 2 := by
      simp only [constVec_apply, ← sum_inner, z, real_inner_self_eq_norm_sq]
    rw [hsum_in] at hineq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  · rw [PiLp.inner_apply]
    have hconst : ∀ i : Fin n, y i - x i = y 0 - x 0 := fun i ↦ by
      rw [mem_consensusSubspace_iff_eq_zero.mp hy i, mem_consensusSubspace_iff_eq_zero.mp hx i]
    calc ∑ i : Fin n, ⟪s i, y i - x i⟫_ℝ
        = ∑ i : Fin n, ⟪s i, y 0 - x 0⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
      _ = ⟪∑ i : Fin n, s i, y 0 - x 0⟫_ℝ := (sum_inner _ _ _).symm
      _ = 0 := by rw [hsum, inner_zero_left]
      _ ≤ 0 := le_rfl

/-- The lifted operator $\mathbf{B}(\mathbf{x}) = (n B(x_0), 0, \dots, 0)$ on the product space.
-/
def liftedB {H : Type*} [Zero H] [SMul ℝ H] {n : ℕ} [NeZero n] (B : H → Set H)
    (x : PiLp 2 (fun _ : Fin n ↦ H)) : Set (PiLp 2 (fun _ : Fin n ↦ H)) :=
  {v | v 0 ∈ opSmul (n : ℝ) B (x 0) ∧ ∀ i : Fin n, i ≠ 0 → v i = 0}

/-- Definitional unfolding of `liftedB`. -/
theorem liftedB_def {H : Type*} [Zero H] [SMul ℝ H] {n : ℕ} [NeZero n] (B : H → Set H)
    (x : PiLp 2 (fun _ : Fin n ↦ H)) :
    liftedB B x = {v | v 0 ∈ opSmul (n : ℝ) B (x 0) ∧ ∀ i : Fin n, i ≠ 0 → v i = 0} :=
  by rfl

/-- Membership characterization for `liftedB`. -/
@[grind =]
theorem mem_liftedB_iff {H : Type*} [Zero H] [SMul ℝ H] {n : ℕ} [NeZero n] {B : H → Set H}
    {x v : PiLp 2 (fun _ : Fin n ↦ H)} :
    v ∈ liftedB B x ↔ (∃ u ∈ B (x 0), (n : ℝ) • u = v 0) ∧ ∀ i : Fin n, i ≠ 0 → v i = 0 :=
  Iff.rfl

/-- The lifted operator $\mathbf{R} = \mathbf{B} + N_{\mathcal{L}}$ on the $L^2$-product space.
-/
noncomputable def liftedR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    [NeZero n] (B : H → Set H) :
    PiLp 2 (fun _ : Fin n ↦ H) → Set (PiLp 2 (fun _ : Fin n ↦ H)) :=
  opAdd (liftedB B) (convexNormalCone (consensusSubspace H n))

/-- Definitional unfolding of `liftedR`. -/
theorem liftedR_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} [NeZero n]
    (B : H → Set H) :
    liftedR (H := H) (n := n) B = opAdd (liftedB B) (convexNormalCone (consensusSubspace H n)) :=
  by rfl

/-- Characterization of `liftedR B x` by consensus membership and average inclusion in `B`. -/
theorem mem_liftedR_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} [NeZero n] {B : H → Set H} {x r : PiLp 2 (fun _ : Fin n ↦ H)} :
    r ∈ liftedR B x ↔ x ∈ consensusSubspace H n ∧ (n : ℝ)⁻¹ • (∑ i : Fin n, r i) ∈ B (x 0) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [liftedR_def, mem_opAdd_iff]
  constructor
  · rintro ⟨v, hv, s, hs, rfl⟩
    rw [mem_liftedB_iff] at hv
    rw [mem_convexNormalCone_consensusSubspace_iff] at hs
    obtain ⟨⟨w, hw, hvw⟩, hv_zero⟩ := hv
    refine ⟨hs.1, ?_⟩
    have hv_sum : ∑ i : Fin n, v i = (n : ℝ) • w :=
      (Finset.sum_eq_single (0 : Fin n) (fun i _ hi ↦ hv_zero i hi)
        (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))).trans hvw.symm
    have hsum : ∑ i : Fin n, (v + s) i = (n : ℝ) • w := by
      simp_rw [PiLp.add_apply, Finset.sum_add_distrib, hs.2, add_zero, hv_sum]
    rwa [hsum, inv_smul_smul₀ hn]
  · rintro ⟨hx, hr⟩
    let v : PiLp 2 (fun _ : Fin n ↦ H) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then ∑ j : Fin n, r j else 0)
    refine ⟨v, ?_, r - v, ?_, add_sub_cancel v r⟩
    · rw [mem_liftedB_iff]
      refine ⟨⟨(n : ℝ)⁻¹ • ∑ j : Fin n, r j, hr, smul_inv_smul₀ hn _⟩, fun i hi ↦ ?_⟩
      change (if i = 0 then ∑ j : Fin n, r j else 0) = 0
      simp [hi]
    · rw [mem_convexNormalCone_consensusSubspace_iff]
      refine ⟨hx, ?_⟩
      have hv_sum : ∑ i : Fin n, v i = ∑ j : Fin n, r j := by
        have h0 : v 0 = ∑ j : Fin n, r j := by
          change (if (0 : Fin n) = 0 then ∑ j : Fin n, r j else 0) = ∑ j : Fin n, r j
          simp
        refine (Finset.sum_eq_single (0 : Fin n) (fun i _ hi ↦ ?_) ?_).trans h0
        · change (if i = 0 then ∑ j : Fin n, r j else 0) = 0; simp [hi]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ 0))
      simp_rw [PiLp.sub_apply, Finset.sum_sub_distrib, hv_sum, sub_self]

/-- Equivalence between zeros of `finiteSumOp A B` and zeros of the consensus splitting operator
`opAdd (prodOp A) (liftedR B)`. -/
theorem mem_zeroSet_finiteSum_iff_lifted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} [NeZero n] {A : Fin n → H → Set H} {B : H → Set H}
    {xStar : H} :
    xStar ∈ zeroSet (finiteSumOp A B) ↔
      constVec n xStar ∈ zeroSet (opAdd (prodOp A) (liftedR B)) := by
  rw [mem_zeroSet_finiteSumOp_iff, mem_zeroSet_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨v, w, hv, hw, heq⟩
    let vVec : PiLp 2 (fun _ : Fin n ↦ H) := WithLp.toLp 2 v
    refine ⟨vVec, ?_, -vVec, ?_, add_neg_cancel vVec⟩
    · rw [mem_prodOp_iff]
      intro i
      simpa [vVec] using hv i
    · rw [mem_liftedR_iff]
      refine ⟨constVec_mem_consensusSubspace n xStar, ?_⟩
      have hw_eq : (n : ℝ)⁻¹ • ∑ i : Fin n, (-vVec) i = w := by
        have hsum : ∑ i : Fin n, (-vVec) i = -(∑ i : Fin n, v i) := by
          simp_rw [PiLp.neg_apply, Finset.sum_neg_distrib]
          rfl
        rw [hsum, smul_neg]
        exact neg_eq_of_add_eq_zero_right heq
      rwa [hw_eq, constVec_apply]
  · rintro ⟨vVec, hv, rVec, hr, heq⟩
    rw [mem_prodOp_iff] at hv
    rw [mem_liftedR_iff] at hr
    have hr_neg : rVec = -vVec := eq_neg_of_add_eq_zero_right heq
    refine ⟨fun i ↦ vVec i, (n : ℝ)⁻¹ • ∑ i : Fin n, rVec i, fun i ↦ hv i, hr.2, ?_⟩
    have hsum : ∑ i : Fin n, rVec i = -(∑ i : Fin n, vVec i) := by
      simp_rw [hr_neg, PiLp.neg_apply, Finset.sum_neg_distrib]
    rw [hsum, smul_neg, add_neg_cancel]

end ConsensusReformulation

/-! ### Solution Characterizations and Lifted Resolvent Calculus -/

section SolutionAndLiftedResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Approximate-solution characterization (part (a)): if $v_i \in A_i(x_i)$, $u_i = x_i - \lambda
v_i$, $\hat{u} = J_{\lambda B}(\frac{1}{n} \sum_i u_i)$, and $\sum_i \|x_i - \hat{u}\|^2 = 0$,
then $x_i = \hat{u}$ for all $i$ and $\hat{u} \in \mathrm{zer}(\frac{1}{n} \sum_i A_i + B)$. -/
theorem approx_sol_characterization_a [CompleteSpace H] {n : ℕ} [NeZero n]
    {A : Fin n → H → Set H} {B : H → Set H} (hB : IsMaximalMonotone B) {lam : ℝ} (hlam : 0 < lam)
    (x v : Fin n → H) (hv : ∀ i, v i ∈ A i (x i))
    (hzero : ∑ i : Fin n,
      ‖x i - resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j))‖ ^ 2 = 0) :
    (∀ i, x i = resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j))) ∧
      resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j)) ∈
        zeroSet (finiteSumOp A B) := by
  let uHat : H := resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j))
  have hx_eq : ∀ i : Fin n, x i = uHat := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  refine ⟨hx_eq, ?_⟩
  rw [mem_zeroSet_finiteSumOp_iff]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havg : (n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j) =
      uHat - lam • ((n : ℝ)⁻¹ • ∑ j : Fin n, v j) := by
    have hcongr : ∑ j : Fin n, (x j - lam • v j) =
        ∑ j : Fin n, (uHat - lam • v j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n uHat, ← Finset.smul_sum, smul_sub, inv_smul_smul₀ hn,
      smul_comm]
  have hsub := hB.sub_resolvent_mem hlam ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j))
  change lam⁻¹ • ((n : ℝ)⁻¹ • ∑ j : Fin n, (x j - lam • v j) - uHat) ∈ B uHat at hsub
  rw [havg, sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hlam.ne'] at hsub
  refine ⟨v, -((n : ℝ)⁻¹ • ∑ j : Fin n, v j),
    fun i ↦ by change v i ∈ A i uHat; rw [← hx_eq i]; exact hv i, hsub, add_neg_cancel _⟩

/-- Approximate-solution characterization (part (b)): if $\hat{u} = J_{\lambda B}(\frac{1}{n}
\sum_i u_i)$ and $\sum_i \|\hat{u} - J_{\lambda A_i}(2\hat{u} - u_i)\|^2 = 0$, then
$\hat{u} \in \mathrm{zer}(\frac{1}{n} \sum_i A_i + B)$. -/
theorem approx_sol_characterization_b [CompleteSpace H] {n : ℕ} [NeZero n]
    {A : Fin n → H → Set H} {B : H → Set H} (hA : ∀ i, IsMaximalMonotone (A i))
    (hB : IsMaximalMonotone B) {lam : ℝ} (hlam : 0 < lam) (u : Fin n → H)
    (hzero : ∑ i : Fin n,
      ‖resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) -
        resolvent (A i) lam (2 • resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) - u i)‖ ^ 2 =
      0) :
    resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) ∈ zeroSet (finiteSumOp A B) := by
  let uHat : H := resolvent B lam ((n : ℝ)⁻¹ • ∑ j : Fin n, u j)
  have hres_eq : ∀ i : Fin n, uHat = resolvent (A i) lam (2 • uHat - u i) := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv_mem : ∀ i : Fin n, lam⁻¹ • (uHat - u i) ∈ A i uHat := fun i ↦ by
    have hmem := ((hA i).eq_resolvent_iff_mem hlam).mp (hres_eq i)
    have hdiff : (2 • uHat - u i) - uHat = uHat - u i := by
      rw [two_smul]
      abel
    rwa [hdiff] at hmem
  have hw_mem : lam⁻¹ • ((n : ℝ)⁻¹ • ∑ j : Fin n, u j - uHat) ∈ B uHat :=
    hB.sub_resolvent_mem hlam ((n : ℝ)⁻¹ • ∑ j : Fin n, u j)
  rw [mem_zeroSet_finiteSumOp_iff]
  refine ⟨fun i ↦ lam⁻¹ • (uHat - u i),
    lam⁻¹ • ((n : ℝ)⁻¹ • ∑ j : Fin n, u j - uHat), hv_mem, hw_mem, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : (n : ℝ)⁻¹ • ∑ i : Fin n, lam⁻¹ • (uHat - u i) =
      lam⁻¹ • (uHat - (n : ℝ)⁻¹ • ∑ i : Fin n, u i) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n uHat, smul_comm, smul_sub, inv_smul_smul₀ hn]
  rw [hsum, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]

/-- Monotonicity of `liftedR B` whenever `B` is monotone. -/
theorem isSetMonotone_liftedR {n : ℕ} [NeZero n] {B : H → Set H} (hB : IsSetMonotone B) :
    IsSetMonotone (liftedR (H := H) (n := n) B) := by
  intro x y u v hu hv
  rw [mem_liftedR_iff] at hu hv
  rw [PiLp.inner_apply]
  simp_rw [PiLp.sub_apply]
  have hconst : ∀ i : Fin n, x i - y i = x 0 - y 0 := fun i ↦ by
    rw [mem_consensusSubspace_iff_eq_zero.mp hu.1 i, mem_consensusSubspace_iff_eq_zero.mp hv.1 i]
  have hinner : ∑ i : Fin n, ⟪x i - y i, u i - v i⟫_ℝ =
      (n : ℝ) * ⟪x 0 - y 0, (n : ℝ)⁻¹ • ∑ i : Fin n, u i - (n : ℝ)⁻¹ • ∑ i : Fin n, v i⟫_ℝ := by
    have h1 : ∑ i : Fin n, ⟪x i - y i, u i - v i⟫_ℝ =
        ⟪x 0 - y 0, ∑ i : Fin n, u i - ∑ i : Fin n, v i⟫_ℝ := by
      calc ∑ i : Fin n, ⟪x i - y i, u i - v i⟫_ℝ
          = ∑ i : Fin n, ⟪x 0 - y 0, u i - v i⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
        _ = ⟪x 0 - y 0, ∑ i : Fin n, (u i - v i)⟫_ℝ := (inner_sum _ _ _).symm
        _ = ⟪x 0 - y 0, ∑ i : Fin n, u i - ∑ i : Fin n, v i⟫_ℝ := by
            rw [Finset.sum_sub_distrib]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [h1, ← smul_sub, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hinner]
  exact mul_nonneg (Nat.cast_nonneg n) (hB hu.2 hv.2)

/-- Maximal monotonicity of `liftedR B` whenever `B` is maximally monotone on a Hilbert space.
-/
theorem isMaximalMonotone_liftedR [CompleteSpace H] {n : ℕ} [NeZero n] {B : H → Set H}
    (hB : IsMaximalMonotone B) :
    IsMaximalMonotone (liftedR (H := H) (n := n) B) := by
  refine (isSetMonotone_liftedR hB.isSetMonotone).isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  let xHat : H := resolvent B 1 ((n : ℝ)⁻¹ • ∑ i : Fin n, y i)
  refine ⟨constVec n xHat, ?_⟩
  rw [mem_liftedR_iff]
  refine ⟨constVec_mem_consensusSubspace n xHat, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, (y - constVec n xHat) i =
      (n : ℝ)⁻¹ • ∑ i : Fin n, y i - xHat := by
    simp_rw [PiLp.sub_apply, constVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n xHat, smul_sub, inv_smul_smul₀ hn]
  rw [constVec_apply, havg]
  simpa using hB.sub_resolvent_mem zero_lt_one ((n : ℝ)⁻¹ • ∑ i : Fin n, y i)

/-- Explicit formula for the $\beta$-resolvent of `liftedR B` ($\beta > 0$). -/
theorem resolvent_liftedR_eq [CompleteSpace H] {n : ℕ} [NeZero n] {B : H → Set H}
    (hB : IsMaximalMonotone B) {β : ℝ} (hβ : 0 < β) (u : PiLp 2 (fun _ : Fin n ↦ H)) :
    resolvent (liftedR B) β u = constVec n (resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)) := by
  symm
  rw [(isMaximalMonotone_liftedR hB).eq_resolvent_iff_mem hβ, mem_liftedR_iff]
  let xHat : H := resolvent B β ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)
  refine ⟨constVec_mem_consensusSubspace n xHat, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, (β⁻¹ • (u - constVec n xHat)) i =
      β⁻¹ • ((n : ℝ)⁻¹ • ∑ i : Fin n, u i - xHat) := by
    simp_rw [PiLp.smul_apply, PiLp.sub_apply, constVec_apply, ← Finset.smul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ n xHat, smul_comm (n : ℝ)⁻¹ β⁻¹, smul_sub, inv_smul_smul₀ hn]
  rw [constVec_apply, havg]
  exact hB.sub_resolvent_mem hβ ((n : ℝ)⁻¹ • ∑ i : Fin n, u i)

end SolutionAndLiftedResolvent

/-! ### Tseng's Forward-Backward-Forward Splitting Operator -/

section TsengFBFS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tseng's forward-backward-forward splitting (FBFS) operator
$S^\lambda(x) = x - J_{\lambda R}(x - \lambda A x) - \lambda (A x - A(J_{\lambda R}(x -
\lambda A x)))$. -/
noncomputable def fbfsOp (A : H → H) (R : H → Set H) (lam : ℝ) (x : H) : H :=
  x - resolvent R lam (x - lam • A x) - lam • (A x - A (resolvent R lam (x - lam • A x)))

/-- Definitional unfolding of `fbfsOp`. -/
theorem fbfsOp_def (A : H → H) (R : H → Set H) (lam : ℝ) :
    fbfsOp A R lam = fun x ↦
      x - resolvent R lam (x - lam • A x) - lam • (A x - A (resolvent R lam (x - lam • A x))) :=
  by rfl

/-- Pointwise evaluation formula for `fbfsOp`. -/
@[simp, grind =]
theorem fbfsOp_apply (A : H → H) (R : H → Set H) (lam : ℝ) (x : H) :
    fbfsOp A R lam x =
      x - resolvent R lam (x - lam • A x) - lam • (A x - A (resolvent R lam (x - lam • A x))) :=
  by rfl

/-- Global Lipschitz bound for `fbfsOp A R lam`: if $R$ is maximally monotone, $A$ is
$L$-Lipschitz ($L \ge 0$), and $\lambda > 0$, then `fbfsOp A R lam` has Lipschitz constant
$(1 + \lambda L)(2 + \lambda L)$. -/
theorem norm_fbfsOp_sub_le [CompleteSpace H] {A : H → H} {R : H → Set H} {L lam : ℝ}
    (hR : IsMaximalMonotone R) (hA : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (hlam : 0 < lam) (x y : H) :
    ‖fbfsOp A R lam x - fbfsOp A R lam y‖ ≤ (1 + lam * L) * (2 + lam * L) * ‖x - y‖ := by
  let zx : H := resolvent R lam (x - lam • A x)
  let zy : H := resolvent R lam (y - lam • A y)
  have hfirm : ‖zx - zy‖ ≤ ‖(x - lam • A x) - (y - lam • A y)‖ := by
    have hlip := (hR.isFirmlyNonexpansive_resolvent hlam).lipschitzWith_one
    simpa [dist_eq_norm] using hlip.dist_le_mul (x - lam • A x) (y - lam • A y)
  have hz : ‖zx - zy‖ ≤ (1 + lam * L) * ‖x - y‖ := by
    calc ‖zx - zy‖ ≤ ‖(x - y) - lam • (A x - A y)‖ := by
          simpa only [show (x - lam • A x) - (y - lam • A y) = (x - y) - lam • (A x - A y) by
            rw [smul_sub]; abel] using hfirm
      _ ≤ ‖x - y‖ + ‖lam • (A x - A y)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + lam * ‖A x - A y‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ‖x - y‖ + lam * (L * ‖x - y‖) := by gcongr; exact hA x y
      _ = (1 + lam * L) * ‖x - y‖ := by ring
  have hsplit : fbfsOp A R lam x - fbfsOp A R lam y =
      ((x - y) - (zx - zy)) - lam • ((A x - A y) - (A zx - A zy)) := by
    simp only [fbfsOp_apply, zx, zy, smul_sub]
    abel
  have hAz : ‖A zx - A zy‖ ≤ L * ((1 + lam * L) * ‖x - y‖) :=
    (hA zx zy).trans (mul_le_mul_of_nonneg_left hz hL)
  calc ‖fbfsOp A R lam x - fbfsOp A R lam y‖
      = ‖((x - y) - (zx - zy)) - lam • ((A x - A y) - (A zx - A zy))‖ := by rw [hsplit]
    _ ≤ ‖(x - y) - (zx - zy)‖ + ‖lam • ((A x - A y) - (A zx - A zy))‖ := norm_sub_le _ _
    _ ≤ (‖x - y‖ + ‖zx - zy‖) + lam * (‖A x - A y‖ + ‖A zx - A zy‖) := by
        rw [norm_smul, Real.norm_of_nonneg hlam.le]
        exact add_le_add (norm_sub_le _ _) (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hlam.le)
    _ ≤ (‖x - y‖ + (1 + lam * L) * ‖x - y‖) +
          lam * (L * ‖x - y‖ + L * ((1 + lam * L) * ‖x - y‖)) := by
        gcongr; exact hA x y
    _ = (1 + lam * L) * (2 + lam * L) * ‖x - y‖ := by ring

/-- Zero-set equivalence for `fbfsOp`: when $R$ is maximally monotone, $A$ is $L$-Lipschitz,
$\lambda > 0$, and $\lambda L < 1$, we have $x^\star \in \mathrm{zer}(A + R)$ iff
`fbfsOp A R lam xStar = 0`. -/
theorem fbfsOp_eq_zero_iff [CompleteSpace H] {A : H → H} {R : H → Set H} {L lam : ℝ}
    (hR : IsMaximalMonotone R) (hA : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L < 1) (xStar : H) :
    xStar ∈ zeroSet (opAdd (ofFun A) R) ↔ fbfsOp A R lam xStar = 0 := by
  let z : H := resolvent R lam (xStar - lam • A xStar)
  constructor
  · intro hx
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
    obtain ⟨u, hu, r, hr, hsum⟩ := hx
    rw [mem_ofFun_iff] at hu
    have hr_neg : r = -A xStar := by rw [← hu]; exact eq_neg_of_add_eq_zero_right hsum
    have hzx : xStar = z := (hR.eq_resolvent_iff_mem hlam).mpr <| by
      rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hlam.ne']
      exact hr_neg ▸ hr
    change xStar - z - lam • (A xStar - A z) = 0
    rw [← hzx, sub_self, sub_self, smul_zero, sub_zero]
  · intro hS
    have hdiff : xStar - z = lam • (A xStar - A z) := by
      have hsub : (xStar - z) - lam • (A xStar - A z) = 0 := by
        simpa only [fbfsOp_apply, z] using hS
      exact sub_eq_zero.mp hsub
    have hnorm : ‖xStar - z‖ ≤ (lam * L) * ‖xStar - z‖ := by
      calc ‖xStar - z‖ = ‖lam • (A xStar - A z)‖ := by rw [hdiff]
        _ = lam * ‖A xStar - A z‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
        _ ≤ lam * (L * ‖xStar - z‖) := mul_le_mul_of_nonneg_left (hA xStar z) hlam.le
        _ = (lam * L) * ‖xStar - z‖ := by ring
    have hzx : xStar = z := by
      have hpos : 0 < 1 - lam * L := sub_pos.mpr hlamL
      have hle0 : (1 - lam * L) * ‖xStar - z‖ ≤ 0 := by linarith
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle0 hpos))
    have hmem_R : -A xStar ∈ R xStar := by
      have hres := ((hR.eq_resolvent_iff_mem hlam).mp hzx)
      simpa only [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hlam.ne'] using hres
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨A xStar, rfl, -A xStar, hmem_R, add_neg_cancel _⟩

/-- Weak-Minty / cohypomonotonicity inner-product inequality for `fbfsOp`: when $R$ is maximally
monotone, $A$ is $L$-Lipschitz, $\lambda > 0$, $\lambda L \le 1$, and $A + R$ satisfies the
$\rho$-weak Minty inequality at $x^\star$, `fbfsOp A R lam` satisfies
$\bigl(\frac{1 - \lambda L}{(1 + \lambda L)^2} - \frac{\rho}{\lambda}\bigr)
\|S^\lambda x\|^2 \le \langle S^\lambda x, x - x^\star \rangle$. -/
theorem fbfsOp_weakMinty [CompleteSpace H] {A : H → H} {R : H → Set H} {L lam ρ : ℝ}
    {xStar : H} (hR : IsMaximalMonotone R) (hA : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hlam : 0 < lam) (hlamL : lam * L ≤ 1)
    (hminty : ∀ x u : H, u ∈ opAdd (ofFun A) R x → -ρ * ‖u‖ ^ 2 ≤ ⟪u, x - xStar⟫_ℝ) (x : H) :
    ((1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam) * ‖fbfsOp A R lam x‖ ^ 2 ≤
      ⟪fbfsOp A R lam x, x - xStar⟫_ℝ := by
  let z : H := resolvent R lam (x - lam • A x)
  let S : H := fbfsOp A R lam x
  have hS_def : S = (x - z) - lam • (A x - A z) := rfl
  rcases eq_or_ne x z with hxz | hxz
  · have hS0 : S = 0 := by simp only [hS_def, ← hxz, sub_self, smul_zero]
    change ((1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam) * ‖S‖ ^ 2 ≤ ⟪S, x - xStar⟫_ℝ
    rw [hS0, norm_zero, zero_pow two_ne_zero, mul_zero, inner_zero_left]
  · have hxz_pos : 0 < ‖x - z‖ := norm_sub_pos_iff.mpr hxz
    have hL_nonneg : 0 ≤ L := by
      have hle := (norm_nonneg (A x - A z)).trans (hA x z)
      exact nonneg_of_mul_nonneg_left hle hxz_pos
    have h1lamL : 0 < 1 + lam * L := by positivity
    have hmem : lam⁻¹ • S ∈ opAdd (ofFun A) R z := by
      rw [mem_opAdd_iff]
      refine ⟨A z, rfl, lam⁻¹ • ((x - lam • A x) - z), hR.sub_resolvent_mem hlam _, ?_⟩
      calc A z + lam⁻¹ • ((x - lam • A x) - z)
          = lam⁻¹ • (x - z) - (A x - A z) := by
            rw [show (x - lam • A x) - z = (x - z) - lam • A x by abel,
              smul_sub, inv_smul_smul₀ hlam.ne']
            abel
        _ = lam⁻¹ • S := by
            rw [hS_def, smul_sub lam⁻¹ (x - z) (lam • (A x - A z)), inv_smul_smul₀ hlam.ne']
    have hwm := hminty z (lam⁻¹ • S) hmem
    have hwm' : -(ρ / lam) * ‖S‖ ^ 2 ≤ ⟪S, z - xStar⟫_ℝ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), mul_pow,
        real_inner_smul_left] at hwm
      have hdiv : lam⁻¹ * (-(ρ / lam) * ‖S‖ ^ 2) ≤ lam⁻¹ * ⟪S, z - xStar⟫_ℝ := by
        calc lam⁻¹ * (-(ρ / lam) * ‖S‖ ^ 2) = -ρ * ((lam⁻¹) ^ 2 * ‖S‖ ^ 2) := by
              field_simp [hlam.ne']
          _ ≤ lam⁻¹ * ⟪S, z - xStar⟫_ℝ := hwm
      exact le_of_mul_le_mul_left hdiv (inv_pos.mpr hlam)
    have hS_norm : ‖S‖ ≤ (1 + lam * L) * ‖x - z‖ := by
      calc ‖S‖ = ‖(x - z) - lam • (A x - A z)‖ := by rw [hS_def]
        _ ≤ ‖x - z‖ + ‖lam • (A x - A z)‖ := norm_sub_le _ _
        _ = ‖x - z‖ + lam * ‖A x - A z‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
        _ ≤ ‖x - z‖ + lam * (L * ‖x - z‖) := by gcongr; exact hA x z
        _ = (1 + lam * L) * ‖x - z‖ := by ring
    have hS_sq : ‖S‖ ^ 2 ≤ (1 + lam * L) ^ 2 * ‖x - z‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg S) hS_norm 2
      rwa [mul_pow] at hsq
    have hS_xz : (1 - lam * L) * ‖x - z‖ ^ 2 ≤ ⟪S, x - z⟫_ℝ := by
      have hcs : ⟪A x - A z, x - z⟫_ℝ ≤ L * ‖x - z‖ ^ 2 :=
        (real_inner_le_norm _ _).trans <| by nlinarith [hA x z, norm_nonneg (x - z)]
      have hexp : ⟪S, x - z⟫_ℝ = ‖x - z‖ ^ 2 - lam * ⟪A x - A z, x - z⟫_ℝ := by
        rw [hS_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hexp]
      nlinarith [hlam.le]
    have hS_xz_div : (1 - lam * L) / (1 + lam * L) ^ 2 * ‖S‖ ^ 2 ≤ ⟪S, x - z⟫_ℝ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1lamL 2)]
      calc (1 - lam * L) * ‖S‖ ^ 2
          ≤ (1 - lam * L) * ((1 + lam * L) ^ 2 * ‖x - z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hS_sq (sub_nonneg.mpr hlamL)
        _ = ((1 - lam * L) * ‖x - z‖ ^ 2) * (1 + lam * L) ^ 2 := by ring
        _ ≤ ⟪S, x - z⟫_ℝ * (1 + lam * L) ^ 2 :=
            mul_le_mul_of_nonneg_right hS_xz (sq_nonneg _)
    have hsum_inner : ⟪S, x - xStar⟫_ℝ = ⟪S, x - z⟫_ℝ + ⟪S, z - xStar⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    change ((1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam) * ‖S‖ ^ 2 ≤ ⟪S, x - xStar⟫_ℝ
    rw [hsum_inner, sub_mul]
    linarith

/-- Lower endpoint $\underline{\lambda}(L, \rho) =
\frac{1 - 2 L \rho - \sqrt{1 - 8 L \rho}}{2 L (1 + L \rho)}$ for the weak-Minty FBFS step-size
interval. -/
noncomputable def fbfsLambdaMin (L ρ : ℝ) : ℝ :=
  (1 - 2 * L * ρ - Real.sqrt (1 - 8 * L * ρ)) / (2 * L * (1 + L * ρ))

/-- Upper endpoint $\overline{\lambda}(L, \rho) =
\frac{1 - 2 L \rho + \sqrt{1 - 8 L \rho}}{2 L (1 + L \rho)}$ for the weak-Minty FBFS step-size
interval. -/
noncomputable def fbfsLambdaMax (L ρ : ℝ) : ℝ :=
  (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ)) / (2 * L * (1 + L * ρ))

/-- Definitional unfolding of `fbfsLambdaMin`. -/
theorem fbfsLambdaMin_def (L ρ : ℝ) :
    fbfsLambdaMin L ρ = (1 - 2 * L * ρ - Real.sqrt (1 - 8 * L * ρ)) / (2 * L * (1 + L * ρ)) :=
  by rfl

/-- Definitional unfolding of `fbfsLambdaMax`. -/
theorem fbfsLambdaMax_def (L ρ : ℝ) :
    fbfsLambdaMax L ρ = (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ)) / (2 * L * (1 + L * ρ)) :=
  by rfl

/-- Positivity of the lower FBFS step-size endpoint when $L > 0$, $\rho > 0$, and
$8 L \rho \le 1$. -/
theorem fbfsLambdaMin_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (h8 : 8 * L * ρ ≤ 1) :
    0 < fbfsLambdaMin L ρ := by
  rw [fbfsLambdaMin_def]
  have hden : 0 < 2 * L * (1 + L * ρ) := by positivity
  refine div_pos (sub_pos.mpr ?_) hden
  have h1 : 0 < 1 - 2 * L * ρ := by linarith
  refine (Real.sqrt_lt' h1).mpr ?_
  have hLR : 0 < L * ρ := mul_pos hL hρ
  nlinarith

/-- Ordering $\underline{\lambda}(L, \rho) \le \overline{\lambda}(L, \rho)$ for $L > 0$ and
$\rho \ge 0$. -/
theorem fbfsLambdaMin_le_fbfsLambdaMax {L ρ : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) :
    fbfsLambdaMin L ρ ≤ fbfsLambdaMax L ρ := by
  rw [fbfsLambdaMin_def, fbfsLambdaMax_def]
  have hden : 0 < 2 * L * (1 + L * ρ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hden.le
  linarith [Real.sqrt_nonneg (1 - 8 * L * ρ)]

/-- Strict contractivity bound $\overline{\lambda}(L, \rho) L < 1$ when $L > 0$ and $\rho > 0$.
-/
theorem fbfsLambdaMax_mul_lt_one {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) :
    fbfsLambdaMax L ρ * L < 1 := by
  rw [fbfsLambdaMax_def]
  have hden : 0 < 2 * (1 + L * ρ) := by positivity
  have hmul : (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ)) / (2 * L * (1 + L * ρ)) * L =
      (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ)) / (2 * (1 + L * ρ)) := by
    field_simp [hL.ne']
  rw [hmul, div_lt_one hden]
  have hsqrt : Real.sqrt (1 - 8 * L * ρ) < 1 + 4 * L * ρ := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hLR : 0 < L * ρ := mul_pos hL hρ
    nlinarith
  linarith

/-- Nonnegativity of $\hat{\rho} = \frac{1 - \lambda L}{(1 + \lambda L)^2} - \frac{\rho}{\lambda}$
on the interval $\underline{\lambda}(L, \rho) \le \lambda \le \overline{\lambda}(L, \rho)$ when
$L > 0$, $\rho \ge 0$, $8 L \rho \le 1$, and $\lambda > 0$. -/
theorem fbfsRhoHat_nonneg {L ρ lam : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (h8 : 8 * L * ρ ≤ 1)
    (hlam : 0 < lam) (hmin : fbfsLambdaMin L ρ ≤ lam) (hmax : lam ≤ fbfsLambdaMax L ρ) :
    0 ≤ (1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam := by
  have h1lamL : 0 < 1 + lam * L := by positivity
  have hden : 0 < lam * (1 + lam * L) ^ 2 := by positivity
  have hrew : (1 - lam * L) / (1 + lam * L) ^ 2 - ρ / lam =
      (lam * (1 - lam * L) - ρ * (1 + lam * L) ^ 2) / (lam * (1 + lam * L) ^ 2) := by
    field_simp [hlam.ne', h1lamL.ne']
  rw [hrew]
  refine div_nonneg ?_ hden.le
  have ha : 0 < L * (1 + L * ρ) := by positivity
  have h1LR : 0 < 1 + L * ρ := by positivity
  have hsqrt_sq : Real.sqrt (1 - 8 * L * ρ) ^ 2 = 1 - 8 * L * ρ :=
    Real.sq_sqrt (sub_nonneg.mpr h8)
  have hquad : lam * (1 - lam * L) - ρ * (1 + lam * L) ^ 2 =
      L * (1 + L * ρ) * (lam - fbfsLambdaMin L ρ) * (fbfsLambdaMax L ρ - lam) := by
    have hsum_roots : fbfsLambdaMin L ρ + fbfsLambdaMax L ρ =
        (1 - 2 * L * ρ) / (L * (1 + L * ρ)) := by
      rw [fbfsLambdaMin_def, fbfsLambdaMax_def]
      field_simp [hL.ne', h1LR.ne']
      ring
    have hprod_roots : fbfsLambdaMin L ρ * fbfsLambdaMax L ρ = ρ / (L * (1 + L * ρ)) := by
      rw [fbfsLambdaMin_def, fbfsLambdaMax_def]
      have hdiff : (1 - 2 * L * ρ - Real.sqrt (1 - 8 * L * ρ)) *
          (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ)) = 4 * L * ρ * (1 + L * ρ) := by
        calc (1 - 2 * L * ρ - Real.sqrt (1 - 8 * L * ρ)) *
              (1 - 2 * L * ρ + Real.sqrt (1 - 8 * L * ρ))
            = (1 - 2 * L * ρ) ^ 2 - Real.sqrt (1 - 8 * L * ρ) ^ 2 := by ring
          _ = (1 - 2 * L * ρ) ^ 2 - (1 - 8 * L * ρ) := by rw [hsqrt_sq]
          _ = 4 * L * ρ * (1 + L * ρ) := by ring
      rw [div_mul_div_comm, hdiff]
      field_simp [hL.ne', h1LR.ne']
      ring
    calc lam * (1 - lam * L) - ρ * (1 + lam * L) ^ 2
        = -(L * (1 + L * ρ)) * lam ^ 2 + (1 - 2 * L * ρ) * lam - ρ := by ring
      _ = L * (1 + L * ρ) * (lam * ((1 - 2 * L * ρ) / (L * (1 + L * ρ))) - lam ^ 2 -
            ρ / (L * (1 + L * ρ))) := by field_simp [hL.ne', h1LR.ne']; ring
      _ = L * (1 + L * ρ) * (lam * (fbfsLambdaMin L ρ + fbfsLambdaMax L ρ) - lam ^ 2 -
            fbfsLambdaMin L ρ * fbfsLambdaMax L ρ) := by rw [hsum_roots, hprod_roots]
      _ = L * (1 + L * ρ) * (lam - fbfsLambdaMin L ρ) * (fbfsLambdaMax L ρ - lam) := by ring
  rw [hquad]
  exact mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hmin)) (sub_nonneg.mpr hmax)

end TsengFBFS

/-! ### Douglas-Rachford Splitting Operator -/

section DouglasRachford

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Douglas-Rachford splitting (DRS) operator
$G^\beta(u) = \beta^{-1}\bigl(J_{\beta R}(u) - J_{\beta A}(2 J_{\beta R}(u) - u)\bigr)$. -/
noncomputable def drOp (A R : H → Set H) (β : ℝ) (u : H) : H :=
  β⁻¹ • (resolvent R β u - resolvent A β (2 • resolvent R β u - u))

/-- Definitional unfolding of `drOp`. -/
theorem drOp_def (A R : H → Set H) (β : ℝ) :
    drOp A R β = fun u ↦ β⁻¹ • (resolvent R β u - resolvent A β (2 • resolvent R β u - u)) :=
  by rfl

/-- Pointwise evaluation formula for `drOp`. -/
@[simp, grind =]
theorem drOp_apply (A R : H → Set H) (β : ℝ) (u : H) :
    drOp A R β u = β⁻¹ • (resolvent R β u - resolvent A β (2 • resolvent R β u - u)) :=
  by rfl

/-- For maximally monotone $A, R$ on a Hilbert space and $\beta > 0$, `drOp A R β` is
$\beta$-cocoercive. -/
theorem isCocoercive_drOp [CompleteSpace H] {A R : H → Set H} (hA : IsMaximalMonotone A)
    (hR : IsMaximalMonotone R) {β : ℝ} (hβ : 0 < β) :
    IsCocoercive β (drOp A R β) := by
  have hRR : LipschitzWith 1 (fun u ↦ (2 : ℝ) • resolvent R β u - u) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
      (hR.isFirmlyNonexpansive_resolvent hβ)
  have hRA : LipschitzWith 1 (fun u ↦ (2 : ℝ) • resolvent A β u - u) :=
    isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
      (hA.isFirmlyNonexpansive_resolvent hβ)
  let S : H → H := fun u ↦ (2 : ℝ) • resolvent A β ((2 : ℝ) • resolvent R β u - u) -
    ((2 : ℝ) • resolvent R β u - u)
  have hS : LipschitzWith 1 (fun u ↦ -S u) := by
    simpa [S, Function.comp_def] using lipschitzWith_one_neg_id.comp (hRA.comp hRR)
  let T : H → H := fun u ↦ (1 / 2 : ℝ) • (u - S u)
  have hT_firm : IsFirmlyNonexpansive T := by
    rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
    have hcomp : (fun u ↦ (2 : ℝ) • T u - u) = fun u ↦ -S u := by
      ext u
      dsimp only [T]
      rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
      abel
    rwa [hcomp]
  have hT_coc : IsCocoercive 1 T := isFirmlyNonexpansive_iff_isCocoercive_one.mp hT_firm
  have h2 : ∀ z : H, (2 : ℕ) • z = (2 : ℝ) • z := fun z ↦ by rw [two_smul, two_smul]
  have hdr : ∀ u : H, drOp A R β u = β⁻¹ • T u := fun u ↦ by
    rw [drOp_apply]
    congr 1
    dsimp only [T, S]
    rw [h2 (resolvent R β u)]
    set w : H := (2 : ℝ) • resolvent R β u - u
    have hdiff : u - ((2 : ℝ) • resolvent A β w - w) =
        (2 : ℝ) • (resolvent R β u - resolvent A β w) := by
      rw [smul_sub]
      dsimp only [w]
      abel
    rw [hdiff, smul_smul]
    norm_num
  rw [isCocoercive_iff] at hT_coc ⊢
  intro x y
  rw [hdr x, hdr y, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), mul_pow,
    real_inner_smul_left]
  have hstep := hT_coc x y
  rw [one_mul] at hstep
  calc β * ((β⁻¹) ^ 2 * ‖T x - T y‖ ^ 2) = β⁻¹ * ‖T x - T y‖ ^ 2 := by field_simp [hβ.ne']
    _ ≤ β⁻¹ * ⟪T x - T y, x - y⟫_ℝ := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hβ.le)

/-- Zero-set equivalence for Douglas-Rachford splitting: $x^\star \in \mathrm{zer}(A + R)$ iff
there exists $u^\star$ with $G^\beta(u^\star) = 0$ and $x^\star = J_{\beta R}(u^\star)$. -/
theorem mem_zeroSet_add_iff_drOp [CompleteSpace H] {A R : H → Set H} (hA : IsMaximalMonotone A)
    (hR : IsMaximalMonotone R) {β : ℝ} (hβ : 0 < β) (xStar : H) :
    xStar ∈ zeroSet (opAdd A R) ↔
      ∃ uStar : H, drOp A R β uStar = 0 ∧ xStar = resolvent R β uStar := by
  constructor
  · intro hx
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
    obtain ⟨a, ha, r, hr, har⟩ := hx
    let uStar : H := xStar + β • r
    have hRu : xStar = resolvent R β uStar := (hR.eq_resolvent_iff hβ).mpr ⟨r, hr, rfl⟩
    have h2u : 2 • resolvent R β uStar - uStar = xStar + β • a := by
      have ha_neg : a = -r := eq_neg_of_add_eq_zero_left har
      rw [← hRu, two_smul, ha_neg, smul_neg]
      dsimp only [uStar]
      abel
    have hAu : xStar = resolvent A β (2 • resolvent R β uStar - uStar) := by
      rw [h2u]
      exact (hA.eq_resolvent_iff hβ).mpr ⟨a, ha, rfl⟩
    refine ⟨uStar, ?_, hRu⟩
    rw [drOp_apply, ← hAu, ← hRu, sub_self, smul_zero]
  · rintro ⟨uStar, hG, hRu⟩
    rw [drOp_apply, smul_eq_zero] at hG
    have hdiff : resolvent R β uStar = resolvent A β (2 • resolvent R β uStar - uStar) :=
      sub_eq_zero.mp (hG.resolve_left (inv_ne_zero hβ.ne'))
    have hAu : xStar = resolvent A β (2 • xStar - uStar) := by
      rw [hRu]; exact hdiff
    have hr_mem : β⁻¹ • (uStar - xStar) ∈ R xStar := by
      rw [hRu]; exact hR.sub_resolvent_mem hβ uStar
    have ha_mem : β⁻¹ • (xStar - uStar) ∈ A xStar := by
      have hmem := ((hA.eq_resolvent_iff_mem hβ).mp hAu)
      have h2x : (2 • xStar - uStar) - xStar = xStar - uStar := by rw [two_smul]; abel
      rwa [h2x] at hmem
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨β⁻¹ • (xStar - uStar), ha_mem, β⁻¹ • (uStar - xStar), hr_mem, ?_⟩
    rw [← smul_add, sub_add_sub_cancel', sub_self, smul_zero]

/-- Coordinatewise resolvent formula for `prodOp A` on `PiLp 2`. -/
theorem resolvent_prodOp_apply [CompleteSpace H] {ι : Type*} [Finite ι] {A : ι → H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) {β : ℝ} (hβ : 0 < β)
    (u : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    resolvent (prodOp A) β u i = resolvent (A i) β (u i) := by
  have : Fintype ι := Fintype.ofFinite ι
  let x : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (fun j ↦ resolvent (A j) β (u j))
  have hx : x = resolvent (prodOp A) β u := by
    rw [(IsMaximalMonotone.prodOp hA).eq_resolvent_iff_mem hβ, mem_prodOp_iff]
    intro j
    simpa [x, PiLp.smul_apply, PiLp.sub_apply] using (hA j).sub_resolvent_mem hβ (u j)
  simpa [x] using congrFun (congrArg WithLp.ofLp hx.symm) i

/-- Coordinate formula for the federated Douglas-Rachford operator `drOp (prodOp A) (liftedR B) β`.
-/
theorem drOp_fed_apply [CompleteSpace H] {n : ℕ} [NeZero n] {A : Fin n → H → Set H}
    {B : H → Set H} (hA : ∀ i, IsMaximalMonotone (A i)) (hB : IsMaximalMonotone B)
    {β : ℝ} (hβ : 0 < β) (u : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    drOp (prodOp A) (liftedR B) β u i =
      β⁻¹ • (resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) -
        resolvent (A i) β (2 • resolvent B β ((n : ℝ)⁻¹ • ∑ j : Fin n, u j) - u i)) := by
  rw [drOp_apply, PiLp.smul_apply, PiLp.sub_apply, resolvent_liftedR_eq hB hβ u,
    resolvent_prodOp_apply hA hβ, constVec_apply, PiLp.sub_apply, PiLp.smul_apply, constVec_apply]

/-- Coordinate formula for the block-separable Douglas-Rachford operator
`drOp (prodOp A) B β` on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem drOp_prodOp_apply [CompleteSpace H] {ι : Type*} [Fintype ι] {A : ι → H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (B : PiLp 2 (fun _ : ι ↦ H) → Set (PiLp 2 (fun _ : ι ↦ H)))
    {β : ℝ} (hβ : 0 < β) (u : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    drOp (prodOp A) B β u i =
      β⁻¹ • (resolvent B β u i - resolvent (A i) β (2 • resolvent B β u i - u i)) := by
  rw [drOp_apply, PiLp.smul_apply, PiLp.sub_apply, resolvent_prodOp_apply hA hβ,
    PiLp.sub_apply, PiLp.smul_apply]

end DouglasRachford

/-! ### Fixed-Point Residual Characterizations -/

section FixedPointResidual

/-- Fixed-point characterization via the residual map $G(x) = x - Tx$:
$Tx^\star = x^\star$ iff $x^\star - Tx^\star = 0$. -/
theorem isFixedPt_iff_sub_eq_zero {E : Type*} [AddCommGroup E] (T : E → E) (xStar : E) :
    Function.IsFixedPt T xStar ↔ (fun x ↦ x - T x) xStar = 0 :=
  eq_comm.trans sub_eq_zero.symm

/-- On a real inner product space, $I - T$ is $1$-cocoercive if and only if $T$ is firmly
nonexpansive (cf. ). -/
theorem isCocoercive_one_sub_iff_isFirmlyNonexpansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H → H) :
    IsCocoercive 1 (fun x ↦ x - T x) ↔ IsFirmlyNonexpansive T :=
  isFirmlyNonexpansive_iff_isCocoercive_one.symm.trans isFirmlyNonexpansive_sub_id_iff

/-- On a real inner product space, $I - T$ is $(1/2)$-cocoercive if and only if $T$ is
nonexpansive (`LipschitzWith 1 T`). -/
theorem isCocoercive_half_sub_iff_lipschitzWith_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H → H) :
    IsCocoercive (1 / 2 : ℝ) (fun x ↦ x - T x) ↔ LipschitzWith 1 T := by
  rw [isCocoercive_iff, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : T x - T y = (x - y) - ((x - T x) - (y - T y)) := by abel
  have hexp :
      ‖(x - y) - ((x - T x) - (y - T y))‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * ⟪(x - T x) - (y - T y), x - y⟫_ℝ +
          ‖(x - T x) - (y - T y)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsq_iff : ‖T x - T y‖ ≤ ‖x - y‖ ↔ ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs⟩
  rw [hsq_iff, hsub, hexp]
  constructor <;> intro h <;> linarith

/-- If $T$ is $L$-Lipschitz, then $I - T$ is $(1 + L)$-Lipschitz. -/
theorem norm_sub_id_sub_le {E : Type*} [SeminormedAddCommGroup E] {T : E → E} {L : ℝ}
    (hT : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖(x - T x) - (y - T y)‖ ≤ (1 + L) * ‖x - y‖ := by
  have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  calc ‖(x - T x) - (y - T y)‖ = ‖(x - y) - (T x - T y)‖ := by rw [hsub]
    _ ≤ ‖x - y‖ + ‖T x - T y‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + L * ‖x - y‖ := add_le_add_right (hT x y) _
    _ = (1 + L) * ‖x - y‖ := by ring

end FixedPointResidual

/-! ### Forward-Backward Splitting Operator -/

section ForwardBackwardSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The forward-backward splitting (FBS) residual operator
$G^\lambda(x) = \lambda^{-1}\bigl(x - J_{\lambda A}(x - \lambda Bx)\bigr)$. -/
noncomputable def fbsOp (A : H → Set H) (B : H → H) (lam : ℝ) (x : H) : H :=
  lam⁻¹ • (x - resolvent A lam (x - lam • B x))

/-- Definitional unfolding of `fbsOp`. -/
theorem fbsOp_def (A : H → Set H) (B : H → H) (lam : ℝ) :
    fbsOp A B lam = fun x ↦ lam⁻¹ • (x - resolvent A lam (x - lam • B x)) :=
  by rfl

/-- Pointwise evaluation formula for `fbsOp`. -/
@[simp, grind =]
theorem fbsOp_apply (A : H → Set H) (B : H → H) (lam : ℝ) (x : H) :
    fbsOp A B lam x = lam⁻¹ • (x - resolvent A lam (x - lam • B x)) :=
  by rfl

/-- Zero-set equivalence for forward-backward splitting: when $A$ is maximally monotone and
$\lambda > 0$, $x^\star \in \mathrm{zer}(A + B)$ iff `fbsOp A B lam xStar = 0`. -/
theorem fbsOp_eq_zero_iff [CompleteSpace H] {A : H → Set H} {B : H → H} {lam : ℝ}
    (hA : IsMaximalMonotone A) (hlam : 0 < lam) (xStar : H) :
    xStar ∈ zeroSet (opAdd A (ofFun B)) ↔ fbsOp A B lam xStar = 0 := by
  have hres : xStar = resolvent A lam (xStar - lam • B xStar) ↔ -B xStar ∈ A xStar := by
    rw [hA.eq_resolvent_iff_mem hlam]
    have hdiff : (xStar - lam • B xStar) - xStar = lam • (-B xStar) := by
      rw [smul_neg]
      abel
    rw [hdiff, inv_smul_smul₀ hlam.ne']
  constructor
  · intro hx
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    rw [mem_ofFun_iff] at hb
    have ha_neg : a = -B xStar := by rw [← hb]; exact eq_neg_of_add_eq_zero_left hab
    have hfix : xStar = resolvent A lam (xStar - lam • B xStar) :=
      hres.mpr (ha_neg ▸ ha)
    rw [fbsOp_apply, ← hfix, sub_self, smul_zero]
  · intro hG
    rw [fbsOp_apply, smul_eq_zero] at hG
    have hfix : xStar = resolvent A lam (xStar - lam • B xStar) :=
      sub_eq_zero.mp (hG.resolve_left (inv_ne_zero hlam.ne'))
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨-B xStar, hres.mp hfix, B xStar, rfl, neg_add_cancel _⟩

/-- Cocoercivity of the forward-backward splitting operator:
if $A$ is maximally monotone, $B$ is $\beta$-cocoercive with $\beta > 0$, and $\lambda > 0$, then
`fbsOp A B lam` is $\frac{\lambda(4\beta - \lambda)}{4\beta}$-cocoercive (with strictly positive
constant whenever $0 < \lambda < 4\beta$). -/
theorem isCocoercive_fbsOp [CompleteSpace H] {A : H → Set H} {B : H → H} {β lam : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsCocoercive β B) (hβ : 0 < β) (hlam : 0 < lam) :
    IsCocoercive (lam * (4 * β - lam) / (4 * β)) (fbsOp A B lam) := by
  rw [isCocoercive_iff] at hB ⊢
  intro x y
  let ux : H := resolvent A lam (x - lam • B x)
  let uy : H := resolvent A lam (y - lam • B y)
  let Gx : H := fbsOp A B lam x
  let Gy : H := fbsOp A B lam y
  have hx_ux : x - ux = lam • Gx := by
    dsimp only [Gx, fbsOp]
    rw [smul_inv_smul₀ hlam.ne']
  have hy_uy : y - uy = lam • Gy := by
    dsimp only [Gy, fbsOp]
    rw [smul_inv_smul₀ hlam.ne']
  have hmem_x : Gx - B x ∈ A ux := by
    have hsub : lam⁻¹ • ((x - lam • B x) - ux) = Gx - B x := by
      rw [show (x - lam • B x) - ux = (x - ux) - lam • B x by abel, smul_sub,
        inv_smul_smul₀ hlam.ne']
      rfl
    exact hsub ▸ hA.sub_resolvent_mem hlam (x - lam • B x)
  have hmem_y : Gy - B y ∈ A uy := by
    have hsub : lam⁻¹ • ((y - lam • B y) - uy) = Gy - B y := by
      rw [show (y - lam • B y) - uy = (y - uy) - lam • B y by abel, smul_sub,
        inv_smul_smul₀ hlam.ne']
      rfl
    exact hsub ▸ hA.sub_resolvent_mem hlam (y - lam • B y)
  have hmono := hA.isSetMonotone hmem_x hmem_y
  have hux_sub : ux - uy = (x - y) - lam • (Gx - Gy) := by
    calc ux - uy = (x - (x - ux)) - (y - (y - uy)) := by abel
      _ = (x - y) - ((x - ux) - (y - uy)) := by abel
      _ = (x - y) - lam • (Gx - Gy) := by rw [hx_ux, hy_uy, smul_sub]
  have hG_sub : (Gx - B x) - (Gy - B y) = (Gx - Gy) - (B x - B y) := by abel
  rw [hux_sub, hG_sub, inner_sub_left, real_inner_smul_left, inner_sub_right (x - y),
    inner_sub_right (Gx - Gy), real_inner_self_eq_norm_sq,
    real_inner_comm (Gx - Gy) (x - y), real_inner_comm (B x - B y) (x - y)] at hmono
  have hBxy := hB x y
  have hcomb : lam * ‖Gx - Gy‖ ^ 2 + β * ‖B x - B y‖ ^ 2 - lam * ⟪Gx - Gy, B x - B y⟫_ℝ ≤
      ⟪Gx - Gy, x - y⟫_ℝ := by
    linarith
  have hsq : 0 ≤ ‖lam • (Gx - Gy) - (2 * β) • (B x - B y)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right] at hsq
  have h4β : 0 < 4 * β := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h4β]
  change lam * (4 * β - lam) * ‖Gx - Gy‖ ^ 2 ≤ ⟪Gx - Gy, x - y⟫_ℝ * (4 * β)
  nlinarith

/-- Coordinate formula for `fbsOp (prodOp A) B lam` on `PiLp 2 (fun _ : ι ↦ H)`. -/
theorem fbsOp_prodOp_apply [CompleteSpace H] {ι : Type*} [Fintype ι] {A : ι → H → Set H}
    (hA : ∀ i, IsMaximalMonotone (A i)) (B : PiLp 2 (fun _ : ι ↦ H) → PiLp 2 (fun _ : ι ↦ H))
    {lam : ℝ} (hlam : 0 < lam) (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    fbsOp (prodOp A) B lam x i =
      lam⁻¹ • (x i - resolvent (A i) lam (x i - lam • B x i)) := by
  rw [fbsOp_apply, PiLp.smul_apply, PiLp.sub_apply, resolvent_prodOp_apply hA hlam,
    PiLp.sub_apply, PiLp.smul_apply]

end ForwardBackwardSplitting

end Papers.arxiv_2301_03113
