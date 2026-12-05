module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Rev
import Mathlib.GroupTheory.Perm.Fin

/-!
# Non-Commutative Product Reorganization and Order-Averaged Potential

This module formalizes the permutation-averaged discretization analysis from Pierfrancesco
Beneventano, *"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`,
Equation `eq:prod_hess` and Proposition `theo:SGD_effect_exp_fixed_batches`):

- `sgdLinApprox_eq_prod_hess` and `sgdQuadPart_shuffle_eq_prod_hess`: exact non-commutative
  product reorganization of `shuffleExpectation k (sgdLinApprox L η (B ∘ σ) θ)` (`eq:prod_hess`),
- `shuffleQuadEnergy`, `shufflePotential`, `paperRegularizer`: order-averaged potential energy,
- `shuffle_sgdEpoch_sub_gdEpoch_quadratic` and `shuffle_sgdEpoch_sub_gdEpoch_approx`: repaired
  gradient theorems with sign `+ gradient (shufflePotential L η D B) θ`,
- `theo_SGD_effect_exp_fixed_batches_counterexample`: compiling 1D quadratic counterexample
  refuting the unadjusted `-η ∇ Regularizer` sign and missing `1/2` factor.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

section ShuffleHelpers

/-- Uniform permutation expectation of a constant equals that constant. -/
theorem shuffleExpectation_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (c : V) : shuffleExpectation k (fun _ => c) = c := by
  rw [shuffleExpectation_def, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'), one_smul]

/-- Additivity of uniform permutation expectation. -/
theorem shuffleExpectation_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (F G : Equiv.Perm (Fin k) → V) :
    shuffleExpectation k (fun σ => F σ + G σ) =
      shuffleExpectation k F + shuffleExpectation k G := by
  simp only [shuffleExpectation_def, Finset.sum_add_distrib, smul_add]

/-- Uniform permutation expectation distributes over subtraction. -/
theorem shuffleExpectation_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (F G : Equiv.Perm (Fin k) → V) :
    shuffleExpectation k (fun σ => F σ - G σ) =
      shuffleExpectation k F - shuffleExpectation k G := by
  simp only [shuffleExpectation_def, Finset.sum_sub_distrib, smul_sub]

/-- Scalar homogeneity of uniform permutation expectation. -/
theorem shuffleExpectation_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (a : ℝ) (F : Equiv.Perm (Fin k) → V) :
    shuffleExpectation k (fun σ => a • F σ) = a • shuffleExpectation k F := by
  rw [shuffleExpectation_def, shuffleExpectation_def, ← Finset.smul_sum, smul_comm]

/-- Continuous linear maps commute with uniform permutation expectation. -/
theorem shuffleExpectation_clm_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (k : ℕ) (F : Equiv.Perm (Fin k) → V) :
    T (shuffleExpectation k F) = shuffleExpectation k (fun σ => T (F σ)) := by
  simp [shuffleExpectation_def, map_smul, map_sum]

end ShuffleHelpers

/-! ### Non-commutative product formula (`eq:prod_hess`) -/

section ProdHess

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem hessNegProd_snoc (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z)
    (Bn : Finset Z) (θ : E) {a b : ℕ} (hb : b ≤ k) :
    hessNegProd L η (Fin.snoc B Bn) θ a b = hessNegProd L η B θ a b := by
  induction b with
  | zero =>
    rw [hessNegProd_of_le L η (Fin.snoc B Bn) θ (Nat.zero_le _),
      hessNegProd_of_le L η B θ (Nat.zero_le _)]
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [hessNegProd_succ L η (Fin.snoc B Bn) θ hab (by omega),
        hessNegProd_succ L η B θ hab (by omega), ih (by omega),
        show (⟨b, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨b, by omega⟩ from rfl, Fin.snoc_castSucc]
    · rw [hessNegProd_of_le L η (Fin.snoc B Bn) θ (by omega),
        hessNegProd_of_le L η B θ (by omega)]

private theorem hessNegProd_congr_lt (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    {B₁ B₂ : Fin k → Finset Z} (θ : E) (a : ℕ) :
    ∀ {b : ℕ}, (∀ h : Fin k, h.1 < b → B₁ h = B₂ h) →
      hessNegProd L η B₁ θ a b = hessNegProd L η B₂ θ a b
  | 0, _ => rfl
  | b + 1, hB => by
    by_cases hab : a ≤ b
    · by_cases hbk : b < k
      · rw [hessNegProd_succ L η B₁ θ hab hbk, hessNegProd_succ L η B₂ θ hab hbk,
          hB ⟨b, hbk⟩ (Nat.lt_succ_self b),
          hessNegProd_congr_lt L η θ a (fun h hh => hB h (Nat.lt_succ_of_lt hh))]
      · rw [hessNegProd_def L η B₁, hessNegProd_def L η B₂]
        simp [hab, hbk, hessNegProd_congr_lt L η θ a (fun h hh => hB h (Nat.lt_succ_of_lt hh))]
    · rw [hessNegProd_of_le L η B₁ θ (by omega), hessNegProd_of_le L η B₂ θ (by omega)]

private theorem shuffleExpectation_mulRight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℕ) (τ : Equiv.Perm (Fin k)) (F : Equiv.Perm (Fin k) → V) :
    shuffleExpectation k (fun σ => F (σ * τ)) = shuffleExpectation k F := by
  simp only [shuffleExpectation_def]; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

private theorem shuffleExpectation_eval_at {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : 0 < k) (f : Fin k → V) (i₀ : Fin k) :
    shuffleExpectation k (fun σ => f (σ i₀)) = (k : ℝ)⁻¹ • ∑ i : Fin k, f i := by
  have hconst : ∀ j : Fin k, ∑ σ : Equiv.Perm (Fin k), f (σ j) =
      ∑ σ : Equiv.Perm (Fin k), f (σ i₀) := fun j =>
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j i₀)) _ _ fun σ => by
      simp [Equiv.Perm.mul_apply]
  have heq : (k : ℝ) • ∑ σ : Equiv.Perm (Fin k), f (σ i₀) =
      (Nat.factorial k : ℝ) • ∑ i : Fin k, f i := by
    calc (k : ℝ) • ∑ σ : Equiv.Perm (Fin k), f (σ i₀)
        = ∑ j : Fin k, ∑ σ : Equiv.Perm (Fin k), f (σ j) := by
          rw [Finset.sum_congr rfl fun j _ => hconst j, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      _ = (Nat.factorial k : ℝ) • ∑ i : Fin k, f i := by
          rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => Fintype.sum_equiv σ _ _ fun _ => rfl,
            Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [shuffleExpectation_def, ← one_smul ℝ (∑ σ : Equiv.Perm (Fin k), f (σ i₀)),
    ← inv_mul_cancel₀ hk0, ← smul_smul, heq, smul_smul, smul_smul]; congr 1; field_simp

private theorem shuffleExpectation_succ_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (F : Equiv.Perm (Fin (n + 2)) → V) :
    shuffleExpectation (n + 2) F = (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), shuffleExpectation (n + 1)
      (fun τ => F (Equiv.Perm.decomposeFin'.symm (j, τ) * finRotate (n + 2))) := by
  let Φ : Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
    Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight (finRotate (n + 2)))
  rw [shuffleExpectation_def, ← Fintype.sum_equiv Φ (fun p => F (Φ p)) F (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [shuffleExpectation_def, ← Finset.smul_sum, smul_smul, Φ, Equiv.trans_apply,
    Equiv.coe_mulRight]
  congr 1; rw [Nat.factorial_succ]; push_cast; rw [mul_inv]; ring

private theorem comp_decomposeFin'_mul_rotate {α : Type*} {n : ℕ} (B : Fin (n + 2) → α)
    (j : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    B ∘ ⇑(Equiv.Perm.decomposeFin'.symm (j, τ) * finRotate (n + 2)) =
      Fin.snoc ((B ∘ j.succAbove) ∘ τ) (B j) := by
  funext i; refine Fin.lastCases (by simp [Equiv.Perm.decomposeFin'_symm]) (fun r => ?_) i
  rw [Function.comp_apply, Equiv.Perm.mul_apply,
    show finRotate (n + 2) r.castSucc = r.succ from Fin.ext (by simp),
    Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_succ, Fin.snoc_castSucc]; rfl

/-- Reorganized non-commutative product formula (`eq:prod_hess`) for `sgdLinApprox`:
`E_σ[sgdLinApprox (B ∘ σ)] =`
`- ∑_{m=1}^k C(k,m) E_σ[(∏_{j=1}^{m-1} (-η ∇²L(B_{σ j}))) (η ∇L(B_{σ 0}))]`. -/
theorem sgdLinApprox_eq_prod_hess (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    shuffleExpectation k (fun σ => sgdLinApprox L η (B ∘ σ) θ) =
      - ∑ m ∈ Finset.Icc 1 k, (Nat.choose k m : ℝ) • shuffleExpectation k (fun σ =>
        if hk : 0 < k then
          hessNegProd L η (B ∘ σ) θ 1 m (η • gradient (batchLoss L (B (σ ⟨0, hk⟩))) θ)
        else 0) := by
  induction k with
  | zero => simp [sgdLinApprox_def, shuffleExpectation_const]
  | succ n ih =>
    cases n with
    | zero =>
      have hσ0 : ∀ (σ : Equiv.Perm (Fin 1)) (i : Fin 1), σ i = 0 :=
        fun _ _ => Subsingleton.elim _ _
      simp [Finset.Icc_self, hσ0, hessNegProd_self, shuffleExpectation_const,
        sgdLinApprox_eq_add_quadPart, sgdQuadPart_def, neg_smul]
    | succ n =>
      let gB : Fin (n + 2) → E := fun j => η • gradient (batchLoss L (B j)) θ
      let HB : Fin (n + 2) → (E →L[ℝ] E) := fun j => -η • hessianOperator (batchLoss L (B j)) θ
      let F : ℕ → Fin (n + 2) → E := fun m j => shuffleExpectation (n + 1) fun τ =>
        hessNegProd L η ((B ∘ j.succAbove) ∘ τ) θ 1 m (gB (j.succAbove (τ 0)))
      let W : ℕ → E := fun m => shuffleExpectation (n + 2) fun σ =>
        hessNegProd L η (B ∘ σ) θ 1 m (gB (σ 0))
      have hW_same : ∀ m ∈ Finset.Icc 1 (n + 1),
          (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), F m j = W m := fun m hm => by
        dsimp only [F, W]; rw [shuffleExpectation_succ_succ]; congr 1
        refine Finset.sum_congr rfl fun j _ =>
          congrArg (shuffleExpectation (n + 1)) (funext fun τ => ?_)
        rw [comp_decomposeFin'_mul_rotate B j τ,
          hessNegProd_snoc _ _ _ _ _ (Finset.mem_Icc.mp hm).2]; rfl
      have hW_step : ∀ m ∈ Finset.Icc 1 (n + 1),
          (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), HB j (F m j) = W (m + 1) := fun m hm => by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmle : m ≤ n + 1 := (Finset.mem_Icc.mp hm).2
        let π : Equiv.Perm (Fin (n + 2)) := Equiv.swap ⟨m, by omega⟩ (Fin.last (n + 1))
        have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne
          (mt (congrArg Fin.val) (by simp; omega)) (mt (congrArg Fin.val) (by simp))
        have hπlt : ∀ h : Fin (n + 2), h.1 < m → π h = h := fun h hh =>
          Equiv.swap_apply_of_ne_of_ne (mt (congrArg Fin.val) (by simp; omega))
            (mt (congrArg Fin.val) (by simp; omega))
        dsimp only [F, HB, W]; rw [← shuffleExpectation_mulRight (n + 2) π,
          shuffleExpectation_succ_succ]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [shuffleExpectation_clm_apply]
        refine congrArg (shuffleExpectation (n + 1)) (funext fun τ => ?_)
        let σ := Equiv.Perm.decomposeFin'.symm (j, τ) * finRotate (n + 2)
        have hBσ : B ∘ σ = Fin.snoc ((B ∘ j.succAbove) ∘ τ) (B j) :=
          comp_decomposeFin'_mul_rotate B j τ
        have hzero : (σ * π) 0 = j.succAbove (τ 0) := by
          rw [Equiv.Perm.mul_apply, hπ0]
          change (Equiv.Perm.decomposeFin'.symm (j, τ) * finRotate (n + 2))
            (0 : Fin (n + 1)).castSucc = _
          rw [Equiv.Perm.mul_apply, show finRotate (n + 2) (0 : Fin (n + 1)).castSucc =
            (0 : Fin (n + 1)).succ from Fin.ext (by simp),
            Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_succ]
        have hprod : hessNegProd L η (B ∘ ⇑(σ * π)) θ 1 (m + 1) =
            (-η • hessianOperator (batchLoss L (B j)) θ).comp
              (hessNegProd L η ((B ∘ j.succAbove) ∘ τ) θ 1 m) := by
          rw [hessNegProd_succ _ _ _ _ hm1 (by omega)]
          have h1 : (B ∘ ⇑(σ * π)) ⟨m, by omega⟩ = B j := by
            rw [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              ← show (B ∘ σ) (Fin.last (n + 1)) = B j by rw [hBσ, Fin.snoc_last]]; rfl
          have h2 : hessNegProd L η (B ∘ ⇑(σ * π)) θ 1 m =
              hessNegProd L η ((B ∘ j.succAbove) ∘ τ) θ 1 m := by
            rw [← hessNegProd_snoc L η ((B ∘ j.succAbove) ∘ τ) (B j) θ hmle, ← hBσ]
            exact hessNegProd_congr_lt L η θ 1 fun h hh => by
              rw [Function.comp_apply, Equiv.Perm.mul_apply, hπlt h hh]; rfl
          rw [h1, h2]
        rw [hprod, ContinuousLinearMap.comp_apply, show (σ * π) 0 = j.succAbove (τ 0) from hzero]
      have hW_one : (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), gB j = W 1 := by
        simpa [W, gB, hessNegProd_self, show (n + 1 + 1 : ℝ) = n + 2 by ring] using
          (shuffleExpectation_eval_at (Nat.succ_pos (n + 1)) gB 0).symm
      let S₀ : Fin (n + 2) → E := fun j =>
        ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • F m j
      have hinner : ∀ j : Fin (n + 2), shuffleExpectation (n + 1) (fun τ =>
          sgdLinApprox L η (B ∘ ⇑(Equiv.Perm.decomposeFin'.symm (j, τ) * finRotate (n + 2))) θ) =
          -(S₀ j + HB j (S₀ j) + gB j) := fun j => by
        have hS : shuffleExpectation (n + 1)
            (fun τ => sgdLinApprox L η ((B ∘ j.succAbove) ∘ τ) θ) = -S₀ j := by
          have := ih (B ∘ j.succAbove)
          simp only [Nat.succ_pos n, ↓reduceDIte, Fin.mk_zero, Function.comp_apply] at this
          exact this
        simp_rw [comp_decomposeFin'_mul_rotate, sgdLinApprox_snoc, shuffleExpectation_sub,
          shuffleExpectation_const, ← shuffleExpectation_clm_apply, hS]
        rw [map_neg, sub_apply, one_apply_eq_self, smul_apply]
        dsimp only [HB, gB]; rw [neg_smul, neg_apply, smul_apply]; abel
      have hs1 : (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), S₀ j =
          ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W m := by
        simp_rw [S₀]; rw [Finset.sum_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m hm => by rw [← Finset.smul_sum, smul_comm, ← hW_same m hm]
      have hs2 : (n + 2 : ℝ)⁻¹ • ∑ j : Fin (n + 2), HB j (S₀ j) =
          ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W (m + 1) := by
        have hstep : ∀ j, HB j (S₀ j) = ∑ m ∈ Finset.Icc 1 (n + 1),
            (Nat.choose (n + 1) m : ℝ) • HB j (F m j) := fun j => by
          dsimp only [S₀]; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
        simp_rw [hstep]; rw [Finset.sum_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m hm => by rw [← Finset.smul_sum, smul_comm, ← hW_step m hm]
      have hpascal : ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W m +
          ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W (m + 1) + W 1 =
          ∑ m ∈ Finset.Icc 1 (n + 2), (Nat.choose (n + 2) m : ℝ) • W m := by
        have h1 : ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W m =
            ∑ m ∈ Finset.Icc 1 (n + 2), (Nat.choose (n + 1) m : ℝ) • W m := by
          rw [show Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) from by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
            zero_smul, zero_add]
        have hshift : ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W (m + 1) =
            ∑ m ∈ Finset.Icc 2 (n + 2), (Nat.choose (n + 1) (m - 1) : ℝ) • W m :=
          Finset.sum_bij (fun m _ => m + 1)
            (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega),
              by have := Finset.mem_Icc.mp hm; omega⟩) (fun _ _ => rfl)
        have h2 : ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (n + 1) m : ℝ) • W (m + 1) + W 1 =
            ∑ m ∈ Finset.Icc 1 (n + 2), (Nat.choose (n + 1) (m - 1) : ℝ) • W m := by
          rw [hshift, show Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) from by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]; simp [Nat.choose_zero_right, add_comm]
        rw [h1, add_assoc, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hm).1
        rw [add_comm 1 m', Nat.add_sub_cancel, ← add_smul, ← Nat.cast_add,
          add_comm (Nat.choose (n + 1) (m' + 1)), Nat.choose_succ_succ' (n + 1) m']
      rw [shuffleExpectation_succ_succ, Finset.sum_congr rfl fun j _ => hinner j,
        Finset.sum_neg_distrib, smul_neg, Finset.sum_add_distrib, Finset.sum_add_distrib,
        smul_add, smul_add, hs1, hs2, hW_one, hpascal]; simp [W, gB]

/-- Reorganized non-commutative product formula (`eq:prod_hess`) for the permutation-averaged
second-and-higher-order term `sgdQuadPart`. -/
theorem sgdQuadPart_shuffle_eq_prod_hess (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    shuffleExpectation k (fun σ => sgdQuadPart L η (B ∘ σ) θ) =
      - ∑ m ∈ Finset.Icc 2 k, (Nat.choose k m : ℝ) • shuffleExpectation k (fun σ =>
        if hk : 0 < k then
          hessNegProd L η (B ∘ σ) θ 1 m (η • gradient (batchLoss L (B (σ ⟨0, hk⟩))) θ)
        else 0) := by
  by_cases hk : k = 0
  · subst hk; simp [sgdQuadPart_def, shuffleExpectation_const]
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hfirst : shuffleExpectation k (fun σ => -η • ∑ i : Fin k,
        gradient (batchLoss L ((B ∘ σ) i)) θ) = -(Nat.choose k 1 : ℝ) • shuffleExpectation k
        (fun σ => hessNegProd L η (B ∘ σ) θ 1 1
          (η • gradient (batchLoss L (B (σ ⟨0, hk0⟩))) θ)) := by
      simp_rw [fun σ : Equiv.Perm (Fin k) => Fintype.sum_equiv σ
        (fun i => gradient (batchLoss L ((B ∘ σ) i)) θ) (fun i => gradient (batchLoss L (B i)) θ)
        fun _ => rfl, shuffleExpectation_const, hessNegProd_self, one_apply_eq_self,
        Nat.choose_one_right, shuffleExpectation_smul,
        shuffleExpectation_eval_at hk0 (fun i => gradient (batchLoss L (B i)) θ) ⟨0, hk0⟩,
        smul_smul]
      congr 1; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'; field_simp
    simp_rw [fun σ : Equiv.Perm (Fin k) => show sgdQuadPart L η (B ∘ σ) θ =
      sgdLinApprox L η (B ∘ σ) θ - -η • ∑ i : Fin k, gradient (batchLoss L ((B ∘ σ) i)) θ by
        rw [sgdLinApprox_eq_add_quadPart]; abel]
    rw [shuffleExpectation_sub, sgdLinApprox_eq_prod_hess, hfirst,
      show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) from by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    simp only [hk0, ↓reduceDIte, neg_smul, neg_add, sub_neg_eq_add]; abel

end ProdHess

/-! ### Order-averaged potential (`theo:SGD_effect_exp_fixed_batches`) -/

section OrderPotential

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Order-averaged quadratic energy
`(1/2) η² E_σ[∑_{i < j} ⟪∇L(B_{σ j}), P_{σ,i+1,j} ∇L(B_{σ i})⟫]`. -/
def shuffleQuadEnergy (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) : ℝ :=
  (2 : ℝ)⁻¹ * η ^ 2 * shuffleExpectation k (fun σ => ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
    ⟪gradient (batchLoss L (B (σ j))) θ,
      hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)⟫)

/-- Defining formula for `shuffleQuadEnergy`. -/
theorem shuffleQuadEnergy_def (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) :
    shuffleQuadEnergy L η B θ =
      (2 : ℝ)⁻¹ * η ^ 2 * shuffleExpectation k (fun σ => ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
        ⟪gradient (batchLoss L (B (σ j))) θ,
          hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)⟫) := rfl

/-- Exact order-averaged quadratic potential relative to full-batch `D`. -/
def shufflePotential (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) : ℝ :=
  shuffleQuadEnergy L η B θ - shuffleQuadEnergy L η (fun _ : Fin k => D) θ

/-- Defining formula for `shufflePotential`. -/
theorem shufflePotential_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    shufflePotential L η D B θ =
      shuffleQuadEnergy L η B θ - shuffleQuadEnergy L η (fun _ : Fin k => D) θ := rfl

/-- Unadjusted `Regularizer` expression from `theo:SGD_effect_exp_fixed_batches`
(missing the factor `(1/2) * η`, used for the 1D counterexample). -/
def paperRegularizer (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) : ℝ :=
  η * shuffleExpectation k (fun σ => ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
    ⟪gradient (batchLoss L (B (σ j))) θ,
      hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)⟫) -
    η * ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
      ⟪gradient (batchLoss L D) θ,
        hessProd L η (fun _ : Fin k => D) θ (i.1 + 1) j.1 (gradient (batchLoss L D) θ)⟫

/-- Defining formula for `paperRegularizer`. -/
theorem paperRegularizer_def (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) :
    paperRegularizer L η D B θ =
      η * shuffleExpectation k (fun σ => ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
        ⟪gradient (batchLoss L (B (σ j))) θ,
          hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)⟫) -
        η * ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
          ⟪gradient (batchLoss L D) θ,
            hessProd L η (fun _ : Fin k => D) θ (i.1 + 1) j.1
              (gradient (batchLoss L D) θ)⟫ := rfl

/-- If equal-sized pairwise disjoint batches `B` partition `D`, their batch gradients sum to
`k • gradient (batchLoss L D) θ`. -/
theorem sum_gradient_batchLoss_of_partition [DecidableEq Z] (L : Z → E → ℝ) (D : Finset Z)
    {k b : ℕ} (B : Fin k → Finset Z) (θ : E) (hb : 0 < b)
    (hcard : ∀ i : Fin k, (B i).card = b)
    (hdisj : Pairwise (Disjoint on B))
    (hpart : Finset.univ.biUnion B = D)
    (hL : ∀ z ∈ D, DifferentiableAt ℝ (L z) θ) :
    ∑ i : Fin k, gradient (batchLoss L (B i)) θ = (k : ℝ) • gradient (batchLoss L D) θ := by
  by_cases hk : k = 0
  · subst hk; have hD : D = ∅ := by simpa using hpart.symm
    subst hD; simp [gradient_batchLoss L ∅ θ hL]
  · have hD_card : D.card = k * b := by
      rw [← hpart, Finset.card_biUnion fun i _ j _ hij => hdisj hij]; simp [hcard]
    have hsub : ∀ i : Fin k, B i ⊆ D :=
      fun i => hpart ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i)
    have hB_grad : ∀ i : Fin k,
        gradient (batchLoss L (B i)) θ = (b : ℝ)⁻¹ • ∑ z ∈ B i, gradient (L z) θ := fun i => by
      rw [gradient_batchLoss L (B i) θ fun z hz => hL z (hsub i hz), empAvg_def, hcard i]
    rw [Finset.sum_congr rfl fun i _ => hB_grad i, ← Finset.smul_sum,
      ← Finset.sum_biUnion fun i _ j _ hij => hdisj hij, hpart,
      gradient_batchLoss L D θ hL, empAvg_def, hD_card, smul_smul]
    congr 1; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'; push_cast; field_simp

private theorem hasFDerivAt_quadPair {f g : E → ℝ} {P : E → (E →L[ℝ] E)} {P_rev : E →L[ℝ] E}
    {θ : E} (hf : ContDiffAt ℝ 3 f θ) (hg : ContDiffAt ℝ 3 g θ) (hP : DifferentiableAt ℝ P θ)
    (hadj : ∀ w v, ⟪w, P θ v⟫ = ⟪P_rev w, v⟫) :
    HasFDerivAt (fun x => ⟪gradient f x, P x (gradient g x)⟫)
      ((InnerProductSpace.toDual ℝ E (hessianOperator f θ (P θ (gradient g θ)) +
          hessianOperator g θ (P_rev (gradient f θ)))) +
        (InnerProductSpace.toDual ℝ E (gradient f θ)).comp
          ((fderiv ℝ P θ).flip (gradient g θ))) θ := by
  have hfj : HasFDerivAt (gradient f) (hessianOperator f θ) θ := by
    rw [← fderiv_gradient]
    exact ((contDiffAt_gradient_of_contDiffAt hf).differentiableAt (by norm_num)).hasFDerivAt
  have hfi : HasFDerivAt (gradient g) (hessianOperator g θ) θ := by
    rw [← fderiv_gradient]
    exact ((contDiffAt_gradient_of_contDiffAt hg).differentiableAt (by norm_num)).hasFDerivAt
  convert hfj.inner ℝ (hP.hasFDerivAt.clm_apply hfi) using 1; ext v
  have hsf : ⟪hessianOperator f θ v, P θ (gradient g θ)⟫ =
      ⟪v, hessianOperator f θ (P θ (gradient g θ))⟫ := by
    simpa [ContinuousLinearMap.coe_coe] using hessian_isSymmetric (hf.of_le (by norm_num)) v _
  have hsg : ⟪P_rev (gradient f θ), hessianOperator g θ v⟫ =
      ⟪v, hessianOperator g θ (P_rev (gradient f θ))⟫ := by
    rw [real_inner_comm]; simpa [ContinuousLinearMap.coe_coe] using
      hessian_isSymmetric (hg.of_le (by norm_num)) v (P_rev (gradient f θ))
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
    map_add, inner_add_right]
  linarith [hsf, hsg, real_inner_comm (hessianOperator f θ (P θ (gradient g θ))) v,
    real_inner_comm (hessianOperator g θ (P_rev (gradient f θ))) v,
    hadj (gradient f θ) (hessianOperator g θ v)]

private def quadPairDual (L : Z → E → ℝ) (η : ℝ) {k : ℕ} (B : Fin k → Finset Z) (θ : E) :
    E →L[ℝ] ℝ :=
  ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
    (InnerProductSpace.toDual ℝ E) (hessianOperator (batchLoss L (B j)) θ
      (hessProd L η B θ (i.1 + 1) j.1 (gradient (batchLoss L (B i)) θ)))

private theorem hasFDerivAt_shuffleQuadEnergy (L : Z → E → ℝ) (η : ℝ) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) (hL : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 3 (L z) θ) :
    ∃ errCLM : E →L[ℝ] ℝ,
      HasFDerivAt (shuffleQuadEnergy L η B)
        ((InnerProductSpace.toDual ℝ E)
          (shuffleExpectation k (fun σ => sgdQuadPart L η (B ∘ σ) θ)) + errCLM) θ ∧
      (∀ (ρ M₃ G : ℝ), 0 ≤ ρ → 0 ≤ M₃ → 0 ≤ G →
        (∀ i : Fin k, ∀ z ∈ B i, ‖gradient (L z) θ‖ ≤ G) →
        (∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ) →
        (∀ i : Fin k, ‖iteratedFDeriv ℝ 2 (gradient (batchLoss L (B i))) θ‖ ≤ M₃) →
        ‖errCLM‖ ≤ (1 / 2 : ℝ) * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ k) ∧
      ((∀ i : Fin k, ∀ x,
          hessianOperator (batchLoss L (B i)) x = hessianOperator (batchLoss L (B i)) θ) →
        errCLM = 0) := by
  classical
  let errTerm : Equiv.Perm (Fin k) → Fin k → Fin k → (E →L[ℝ] ℝ) := fun σ j i =>
    (InnerProductSpace.toDual ℝ E (gradient (batchLoss L (B (σ j))) θ)).comp
      ((fderiv ℝ (fun x => hessProd L η (B ∘ σ) x (i.1 + 1) j.1) θ).flip
        (gradient (batchLoss L (B (σ i))) θ))
  let errCLM : E →L[ℝ] ℝ := ((2 : ℝ)⁻¹ * η ^ 2 * (Nat.factorial k : ℝ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin k), ∑ j : Fin k, ∑ i ∈ Finset.Iio j, errTerm σ j i
  refine ⟨errCLM, ?_, ?_, ?_⟩
  · have hterm : ∀ (σ : Equiv.Perm (Fin k)) (j i : Fin k), i ∈ Finset.Iio j →
        HasFDerivAt (fun x => ⟪gradient (batchLoss L (B (σ j))) x,
            hessProd L η (B ∘ σ) x (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) x)⟫)
          ((InnerProductSpace.toDual ℝ E (hessianOperator (batchLoss L (B (σ j))) θ
              (hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)) +
            hessianOperator (batchLoss L (B (σ i))) θ
              (hessProd L η ((B ∘ σ) ∘ Fin.rev) θ ((k - 1 - j.1) + 1) (k - 1 - i.1)
                (gradient (batchLoss L (B (σ j))) θ)))) + errTerm σ j i) θ :=
      fun σ j i hij => hasFDerivAt_quadPair (contDiffAt_batchLoss L (B (σ j)) θ (hL (σ j)))
        (contDiffAt_batchLoss L (B (σ i)) θ (hL (σ i)))
        (differentiableAt_hessProd L η (B ∘ σ) θ (fun idx => hL (σ idx)) (i.1 + 1) j.1)
        (hessProd_inner_rev_of_lt L η (B ∘ σ) θ
          (fun idx z hz => (hL (σ idx) z hz).of_le (by norm_num))
          (Fin.lt_def.mp (Finset.mem_Iio.mp hij)) j.isLt)
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun σ _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        HasFDerivAt.fun_sum (u := Finset.Iio j) fun i hi => hterm σ j i hi).const_smul
      ((2 : ℝ)⁻¹ * η ^ 2 * (Nat.factorial k : ℝ)⁻¹)
    convert hsum using 1
    · ext x; simp only [shuffleQuadEnergy_def, shuffleExpectation_def, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [map_add, Finset.sum_add_distrib]
      have hrev_σ : ∀ σ : Equiv.Perm (Fin k), (∑ j : Fin k, ∑ i ∈ Finset.Iio j,
          (InnerProductSpace.toDual ℝ E) (hessianOperator (batchLoss L (B (σ i))) θ
            (hessProd L η ((B ∘ σ) ∘ Fin.rev) θ ((k - 1 - j.1) + 1) (k - 1 - i.1)
              (gradient (batchLoss L (B (σ j))) θ)))) =
          quadPairDual L η (B ∘ ⇑(σ * Fin.revPerm : Equiv.Perm (Fin k))) θ := fun σ => by
        rw [show B ∘ ⇑(σ * Fin.revPerm : Equiv.Perm (Fin k)) = (B ∘ σ) ∘ Fin.rev from
          funext fun x => by simp]
        dsimp only [quadPairDual]; rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨Fin.rev p.2, Fin.rev p.1⟩)
          (fun ⟨_, _⟩ hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr
            (Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2))⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            have h1 := Fin.rev_injective (congrArg Sigma.fst h)
            have h2 := Fin.rev_injective (congrArg Sigma.snd h); subst h1 h2; rfl)
          (fun ⟨j', i'⟩ hp => ⟨⟨Fin.rev i', Fin.rev j'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_Iio.mpr (Fin.rev_lt_rev.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2))⟩,
            by simp⟩)
          (fun ⟨j, i⟩ _ => by
            dsimp only; rw [show (Fin.rev j).1 + 1 = k - 1 - j.1 + 1 by simp [Fin.val_rev]; omega,
              show (Fin.rev i).1 = k - 1 - i.1 by simp [Fin.val_rev]; omega]
            simp [Function.comp_apply])
      have hsum2 : (∑ σ : Equiv.Perm (Fin k), ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
          (InnerProductSpace.toDual ℝ E) (hessianOperator (batchLoss L (B (σ i))) θ
            (hessProd L η ((B ∘ σ) ∘ Fin.rev) θ ((k - 1 - j.1) + 1) (k - 1 - i.1)
              (gradient (batchLoss L (B (σ j))) θ)))) =
          ∑ σ : Equiv.Perm (Fin k), quadPairDual L η (B ∘ σ) θ :=
        (Finset.sum_congr rfl fun σ _ => hrev_σ σ).trans <|
          Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun _ => rfl
      rw [show (∑ σ : Equiv.Perm (Fin k), ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
          (InnerProductSpace.toDual ℝ E) (hessianOperator (batchLoss L (B (σ j))) θ
            (hessProd L η (B ∘ σ) θ (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) θ)))) =
          ∑ σ : Equiv.Perm (Fin k), quadPairDual L η (B ∘ σ) θ from rfl,
        hsum2, ← two_smul ℝ, smul_add]; congr 1
      simp only [quadPairDual, sgdQuadPart_def, shuffleExpectation_def, map_smul, map_sum]
      rw [← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
  · intro ρ M₃ G hρ hM₃ hG hgrad hH h3
    let C : ℝ := (k : ℝ) * |η| * M₃ * G ^ 2 * (max ρ 1) ^ k
    have hgrad_b : ∀ i : Fin k, ‖gradient (batchLoss L (B i)) θ‖ ≤ G := fun i =>
      norm_gradient_batchLoss_le L (B i) θ hG (hgrad i)
        fun z hz => (hL i z hz).differentiableAt (by norm_num)
    have herr_term : ∀ (σ : Equiv.Perm (Fin k)) (j i : Fin k), i ∈ Finset.Iio j →
        ‖errTerm σ j i‖ ≤ C := fun σ j i hi => by
      have hij : i.1 + 1 ≤ j.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      have hfd : ‖fderiv ℝ (fun x => hessProd L η (B ∘ σ) x (i.1 + 1) j.1) θ‖ ≤
          (k : ℝ) * |η| * M₃ * (max ρ 1) ^ k :=
        (differentiableAt_and_norm_fderiv_hessProd_le L η (B ∘ σ) θ
          (fun idx => hL (σ idx)) hρ hM₃ (fun idx => hH (σ idx)) (fun idx => h3 (σ idx))
          hij j.isLt.le).2.trans <|
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Nat.sub_le _ _).trans j.isLt.le)) (abs_nonneg _)) hM₃)
            ((pow_le_pow_left₀ hρ (le_max_left ρ 1) _).trans
              (pow_le_pow_right₀ (le_max_right ρ 1)
                ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans j.isLt.le))))
            (by positivity) (by positivity)
      have hflip : ‖(fderiv ℝ (fun x => hessProd L η (B ∘ σ) x (i.1 + 1) j.1) θ).flip
          (gradient (batchLoss L (B (σ i))) θ)‖ ≤
          (k : ℝ) * |η| * M₃ * (max ρ 1) ^ k * G := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul hfd (hgrad_b (σ i)) (norm_nonneg _) (by positivity)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul (hgrad_b (σ j)) hflip (norm_nonneg _) hG).trans_eq
        (by dsimp only [C]; ring)
    have hsum_σ : ∀ σ : Equiv.Perm (Fin k),
        ‖∑ j : Fin k, ∑ i ∈ Finset.Iio j, errTerm σ j i‖ ≤ (k : ℝ) ^ 2 * C := fun σ => by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans
        ((Finset.sum_le_sum (g := fun _ => (k : ℝ) * C) fun j _ =>
          (Finset.sum_le_sum (g := fun _ => C) fun i hi => herr_term σ j i hi).trans <| by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast
              (Finset.card_le_univ (Finset.Iio j)).trans_eq (Fintype.card_fin k))
              (by dsimp only [C]; positivity)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun _ => (k : ℝ) ^ 2 * C) fun σ _ => hsum_σ σ)) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]; dsimp only [C]; field_simp
  · intro hconst
    have hP_const : ∀ (σ : Equiv.Perm (Fin k)) (a b : ℕ),
        (fun x => hessProd L η (B ∘ σ) x a b) = fun _ => hessProd L η (B ∘ σ) θ a b := by
      intro σ a b; ext x v; induction b with
      | zero => rfl
      | succ b ih =>
        by_cases hab : a ≤ b
        · by_cases hbk : b < k
          · rw [hessProd_succ L η (B ∘ σ) x hab hbk, hessProd_succ L η (B ∘ σ) θ hab hbk]
            simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, smul_apply,
              Function.comp_apply, hconst (σ ⟨b, hbk⟩) x, ih]
          · rw [hessProd_def L η (B ∘ σ) x, hessProd_def L η (B ∘ σ) θ]
            simp [hab, hbk, ih]
        · rw [hessProd_of_le L η (B ∘ σ) x (by omega), hessProd_of_le L η (B ∘ σ) θ (by omega)]
    simp [errCLM, errTerm, hP_const]

private theorem contDiffAt_three_of_const_hessian {f : E → ℝ} {θ : E}
    (hf : ContDiff ℝ 2 f) (hconst : ∀ x, hessianOperator f x = hessianOperator f θ) (y : E) :
    ContDiffAt ℝ 3 f y := by
  have hcd2 : ContDiffAt ℝ 2 (gradient f) y :=
    (contDiffAt_const.add ((hessianOperator f θ).contDiff.contDiffAt.comp y
      (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (gradient_eq_add_hessian_of_const hf hconst))
  have hfderiv_cd : ContDiffAt ℝ 2 (fderiv ℝ f) y := by
    rw [show fderiv ℝ f =
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap ∘ gradient f
        from by ext x v; simp]
    exact (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
      |>.contDiff.contDiffAt.comp y hcd2
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr ⟨fderiv ℝ f,
    ⟨Set.univ, Filter.univ_mem, fun w _ => (hf.differentiable (by norm_num) w).hasFDerivAt⟩,
    hfderiv_cd⟩

private theorem sgdSubGdLinApprox_shuffle_eq_sub_quadPart (L : Z → E → ℝ) (η : ℝ) (D : Finset Z)
    {k : ℕ} (B : Fin k → Finset Z) (θ : E)
    (hgrad_eq : ∑ i : Fin k, gradient (batchLoss L (B i)) θ =
      (k : ℝ) • gradient (batchLoss L D) θ) (σ : Equiv.Perm (Fin k)) :
    sgdSubGdLinApprox L η D (B ∘ σ) θ =
      sgdQuadPart L η (B ∘ σ) θ - sgdQuadPart L η (fun _ : Fin k => D) θ := by
  rw [sgdSubGdLinApprox_def, sgdLinApprox_eq_add_quadPart, sgdLinApprox_eq_add_quadPart]
  simp only [Function.comp_apply]
  rw [Fintype.sum_equiv σ (fun i => gradient (batchLoss L (B (σ i))) θ)
    (fun i => gradient (batchLoss L (B i)) θ) (fun _ => rfl),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, hgrad_eq]
  abel

/-- Repaired order-averaged potential gradient theorem (`theo:SGD_effect_exp_fixed_batches`) for
quadratic losses: the true expected deviation equals `+ gradient (shufflePotential L η D B) θ`. -/
theorem shuffle_sgdEpoch_sub_gdEpoch_quadratic (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E)
    (hB : ∀ i : Fin k, ∀ z ∈ B i,
      ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ)
    (hD : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧ ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ)
    (hgrad_eq : ∑ i : Fin k, gradient (batchLoss L (B i)) θ =
      (k : ℝ) • gradient (batchLoss L D) θ) :
    shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) =
      gradient (shufflePotential L η D B) θ := by
  obtain ⟨errB, hfdB, _, herrB0⟩ := hasFDerivAt_shuffleQuadEnergy L η B θ
    fun i z hz => contDiffAt_three_of_const_hessian (hB i z hz).1 (hB i z hz).2 θ
  obtain ⟨errD, hfdD, _, herrD0⟩ := hasFDerivAt_shuffleQuadEnergy L η (fun _ : Fin k => D) θ
    fun _ z hz => contDiffAt_three_of_const_hessian (hD z hz).1 (hD z hz).2 θ
  rw [herrB0 fun i => hessian_batchLoss_const_of (hB i), add_zero] at hfdB
  rw [herrD0 fun _ => hessian_batchLoss_const_of hD, add_zero] at hfdD
  have hcompD : (fun σ : Equiv.Perm (Fin k) => sgdQuadPart L η ((fun _ : Fin k => D) ∘ σ) θ) =
      fun _ => sgdQuadPart L η (fun _ : Fin k => D) θ := rfl
  rw [hcompD, shuffleExpectation_const] at hfdD
  have hpot_fd : HasFDerivAt (shufflePotential L η D B) ((InnerProductSpace.toDual ℝ E)
      (shuffleExpectation k (fun σ => sgdQuadPart L η (B ∘ σ) θ) -
        sgdQuadPart L η (fun _ : Fin k => D) θ)) θ := by
    rw [show shufflePotential L η D B =
      fun x => shuffleQuadEnergy L η B x - shuffleQuadEnergy L η (fun _ : Fin k => D) x from
        funext fun x => shufflePotential_def L η D B x, map_sub]
    exact hfdB.sub hfdD
  rw [hpot_fd.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply,
    ← shuffleExpectation_const k (sgdQuadPart L η (fun _ : Fin k => D) θ), ← shuffleExpectation_sub]
  refine congrArg (shuffleExpectation k) (funext fun σ => ?_)
  rw [sgdEpoch_sub_gdEpoch_eq_of_quadratic L η D (B ∘ σ) θ (fun i => hB (σ i)) hD,
    sgdSubGdLinApprox_shuffle_eq_sub_quadPart L η D B θ hgrad_eq σ]

/-- Repaired order-averaged potential gradient theorem (`theo:SGD_effect_exp_fixed_batches`) for
general `C^3` losses:
`‖E_σ[sgdEpoch (B ∘ σ) θ - gdEpoch D θ] - ∇(shufflePotential L η D B) θ‖ = O(|η|³ k³ M₃ G²)`. -/
theorem shuffle_sgdEpoch_sub_gdEpoch_approx (L : Z → E → ℝ) (η : ℝ) (D : Finset Z) {k : ℕ}
    (B : Fin k → Finset Z) (θ : E) {ρ M₃ G : ℝ} (hBsub : ∀ i : Fin k, B i ⊆ D)
    (hρ : 0 ≤ ρ) (hM₃ : 0 ≤ M₃) (hG : 0 ≤ G)
    (hL : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ContDiffAt ℝ 3 (L z) x)
    (hgrad : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ G)
    (hHessB : ∀ i : Fin k, ‖1 - η • hessianOperator (batchLoss L (B i)) θ‖ ≤ ρ)
    (hHessD : ‖1 - η • hessianOperator (batchLoss L D) θ‖ ≤ ρ)
    (hThird : ∀ z ∈ D, ∀ x ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G),
      ‖iteratedFDeriv ℝ 2 (gradient (L z)) x‖ ≤ M₃)
    (hsmall : M₃ * (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) ^ 2 ≤ 2 * G)
    (hgrad_eq : ∑ i : Fin k, gradient (batchLoss L (B i)) θ =
      (k : ℝ) • gradient (batchLoss L D) θ) :
    ‖shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) -
        gradient (shufflePotential L η D B) θ‖ ≤
      5 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
  have hθ_mem : θ ∈ Metric.closedBall θ (2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G) := by
    simp [show 0 ≤ 2 * |η| * (∑ j ∈ Finset.range k, ρ ^ j) * G by positivity]
  have hB3 : ∀ i : Fin k, ∀ z ∈ B i, ContDiffAt ℝ 3 (L z) θ :=
    fun i z hz => hL z (hBsub i hz) θ hθ_mem
  have hD3 : ∀ _ : Fin k, ∀ z ∈ D, ContDiffAt ℝ 3 (L z) θ := fun _ z hz => hL z hz θ hθ_mem
  obtain ⟨errB, hfdB, herrB_le, _⟩ := hasFDerivAt_shuffleQuadEnergy L η B θ hB3
  obtain ⟨errD, hfdD, herrD_le, _⟩ := hasFDerivAt_shuffleQuadEnergy L η (fun _ : Fin k => D) θ hD3
  have herrB_bound := herrB_le ρ M₃ G hρ hM₃ hG (fun i z hz => hgrad z (hBsub i hz)) hHessB
    fun i => norm_iteratedFDeriv_two_gradient_batchLoss L (B i) θ (hB3 i) hM₃
      fun z hz => hThird z (hBsub i hz) θ hθ_mem
  have herrD_bound := herrD_le ρ M₃ G hρ hM₃ hG (fun _ z hz => hgrad z hz) (fun _ => hHessD)
    fun i => norm_iteratedFDeriv_two_gradient_batchLoss L D θ (hD3 i) hM₃
      fun z hz => hThird z hz θ hθ_mem
  let target : E := shuffleExpectation k (fun σ => sgdQuadPart L η (B ∘ σ) θ) -
    sgdQuadPart L η (fun _ : Fin k => D) θ
  have hcompD : (fun σ : Equiv.Perm (Fin k) => sgdQuadPart L η ((fun _ : Fin k => D) ∘ σ) θ) =
      fun _ => sgdQuadPart L η (fun _ : Fin k => D) θ := rfl
  rw [hcompD, shuffleExpectation_const] at hfdD
  have hpot_fd : HasFDerivAt (shufflePotential L η D B)
      ((InnerProductSpace.toDual ℝ E) target + (errB - errD)) θ := by
    rw [show shufflePotential L η D B =
      fun x => shuffleQuadEnergy L η B x - shuffleQuadEnergy L η (fun _ : Fin k => D) x from
        funext fun x => shufflePotential_def L η D B x]
    convert hfdB.sub hfdD using 1; rw [map_sub]; abel
  have hgrad_err : ‖target - gradient (shufflePotential L η D B) θ‖ ≤
      |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
    have hdf_eq := hpot_fd.differentiableAt.hasGradientAt.hasFDerivAt.unique hpot_fd
    have hinner : ‖gradient (shufflePotential L η D B) θ - target‖ ^ 2 ≤
        ‖errB - errD‖ * ‖gradient (shufflePotential L η D B) θ - target‖ := by
      have happ := DFunLike.congr_fun hdf_eq (gradient (shufflePotential L η D B) θ - target)
      simp only [add_apply, InnerProductSpace.toDual_apply_apply] at happ
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, happ, add_sub_cancel_left]
      exact (le_abs_self _).trans (ContinuousLinearMap.le_opNorm (errB - errD) _)
    have hgrad_pot : ‖gradient (shufflePotential L η D B) θ - target‖ ≤ ‖errB - errD‖ := by
      by_cases h0 : ‖gradient (shufflePotential L η D B) θ - target‖ = 0
      · rw [h0]; exact norm_nonneg _
      · have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0); nlinarith
    rw [norm_sub_rev]
    exact hgrad_pot.trans ((norm_sub_le _ _).trans ((add_le_add herrB_bound herrD_bound).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_right ρ 1) (by omega : k ≤ 3 * k))
        (by positivity)).trans_eq' (by ring)))
  have havg_rem :
      ‖shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) - target‖ ≤
        4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k) := by
    have hrew : shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) -
        target = shuffleExpectation k (fun σ => (sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) -
          (sgdQuadPart L η (B ∘ σ) θ - sgdQuadPart L η (fun _ : Fin k => D) θ)) := by
      simp only [target, shuffleExpectation_sub, shuffleExpectation_const]
    have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [hrew, shuffleExpectation_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hfac_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun _ => 4 * |η| ^ 3 * (k : ℝ) ^ 3 * M₃ * G ^ 2 * (max ρ 1) ^ (3 * k)) fun σ _ => by
        rw [← sgdSubGdLinApprox_shuffle_eq_sub_quadPart L η D B θ hgrad_eq σ]
        exact sgdEpoch_sub_gdEpoch_approx L η D (B ∘ σ) θ (fun i => hBsub (σ i)) hρ hM₃ hG hL
          hgrad (fun i => hHessB (σ i)) hHessD hThird hsmall))
      (inv_nonneg.mpr hfac_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
  rw [show shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) -
      gradient (shufflePotential L η D B) θ =
      (shuffleExpectation k (fun σ => sgdEpoch L η (B ∘ σ) θ - gdEpoch L η D k θ) - target) +
        (target - gradient (shufflePotential L η D B) θ) by abel]
  exact (norm_add_le _ _).trans ((add_le_add havg_rem hgrad_err).trans_eq (by ring))

private theorem univ_perm_fin2 :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne : (σ 1).1 ≠ (σ 0).1 := Fin.val_ne_of_ne (σ.injective.ne (by decide))
  rcases (by omega : (σ 0).1 = 0 ∨ (σ 0).1 = 1) with h | h
  · left; ext i; fin_cases i <;> first | exact h | (simp; omega)
  · right; ext i; fin_cases i <;> first | exact h | (simp; omega)

/-- Compiling 1D quadratic counterexample for `theo:SGD_effect_exp_fixed_batches`:
for `L 0 θ = (1/2) * θ² + θ`, `L 1 θ = (3/2) * θ² - θ`, `B = ![{0}, {1}]`, `D = {0, 1}`,
`θ = 0`, `η = 1/2`, true expectation is `+η² = 1/4 = gradient (shufflePotential ...) 0`,
while unadjusted `-η * deriv (paperRegularizer ...) 0 = -2 * η² = -1/2`. -/
theorem theo_SGD_effect_exp_fixed_batches_counterexample :
    let L : ℕ → ℝ → ℝ := fun z θ =>
      if z = 0 then (1 / 2 : ℝ) * θ ^ 2 + θ else (3 / 2 : ℝ) * θ ^ 2 - θ
    let D : Finset ℕ := {0, 1}
    let B : Fin 2 → Finset ℕ := ![{0}, {1}]
    let η : ℝ := 1 / 2
    shuffleExpectation 2 (fun σ => sgdEpoch L η (B ∘ σ) 0 - gdEpoch L η D 2 0) = η ^ 2 ∧
      shuffleExpectation 2 (fun σ => sgdEpoch L η (B ∘ σ) 0 - gdEpoch L η D 2 0) = 1 / 4 ∧
      gradient (shufflePotential L η D B) 0 = η ^ 2 ∧
      gradient (shufflePotential L η D B) 0 = 1 / 4 ∧
      -η * deriv (paperRegularizer L η D B) 0 = -(2 * η ^ 2) ∧
      -η * deriv (paperRegularizer L η D B) 0 = -(1 / 2) ∧
      -η * deriv (paperRegularizer L η D B) 0 ≠
        shuffleExpectation 2 (fun σ => sgdEpoch L η (B ∘ σ) 0 - gdEpoch L η D 2 0) := by
  intro L D B η
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have hL0 : ∀ x : ℝ, HasDerivAt (L 0) (x + 1) x := fun x => by
    convert (((hsq x).const_mul (1 / 2 : ℝ)).add (hasDerivAt_id x)) using 1 <;>
      first | (ext y; simp [L]) | ring
  have hL1 : ∀ x : ℝ, HasDerivAt (L 1) (3 * x - 1) x := fun x => by
    convert (((hsq x).const_mul (3 / 2 : ℝ)).sub (hasDerivAt_id x)) using 1 <;>
      first | (ext y; simp [L]) | ring
  have hgB0 : ∀ x, gradient (batchLoss L ({0} : Finset ℕ)) x = x + 1 := fun x => by
    rw [gradient_batchLoss L {0} x (by simp [(hL0 x).differentiableAt]), empAvg_def,
      Finset.card_singleton, Finset.sum_singleton, gradient_eq_deriv', (hL0 x).deriv]; norm_num
  have hgB1 : ∀ x, gradient (batchLoss L ({1} : Finset ℕ)) x = 3 * x - 1 := fun x => by
    rw [gradient_batchLoss L {1} x (by simp [(hL1 x).differentiableAt]), empAvg_def,
      Finset.card_singleton, Finset.sum_singleton, gradient_eq_deriv', (hL1 x).deriv]; norm_num
  have hgD : ∀ x, gradient (batchLoss L D) x = 2 * x := fun x => by
    rw [gradient_batchLoss L D x (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (hL0 x).differentiableAt
      · obtain rfl : z = 1 := Finset.mem_singleton.mp hz'; exact (hL1 x).differentiableAt),
      empAvg_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      show (D.card : ℝ) = 2 by simp [D], gradient_eq_deriv', gradient_eq_deriv',
      (hL0 x).deriv, (hL1 x).deriv]; ring
  have hsgd_id : sgdEpoch L η (B ∘ (1 : Equiv.Perm (Fin 2))) 0 = 3 / 4 := by
    rw [show (B ∘ (1 : Equiv.Perm (Fin 2))) = Fin.snoc (fun _ : Fin 1 => ({0} : Finset ℕ)) {1} by
        funext i; fin_cases i <;> rfl, sgdEpoch_snoc, sgdStep_def, sgdEpoch_def,
      show Fin.foldl 1 (fun θ' (_ : Fin 1) => sgdStep L η {0} θ') 0 = -(1 / 2 : ℝ) by
        rw [Fin.foldl_succ_last, Fin.foldl_zero, sgdStep_def, hgB0 0]; norm_num [η], hgB1]
    norm_num [η]
  have hsgd_swap : sgdEpoch L η (B ∘ Equiv.swap (0 : Fin 2) 1) 0 = -(1 / 4 : ℝ) := by
    rw [show (B ∘ Equiv.swap (0 : Fin 2) 1) = Fin.snoc (fun _ : Fin 1 => ({1} : Finset ℕ)) {0} by
        funext i; fin_cases i <;> simp [B, Fin.snoc], sgdEpoch_snoc, sgdStep_def, sgdEpoch_def,
      show Fin.foldl 1 (fun θ' (_ : Fin 1) => sgdStep L η {1} θ') 0 = 1 / 2 by
        rw [Fin.foldl_succ_last, Fin.foldl_zero, sgdStep_def, hgB1 0]; norm_num [η], hgB0]
    norm_num [η]
  have hgd : gdEpoch L η D 2 0 = 0 := by
    rw [gdEpoch_succ, gdEpoch_succ, gdEpoch_zero, sgdStep_def, sgdStep_def, hgD 0]
    norm_num [hgD 0]
  have hshuf_traj :
      shuffleExpectation 2 (fun σ => sgdEpoch L η (B ∘ σ) 0 - gdEpoch L η D 2 0) = 1 / 4 := by
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
      have := DFunLike.congr_fun h 0; simp at this
    rw [shuffleExpectation_def, univ_perm_fin2, Finset.sum_pair hne, hsgd_id, hsgd_swap, hgd]
    norm_num
  have h01 : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
  have h00 : (Finset.Iio (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
  have hpair_B : ∀ x : ℝ, ∀ σ : Equiv.Perm (Fin 2), (∑ j : Fin 2, ∑ i ∈ Finset.Iio j,
      ⟪gradient (batchLoss L (B (σ j))) x,
        hessProd L η (B ∘ σ) x (i.1 + 1) j.1 (gradient (batchLoss L (B (σ i))) x)⟫) =
      3 * x ^ 2 + 2 * x - 1 := fun x σ => by
    rw [Fin.sum_univ_two, h00, h01, Finset.sum_empty, Finset.sum_singleton, zero_add,
      show (0 : Fin 2).1 + 1 = 1 from rfl, show (1 : Fin 2).1 = 1 from rfl,
      hessProd_self, one_apply_eq_self, RCLike.inner_apply]
    have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases h2 (σ 0) with h0 | h0 <;> rcases h2 (σ 1) with h1 | h1 <;> first
      | exact absurd (h0.trans h1.symm) hne01
      | (simp only [h0, h1, B, Matrix.cons_val_zero, Matrix.cons_val_one, hgB0 x, hgB1 x,
          conj_trivial]; ring)
  have hpair_D : ∀ x : ℝ, (∑ j : Fin 2, ∑ i ∈ Finset.Iio j, ⟪gradient (batchLoss L D) x,
      hessProd L η (fun _ : Fin 2 => D) x (i.1 + 1) j.1 (gradient (batchLoss L D) x)⟫) =
      4 * x ^ 2 := fun x => by
    rw [Fin.sum_univ_two, h00, h01, Finset.sum_empty, Finset.sum_singleton, zero_add,
      show (0 : Fin 2).1 + 1 = 1 from rfl, show (1 : Fin 2).1 = 1 from rfl,
      hessProd_self, one_apply_eq_self, RCLike.inner_apply, hgD x, conj_trivial]; ring
  have hquad_fn : HasDerivAt (fun x : ℝ => -x ^ 2 + 2 * x - 1) (-(2 * 0) + 2 * 1 - 0) 0 :=
    ((hsq 0).fun_neg.fun_add ((hasDerivAt_id' 0).const_mul 2)).fun_sub (hasDerivAt_const 0 1)
  have hD_eval : ∀ x : ℝ, ∀ σ : Equiv.Perm (Fin 2),
      (∑ j : Fin 2, ∑ i ∈ Finset.Iio j,
        ⟪gradient (batchLoss L ((fun _ : Fin 2 => D) (σ j))) x,
          hessProd L η ((fun _ : Fin 2 => D) ∘ σ) x (i.1 + 1) j.1
            (gradient (batchLoss L ((fun _ : Fin 2 => D) (σ i))) x)⟫) = 4 * x ^ 2 :=
    fun x _ => hpair_D x
  have hpot_deriv : HasDerivAt (shufflePotential L η D B) (η ^ 2) 0 := by
    rw [show shufflePotential L η D B = fun x : ℝ => (1 / 2 : ℝ) * η ^ 2 * (-x ^ 2 + 2 * x - 1) by
      ext x
      rw [shufflePotential_def, shuffleQuadEnergy_def, shuffleQuadEnergy_def]
      simp_rw [hpair_B x, hD_eval x, shuffleExpectation_const]
      ring]
    convert hquad_fn.const_mul ((1 / 2 : ℝ) * η ^ 2) using 1; ring
  have hreg_deriv : HasDerivAt (paperRegularizer L η D B) (2 * η) 0 := by
    rw [show paperRegularizer L η D B = fun x : ℝ => η * (-x ^ 2 + 2 * x - 1) by
      ext x
      rw [paperRegularizer_def]
      simp_rw [hpair_B x, shuffleExpectation_const]
      rw [hpair_D x]
      ring]
    convert hquad_fn.const_mul η using 1; ring
  have hgrad_pot : gradient (shufflePotential L η D B) 0 = 1 / 4 := by
    rw [gradient_eq_deriv', hpot_deriv.deriv]; norm_num [η]
  have hpaper_val : -η * deriv (paperRegularizer L η D B) 0 = -(1 / 2) := by
    rw [hreg_deriv.deriv]; norm_num [η]
  exact ⟨by rw [hshuf_traj]; norm_num [η], hshuf_traj, by rw [hgrad_pot]; norm_num [η], hgrad_pot,
    by rw [hpaper_val]; norm_num [η], hpaper_val, by rw [hshuf_traj, hpaper_val]; norm_num⟩

end OrderPotential

end Papers.arxiv_2312_16143
