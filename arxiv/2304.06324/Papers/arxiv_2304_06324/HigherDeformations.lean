module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06324.Basic
public import Papers.arxiv_2304_06324.Deformations
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Higher-Order Deformations and Obstruction Theory of Relative Rota–Baxter Operators

This module formalizes order-`n` deformations and obstruction theory from Section 5.2.2 of Jia Zhao,
Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero
weights, and their deformations"* (`arXiv:2304.06324`), under standard Lean axioms:

- **Order-`n` deformations (`orderNMap`, `IsOrderNDeformation`)**: truncated polynomial
  maps `T_t = ∑_{k=0}^n 𝔗_k t^k` over `TruncPoly R n = R[t] / (t^(n+1))`, Cauchy-convolution
  characterization (`isOrderNDeformation_iff_antidiagonal`), truncation monotonicity, and the
  order-`1` `1`-cocycle equivalence (`isOrderNDeformation_one_iff_cocycle`).
- **Extendability and obstruction class (`IsExtendableOrderNDeformation`, `obstructionCochain`,
  `obstructionClass`)**: the obstruction `2`-cochain `(Ob_I^T, Ob_II^T)` with repaired ternary
  index range `0 ≤ i, j, k ≤ n`, its `2`-cocycle proof via the degree-`(n + 1)` defect-Bianchi
  identity (`obstructionCochain_mem_cocycles`), and Theorem 5.14
  (`isExtendableOrderNDeformation_iff_obstructionClass_eq_zero`).

Formal power-series deformations (`FormalSeriesYamaguti`, `IsFormalDeformation`, and Corollary
5.16) are formalized in `Papers/arxiv-2304.06324/FormalDeformations.lean`.

## Source correspondence

- `main.tex` lines 1229–1303 (Section 5.2.2: Definitions 5.11,
  5.13, 5.15, Remark 5.12, and Theorem 5.14).

## Formalization notes

- **Theorem 5.14 (`\label{ob}`, `main.tex` line 1254)**: the literal ternary obstruction sum
  restricts `i, j, k ≥ 1`, which misses terms with `0` indices and vanishes identically on
  unextendable order-`1` deformations; repaired to sum over `0 ≤ i, j, k ≤ n` with
  `i + j + k = n + 1` (see `Papers/arxiv-2304.06324/Errata.lean` and
  `Papers/arxiv-2304.06324/README.md`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

open scoped Polynomial TensorProduct

/-! ### 1. Order-`n` Deformations and Extendability -/

/-- Truncated polynomial linear map `T_t = ∑_{k=0}^n t^k • 𝔗_k` from
`BaseChangeYamaguti R (TruncPoly R n) H` to `BaseChangeYamaguti R (TruncPoly R n) G`. -/
noncomputable def orderNMap (R : Type u) [CommRing R] {G : Type v} {H : Type w}
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    BaseChangeYamaguti R (TruncPoly R n) H →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) G :=
  ∑ k : Fin (n + 1),
    truncX R n ^ k.val • BaseChangeYamaguti.baseChangeLinear (S := TruncPoly R n) (𝔗 k.val)

section OrderNDeformation

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]

section LinearTruncOps

variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

/-- Definitional formula for `orderNMap`. -/
theorem orderNMap_def (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    orderNMap R n 𝔗 = ∑ k : Fin (n + 1),
      truncX R n ^ k.val • BaseChangeYamaguti.baseChangeLinear (S := TruncPoly R n) (𝔗 k.val) :=
  by rfl

/-- Pointwise evaluation of `orderNMap`. -/
@[simp] theorem orderNMap_apply (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G)
    (x : BaseChangeYamaguti R (TruncPoly R n) H) :
    orderNMap R n 𝔗 x = ∑ k : Fin (n + 1),
      truncX R n ^ k.val • BaseChangeYamaguti.baseChangeLinear (S := TruncPoly R n) (𝔗 k.val) x :=
  by simp [orderNMap_def]

/-- Evaluation of `orderNMap` on canonical inclusions `BaseChangeYamaguti.inl u`. -/
theorem orderNMap_inl (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) (u : H) :
    orderNMap R n 𝔗 (BaseChangeYamaguti.inl u) =
      ∑ k : Fin (n + 1), truncX R n ^ k.val • BaseChangeYamaguti.inl (𝔗 k.val u) := by
  simp [orderNMap_apply]

private theorem truncVal_baseChangeLinear {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (n k : ℕ) (f : M₁ →ₗ[R] M₂)
    (x : BaseChangeYamaguti R (TruncPoly R n) M₁) :
    truncVal n k (BaseChangeYamaguti.baseChangeLinear (S := TruncPoly R n) f x) =
      f (truncVal n k x) := by
  induction x using BaseChangeYamaguti.inductionOn with
  | tmul_case _ _ =>
    rw [BaseChangeYamaguti.baseChangeLinear_tmul, truncVal_tmul, truncVal_tmul, map_smul]
  | add _ _ ha hb => simp only [map_add, truncVal_add, ha, hb]

private theorem truncVal_smul {M : Type*} [AddCommGroup M] [Module R M]
    {n s : ℕ} (hs : s ≤ n) (a : TruncPoly R n) (x : BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n s (a • x) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      truncCoeff R n ij.1 a • truncVal n ij.2 x := by
  induction x using BaseChangeYamaguti.inductionOn with
  | tmul_case _ _ =>
    conv_lhs =>
      rw [BaseChangeYamaguti.tmul_eq_smul_inl, ← mul_smul, ← BaseChangeYamaguti.tmul_eq_smul_inl,
        truncVal_tmul, truncCoeff_mul hs, Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [truncVal_tmul, smul_smul]
  | add _ _ h₁ h₂ => simp only [smul_add, truncVal_add, h₁, h₂, Finset.sum_add_distrib]

private theorem truncVal_X_pow_smul {M : Type*} [AddCommGroup M] [Module R M]
    {n s : ℕ} (hs : s ≤ n) (k : ℕ) (x : BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n s (truncX R n ^ k • x) = if k ≤ s then truncVal n (s - k) x else 0 := by
  rw [truncVal_smul hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  split_ifs with hks
  · rw [Finset.sum_eq_single k]
    · simp [truncCoeff_X_pow (le_trans hks hs)]
    · intro j hj hjk; rw [Finset.mem_range_succ_iff] at hj
      rw [truncCoeff_X_pow (le_trans hj hs), ite_eq_right_iff.mpr fun h ↦ (hjk h.symm).elim,
        zero_smul]
    · exact fun hk ↦ (hk (Finset.mem_range_succ_iff.mpr hks)).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range_succ_iff] at hj
    rw [truncCoeff_X_pow (le_trans hj hs), ite_eq_right_iff.mpr fun h ↦ by omega, zero_smul]

/-- Cauchy-convolution coefficient extraction for `orderNMap R n 𝔗 x` in degree `s ≤ n`. -/
theorem truncVal_orderNMap {n s : ℕ} (hs : s ≤ n) (𝔗 : ℕ → H →ₗ[R] G)
    (x : BaseChangeYamaguti R (TruncPoly R n) H) :
    truncVal n s (orderNMap R n 𝔗 x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, 𝔗 ij.1 (truncVal n ij.2 x) := by
  rw [orderNMap_apply, truncVal_sum]
  simp_rw [truncVal_X_pow_smul hs, truncVal_baseChangeLinear]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ s then 𝔗 k (truncVal n (s - k) x) else 0)
      (n + 1), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_filter (p := fun k ↦ k ≤ s)]
  refine Finset.sum_bij (fun k _ ↦ k) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_range_succ_iff.mpr hk.2
  · intro k hk; rw [Finset.mem_range_succ_iff] at hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩, rfl⟩

/-- Degree-`s` coefficient of `orderNMap R n 𝔗 (inl u)` equals `𝔗 s u` for all `s ≤ n`. -/
theorem truncVal_orderNMap_inl {n s : ℕ} (hs : s ≤ n) (𝔗 : ℕ → H →ₗ[R] G) (u : H) :
    truncVal n s (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u)) = 𝔗 s u := by
  rw [truncVal_orderNMap hs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single s]
  · rw [Nat.sub_self, truncVal_inl (Nat.zero_le n), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · intro k hk _; rw [Finset.mem_range_succ_iff] at hk
    rw [truncVal_inl (by omega), ite_eq_right_iff.mpr fun h ↦ by omega, map_zero]
  · exact fun hs' ↦ (hs' (Finset.mem_range_succ_iff.mpr le_rfl)).elim

end LinearTruncOps

variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Definition 5.11 (`main.tex:1232–1238`): a sequence `𝔗 : ℕ → H →ₗ[R] G` defines an
order-`n` deformation of `T` if `𝔗 0 = T` and `orderNMap R n 𝔗` is a weight-`1` relative
Rota–Baxter operator over `TruncPoly R n = R[t] / (t^(n+1))`. -/
def IsOrderNDeformation (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) : Prop :=
  𝔗 0 = T ∧
    LieYamaguti.IsRelativeRotaBaxterOp (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act)
      1 (orderNMap R n 𝔗)

/-- Defining equivalence for `IsOrderNDeformation`. -/
theorem isOrderNDeformation_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    IsOrderNDeformation act T n 𝔗 ↔
      𝔗 0 = T ∧ LieYamaguti.IsRelativeRotaBaxterOp
        (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act) 1 (orderNMap R n 𝔗) :=
  by rfl

/-- Remark 5.12 (`main.tex:1241–1243`): an order-`n` deformation is equivalently characterized by
Equations `(ordern1)`–`(ordern2)` evaluated on embedded elements `inl u, inl v, inl w`. -/
theorem isOrderNDeformation_iff_inl (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    IsOrderNDeformation act T n 𝔗 ↔
      𝔗 0 = T ∧
      (∀ u v : H, rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act)
        (orderNMap R n 𝔗) (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) = 0) ∧
      (∀ u v w : H, rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act)
        (orderNMap R n 𝔗) (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)
        (BaseChangeYamaguti.inl w) = 0) := by
  rw [isOrderNDeformation_def, isRelativeRotaBaxterOp_baseChange_iff_inl]

private theorem sum_antidiag_if_snd_zero {M : Type*} [AddCommMonoid M] (s : ℕ) (m : M) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, if ij.2 = 0 then m else 0) = m := by
  rw [Finset.sum_eq_single (s, 0)]
  · simp
  · intro ij hij hne; have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact ite_eq_right_iff.mpr fun h ↦ (hne (Prod.ext (by omega) h)).elim
  · exact fun h ↦ (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero s))).elim

private theorem truncVal_rho_orderNMap_inl (act : LieYamaguti.Action LYG LYH) {n k : ℕ}
    (hk : k ≤ n) (𝔗 : ℕ → H →ₗ[R] G) (a b : H) :
    truncVal n k ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).rho
      (orderNMap R n 𝔗 (BaseChangeYamaguti.inl a)) (BaseChangeYamaguti.inl b)) =
      act.rho (𝔗 k a) b := by
  rw [truncVal_rho hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
  · rw [Nat.sub_self, truncVal_inl (Nat.zero_le n), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      truncVal_orderNMap_inl hk]
  · intro j hj _; rw [Finset.mem_range_succ_iff] at hj
    rw [truncVal_inl (by omega), ite_eq_right_iff.mpr fun h ↦ by omega, map_zero]
  · exact fun hk' ↦ (hk' (Finset.mem_range_succ_iff.mpr le_rfl)).elim

private theorem truncVal_trilin_orderNMap_inl {n : ℕ}
    {T₃ : BaseChangeYamaguti R (TruncPoly R n) G →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) G →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) H →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) H} (t₃ : G →ₗ[R] G →ₗ[R] H →ₗ[R] H)
    (ht₃ : ∀ {k : ℕ}, k ≤ n → ∀ x y z, truncVal n k (T₃ x y z) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal k,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          t₃ (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 z))
    {k : ℕ} (hk : k ≤ n) (𝔗 : ℕ → H →ₗ[R] G) (a b c : H) :
    truncVal n k (T₃ (orderNMap R n 𝔗 (BaseChangeYamaguti.inl a))
      (orderNMap R n 𝔗 (BaseChangeYamaguti.inl b)) (BaseChangeYamaguti.inl c)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, t₃ (𝔗 ij.1 a) (𝔗 ij.2 b) c := by
  rw [ht₃ hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single k]
  · rw [Nat.sub_self, truncVal_inl (Nat.zero_le n), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [truncVal_orderNMap_inl (by omega), truncVal_orderNMap_inl (by omega)]
  · intro p hp _; rw [Finset.mem_range_succ_iff] at hp
    rw [truncVal_inl (by omega), ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  · exact fun hk' ↦ (hk' (Finset.mem_range_succ_iff.mpr le_rfl)).elim

private theorem truncVal_rboBinaryDefect_orderNMap_inl (act : LieYamaguti.Action LYG LYH)
    {n s : ℕ} (hs : s ≤ n) (𝔗 : ℕ → H →ₗ[R] G) (u v : H) :
    truncVal n s
      (rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act)
        (orderNMap R n 𝔗) (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)) =
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
        (LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) -
          𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u))) -
        𝔗 s (LYH.bracket u v) := by
  rw [rboBinaryDefect_apply, truncVal_sub, truncVal_bracket hs, truncVal_orderNMap hs]
  have hbr : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      LYG.bracket (truncVal n ij.1 (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u)))
        (truncVal n ij.2 (orderNMap R n 𝔗 (BaseChangeYamaguti.inl v))) =
      LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) := fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [truncVal_orderNMap_inl (by omega), truncVal_orderNMap_inl (by omega)]
  have harg : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      𝔗 ij.1 (truncVal n ij.2
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).rho
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u)) (BaseChangeYamaguti.inl v) -
          (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).rho
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl v)) (BaseChangeYamaguti.inl u) +
          (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYH).bracket
            (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v))) =
      𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u) +
        if ij.2 = 0 then 𝔗 s (LYH.bracket u v) else 0 := fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hsj : ij.2 ≤ n := by omega
    rw [truncVal_add, truncVal_sub, truncVal_rho_orderNMap_inl act hsj,
      truncVal_rho_orderNMap_inl act hsj, BaseChangeYamaguti.baseChangeAlgebra_bracket_inl,
      truncVal_inl hsj, map_add]
    split_ifs with h0
    · rw [show ij.1 = s by omega]
    · simp
  rw [Finset.sum_congr rfl hbr, Finset.sum_congr rfl harg, Finset.sum_add_distrib,
    sum_antidiag_if_snd_zero]
  simp_rw [Finset.sum_sub_distrib]; abel

private theorem truncVal_rboTernaryDefect_orderNMap_inl (act : LieYamaguti.Action LYG LYH)
    {n s : ℕ} (hs : s ≤ n) (𝔗 : ℕ → H →ₗ[R] G) (u v w : H) :
    truncVal n s
      (rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act)
        (orderNMap R n 𝔗) (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)
        (BaseChangeYamaguti.inl w)) =
      (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          (LYG.triple (𝔗 ij.1 u) (𝔗 ij.2 v) (𝔗 pq.2 w) -
            𝔗 ij.1 (act.derivOp (𝔗 ij.2 u) (𝔗 pq.2 v) w +
              act.theta (𝔗 ij.2 v) (𝔗 pq.2 w) u - act.theta (𝔗 ij.2 u) (𝔗 pq.2 w) v))) -
        𝔗 s (LYH.triple u v w) := by
  rw [rboTernaryDefect_apply, truncVal_sub, truncVal_triple hs, truncVal_orderNMap hs]
  have htr : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
        LYG.triple (truncVal n ij.1 (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u)))
          (truncVal n ij.2 (orderNMap R n 𝔗 (BaseChangeYamaguti.inl v)))
          (truncVal n pq.2 (orderNMap R n 𝔗 (BaseChangeYamaguti.inl w)))) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
        LYG.triple (𝔗 ij.1 u) (𝔗 ij.2 v) (𝔗 pq.2 w) :=
    fun pq hpq ↦ Finset.sum_congr rfl fun ij hij ↦ by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [truncVal_orderNMap_inl (by omega), truncVal_orderNMap_inl (by omega),
        truncVal_orderNMap_inl (by omega)]
  have harg : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      𝔗 p.1 (truncVal n p.2
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).derivOp
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u))
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl v)) (BaseChangeYamaguti.inl w) +
          (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).theta
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl v))
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl w)) (BaseChangeYamaguti.inl u) -
          (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).theta
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl u))
            (orderNMap R n 𝔗 (BaseChangeYamaguti.inl w)) (BaseChangeYamaguti.inl v) +
          (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYH).triple
            (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w))) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
        𝔗 p.1 (act.derivOp (𝔗 q.1 u) (𝔗 q.2 v) w +
          act.theta (𝔗 q.1 v) (𝔗 q.2 w) u - act.theta (𝔗 q.1 u) (𝔗 q.2 w) v)) +
        if p.2 = 0 then 𝔗 s (LYH.triple u v w) else 0 := fun p hp ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 ≤ n := by omega
    rw [truncVal_add, truncVal_sub, truncVal_add,
      truncVal_trilin_orderNMap_inl act.derivOp (fun hk ↦ truncVal_derivOp hk act) hp2 𝔗 u v w,
      truncVal_trilin_orderNMap_inl act.theta (fun hk ↦ truncVal_theta hk act) hp2 𝔗 v w u,
      truncVal_trilin_orderNMap_inl act.theta (fun hk ↦ truncVal_theta hk act) hp2 𝔗 u w v,
      BaseChangeYamaguti.baseChangeAlgebra_triple_inl, truncVal_inl hp2, map_add, map_sub,
      map_add, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_add, ← map_sub]
    · split_ifs with h0
      · rw [show p.1 = s by omega]
      · simp
  rw [Finset.sum_congr rfl htr, Finset.sum_congr rfl harg, Finset.sum_add_distrib,
    sum_antidiag_if_snd_zero, ← Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst s
      (fun a b c ↦ 𝔗 a (act.derivOp (𝔗 b u) (𝔗 c v) w +
        act.theta (𝔗 b v) (𝔗 c w) u - act.theta (𝔗 b u) (𝔗 c w) v))]
  simp_rw [Finset.sum_sub_distrib]; abel

/-- Antidiagonal Cauchy-convolution characterization of an order-`n` deformation. -/
theorem isOrderNDeformation_iff_antidiagonal (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    IsOrderNDeformation act T n 𝔗 ↔
      𝔗 0 = T ∧
      (∀ s ≤ n, ∀ u v : H,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
          (LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) -
            𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u)) =
          𝔗 s (LYH.bracket u v)) ∧
      (∀ s ≤ n, ∀ u v w : H,
        ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
            (LYG.triple (𝔗 ij.1 u) (𝔗 ij.2 v) (𝔗 pq.2 w) -
              𝔗 ij.1 (act.derivOp (𝔗 ij.2 u) (𝔗 pq.2 v) w +
                act.theta (𝔗 ij.2 v) (𝔗 pq.2 w) u - act.theta (𝔗 ij.2 u) (𝔗 pq.2 w) v)) =
          𝔗 s (LYH.triple u v w)) := by
  rw [isOrderNDeformation_iff_inl]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun h s hs u v ↦ by
        have hc := congrArg (truncVal n s) (h u v)
        rw [truncVal_rboBinaryDefect_orderNMap_inl act hs, truncVal_zero] at hc
        exact sub_eq_zero.mp hc,
      fun h u v ↦ baseChange_truncPoly_ext.mpr fun s hs ↦ by
        rw [truncVal_zero, truncVal_rboBinaryDefect_orderNMap_inl act hs, sub_eq_zero]
        exact h s hs u v⟩
    ⟨fun h s hs u v w ↦ by
        have hc := congrArg (truncVal n s) (h u v w)
        rw [truncVal_rboTernaryDefect_orderNMap_inl act hs, truncVal_zero] at hc
        exact sub_eq_zero.mp hc,
      fun h u v w ↦ baseChange_truncPoly_ext.mpr fun s hs ↦ by
        rw [truncVal_zero, truncVal_rboTernaryDefect_orderNMap_inl act hs, sub_eq_zero]
        exact h s hs u v w⟩

/-- Two sequences agreeing in all degrees `≤ n` simultaneously satisfy `IsOrderNDeformation`. -/
theorem isOrderNDeformation_congr {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {n : ℕ} {𝔗 𝔗' : ℕ → H →ₗ[R] G} (hagree : ∀ k ≤ n, 𝔗' k = 𝔗 k) :
    IsOrderNDeformation act T n 𝔗' ↔ IsOrderNDeformation act T n 𝔗 := by
  rw [isOrderNDeformation_iff_antidiagonal, isOrderNDeformation_iff_antidiagonal,
    hagree 0 (Nat.zero_le n)]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun s hs ↦ forall₂_congr fun u v ↦ ?_
    rw [hagree s hs, Finset.sum_congr rfl fun ij hij ↦ by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hagree ij.1 (by omega), hagree ij.2 (by omega)]]
  · refine forall₂_congr fun s hs ↦ forall₃_congr fun u v w ↦ ?_
    rw [hagree s hs, Finset.sum_congr rfl fun pq hpq ↦ Finset.sum_congr rfl fun ij hij ↦ by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hagree ij.1 (by omega), hagree ij.2 (by omega), hagree pq.2 (by omega)]]

/-- The degree-`0` coefficient `T` of any order-`n` deformation is a weight-`1` relative
Rota–Baxter operator. -/
theorem IsOrderNDeformation.isRelativeRotaBaxterOp {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (hdef : IsOrderNDeformation act T n 𝔗) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T := by
  rcases (isOrderNDeformation_iff_antidiagonal act T n 𝔗).mp hdef with ⟨h0, hbin, hter⟩
  rw [isRelativeRotaBaxterOp_one_iff]
  refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
  · have hb := hbin 0 (Nat.zero_le n) u v
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0] at hb
    apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr hb]; simp only [map_add, map_sub]; abel
  · have ht := hter 0 (Nat.zero_le n) u v w
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0] at ht
    apply eq_of_sub_eq_zero; rw [← sub_eq_zero.mpr ht]; simp only [map_add, map_sub]; abel

/-- Order-`m` deformations restrict to order-`n` deformations whenever `n ≤ m`. -/
theorem isOrderNDeformation_mono {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {m n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (hdef : IsOrderNDeformation act T m 𝔗) (hnm : n ≤ m) :
    IsOrderNDeformation act T n 𝔗 := by
  rcases (isOrderNDeformation_iff_antidiagonal act T m 𝔗).mp hdef with ⟨h0, hbin, hter⟩
  exact (isOrderNDeformation_iff_antidiagonal act T n 𝔗).mpr
    ⟨h0, fun s hs ↦ hbin s (le_trans hs hnm), fun s hs ↦ hter s (le_trans hs hnm)⟩

/-- Order-`1` deformations with `𝔗 0 = T` correspond bijectively to `1`-cocycles in
`rboCocycles act T hT 1`. -/
theorem isOrderNDeformation_one_iff_cocycle [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) :
    IsOrderNDeformation act T 1 𝔗 ↔
      (RBOCochain.oneEquiv act T hT).symm (𝔗 1) ∈ rboCocycles act T hT 1 := by
  rw [isOrderNDeformation_iff_antidiagonal, mem_rboCocycles_one_iff_expanded]
  simp only [LinearEquiv.apply_symm_apply, h0, true_and]
  have hT_eq := (isRelativeRotaBaxterOp_one_iff act T).mp hT
  refine ⟨fun ⟨hb, ht⟩ ↦ ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs u v ↦ ?_,
      fun s hs u v w ↦ ?_⟩⟩
  · have h := hb 1 le_rfl u v
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, h0] at h
    rw [← sub_eq_zero.mpr h]; simp only [map_add, map_sub]; abel
  · have h := ht 1 le_rfl u v w
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, h0] at h
    rw [← sub_eq_zero.mpr h]; simp only [map_add, map_sub]; abel
  · interval_cases s
    · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0]
      rw [hT_eq.1 u v]; simp only [map_add, map_sub]; abel
    · have h := h1 u v
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, h0]
      apply eq_of_sub_eq_zero; rw [← h]; simp only [map_add, map_sub]; abel
  · interval_cases s
    · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0]
      rw [hT_eq.2 u v w]; simp only [map_add, map_sub]; abel
    · have h := h2 u v w
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, h0]
      apply eq_of_sub_eq_zero; rw [← h]; simp only [map_add, map_sub]; abel

/-- Replace the degree-`(n + 1)` term of a coefficient sequence `𝔗` by `T_next`. -/
def extendSeq (𝔗 : ℕ → H →ₗ[R] G) (n : ℕ) (T_next : H →ₗ[R] G) (k : ℕ) : H →ₗ[R] G :=
  if k = n + 1 then T_next else 𝔗 k

/-- Degree-`(n + 1)` value of `extendSeq 𝔗 n T_next`. -/
@[simp] theorem extendSeq_succ (𝔗 : ℕ → H →ₗ[R] G) (n : ℕ) (T_next : H →ₗ[R] G) :
    extendSeq 𝔗 n T_next (n + 1) = T_next := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
/-- Values of `extendSeq` outside degree `n + 1`. -/
@[simp] theorem extendSeq_of_ne (𝔗 : ℕ → H →ₗ[R] G) (n : ℕ) (T_next : H →ₗ[R] G)
    {k : ℕ} (hk : k ≠ n + 1) : extendSeq 𝔗 n T_next k = 𝔗 k :=
  ite_eq_right_iff.mpr fun h ↦ (hk h).elim
/-- Values of `extendSeq` in degrees `≤ n`. -/
@[simp] theorem extendSeq_of_le (𝔗 : ℕ → H →ₗ[R] G) (n : ℕ) (T_next : H →ₗ[R] G)
    {k : ℕ} (hk : k ≤ n) : extendSeq 𝔗 n T_next k = 𝔗 k :=
  extendSeq_of_ne 𝔗 n T_next (by omega)

/-- Definition 5.13 (`main.tex:1245–1247`): an order-`n` deformation `𝔗` is extendable if there
exists `T_{n+1} : H →ₗ[R] G` such that `𝔗 + T_{n+1} t^(n+1)` is an order-`(n + 1)` deformation.
-/
def IsExtendableOrderNDeformation (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) : Prop :=
  ∃ T_next : H →ₗ[R] G, IsOrderNDeformation act T (n + 1) (extendSeq 𝔗 n T_next)

/-- Defining equivalence for `IsExtendableOrderNDeformation`. -/
theorem isExtendableOrderNDeformation_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    IsExtendableOrderNDeformation act T n 𝔗 ↔
      ∃ T_next : H →ₗ[R] G, IsOrderNDeformation act T (n + 1) (extendSeq 𝔗 n T_next) :=
  by rfl

/-- Sequence characterization of `IsExtendableOrderNDeformation`. -/
theorem isExtendableOrderNDeformation_iff_exists_seq (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    IsExtendableOrderNDeformation act T n 𝔗 ↔
      ∃ 𝔗' : ℕ → H →ₗ[R] G, (∀ k ≤ n, 𝔗' k = 𝔗 k) ∧ IsOrderNDeformation act T (n + 1) 𝔗' := by
  refine ⟨fun ⟨T_next, hdef⟩ ↦ ⟨extendSeq 𝔗 n T_next, fun k hk ↦ extendSeq_of_le _ _ _ hk, hdef⟩,
    fun ⟨𝔗', hagree, hdef⟩ ↦ ⟨𝔗' (n + 1), (isOrderNDeformation_congr fun k hk ↦ ?_).mpr hdef⟩⟩
  by_cases hkn : k = n + 1
  · subst hkn; simp
  · rw [extendSeq_of_ne _ _ _ hkn, hagree k (by omega)]

end OrderNDeformation

/-! ### 2. Obstruction `2`-Cochain, Defect-Bianchi Cocycle Proof, and Theorem 5.14 -/

section ObstructionTheory

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Binary obstruction bilinear map `Ob_I^T : H →ₗ[R] H →ₗ[R] G` at order `n`. -/
def obstructionBinary (act : LieYamaguti.Action LYG LYH) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] G :=
  LinearMap.mk₂ R
    (fun u v ↦ ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter
        (fun ij ↦ 1 ≤ ij.1 ∧ 1 ≤ ij.2),
      (LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) -
        𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u)))
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_smul, map_sub, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_smul, map_sub, LinearMap.smul_apply, smul_sub])

/-- Pointwise evaluation of `obstructionBinary`. -/
@[simp] theorem obstructionBinary_apply (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u v : H) :
    obstructionBinary act n 𝔗 u v =
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter
          (fun ij ↦ 1 ≤ ij.1 ∧ 1 ≤ ij.2),
        (LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) -
          𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u)) :=
  by simp [obstructionBinary]

/-- Diagonal vanishing of `obstructionBinary` when `2` is invertible in `R`. -/
theorem obstructionBinary_self [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u : H) : obstructionBinary act n 𝔗 u u = 0 := by
  rw [obstructionBinary_apply]
  have hterm : ∀ ij : ℕ × ℕ,
      LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 u) -
          𝔗 ij.1 (act.rho (𝔗 ij.2 u) u - act.rho (𝔗 ij.2 u) u) =
        LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 u) := fun _ ↦ by simp
  simp_rw [hterm]
  refine Finset.sum_involution (fun ij _ ↦ ij.swap)
    (fun ij _ ↦ by
      rw [Prod.fst_swap, Prod.snd_swap, LYG.bracket_skew (𝔗 ij.1 u) (𝔗 ij.2 u)]
      abel)
    (fun ij _ hne heq ↦ hne (by
      have h12 : ij.1 = ij.2 := congrArg Prod.snd heq
      rw [h12, LYG.bracket_self]))
    (fun ij hij ↦ by
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
      exact ⟨by rw [Prod.fst_swap, Prod.snd_swap]; omega, hij.2.2, hij.2.1⟩)
    (fun _ _ ↦ Prod.swap_swap _)

/-- Ternary obstruction trilinear map `Ob_II^T : H →ₗ[R] H →ₗ[R] H →ₗ[R] G` at order `n`
(repaired ternary index range `0 ≤ i, j, k ≤ n` with `i + j + k = n + 1`). -/
def obstructionTernary (act : LieYamaguti.Action LYG LYH) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] G :=
  ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun pq ↦ pq.2 ≤ n),
    ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal pq.1).filter (fun ij ↦ ij.1 ≤ n ∧ ij.2 ≤ n),
      { toFun := fun u ↦ LinearMap.mk₂ R
          (fun v w ↦ LYG.triple (𝔗 ij.1 u) (𝔗 ij.2 v) (𝔗 pq.2 w) -
            𝔗 ij.1 (act.derivOp (𝔗 ij.2 u) (𝔗 pq.2 v) w +
              act.theta (𝔗 ij.2 v) (𝔗 pq.2 w) u - act.theta (𝔗 ij.2 u) (𝔗 pq.2 w) v))
          (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, map_add, map_sub, LinearMap.smul_apply,
            smul_add, smul_sub])
          (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by simp only [map_smul, map_add, map_sub, LinearMap.smul_apply,
            smul_add, smul_sub])
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.mk₂_apply, map_add, map_sub, LinearMap.add_apply]; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.mk₂_apply, RingHom.id_apply, map_smul, map_add, map_sub,
            LinearMap.smul_apply, smul_add, smul_sub] }

/-- Pointwise evaluation of `obstructionTernary`. -/
@[simp] theorem obstructionTernary_apply (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u v w : H) :
    obstructionTernary act n 𝔗 u v w =
      ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter (fun pq ↦ pq.2 ≤ n),
        ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal pq.1).filter
            (fun ij ↦ ij.1 ≤ n ∧ ij.2 ≤ n),
          (LYG.triple (𝔗 ij.1 u) (𝔗 ij.2 v) (𝔗 pq.2 w) -
            𝔗 ij.1 (act.derivOp (𝔗 ij.2 u) (𝔗 pq.2 v) w +
              act.theta (𝔗 ij.2 v) (𝔗 pq.2 w) u - act.theta (𝔗 ij.2 u) (𝔗 pq.2 w) v)) := by
  simp [obstructionTernary, LinearMap.sum_apply]

/-- Explicit triple-sum representation of `obstructionTernary` over
`{(i, j, k) ∈ range (n + 1) × range (n + 1) × range (n + 1) | i + j + k = n + 1}`. -/
theorem obstructionTernary_eq_sum_triple (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u v w : H) :
    obstructionTernary act n 𝔗 u v w =
      ∑ t ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1),
        (LYG.triple (𝔗 t.1 u) (𝔗 t.2.1 v) (𝔗 t.2.2 w) -
          𝔗 t.1 (act.derivOp (𝔗 t.2.1 u) (𝔗 t.2.2 v) w +
            act.theta (𝔗 t.2.1 v) (𝔗 t.2.2 w) u - act.theta (𝔗 t.2.1 u) (𝔗 t.2.2 w) v)) := by
  rw [obstructionTernary_apply, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ (x.2.1, x.2.2, x.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨p, c⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨p₁, c₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨p₂, c₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
    rcases Prod.mk.inj heq with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    have hp : p₁ = p₂ := by rw [← h₁.2.1, ← h₂.2.1]
    subst hp; rfl
  · rintro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    refine ⟨⟨(a + b, c), (a, b)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ?_,
      Finset.mem_filter.mpr ?_⟩, rfl⟩
    · exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ht.2, Nat.lt_succ_iff.mp ht.1.2.2⟩
    · exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl,
        Nat.lt_succ_iff.mp ht.1.1, Nat.lt_succ_iff.mp ht.1.2.1⟩

/-- Diagonal vanishing of `obstructionTernary` when `2` is invertible in `R`. -/
theorem obstructionTernary_self [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u w : H) : obstructionTernary act n 𝔗 u u w = 0 := by
  rw [obstructionTernary_eq_sum_triple]
  set S := (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1)
  have hsplit : (∑ t ∈ S, (LYG.triple (𝔗 t.1 u) (𝔗 t.2.1 u) (𝔗 t.2.2 w) -
      𝔗 t.1 (act.derivOp (𝔗 t.2.1 u) (𝔗 t.2.2 u) w +
        act.theta (𝔗 t.2.1 u) (𝔗 t.2.2 w) u - act.theta (𝔗 t.2.1 u) (𝔗 t.2.2 w) u))) =
      (∑ t ∈ S, LYG.triple (𝔗 t.1 u) (𝔗 t.2.1 u) (𝔗 t.2.2 w)) -
      ∑ t ∈ S, 𝔗 t.1 (act.derivOp (𝔗 t.2.1 u) (𝔗 t.2.2 u) w) := by
    simp_rw [add_sub_cancel_right, Finset.sum_sub_distrib]
  have h1 : ∑ t ∈ S, LYG.triple (𝔗 t.1 u) (𝔗 t.2.1 u) (𝔗 t.2.2 w) = 0 :=
    Finset.sum_involution (fun t _ ↦ (t.2.1, t.1, t.2.2))
      (fun t _ ↦ by
        rw [LYG.triple_skew_left (𝔗 t.1 u) (𝔗 t.2.1 u) (𝔗 t.2.2 w)]; abel)
      (fun t _ hne heq ↦ hne (by
        have h12 : t.1 = t.2.1 := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) heq
        rw [h12, LYG.triple_self_left]))
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∑ t ∈ S, 𝔗 t.1 (act.derivOp (𝔗 t.2.1 u) (𝔗 t.2.2 u) w) = 0 :=
    Finset.sum_involution (fun t _ ↦ (t.1, t.2.2, t.2.1))
      (fun t _ ↦ by
        dsimp only; rw [act.derivOp_skew, LinearMap.neg_apply, map_neg]; abel)
      (fun t _ hne heq ↦ hne (by
        have h23 : t.2.1 = t.2.2 := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) heq
        rw [h23, act.derivOp_self, LinearMap.zero_apply, map_zero]))
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, h1, h2, sub_zero]

/-- The obstruction `2`-cochain `Ob^T = (Ob_I^T, Ob_II^T) ∈ ℭ_T^2(H, G)` associated to an
order-`n` deformation `𝔗`. -/
noncomputable def obstructionCochain [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    RBOCochain act T hT 2 :=
  mkRBOCochainTwo act T hT (obstructionBinary act n 𝔗) (obstructionBinary_self act n 𝔗)
    (obstructionTernary act n 𝔗) (obstructionTernary_self act n 𝔗)

/-- First component of `obstructionCochain` evaluated on an elementary wedge pair `u ∧ v`. -/
@[simp] theorem obstructionCochain_fst_wedgePair [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) (u v : H) :
    (RBOCochain.succSuccEquiv act T hT 0 (obstructionCochain act T hT n 𝔗)).1
      ![LieYamaguti.wedgePair R u v] = obstructionBinary act n 𝔗 u v :=
  mkRBOCochainTwo_fst_wedgePair act T hT _ _ _ _ u v

/-- Second component of `obstructionCochain` evaluated on `u ∧ v` and `w`. -/
@[simp] theorem obstructionCochain_snd_wedgePair [Invertible (2 : R)]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G)
    (u v w : H) :
    (RBOCochain.succSuccEquiv act T hT 0 (obstructionCochain act T hT n 𝔗)).2
      ![LieYamaguti.wedgePair R u v] w = obstructionTernary act n 𝔗 u v w :=
  mkRBOCochainTwo_snd_wedgePair act T hT _ _ _ _ u v w

private theorem sum_antidiag_succ_split {M : Type*} [AddCommGroup M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), f ij =
      f (n + 1, 0) + f (0, n + 1) +
        ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter
            (fun ij ↦ 1 ≤ ij.1 ∧ 1 ≤ ij.2), f ij := by
  have h1 : (n + 1, 0) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)
  have h2 : (0, n + 1) ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).erase (n + 1, 0) :=
    Finset.mem_erase.mpr ⟨by simp, Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)⟩
  rw [← Finset.add_sum_erase _ f h1, ← Finset.add_sum_erase _ f h2, add_assoc]
  congr 2; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨a, b⟩; simp only [Finset.mem_erase, Finset.mem_filter,
    Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq, ne_eq]; omega

private theorem sum_antidiag_fst_three_eq {M : Type*} [AddCommMonoid M] (s : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1, f ij.1 ij.2 pq.2) =
      ∑ t ∈ (Finset.range (s + 1) ×ˢ Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = s), f t.1 t.2.1 t.2.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ (x.2.1, x.2.2, x.1.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨p, c⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  · rintro ⟨⟨p₁, c₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨p₂, c₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂
    rcases Prod.mk.inj heq with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    have hp : p₁ = p₂ := by rw [← h₁.2, ← h₂.2]
    subst hp; rfl
  · rintro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    exact ⟨⟨(a + b, c), (a, b)⟩, Finset.mem_sigma.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ht.2,
       Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, rfl⟩

private theorem sum_triple_succ_split {M : Type*} [AddCommGroup M] (n : ℕ)
    (f : ℕ × ℕ × ℕ → M) :
    (∑ t ∈ (Finset.range (n + 2) ×ˢ Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter
        (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1), f t) =
      f (n + 1, 0, 0) + f (0, n + 1, 0) + f (0, 0, n + 1) +
        ∑ t ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1), f t := by
  set U := (Finset.range (n + 2) ×ˢ Finset.range (n + 2) ×ˢ Finset.range (n + 2)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1)
  have h1 : (n + 1, 0, 0) ∈ U := by simp [U]
  have h2 : (0, n + 1, 0) ∈ U.erase (n + 1, 0, 0) := by simp [U]
  have h3 : (0, 0, n + 1) ∈ (U.erase (n + 1, 0, 0)).erase (0, n + 1, 0) := by simp [U]
  rw [← Finset.add_sum_erase U f h1, ← Finset.add_sum_erase _ f h2,
    ← Finset.add_sum_erase _ f h3, add_assoc, add_assoc]
  congr 3; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨a, b, c⟩; simp only [U, Finset.mem_erase, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.mk.injEq, ne_eq]; omega

private theorem truncVal_rboBinaryDefect_extendSeq_succ (act : LieYamaguti.Action LYG LYH)
    {n : ℕ} (𝔗 : ℕ → H →ₗ[R] G) (T_next : H →ₗ[R] G) (u v : H) :
    truncVal (n + 1) (n + 1)
      (rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)) =
      obstructionBinary act n 𝔗 u v +
        (LYG.bracket (T_next u) (𝔗 0 v) + LYG.bracket (𝔗 0 u) (T_next v) +
          𝔗 0 (act.rho (T_next v) u - act.rho (T_next u) v) -
          T_next (act.rho (𝔗 0 u) v - act.rho (𝔗 0 v) u + LYH.bracket u v)) := by
  rw [truncVal_rboBinaryDefect_orderNMap_inl act (le_refl (n + 1)),
    sum_antidiag_succ_split n, extendSeq_succ, extendSeq_of_le 𝔗 n T_next (Nat.zero_le n),
    obstructionBinary_apply]
  have hrem : (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter
        (fun ij ↦ 1 ≤ ij.1 ∧ 1 ≤ ij.2),
      (LYG.bracket (extendSeq 𝔗 n T_next ij.1 u) (extendSeq 𝔗 n T_next ij.2 v) -
        extendSeq 𝔗 n T_next ij.1 (act.rho (extendSeq 𝔗 n T_next ij.2 u) v -
          act.rho (extendSeq 𝔗 n T_next ij.2 v) u))) =
      ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (n + 1)).filter
          (fun ij ↦ 1 ≤ ij.1 ∧ 1 ≤ ij.2),
        (LYG.bracket (𝔗 ij.1 u) (𝔗 ij.2 v) -
          𝔗 ij.1 (act.rho (𝔗 ij.2 u) v - act.rho (𝔗 ij.2 v) u)) :=
    Finset.sum_congr rfl fun ij hij ↦ by
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [extendSeq_of_le 𝔗 n T_next (by omega), extendSeq_of_le 𝔗 n T_next (by omega)]
  rw [hrem]; simp only [map_add, map_sub]; abel

private theorem truncVal_rboTernaryDefect_extendSeq_succ (act : LieYamaguti.Action LYG LYH)
    {n : ℕ} (𝔗 : ℕ → H →ₗ[R] G) (T_next : H →ₗ[R] G) (u v w : H) :
    truncVal (n + 1) (n + 1)
      (rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w)) =
      obstructionTernary act n 𝔗 u v w +
        (LYG.triple (T_next u) (𝔗 0 v) (𝔗 0 w) +
          LYG.triple (𝔗 0 u) (T_next v) (𝔗 0 w) +
          LYG.triple (𝔗 0 u) (𝔗 0 v) (T_next w) -
          𝔗 0 (act.derivOp (T_next u) (𝔗 0 v) w + act.derivOp (𝔗 0 u) (T_next v) w +
            act.theta (T_next v) (𝔗 0 w) u + act.theta (𝔗 0 v) (T_next w) u -
            act.theta (T_next u) (𝔗 0 w) v - act.theta (𝔗 0 u) (T_next w) v) -
          T_next (act.derivOp (𝔗 0 u) (𝔗 0 v) w +
            act.theta (𝔗 0 v) (𝔗 0 w) u - act.theta (𝔗 0 u) (𝔗 0 w) v +
            LYH.triple u v w)) := by
  rw [truncVal_rboTernaryDefect_orderNMap_inl act (le_refl (n + 1)),
    sum_antidiag_fst_three_eq (n + 1) (fun a b c ↦
      LYG.triple (extendSeq 𝔗 n T_next a u) (extendSeq 𝔗 n T_next b v)
        (extendSeq 𝔗 n T_next c w) -
      extendSeq 𝔗 n T_next a (act.derivOp (extendSeq 𝔗 n T_next b u)
          (extendSeq 𝔗 n T_next c v) w +
        act.theta (extendSeq 𝔗 n T_next b v) (extendSeq 𝔗 n T_next c w) u -
        act.theta (extendSeq 𝔗 n T_next b u) (extendSeq 𝔗 n T_next c w) v)),
    sum_triple_succ_split n, extendSeq_succ, extendSeq_of_le 𝔗 n T_next (Nat.zero_le n)]
  have hrem : (∑ t ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = n + 1),
        (LYG.triple (extendSeq 𝔗 n T_next t.1 u) (extendSeq 𝔗 n T_next t.2.1 v)
            (extendSeq 𝔗 n T_next t.2.2 w) -
          extendSeq 𝔗 n T_next t.1
            (act.derivOp (extendSeq 𝔗 n T_next t.2.1 u) (extendSeq 𝔗 n T_next t.2.2 v) w +
              act.theta (extendSeq 𝔗 n T_next t.2.1 v) (extendSeq 𝔗 n T_next t.2.2 w) u -
              act.theta (extendSeq 𝔗 n T_next t.2.1 u) (extendSeq 𝔗 n T_next t.2.2 w) v))) =
      obstructionTernary act n 𝔗 u v w := by
    rw [obstructionTernary_eq_sum_triple]
    exact Finset.sum_congr rfl fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      rw [extendSeq_of_le _ _ _ (by omega), extendSeq_of_le _ _ _ (by omega),
        extendSeq_of_le _ _ _ (by omega)]
  rw [hrem]; simp only [map_add, map_sub]; abel

private theorem truncVal_rboBinaryDefect_extendSeq_of_le {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n s : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (hdef : IsOrderNDeformation act T n 𝔗)
    (hs : s ≤ n) (T_next : H →ₗ[R] G) (u v : H) :
    truncVal (n + 1) s
      (rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)) = 0 := by
  rcases (isOrderNDeformation_iff_antidiagonal act T n 𝔗).mp hdef with ⟨_, hbin, _⟩
  rw [truncVal_rboBinaryDefect_orderNMap_inl act (by omega),
    extendSeq_of_le _ _ _ hs, sub_eq_zero, ← hbin s hs u v]
  exact Finset.sum_congr rfl fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [extendSeq_of_le _ _ _ (by omega), extendSeq_of_le _ _ _ (by omega)]

private theorem truncVal_rboTernaryDefect_extendSeq_of_le {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n s : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (hdef : IsOrderNDeformation act T n 𝔗)
    (hs : s ≤ n) (T_next : H →ₗ[R] G) (u v w : H) :
    truncVal (n + 1) s
      (rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w)) = 0 := by
  rcases (isOrderNDeformation_iff_antidiagonal act T n 𝔗).mp hdef with ⟨_, _, hter⟩
  rw [truncVal_rboTernaryDefect_orderNMap_inl act (by omega),
    extendSeq_of_le _ _ _ hs, sub_eq_zero, ← hter s hs u v w]
  exact Finset.sum_congr rfl fun pq hpq ↦ Finset.sum_congr rfl fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [extendSeq_of_le _ _ _ (by omega), extendSeq_of_le _ _ _ (by omega),
      extendSeq_of_le _ _ _ (by omega)]

section DefectBianchi

section SemidirectIdentities

variable {S GS HS : Type*} [CommRing S]
variable [AddCommGroup GS] [Module S GS] [AddCommGroup HS] [Module S HS]
variable {LYGS : LieYamaguti.Algebra S GS} {LYHS : LieYamaguti.Algebra S HS}
variable (actS : LieYamaguti.Action LYGS LYHS) (Φ : HS →ₗ[S] GS)

private def sdBr (a b : HS) : HS := actS.rho (Φ a) b - actS.rho (Φ b) a + LYHS.bracket a b

private def sdTr (a b c : HS) : HS :=
  actS.derivOp (Φ a) (Φ b) c + actS.theta (Φ b) (Φ c) a -
    actS.theta (Φ a) (Φ c) b + LYHS.triple a b c

private def sdPhiRho (a : HS) (g : GS) : GS := LYGS.bracket (Φ a) g + Φ (actS.rho g a)

private def sdPhiMu (a b : HS) (g : GS) : GS :=
  LYGS.triple g (Φ a) (Φ b) - Φ (actS.derivOp g (Φ a) b - actS.theta g (Φ b) a)

private def sdPhiDT (a b : HS) (g : GS) : GS :=
  LYGS.triple (Φ a) (Φ b) g - Φ (actS.theta (Φ b) g a - actS.theta (Φ a) g b)

private theorem sdPhiRho_smul (a : HS) (s : S) (g : GS) :
    sdPhiRho actS Φ a (s • g) = s • sdPhiRho actS Φ a g := by
  simp [sdPhiRho, smul_add]

private theorem sdPhiMu_smul (a b : HS) (s : S) (g : GS) :
    sdPhiMu actS Φ a b (s • g) = s • sdPhiMu actS Φ a b g := by
  simp [sdPhiMu, smul_sub]

private theorem sdPhiDT_smul (a b : HS) (s : S) (g : GS) :
    sdPhiDT actS Φ a b (s • g) = s • sdPhiDT actS Φ a b g := by
  simp [sdPhiDT, smul_sub]

private def sdProjMap : GS × HS →ₗ[S] GS where
  toFun p := p.1 - Φ p.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by simp [smul_sub]

@[simp] private theorem sdProjMap_apply (p : GS × HS) : sdProjMap Φ p = p.1 - Φ p.2 := rfl

private theorem sdGraph_lyBracket_decomp (a b : HS) :
    actS.semidirect.bracket (Φ a, a) (Φ b, b) =
      (Φ (sdBr actS Φ a b), sdBr actS Φ a b) + (rboBinaryDefect actS Φ a b, 0) := by
  ext <;> simp [actS.semidirect_bracket_apply, sdBr, rboBinaryDefect_apply]

private theorem sdGraph_lyTriple_decomp (a b c : HS) :
    actS.semidirect.triple (Φ a, a) (Φ b, b) (Φ c, c) =
      (Φ (sdTr actS Φ a b c), sdTr actS Φ a b c) + (rboTernaryDefect actS Φ a b c, 0) := by
  ext <;> simp [actS.semidirect_triple_apply, sdTr, rboTernaryDefect_apply]

private theorem sdProj_graph_inl_bracket (a : HS) (g : GS) :
    sdProjMap Φ (actS.semidirect.bracket (Φ a, a) (g, 0)) =
      sdPhiRho actS Φ a g := by
  rw [actS.semidirect_bracket_apply, sdProjMap_apply]
  simp [sdPhiRho]

private theorem sdProj_inl_graph_bracket (g : GS) (a : HS) :
    sdProjMap Φ (actS.semidirect.bracket (g, 0) (Φ a, a)) =
      -sdPhiRho actS Φ a g := by
  rw [actS.semidirect.bracket_skew (g, 0) (Φ a, a), map_neg,
    sdProj_graph_inl_bracket]

private theorem sdProj_graph_inl_triple_right (a b : HS) (g : GS) :
    sdProjMap Φ (actS.semidirect.triple (Φ a, a) (Φ b, b) (g, 0)) =
      sdPhiDT actS Φ a b g := by
  rw [actS.semidirect_triple_apply, sdProjMap_apply]
  simp [sdPhiDT]

private theorem sdProj_inl_graph_triple_left (g : GS) (a b : HS) :
    sdProjMap Φ (actS.semidirect.triple (g, 0) (Φ a, a) (Φ b, b)) =
      sdPhiMu actS Φ a b g := by
  rw [actS.semidirect_triple_apply, sdProjMap_apply]
  simp [sdPhiMu]

private theorem sdProj_graph_inl_triple_mid (a : HS) (g : GS) (b : HS) :
    sdProjMap Φ (actS.semidirect.triple (Φ a, a) (g, 0) (Φ b, b)) =
      -sdPhiMu actS Φ a b g := by
  rw [actS.semidirect.triple_skew_left (Φ a, a) (g, 0) (Φ b, b), map_neg,
    sdProj_inl_graph_triple_left]

private theorem sdProj_graph_bracket (a b : HS) :
    sdProjMap Φ (actS.semidirect.bracket (Φ a, a) (Φ b, b)) =
      rboBinaryDefect actS Φ a b := by
  rw [actS.semidirect_bracket_apply, sdProjMap_apply]
  simp [rboBinaryDefect_apply]

private theorem sdProj_graph_triple (a b c : HS) :
    sdProjMap Φ (actS.semidirect.triple (Φ a, a) (Φ b, b) (Φ c, c)) =
      rboTernaryDefect actS Φ a b c := by
  rw [actS.semidirect_triple_apply, sdProjMap_apply]
  simp [rboTernaryDefect_apply]

private theorem defect_bianchi_ly3 (x₁ y₁ x₂ y₂ : HS) :
    -(sdPhiRho actS Φ x₂ (rboTernaryDefect actS Φ x₁ y₁ y₂) -
        sdPhiRho actS Φ y₂ (rboTernaryDefect actS Φ x₁ y₁ x₂) -
        rboTernaryDefect actS Φ x₁ y₁ (sdBr actS Φ x₂ y₂)) +
      sdPhiDT actS Φ x₁ y₁ (rboBinaryDefect actS Φ x₂ y₂) -
      rboBinaryDefect actS Φ (sdTr actS Φ x₁ y₁ x₂) y₂ -
      rboBinaryDefect actS Φ x₂ (sdTr actS Φ x₁ y₁ y₂) = 0 := by
  have h3 := congrArg (sdProjMap Φ) (actS.semidirect.triple_bracket_right
    (Φ x₁, x₁) (Φ y₁, y₁) (Φ x₂, x₂) (Φ y₂, y₂))
  rw [sdGraph_lyBracket_decomp actS Φ x₂ y₂, sdGraph_lyTriple_decomp actS Φ x₁ y₁ x₂,
    sdGraph_lyTriple_decomp actS Φ x₁ y₁ y₂] at h3
  simp only [map_add, LinearMap.add_apply, sdProj_graph_triple,
    sdProj_graph_inl_triple_right, sdProj_graph_bracket, sdProj_inl_graph_bracket,
    sdProj_graph_inl_bracket] at h3
  rw [← sub_eq_zero.mpr h3]; abel

private theorem defect_bianchi_ly4 (x₁ y₁ x₂ y₂ z : HS) :
    sdPhiMu actS Φ x₂ z (rboTernaryDefect actS Φ x₁ y₁ y₂) -
      sdPhiMu actS Φ y₂ z (rboTernaryDefect actS Φ x₁ y₁ x₂) +
      sdPhiDT actS Φ x₁ y₁ (rboTernaryDefect actS Φ x₂ y₂ z) -
      sdPhiDT actS Φ x₂ y₂ (rboTernaryDefect actS Φ x₁ y₁ z) -
      rboTernaryDefect actS Φ (sdTr actS Φ x₁ y₁ x₂) y₂ z -
      rboTernaryDefect actS Φ x₂ (sdTr actS Φ x₁ y₁ y₂) z -
      rboTernaryDefect actS Φ x₂ y₂ (sdTr actS Φ x₁ y₁ z) +
      rboTernaryDefect actS Φ x₁ y₁ (sdTr actS Φ x₂ y₂ z) = 0 := by
  have h4 := congrArg (sdProjMap Φ) (actS.semidirect.triple_triple
    (Φ x₁, x₁) (Φ y₁, y₁) (Φ x₂, x₂) (Φ y₂, y₂) (Φ z, z))
  rw [sdGraph_lyTriple_decomp actS Φ x₂ y₂ z, sdGraph_lyTriple_decomp actS Φ x₁ y₁ x₂,
    sdGraph_lyTriple_decomp actS Φ x₁ y₁ y₂, sdGraph_lyTriple_decomp actS Φ x₁ y₁ z] at h4
  simp only [map_add, LinearMap.add_apply, sdProj_graph_triple,
    sdProj_graph_inl_triple_right, sdProj_inl_graph_triple_left,
    sdProj_graph_inl_triple_mid] at h4
  rw [← sub_eq_zero.mpr h4]; abel

end SemidirectIdentities

private theorem truncVal_zero_sdPhiRho {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u : H) (g : G) :
    truncVal (n + 1) 0
      (sdPhiRho (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl g)) = rboRho act T u g := by
  rw [sdPhiRho, truncVal_add, truncVal_bracket (Nat.zero_le _),
    truncVal_orderNMap (Nat.zero_le _), rboRho_apply]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    truncVal_orderNMap_inl (Nat.zero_le _), extendSeq_of_le 𝔗 n 0 (Nat.zero_le n), h0,
    truncVal_inl (Nat.zero_le _), ite_true, BaseChangeYamaguti.baseChangeAction_rho_inl]

private theorem truncVal_zero_sdPhiMu {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u v : H) (g : G) :
    truncVal (n + 1) 0
      (sdPhiMu (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl g)) = rboMu act T u v g := by
  rw [sdPhiMu, truncVal_sub, truncVal_triple (Nat.zero_le _),
    truncVal_orderNMap (Nat.zero_le _), rboMu_apply]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    truncVal_orderNMap_inl (Nat.zero_le _), extendSeq_of_le 𝔗 n 0 (Nat.zero_le n), h0,
    truncVal_inl (Nat.zero_le _), ite_true, truncVal_sub, truncVal_derivOp (Nat.zero_le _),
    truncVal_theta (Nat.zero_le _)]

private theorem truncVal_zero_sdPhiDT {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u v : H) (g : G) :
    truncVal (n + 1) 0
      (sdPhiDT (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl g)) = rboDT act T u v g := by
  rw [sdPhiDT, truncVal_sub, truncVal_triple (Nat.zero_le _),
    truncVal_orderNMap (Nat.zero_le _), rboDT_apply]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    truncVal_orderNMap_inl (Nat.zero_le _), extendSeq_of_le 𝔗 n 0 (Nat.zero_le n), h0,
    truncVal_inl (Nat.zero_le _), ite_true, truncVal_sub, truncVal_theta (Nat.zero_le _)]

private theorem truncVal_zero_sdBr {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (h0 : 𝔗 0 = T) (u v : H) :
    truncVal (n + 1) 0
      (sdBr (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v)) = (act.descentAlgebra T hT).bracket u v := by
  rw [sdBr, truncVal_add, truncVal_sub, truncVal_rho (Nat.zero_le _),
    truncVal_rho (Nat.zero_le _), BaseChangeYamaguti.baseChangeAlgebra_bracket_inl,
    truncVal_inl (Nat.zero_le _)]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    truncVal_orderNMap_inl (Nat.zero_le _), extendSeq_of_le 𝔗 n 0 (Nat.zero_le n), h0,
    truncVal_inl (Nat.zero_le _), ite_true, act.descentAlgebra_bracket_apply]

private theorem truncVal_zero_sdTr {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (h0 : 𝔗 0 = T) (u v w : H) :
    truncVal (n + 1) 0
      (sdTr (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w)) =
      (act.descentAlgebra T hT).triple u v w := by
  rw [sdTr, truncVal_add, truncVal_sub, truncVal_add, truncVal_derivOp (Nat.zero_le _),
    truncVal_theta (Nat.zero_le _), truncVal_theta (Nat.zero_le _),
    BaseChangeYamaguti.baseChangeAlgebra_triple_inl, truncVal_inl (Nat.zero_le _)]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    truncVal_orderNMap_inl (Nat.zero_le _), extendSeq_of_le 𝔗 n 0 (Nat.zero_le n), h0,
    truncVal_inl (Nat.zero_le _), ite_true, act.descentAlgebra_triple_apply]

private theorem truncVal_succ_sdPhiRho_X_pow_smul {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u : H) (g : G) :
    truncVal (n + 1) (n + 1)
      (sdPhiRho (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (truncX R (n + 1) ^ (n + 1) • BaseChangeYamaguti.inl g)) =
      rboRho act T u g := by
  rw [sdPhiRho_smul, truncVal_X_pow_smul (le_refl (n + 1))]
  simp [truncVal_zero_sdPhiRho h0]

private theorem truncVal_succ_sdPhiMu_X_pow_smul {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u v : H) (g : G) :
    truncVal (n + 1) (n + 1)
      (sdPhiMu (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v)
        (truncX R (n + 1) ^ (n + 1) • BaseChangeYamaguti.inl g)) =
      rboMu act T u v g := by
  rw [sdPhiMu_smul, truncVal_X_pow_smul (le_refl (n + 1))]
  simp [truncVal_zero_sdPhiMu h0]

private theorem truncVal_succ_sdPhiDT_X_pow_smul {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G} (h0 : 𝔗 0 = T) (u v : H) (g : G) :
    truncVal (n + 1) (n + 1)
      (sdPhiDT (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
        (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
        (BaseChangeYamaguti.inl v)
        (truncX R (n + 1) ^ (n + 1) • BaseChangeYamaguti.inl g)) =
      rboDT act T u v g := by
  rw [sdPhiDT_smul, truncVal_X_pow_smul (le_refl (n + 1))]
  simp [truncVal_zero_sdPhiDT h0]

private theorem rboBinaryDefect_extendSeq_zero_eq {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) (u v : H) :
    rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
      (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
      (BaseChangeYamaguti.inl v) =
      truncX R (n + 1) ^ (n + 1) • BaseChangeYamaguti.inl (obstructionBinary act n 𝔗 u v) := by
  rw [baseChange_truncPoly_ext]; intro s hs; rw [truncVal_X_pow_smul hs]
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [truncVal_rboBinaryDefect_extendSeq_succ]; simp
  · rw [truncVal_rboBinaryDefect_extendSeq_of_le hdef (Nat.lt_succ_iff.mp hlt) 0 u v,
      ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem rboTernaryDefect_extendSeq_zero_eq {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G} {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) (u v w : H) :
    rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
      (orderNMap R (n + 1) (extendSeq 𝔗 n 0)) (BaseChangeYamaguti.inl u)
      (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w) =
      truncX R (n + 1) ^ (n + 1) •
        BaseChangeYamaguti.inl (obstructionTernary act n 𝔗 u v w) := by
  rw [baseChange_truncPoly_ext]; intro s hs; rw [truncVal_X_pow_smul hs]
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [truncVal_rboTernaryDefect_extendSeq_succ]; simp
  · rw [truncVal_rboTernaryDefect_extendSeq_of_le hdef (Nat.lt_succ_iff.mp hlt) 0 u v w,
      ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem truncVal_succ_linear_eq_inl_zero (n : ℕ)
    (L : BaseChangeYamaguti R (TruncPoly R (n + 1)) H →ₗ[TruncPoly R (n + 1)]
      BaseChangeYamaguti R (TruncPoly R (n + 1)) G)
    (h0 : ∀ (k : ℕ), k ≤ n → ∀ u : H, truncVal (n + 1) k (L (BaseChangeYamaguti.inl u)) = 0)
    (ξ : BaseChangeYamaguti R (TruncPoly R (n + 1)) H) :
    truncVal (n + 1) (n + 1) (L ξ) =
      truncVal (n + 1) (n + 1) (L (BaseChangeYamaguti.inl (truncVal (n + 1) 0 ξ))) := by
  conv_lhs => rw [baseChange_truncPoly_eq_sum ξ]
  simp only [map_sum, map_smul, truncVal_sum, truncVal_X_pow_smul (le_refl (n + 1))]
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · simp
  · intro k _ hk0
    have hk_le : k.val ≤ n + 1 := Nat.le_of_lt_succ k.isLt
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hk_le).elim, h0 (n + 1 - k.val) (by omega)]
  · exact fun hk ↦ (hk (Finset.mem_univ 0)).elim

end DefectBianchi

/-- The obstruction `2`-cochain of any order-`n` deformation is a `2`-cocycle in
`rboCocycles act T hT 2` (proved via the degree-`(n + 1)` defect-Bianchi identity). -/
theorem obstructionCochain_mem_cocycles [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) :
    obstructionCochain act T hT n 𝔗 ∈ rboCocycles act T hT 2 := by
  have h0 : 𝔗 0 = T := hdef.1
  let actS := BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act
  let Φ := orderNMap R (n + 1) (extendSeq 𝔗 n 0)
  let b₂ := rboBinaryDefect actS Φ
  let t₃ := rboTernaryDefect actS Φ
  have hb_l : ∀ ξ v, truncVal (n + 1) (n + 1) (b₂ ξ (BaseChangeYamaguti.inl v)) =
      obstructionBinary act n 𝔗 (truncVal (n + 1) 0 ξ) v := fun ξ v ↦ by
    change truncVal (n + 1) (n + 1) (b₂.flip (BaseChangeYamaguti.inl v) ξ) = _
    rw [truncVal_succ_linear_eq_inl_zero n (b₂.flip (BaseChangeYamaguti.inl v))
      (fun k hk u ↦ truncVal_rboBinaryDefect_extendSeq_of_le hdef hk 0 u v),
      LinearMap.flip_apply, truncVal_rboBinaryDefect_extendSeq_succ]; simp
  have hb_r : ∀ u ξ, truncVal (n + 1) (n + 1) (b₂ (BaseChangeYamaguti.inl u) ξ) =
      obstructionBinary act n 𝔗 u (truncVal (n + 1) 0 ξ) := fun u ξ ↦ by
    rw [truncVal_succ_linear_eq_inl_zero n (b₂ (BaseChangeYamaguti.inl u))
      (fun k hk v ↦ truncVal_rboBinaryDefect_extendSeq_of_le hdef hk 0 u v),
      truncVal_rboBinaryDefect_extendSeq_succ]; simp
  have ht_l : ∀ ξ v w, truncVal (n + 1) (n + 1)
      (t₃ ξ (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w)) =
      obstructionTernary act n 𝔗 (truncVal (n + 1) 0 ξ) v w := fun ξ v w ↦ by
    change truncVal (n + 1) (n + 1)
      ((t₃.flip (BaseChangeYamaguti.inl v)).flip (BaseChangeYamaguti.inl w) ξ) = _
    rw [truncVal_succ_linear_eq_inl_zero n ((t₃.flip (BaseChangeYamaguti.inl v)).flip
      (BaseChangeYamaguti.inl w))
      (fun k hk u ↦ truncVal_rboTernaryDefect_extendSeq_of_le hdef hk 0 u v w),
      LinearMap.flip_apply, LinearMap.flip_apply, truncVal_rboTernaryDefect_extendSeq_succ]; simp
  have ht_m : ∀ u ξ w, truncVal (n + 1) (n + 1)
      (t₃ (BaseChangeYamaguti.inl u) ξ (BaseChangeYamaguti.inl w)) =
      obstructionTernary act n 𝔗 u (truncVal (n + 1) 0 ξ) w := fun u ξ w ↦ by
    change truncVal (n + 1) (n + 1)
      ((t₃ (BaseChangeYamaguti.inl u)).flip (BaseChangeYamaguti.inl w) ξ) = _
    rw [truncVal_succ_linear_eq_inl_zero n ((t₃ (BaseChangeYamaguti.inl u)).flip
      (BaseChangeYamaguti.inl w))
      (fun k hk v ↦ truncVal_rboTernaryDefect_extendSeq_of_le hdef hk 0 u v w),
      LinearMap.flip_apply, truncVal_rboTernaryDefect_extendSeq_succ]; simp
  have ht_r : ∀ u v ξ, truncVal (n + 1) (n + 1)
      (t₃ (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) ξ) =
      obstructionTernary act n 𝔗 u v (truncVal (n + 1) 0 ξ) := fun u v ξ ↦ by
    rw [truncVal_succ_linear_eq_inl_zero n
        (t₃ (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v))
      (fun k hk w ↦ truncVal_rboTernaryDefect_extendSeq_of_le hdef hk 0 u v w),
      truncVal_rboTernaryDefect_extendSeq_succ]; simp
  rw [mem_rboCocycles_two_iff]
  refine ⟨fun u₁ v₁ u₂ v₂ ↦ ?_, fun u₁ v₁ u₂ v₂ w ↦ ?_⟩
  · rw [rboCoboundary_two_fst_wedgePair]
    simp only [obstructionCochain_fst_wedgePair, obstructionCochain_snd_wedgePair]
    have hdb := congrArg (truncVal (n + 1) (n + 1)) (defect_bianchi_ly3 actS Φ
      (BaseChangeYamaguti.inl u₁) (BaseChangeYamaguti.inl v₁)
      (BaseChangeYamaguti.inl u₂) (BaseChangeYamaguti.inl v₂))
    rw [truncVal_zero, truncVal_sub, truncVal_sub, truncVal_add, truncVal_neg, truncVal_sub,
      truncVal_sub] at hdb
    change -(truncVal (n + 1) (n + 1) (sdPhiRho actS Φ _ (t₃ _ _ _)) -
        truncVal (n + 1) (n + 1) (sdPhiRho actS Φ _ (t₃ _ _ _)) -
        truncVal (n + 1) (n + 1) (t₃ _ _ _)) +
      truncVal (n + 1) (n + 1) (sdPhiDT actS Φ _ _ (b₂ _ _)) -
      truncVal (n + 1) (n + 1) (b₂ _ _) - truncVal (n + 1) (n + 1) (b₂ _ _) = 0 at hdb
    rw [rboTernaryDefect_extendSeq_zero_eq hdef, rboTernaryDefect_extendSeq_zero_eq hdef,
      rboBinaryDefect_extendSeq_zero_eq hdef, ht_r, hb_l, hb_r] at hdb
    dsimp only [actS, Φ] at hdb
    rw [truncVal_succ_sdPhiRho_X_pow_smul h0, truncVal_succ_sdPhiRho_X_pow_smul h0,
      truncVal_succ_sdPhiDT_X_pow_smul h0, truncVal_zero_sdBr hT h0,
      truncVal_zero_sdTr hT h0, truncVal_zero_sdTr hT h0] at hdb
    exact hdb
  · rw [rboCoboundary_two_snd_wedgePair]
    simp only [obstructionCochain_snd_wedgePair]
    have hdb := congrArg (truncVal (n + 1) (n + 1)) (defect_bianchi_ly4 actS Φ
      (BaseChangeYamaguti.inl u₁) (BaseChangeYamaguti.inl v₁)
      (BaseChangeYamaguti.inl u₂) (BaseChangeYamaguti.inl v₂)
      (BaseChangeYamaguti.inl w))
    rw [truncVal_zero, truncVal_add, truncVal_sub, truncVal_sub, truncVal_sub, truncVal_sub,
      truncVal_add, truncVal_sub] at hdb
    change truncVal (n + 1) (n + 1) (sdPhiMu actS Φ _ _ (t₃ _ _ _)) -
        truncVal (n + 1) (n + 1) (sdPhiMu actS Φ _ _ (t₃ _ _ _)) +
        truncVal (n + 1) (n + 1) (sdPhiDT actS Φ _ _ (t₃ _ _ _)) -
        truncVal (n + 1) (n + 1) (sdPhiDT actS Φ _ _ (t₃ _ _ _)) -
        truncVal (n + 1) (n + 1) (t₃ _ _ _) - truncVal (n + 1) (n + 1) (t₃ _ _ _) -
        truncVal (n + 1) (n + 1) (t₃ _ _ _) + truncVal (n + 1) (n + 1) (t₃ _ _ _) = 0 at hdb
    rw [rboTernaryDefect_extendSeq_zero_eq hdef, rboTernaryDefect_extendSeq_zero_eq hdef,
      rboTernaryDefect_extendSeq_zero_eq hdef, rboTernaryDefect_extendSeq_zero_eq hdef,
      ht_l, ht_m, ht_r, ht_r] at hdb
    dsimp only [actS, Φ] at hdb
    rw [truncVal_succ_sdPhiMu_X_pow_smul h0, truncVal_succ_sdPhiMu_X_pow_smul h0,
      truncVal_succ_sdPhiDT_X_pow_smul h0, truncVal_succ_sdPhiDT_X_pow_smul h0,
      truncVal_zero_sdTr hT h0, truncVal_zero_sdTr hT h0,
      truncVal_zero_sdTr hT h0, truncVal_zero_sdTr hT h0] at hdb
    exact hdb

/-- An order-`n` deformation `𝔗` is extendable to order `n + 1` iff its obstruction `2`-cochain
is a `2`-coboundary `rboCoboundary act T hT 1 c₁`. -/
theorem isExtendableOrderNDeformation_iff_exists_coboundary [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) :
    IsExtendableOrderNDeformation act T n 𝔗 ↔
      ∃ c₁ : RBOCochain act T hT 1,
        obstructionCochain act T hT n 𝔗 = rboCoboundary act T hT 1 c₁ := by
  have h0 : 𝔗 0 = T := hdef.1
  have hext : ∀ T_next : H →ₗ[R] G,
      IsOrderNDeformation act T (n + 1) (extendSeq 𝔗 n T_next) ↔
        obstructionCochain act T hT n 𝔗 =
          rboCoboundary act T hT 1 (-((RBOCochain.oneEquiv act T hT).symm T_next)) := by
    intro T_next
    rw [isOrderNDeformation_iff_inl]
    have h0_ext : extendSeq 𝔗 n T_next 0 = T := by
      rw [extendSeq_of_le 𝔗 n T_next (Nat.zero_le n), h0]
    have hbin_ext :
        (∀ u v : H,
          rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
            (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
            (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) = 0) ↔
        ∀ u v : H,
          (RBOCochain.succSuccEquiv act T hT 0 (obstructionCochain act T hT n 𝔗)).1
              ![LieYamaguti.wedgePair R u v] =
            (RBOCochain.succSuccEquiv act T hT 0
              (rboCoboundary act T hT 1 (-((RBOCochain.oneEquiv act T hT).symm T_next)))).1
              ![LieYamaguti.wedgePair R u v] := by
      refine forall₂_congr fun u v ↦ ?_; rw [baseChange_truncPoly_ext]
      refine ⟨fun hs ↦ ?_, fun heq s hs ↦ ?_⟩
      · have htop := hs (n + 1) (le_refl (n + 1))
        rw [truncVal_zero, truncVal_rboBinaryDefect_extendSeq_succ, h0] at htop
        rw [obstructionCochain_fst_wedgePair, map_neg, map_neg, Prod.fst_neg,
          neg_apply, rboCoboundary_one_fst_wedgePair_expanded,
          LinearEquiv.apply_symm_apply]
        apply eq_of_sub_eq_zero; rw [← htop]; abel
      · rw [truncVal_zero]
        rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [truncVal_rboBinaryDefect_extendSeq_succ, h0]
          rw [obstructionCochain_fst_wedgePair, map_neg, map_neg, Prod.fst_neg,
            neg_apply, rboCoboundary_one_fst_wedgePair_expanded,
            LinearEquiv.apply_symm_apply] at heq
          rw [heq]; abel
        · exact truncVal_rboBinaryDefect_extendSeq_of_le hdef (Nat.lt_succ_iff.mp hlt) T_next u v
    have hter_ext :
        (∀ u v w : H,
          rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R (n + 1)) act)
            (orderNMap R (n + 1) (extendSeq 𝔗 n T_next))
            (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v)
            (BaseChangeYamaguti.inl w) = 0) ↔
        ∀ u v w : H,
          (RBOCochain.succSuccEquiv act T hT 0 (obstructionCochain act T hT n 𝔗)).2
              ![LieYamaguti.wedgePair R u v] w =
            (RBOCochain.succSuccEquiv act T hT 0
              (rboCoboundary act T hT 1 (-((RBOCochain.oneEquiv act T hT).symm T_next)))).2
              ![LieYamaguti.wedgePair R u v] w := by
      refine forall₃_congr fun u v w ↦ ?_; rw [baseChange_truncPoly_ext]
      refine ⟨fun hs ↦ ?_, fun heq s hs ↦ ?_⟩
      · have htop := hs (n + 1) (le_refl (n + 1))
        rw [truncVal_zero, truncVal_rboTernaryDefect_extendSeq_succ, h0] at htop
        rw [obstructionCochain_snd_wedgePair, map_neg, map_neg, Prod.snd_neg,
          neg_apply, LinearMap.neg_apply, rboCoboundary_one_snd_wedgePair_expanded,
          LinearEquiv.apply_symm_apply]
        apply eq_of_sub_eq_zero; rw [← htop]; abel
      · rw [truncVal_zero]
        rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [truncVal_rboTernaryDefect_extendSeq_succ, h0]
          rw [obstructionCochain_snd_wedgePair, map_neg, map_neg, Prod.snd_neg,
            neg_apply, LinearMap.neg_apply,
            rboCoboundary_one_snd_wedgePair_expanded, LinearEquiv.apply_symm_apply] at heq
          rw [heq]; abel
        · exact truncVal_rboTernaryDefect_extendSeq_of_le hdef (Nat.lt_succ_iff.mp hlt) T_next u v w
    rw [hbin_ext, hter_ext]; simp only [h0_ext, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ rboCochain_two_ext h₁ h₂, fun h ↦ ⟨fun _ _ ↦ by rw [h],
      fun _ _ _ ↦ by rw [h]⟩⟩
  rw [isExtendableOrderNDeformation_def]
  exact ⟨fun ⟨T_next, hnext⟩ ↦ ⟨-((RBOCochain.oneEquiv act T hT).symm T_next),
      (hext T_next).mp hnext⟩,
    fun ⟨c₁, hc₁⟩ ↦ ⟨-(RBOCochain.oneEquiv act T hT c₁),
      (hext _).mpr (by simpa [map_neg, neg_neg] using hc₁)⟩⟩

/-- Definition 5.15 (`main.tex:1299–1303`): the obstruction cohomology class
`[Ob^T] ∈ ℋ_T^2(H, G)` attached to an order-`n` deformation `𝔗`. -/
noncomputable def obstructionClass [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) : RBOCohomology act T hT 2 :=
  mkRBOCohomology act T hT 2
    ⟨obstructionCochain act T hT n 𝔗, obstructionCochain_mem_cocycles hT hdef⟩

/-- Theorem 5.14 (`main.tex:1250–1297`, `\label{ob}`): an order-`n` deformation `𝔗` of `T` is
extendable to order `n + 1` if and only if its obstruction class `[Ob^T] ∈ ℋ_T^2(H, G)` vanishes.
-/
theorem isExtendableOrderNDeformation_iff_obstructionClass_eq_zero [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T) {n : ℕ} {𝔗 : ℕ → H →ₗ[R] G}
    (hdef : IsOrderNDeformation act T n 𝔗) :
    IsExtendableOrderNDeformation act T n 𝔗 ↔ obstructionClass hT hdef = 0 := by
  rw [obstructionClass, mkRBOCohomology_eq_zero_iff, mem_rboCoboundaries_succ_iff,
    isExtendableOrderNDeformation_iff_exists_coboundary hT hdef]
  exact ⟨fun ⟨c₁, hc₁⟩ ↦ ⟨c₁, hc₁.symm⟩, fun ⟨c₁, hc₁⟩ ↦ ⟨c₁, hc₁.symm⟩⟩

end ObstructionTheory

end Papers.arxiv_2304_06324
