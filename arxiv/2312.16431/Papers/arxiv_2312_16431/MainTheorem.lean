module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.ExtendedWeylMu
public import Papers.arxiv_2312_16431.PainleveTranslations
public import Papers.arxiv_2312_16431.UniversalSymmetries
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1
public import Papers.arxiv_2312_16431.WeylRelationsA2NA1
public import Papers.arxiv_2312_16431.WeylReviewA2NA1
public import Papers.arxiv_2312_16431.WeylStructureA2NA1
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extended Symmetry $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)})$ and Main Theorem

Formalizes the group structural decompositions, Remark 1.4,
Section 3.2 (lines 1013–1016 and 1213–1231), Remark 3.4 (`\label{remark:wT}`,
$\widetilde{T} = \mu_0 \mu_1$), and Theorem 1.2 of Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`, under standard Lean axioms.

## Main declarations

- `weylGroupA2NA1A1`, `extWeylGroupA2NA1A1`, `weylGroupA2NA1A1_eq_closure`,
  `extWeylGroupA2NA1A1_eq_closure`, `extWeylGroupA2NA1A1_eq_closure_generators`:
  the extended affine Weyl group
  $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)})$ and its unextended subgroup
  $W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)})$ on `RatFuncN K N`.
- `weylGroupA2NA1A1_mulEquiv_prod`, `weylGroupA2NA1A1_mulEquiv_semidirect_prod`,
  `extWeylGroupA2NA1A1_mulEquiv_semidirect`, `extWeylGroupA2NA1A1_mulEquiv_full`:
  explicit group isomorphisms establishing
  $W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \cong
  (\langle s_0,\dots,s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
  \langle \mu_0, \mu_1\rangle$ and
  $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \cong
  ((\langle s_0,\dots,s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
  \langle \mu_0, \mu_1\rangle) \rtimes \langle r\rangle$.
- `mem_extWeylGroupA2NA1_apply_varC`, `muEquiv_not_mem_extWeylGroupA2NA1`,
  `wTEquiv_not_mem_extWeylGroupA2NA1`: proof that $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$
  only acts by $c \mapsto c^{\pm 1}$ while $\mu, \widetilde{T} \notin
  \widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$.
- `wTEquiv`, `wTEquiv_varC`, `wTEquiv_pow_varC`, `not_isOfFinOrder_wTEquiv`:
  Remark 3.4 translation $\widetilde{T} = \mu_0 \mu_1$ shifting $c \mapsto \varepsilon^2 c$.
- `theorem_main`: Theorem 1.2 combining the fundamental relations
  `\eqref{eqns:fundamental_A2NA1}` and `\eqref{eqn:fundamental_mu}`, the Coxeter and semidirect
  product decompositions, the parameter actions of $T_0$, $\hat{T}$, and $\widetilde{T}$, and the
  derivation of `qPA4Evolution` from $T_0$.

## Source correspondence

- Section 1 (`\label{theorem:main}`, lines 240–245):
  `weylGroupA2NA1A1`, `extWeylGroupA2NA1A1`, `mem_extWeylGroupA2NA1_apply_varC`, `theorem_main`.
- Section 3.2 (lines 1013–1016, 1213–1231):
  `muEquiv_not_mem_extWeylGroupA2NA1`, `weylGroupA2NA1A1_mulEquiv_semidirect_prod`,
  `extWeylGroupA2NA1A1_mulEquiv_full`, `wTEquiv`, `wTEquiv_not_mem_extWeylGroupA2NA1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section PrivateHelpers

variable {K : Type*} [Field K] {N : ℕ}

private theorem varC_eq : varC K N = RatFunc.mvX K SymVar.c := rfl
private theorem varT_eq : varT K N = RatFunc.mvX K SymVar.t := rfl
private theorem varQ_eq : varQ K N = varT K N ^ (2 * (N : ℤ) - 1) := rfl
private theorem varEps_eq : varEps K N = varT K N ^ (-(2 * (N : ℤ) + 1)) := rfl

private theorem mvX_pow_ne_one (v : SymVar N) {d : ℕ} (hd : d ≠ 0) :
    RatFunc.mvX K v ^ d ≠ 1 := fun h ↦ by
  rw [RatFunc.mvX_def, ← map_pow,
    ← map_one (algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N))] at h
  have hev := congrArg (MvPolynomial.eval (fun _ : SymVar N ↦ (0 : K)))
    (IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N) h)
  simp [hd] at hev

private theorem varT_pow_ne_one {d : ℕ} (hd : d ≠ 0) : varT K N ^ d ≠ 1 :=
  mvX_pow_ne_one SymVar.t hd

private theorem varT_zpow_eq_one_iff {m : ℤ} : varT K N ^ m = 1 ↔ m = 0 := by
  refine ⟨fun h ↦ Classical.byContradiction fun h0 ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  by_cases hm : 0 ≤ m
  · exact varT_pow_ne_one (K := K) (N := N) (d := m.toNat) (by omega)
      (by rwa [← zpow_natCast, Int.toNat_of_nonneg hm])
  · exact varT_pow_ne_one (K := K) (N := N) (d := (-m).toNat) (by omega)
      (by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one])

private theorem varEps_zpow_eq_one_iff (_hN : 1 ≤ N) {m : ℤ} : varEps K N ^ m = 1 ↔ m = 0 := by
  rw [varEps_eq, ← zpow_mul, varT_zpow_eq_one_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

private theorem varC_sq_ne_varT_zpow (m : ℤ) : varC K N ^ 2 ≠ varT K N ^ m := fun h ↦ by
  have hpow : ∃ k l : ℕ, (varC K N ^ 2 * varT K N ^ k : RatFuncN K N) = varT K N ^ l := by
    by_cases hm : 0 ≤ m
    · exact ⟨0, m.toNat, by rw [pow_zero, mul_one, h, ← zpow_natCast, Int.toNat_of_nonneg hm]⟩
    · exact ⟨(-m).toNat, 0, by
        rw [pow_zero, h, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
          ← zpow_add₀ varT_ne_zero, add_neg_cancel, zpow_zero]⟩
  rcases hpow with ⟨k, l, hkl⟩
  rw [varC_eq, varT_eq, RatFunc.mvX_def, RatFunc.mvX_def, ← map_pow, ← map_pow, ← map_pow,
    ← map_mul] at hkl
  simpa using congrArg (MvPolynomial.eval (fun | SymVar.c => (0 : K) | _ => 1))
    (IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N) hkl)

private theorem varC_sq_ne_varEps_zpow (_hN : 1 ≤ N) (m : ℤ) :
    varC K N ^ 2 ≠ varEps K N ^ m := by
  rw [varEps_eq, ← zpow_mul]; exact varC_sq_ne_varT_zpow _

private theorem piEquiv_two_mul_zpow_varC (hN : 1 ≤ N) (m : ℤ) :
    (piEquiv (K := K) hN ^ (2 * m)) (varC K N) = varC K N := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  simp only [piEquiv_zpow_varC, hev, ↓reduceIte]

private theorem piEquiv_two_mul_zpow_varEps (hN : 1 ≤ N) (m : ℤ) :
    (piEquiv (K := K) hN ^ (2 * m)) (varEps K N) = varEps K N :=
  piEquiv_zpow_varEps hN (2 * m)

private theorem mem_subgroupS_apply_varEps (hN : 1 ≤ N) {s : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (hs : s ∈ subgroupS (K := K) hN) : s (varEps K N) = varEps K N := by
  rw [varEps_eq, map_zpow₀, mem_subgroupS_apply_varT hN hs]

end PrivateHelpers

section GroupExtensionsAndDecompositions

open scoped Pointwise

variable {K : Type*} [Field K] {N : ℕ}

/-- Weyl group $W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) =
\langle s_0, \dots, s_{2N}, w_0, w_1, \mu_0, \mu_1\rangle$ on `RatFuncN K N`. -/
noncomputable def weylGroupA2NA1A1 (hN : 1 ≤ N) :
    Subgroup (RatFuncN K N ≃ₐ[K] RatFuncN K N) :=
  weylGroupA2NA1 (K := K) hN ⊔ subgroupMu (K := K) hN

/-- Definitional expansion of `weylGroupA2NA1A1`. -/
theorem weylGroupA2NA1A1_def (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN = weylGroupA2NA1 (K := K) hN ⊔ subgroupMu (K := K) hN := by rfl

/-- Extended affine Weyl group
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) =
\langle s_0, \dots, s_{2N}, w_0, w_1, \mu_0, \mu_1, r\rangle$ on `RatFuncN K N`. -/
noncomputable def extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    Subgroup (RatFuncN K N ≃ₐ[K] RatFuncN K N) :=
  weylGroupA2NA1A1 (K := K) hN ⊔ subgroupR (K := K) hN

/-- Definitional expansion of `extWeylGroupA2NA1A1`. -/
theorem extWeylGroupA2NA1A1_def (hN : 1 ≤ N) :
    extWeylGroupA2NA1A1 (K := K) hN =
      weylGroupA2NA1A1 (K := K) hN ⊔ subgroupR (K := K) hN := by rfl

theorem weylGroupA2NA1_le_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    weylGroupA2NA1 (K := K) hN ≤ weylGroupA2NA1A1 (K := K) hN := le_sup_left
theorem subgroupMu_le_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupMu (K := K) hN ≤ weylGroupA2NA1A1 (K := K) hN := le_sup_right
theorem weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN := le_sup_left
theorem subgroupR_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupR (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN := le_sup_right
theorem subgroupS_le_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupS (K := K) hN ≤ weylGroupA2NA1A1 (K := K) hN :=
  (subgroupS_le_weylGroupA2NA1 hN).trans (weylGroupA2NA1_le_weylGroupA2NA1A1 hN)
theorem subgroupW_le_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupW (K := K) hN ≤ weylGroupA2NA1A1 (K := K) hN :=
  (subgroupW_le_weylGroupA2NA1 hN).trans (weylGroupA2NA1_le_weylGroupA2NA1A1 hN)
theorem subgroupS_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupS (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN :=
  (subgroupS_le_weylGroupA2NA1A1 hN).trans (weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN)
theorem subgroupW_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupW (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN :=
  (subgroupW_le_weylGroupA2NA1A1 hN).trans (weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN)
theorem subgroupMu_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupMu (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN :=
  (subgroupMu_le_weylGroupA2NA1A1 hN).trans (weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN)
theorem weylGroupA2NA1_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    weylGroupA2NA1 (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN :=
  (weylGroupA2NA1_le_weylGroupA2NA1A1 hN).trans (weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN)
theorem extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    extWeylGroupA2NA1 (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN := by
  rw [extWeylGroupA2NA1_def]
  exact sup_le (weylGroupA2NA1_le_extWeylGroupA2NA1A1 hN) (subgroupR_le_extWeylGroupA2NA1A1 hN)

theorem sMod_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k ∈ weylGroupA2NA1A1 (K := K) hN :=
  weylGroupA2NA1_le_weylGroupA2NA1A1 hN (sMod_mem_weylGroupA2NA1 hN k)
theorem w0Equiv_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    w0Equiv (K := K) hN ∈ weylGroupA2NA1A1 (K := K) hN :=
  weylGroupA2NA1_le_weylGroupA2NA1A1 hN (w0Equiv_mem_weylGroupA2NA1 hN)
theorem w1Equiv_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    w1Equiv (K := K) hN ∈ weylGroupA2NA1A1 (K := K) hN :=
  weylGroupA2NA1_le_weylGroupA2NA1A1 hN (w1Equiv_mem_weylGroupA2NA1 hN)
theorem mu0Equiv_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN ∈ weylGroupA2NA1A1 (K := K) hN :=
  subgroupMu_le_weylGroupA2NA1A1 hN (mu0Equiv_mem_subgroupMu hN)
theorem mu1Equiv_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN ∈ weylGroupA2NA1A1 (K := K) hN :=
  subgroupMu_le_weylGroupA2NA1A1 hN (mu1Equiv_mem_subgroupMu hN)

theorem sMod_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN (sMod_mem_extWeylGroupA2NA1 hN k)
theorem w0Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    w0Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN (w0Equiv_mem_extWeylGroupA2NA1 hN)
theorem w1Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    w1Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN (w1Equiv_mem_extWeylGroupA2NA1 hN)
theorem mu0Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    mu0Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  subgroupMu_le_extWeylGroupA2NA1A1 hN (mu0Equiv_mem_subgroupMu hN)
theorem mu1Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    mu1Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  subgroupMu_le_extWeylGroupA2NA1A1 hN (mu1Equiv_mem_subgroupMu hN)
theorem rEquiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    rEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN (rEquiv_mem_extWeylGroupA2NA1 hN)
theorem piEquiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    piEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN (piEquiv_mem_extWeylGroupA2NA1 hN)
theorem muEquiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    muEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN := by
  rw [← mu1Equiv_def hN]; exact mu1Equiv_mem_extWeylGroupA2NA1A1 hN

theorem T0Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    T0Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN := by
  rw [T0Equiv_def]; exact Subgroup.zpow_mem _ (piEquiv_mem_extWeylGroupA2NA1A1 hN) _

theorem T1Equiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    T1Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN := by
  rw [T1Equiv_def]
  refine Subgroup.mul_mem _ (piEquiv_mem_extWeylGroupA2NA1A1 hN) (Subgroup.list_prod_mem _ ?_)
  intro x hx; rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  exact subgroupS_le_extWeylGroupA2NA1A1 hN (sEquiv_mem_subgroupS hN k)

theorem THatEquiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    THatEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN := by
  rw [THatEquiv_def]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (T1Equiv_mem_extWeylGroupA2NA1A1 hN) _)
    (T0Equiv_mem_extWeylGroupA2NA1A1 hN)

/-- `weylGroupA2NA1A1 hN` equals the subgroup generated by
$\{s_0, \dots, s_{2N}, w_0, w_1, \mu_0, \mu_1\}$. -/
theorem weylGroupA2NA1A1_eq_closure (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN = Subgroup.closure
      (Set.range (sMod (K := K) hN) ∪
        {w0Equiv (K := K) hN, w1Equiv hN, mu0Equiv hN, mu1Equiv hN}) := by
  rw [weylGroupA2NA1A1_def, weylGroupA2NA1_eq_closure, subgroupMu_def, ← Subgroup.closure_union]
  congr 1; ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; tauto

/-- `extWeylGroupA2NA1A1 hN` equals the subgroup generated by
$\{s_0, \dots, s_{2N}, w_0, w_1, \mu_0, \mu_1, r\}$. -/
theorem extWeylGroupA2NA1A1_eq_closure (hN : 1 ≤ N) :
    extWeylGroupA2NA1A1 (K := K) hN = Subgroup.closure
      (Set.range (sMod (K := K) hN) ∪
        {w0Equiv (K := K) hN, w1Equiv hN, mu0Equiv hN, mu1Equiv hN, rEquiv hN}) := by
  rw [extWeylGroupA2NA1A1_def, weylGroupA2NA1A1_eq_closure, subgroupR_def,
    ← Subgroup.closure_union]
  congr 1; ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; tauto

/-- `extWeylGroupA2NA1A1 hN` equals the subgroup generated by
$\{s_1, \dots, s_{2N}, w_1, \pi, \mu\}$. -/
theorem extWeylGroupA2NA1A1_eq_closure_generators (hN : 1 ≤ N) :
    extWeylGroupA2NA1A1 (K := K) hN = Subgroup.closure
      (Set.range (sEquiv (K := K) hN) ∪
        {w1Equiv (K := K) hN, piEquiv hN, muEquiv hN}) := by
  apply le_antisymm
  · let C := Subgroup.closure
      (Set.range (sEquiv (K := K) hN) ∪ {w1Equiv (K := K) hN, piEquiv hN, muEquiv hN})
    have hE : extWeylGroupA2NA1 (K := K) hN ≤ C := by
      rw [extWeylGroupA2NA1_eq_closure_sEquiv_w1_pi, Subgroup.closure_le]
      rintro x (⟨i, rfl⟩ | rfl | rfl)
      · exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    have hMu : subgroupMu (K := K) hN ≤ C := by
      rw [subgroupMu_def, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [mu0Equiv_def]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _
            (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
            (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
      · rw [mu1Equiv_def]; exact Subgroup.subset_closure (by simp)
    rw [extWeylGroupA2NA1A1_def, weylGroupA2NA1A1_def]
    exact sup_le (sup_le ((weylGroupA2NA1_le_extWeylGroupA2NA1 hN).trans hE) hMu)
      ((subgroupR_le_extWeylGroupA2NA1 hN).trans hE)
  · rw [Subgroup.closure_le]
    rintro x (⟨i, rfl⟩ | rfl | rfl | rfl)
    · exact subgroupS_le_extWeylGroupA2NA1A1 hN (sEquiv_mem_subgroupS hN i)
    · exact w1Equiv_mem_extWeylGroupA2NA1A1 hN
    · exact piEquiv_mem_extWeylGroupA2NA1A1 hN
    · exact muEquiv_mem_extWeylGroupA2NA1A1 hN

/-- Every element of `extWeylGroupA2NA1 hN` acts on `varC K N` as either $c \mapsto c$ or
$c \mapsto c^{-1}$. -/
theorem mem_extWeylGroupA2NA1_apply_varC (hN : 1 ≤ N)
    {g : RatFuncN K N ≃ₐ[K] RatFuncN K N} (hg : g ∈ extWeylGroupA2NA1 (K := K) hN) :
    g (varC K N) = varC K N ∨ g (varC K N) = (varC K N)⁻¹ := by
  rw [extWeylGroupA2NA1_eq_closure_sEquiv_w1_pi] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | rfl | rfl
    · left; exact sEquiv_varC hN i
    · right; exact w1Equiv_varC hN
    · right; exact piEquiv_varC hN
  | one => left; rfl
  | mul x y _ _ ihx ihy =>
    rw [AlgEquiv.mul_apply]
    rcases ihy with hy | hy
    · rw [hy]; exact ihx
    · rw [hy, map_inv₀]
      rcases ihx with hx | hx
      · right; rw [hx]
      · left; rw [hx, inv_inv]
  | inv x _ ihx =>
    rcases ihx with hx | hx
    · left; exact (x.symm_apply_eq).mpr hx.symm
    · right; exact (x.symm_apply_eq).mpr (by rw [map_inv₀, hx, inv_inv])

/-- The transformation $\mu$ does not belong to $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$
(Section 3.2, line 1014). -/
theorem muEquiv_not_mem_extWeylGroupA2NA1 (hN : 1 ≤ N) :
    muEquiv (K := K) hN ∉ extWeylGroupA2NA1 (K := K) hN := fun hmem ↦ by
  rcases mem_extWeylGroupA2NA1_apply_varC hN hmem with h1 | h2
  · rw [muEquiv_varC, div_eq_iff (varC_ne_zero (K := K) (N := N)), ← sq] at h1
    exact varC_sq_ne_varEps_zpow (K := K) hN 1 (by rw [zpow_one]; exact h1.symm)
  · rw [muEquiv_varC, div_eq_mul_inv] at h2
    have he1 : varEps K N ^ (1 : ℤ) = 1 := by
      rw [zpow_one]
      exact mul_right_cancel₀ (inv_ne_zero (varC_ne_zero (K := K) (N := N)))
        (h2.trans (one_mul _).symm)
    have h10 := (varEps_zpow_eq_one_iff hN).mp he1
    omega

private theorem mem_weylGroupA2NA1A1_factor (hN : 1 ≤ N)
    {g : RatFuncN K N ≃ₐ[K] RatFuncN K N} (hg : g ∈ weylGroupA2NA1A1 (K := K) hN) :
    ∃ x ∈ weylGroupA2NA1 (K := K) hN, ∃ m ∈ subgroupMu (K := K) hN, g = x * m := by
  rw [weylGroupA2NA1A1_def, Subgroup.sup_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hyW | hyM
    · exact ⟨y, hyW, 1, Subgroup.one_mem _, (mul_one y).symm⟩
    · exact ⟨1, Subgroup.one_mem _, y, hyM, (one_mul y).symm⟩
  | one => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (mul_one 1).symm⟩
  | mul y z _ _ ihy ihz =>
    rcases ihy with ⟨x₁, hx₁, m₁, hm₁, rfl⟩
    rcases ihz with ⟨x₂, hx₂, m₂, hm₂, rfl⟩
    refine ⟨x₁ * x₂, Subgroup.mul_mem _ hx₁ hx₂, m₁ * m₂, Subgroup.mul_mem _ hm₁ hm₂, ?_⟩
    rw [mul_assoc x₁ m₁, ← mul_assoc m₁ x₂ m₂, subgroupMu_commute_weylGroupA2NA1 hN m₁ hm₁ x₂ hx₂]
    group
  | inv y _ ihy =>
    rcases ihy with ⟨x, hx, m, hm, rfl⟩
    refine ⟨x⁻¹, Subgroup.inv_mem _ hx, m⁻¹, Subgroup.inv_mem _ hm, ?_⟩
    rw [mul_inv_rev, subgroupMu_commute_weylGroupA2NA1 hN m⁻¹ (inv_mem hm) x⁻¹ (inv_mem hx)]

/-- Every element of `weylGroupA2NA1A1 hN` factors as $x \cdot m$ with
$x \in \mathrm{weylGroupA2NA1}$ and $m \in \mathrm{subgroupMu}$. -/
theorem coe_weylGroupA2NA1A1_eq_mul (hN : 1 ≤ N) :
    (weylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) =
      (weylGroupA2NA1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) *
        (subgroupMu (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases mem_weylGroupA2NA1A1_factor hN hg with ⟨x, hx, m, hm, rfl⟩
    exact Set.mem_mul.mpr ⟨x, hx, m, hm, rfl⟩
  · rintro ⟨x, hx, m, hm, rfl⟩
    exact Subgroup.mul_mem _ (weylGroupA2NA1_le_weylGroupA2NA1A1 hN hx)
      (subgroupMu_le_weylGroupA2NA1A1 hN hm)

/-- Direct product decomposition
$W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \simeq
W((A_{2N}\rtimes A_1)^{(1)}) \times \langle \mu_0, \mu_1\rangle$. -/
noncomputable def weylGroupA2NA1A1_mulEquiv_prod (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN ≃*
      weylGroupA2NA1 (K := K) hN × subgroupMu (K := K) hN :=
  let φ : weylGroupA2NA1 (K := K) hN × subgroupMu (K := K) hN →*
      weylGroupA2NA1A1 (K := K) hN :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1,
        Subgroup.mul_mem _ (weylGroupA2NA1_le_weylGroupA2NA1A1 hN p.1.2)
          (subgroupMu_le_weylGroupA2NA1A1 hN p.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p₁ p₂ ↦ Subtype.ext (by
        dsimp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul]
        rw [mul_assoc p₁.1.1 p₁.2.1, ← mul_assoc p₁.2.1 p₂.1.1 p₂.2.1,
          subgroupMu_commute_weylGroupA2NA1 hN p₁.2.1 p₁.2.2 p₂.1.1 p₂.1.2]
        group) }
  have hinj : Function.Injective φ := by
    intro ⟨⟨x₁, hx₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨m₂, hm₂⟩⟩ heq
    have hval : x₁ * m₁ = x₂ * m₂ := congrArg Subtype.val heq
    have hcommon : x₂⁻¹ * x₁ = m₂ * m₁⁻¹ := by
      calc x₂⁻¹ * x₁ = x₂⁻¹ * (x₁ * m₁) * m₁⁻¹ := by group
        _ = x₂⁻¹ * (x₂ * m₂) * m₁⁻¹ := by rw [hval]
        _ = m₂ * m₁⁻¹ := by group
    have hmem : x₂⁻¹ * x₁ ∈ weylGroupA2NA1 (K := K) hN ⊓ subgroupMu (K := K) hN :=
      ⟨Subgroup.mul_mem _ (inv_mem hx₂) hx₁,
        hcommon ▸ Subgroup.mul_mem _ hm₂ (inv_mem hm₁)⟩
    rw [weylGroupA2NA1_disjoint_subgroupMu hN, Subgroup.mem_bot] at hmem
    have hx_eq : x₁ = x₂ := (inv_mul_eq_one.mp hmem).symm
    have hm_eq : m₁ = m₂ := (mul_inv_eq_one.mp (hcommon.symm.trans hmem)).symm
    simp [hx_eq, hm_eq]
  have hsurj : Function.Surjective φ := fun ⟨g, hg⟩ ↦ by
    rcases mem_weylGroupA2NA1A1_factor hN hg with ⟨x, hx, m, hm, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨m, hm⟩), Subtype.ext rfl⟩
  (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Unfolding of the inverse isomorphism of `weylGroupA2NA1A1_mulEquiv_prod`. -/
@[simp]
theorem coe_weylGroupA2NA1A1_mulEquiv_prod_symm (hN : 1 ≤ N)
    (p : weylGroupA2NA1 (K := K) hN × subgroupMu (K := K) hN) :
    ((weylGroupA2NA1A1_mulEquiv_prod (K := K) hN).symm p :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) = (p.1 : _) * (p.2 : _) := by rfl

/-- Full decomposition of the unextended Weyl group:
$W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \simeq
(\langle s_0, \dots, s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
\langle \mu_0, \mu_1\rangle$. -/
noncomputable def weylGroupA2NA1A1_mulEquiv_semidirect_prod (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN ≃*
      (subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
        subgroupMu (K := K) hN :=
  (weylGroupA2NA1A1_mulEquiv_prod (K := K) hN).trans
    ((weylGroupA2NA1_mulEquiv_semidirect (K := K) hN).prodCongr
      (MulEquiv.refl (subgroupMu (K := K) hN)))

/-- Unfolding of the inverse isomorphism of `weylGroupA2NA1A1_mulEquiv_semidirect_prod`. -/
@[simp]
theorem coe_weylGroupA2NA1A1_mulEquiv_semidirect_prod_symm (hN : 1 ≤ N)
    (p : (subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
      subgroupMu (K := K) hN) :
    ((weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN).symm p :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      (p.1.left : _) * (p.1.right : _) * (p.2 : _) := by
  rw [weylGroupA2NA1A1_mulEquiv_semidirect_prod, MulEquiv.symm_trans_apply,
    coe_weylGroupA2NA1A1_mulEquiv_prod_symm]
  change (((weylGroupA2NA1_mulEquiv_semidirect (K := K) hN).symm p.1 :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) *
    (p.2 : RatFuncN K N ≃ₐ[K] RatFuncN K N)) = _
  rw [coe_weylGroupA2NA1_mulEquiv_semidirect_symm]

/-- `subgroupR hN` normalizes `weylGroupA2NA1A1 hN`. -/
theorem subgroupR_le_normalizer_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    subgroupR (K := K) hN ≤ Subgroup.normalizer
      (weylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
  intro r hr
  have hW : r ∈ Subgroup.normalizer
      (weylGroupA2NA1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) :=
    subgroupR_le_normalizer_weylGroupA2NA1 hN hr
  have hM : r ∈ Subgroup.normalizer
      (subgroupMu (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) :=
    subgroupR_le_normalizer_subgroupMu hN hr
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rcases mem_weylGroupA2NA1A1_factor hN hg with ⟨x, hx, m, hm, rfl⟩
    have hx' : r * x * r⁻¹ ∈ weylGroupA2NA1 (K := K) hN :=
      (Subgroup.mem_normalizer_iff.mp hW x).mp hx
    have hm' : r * m * r⁻¹ ∈ subgroupMu (K := K) hN :=
      (Subgroup.mem_normalizer_iff.mp hM m).mp hm
    rw [show r * (x * m) * r⁻¹ = (r * x * r⁻¹) * (r * m * r⁻¹) by group]
    exact Subgroup.mul_mem _ (weylGroupA2NA1_le_weylGroupA2NA1A1 hN hx')
      (subgroupMu_le_weylGroupA2NA1A1 hN hm')
  · rcases mem_weylGroupA2NA1A1_factor hN hg with ⟨x, hx, m, hm, hxmy⟩
    have hx' : r⁻¹ * x * r ∈ weylGroupA2NA1 (K := K) hN :=
      (Subgroup.mem_normalizer_iff.mp hW (r⁻¹ * x * r)).mpr
        (by rw [show r * (r⁻¹ * x * r) * r⁻¹ = x by group]; exact hx)
    have hm' : r⁻¹ * m * r ∈ subgroupMu (K := K) hN :=
      (Subgroup.mem_normalizer_iff.mp hM (r⁻¹ * m * r)).mpr
        (by rw [show r * (r⁻¹ * m * r) * r⁻¹ = m by group]; exact hm)
    rw [show g = (r⁻¹ * x * r) * (r⁻¹ * m * r) by
      calc g = r⁻¹ * (r * g * r⁻¹) * r := by group
        _ = r⁻¹ * (x * m) * r := by rw [hxmy]
        _ = (r⁻¹ * x * r) * (r⁻¹ * m * r) := by group]
    exact Subgroup.mul_mem _ (weylGroupA2NA1_le_weylGroupA2NA1A1 hN hx')
      (subgroupMu_le_weylGroupA2NA1A1 hN hm')

/-- `weylGroupA2NA1A1 hN` is a normal subgroup of `extWeylGroupA2NA1A1 hN`. -/
instance weylGroupA2NA1A1_normal_in_ext (hN : 1 ≤ N) :
    ((weylGroupA2NA1A1 (K := K) hN).subgroupOf (extWeylGroupA2NA1A1 (K := K) hN)).Normal := by
  have hle : extWeylGroupA2NA1A1 (K := K) hN ≤ Subgroup.normalizer
      (weylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) :=
    sup_le (Subgroup.le_normalizer) (subgroupR_le_normalizer_weylGroupA2NA1A1 hN)
  refine ⟨fun ⟨x, hx⟩ hxW ⟨g, hg⟩ ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf] at hxW ⊢
  exact (Subgroup.mem_normalizer_iff.mp (hle hg) x).mp hxW

/-- Every element of `extWeylGroupA2NA1A1 hN` factors as $y \cdot r$ with
$y \in \mathrm{weylGroupA2NA1A1}$ and $r \in \mathrm{subgroupR}$. -/
theorem coe_extWeylGroupA2NA1A1_eq_mul (hN : 1 ≤ N) :
    (extWeylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) =
      (weylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) *
        (subgroupR (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) :=
  Subgroup.coe_mul_of_right_le_normalizer_left _ _
    (subgroupR_le_normalizer_weylGroupA2NA1A1 hN)

/-- `weylGroupA2NA1A1 hN` and `subgroupR hN` have trivial intersection. -/
theorem weylGroupA2NA1A1_disjoint_subgroupR (hN : 1 ≤ N) :
    weylGroupA2NA1A1 (K := K) hN ⊓ subgroupR (K := K) hN = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgWM, hgR⟩; rw [Subgroup.mem_bot]
  rcases (mem_subgroupR_iff hN).mp hgR with rfl | rfl
  · rfl
  · exfalso
    rcases mem_weylGroupA2NA1A1_factor hN hgWM with ⟨x, hxW, m, hm, hxm⟩
    have hmul : x ∈ (subgroupS (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) *
        (subgroupW (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
      rw [← coe_weylGroupA2NA1_eq_mul hN]; exact hxW
    rcases Set.mem_mul.mp hmul with ⟨s, hs, w, hw, rfl⟩
    rcases mem_subgroupW_cases hN hw with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hQ := congrArg (fun φ ↦ φ (varQ K N)) hxm
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_subgroupMu_apply_varQ hN hm,
        piEquiv_zpow_varQ hN (2 * n), mem_subgroupS_apply_varQ hN hs, rEquiv_varQ] at hQ
      have hq2 : varQ K N ^ (2 : ℤ) = 1 := by
        calc varQ K N ^ (2 : ℤ) = varQ K N * varQ K N := zpow_two _
          _ = varQ K N * (varQ K N)⁻¹ := by rw [hQ]
          _ = 1 := mul_inv_cancel₀ varQ_ne_zero
      rw [varQ_eq, ← zpow_mul, varT_zpow_eq_one_iff, mul_eq_zero] at hq2
      have h20 := hq2.resolve_left (by omega)
      omega
    · have hC := congrArg (fun φ ↦ φ (varC K N)) hxm
      have hsC := mem_subgroupS_apply_varC hN hs
      have hsE := mem_subgroupS_apply_varEps hN hs
      have hpiC := piEquiv_two_mul_zpow_varC (K := K) hN n
      have hpiE := piEquiv_two_mul_zpow_varEps (K := K) hN n
      have hw0C := w0Equiv_varC (K := K) hN
      have hw0E := w0Equiv_varEps (K := K) hN
      have hc_ne : varC K N ≠ 0 := varC_ne_zero
      have he_ne : varEps K N ≠ 0 := varEps_ne_zero
      rcases mem_subgroupMu_cases hN hm with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp only [AlgEquiv.mul_apply, mu0Equiv_mul_mu1Equiv_zpow_varC, map_mul, map_zpow₀,
          hpiE, hpiC, hw0E, hw0C, map_inv₀, hsE, hsC, rEquiv_varC, inv_zpow] at hC
        have hsq : varC K N ^ 2 = varEps K N ^ (-2 * k) := by
          have hek : varEps K N ^ (2 * k) ≠ 0 := zpow_ne_zero _ he_ne
          field_simp at hC
          rw [show (-2 * k : ℤ) = -(2 * k) by ring, zpow_neg]
          field_simp
          exact hC
        exact varC_sq_ne_varEps_zpow (K := K) hN (-2 * k) hsq
      · simp only [AlgEquiv.mul_apply, mu0Equiv_mul_mu1Equiv_zpow_varC, map_mul, map_zpow₀,
          mu0Equiv_varEps, mu0Equiv_varC, map_inv₀, hpiE, hpiC, hw0E, hw0C, hsE, hsC,
          rEquiv_varC, inv_zpow, mul_inv_rev, inv_inv] at hC
        have heq : varEps K N ^ (1 - 2 * k) = 1 := by
          rw [sub_eq_add_neg, zpow_add₀ he_ne, zpow_one, zpow_neg]
          apply mul_right_cancel₀ hc_ne; rw [one_mul]
          have hek : varEps K N ^ (2 * k) ≠ 0 := zpow_ne_zero _ he_ne
          field_simp at hC ⊢; linear_combination -hC
        have hne0 := (varEps_zpow_eq_one_iff hN).mp heq
        omega

/-- `weylGroupA2NA1A1 hN` and `subgroupR hN` are disjoint subgroups. -/
theorem disjoint_weylGroupA2NA1A1_subgroupR (hN : 1 ≤ N) :
    Disjoint (weylGroupA2NA1A1 (K := K) hN) (subgroupR (K := K) hN) :=
  disjoint_iff.mpr (weylGroupA2NA1A1_disjoint_subgroupR hN)

/-- Inside `extWeylGroupA2NA1A1 hN`, `weylGroupA2NA1A1 hN` and `subgroupR hN` are
complementary subgroups. -/
theorem isComplement'_weylGroupA2NA1A1_subgroupR (hN : 1 ≤ N) :
    ((weylGroupA2NA1A1 (K := K) hN).subgroupOf
        (extWeylGroupA2NA1A1 (K := K) hN)).IsComplement'
      ((subgroupR (K := K) hN).subgroupOf (extWeylGroupA2NA1A1 (K := K) hN)) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff, eq_bot_iff]; rintro ⟨g, hg⟩ ⟨hx, hr⟩; rw [Subgroup.mem_bot]
    exact Subtype.ext (Subgroup.mem_bot.mp ((weylGroupA2NA1A1_disjoint_subgroupR hN).le ⟨hx, hr⟩))
  · rw [Set.eq_univ_iff_forall]; rintro ⟨g, hg⟩
    have hmul : g ∈ (weylGroupA2NA1A1 (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) *
        (subgroupR (K := K) hN : Set (RatFuncN K N ≃ₐ[K] RatFuncN K N)) := by
      rw [← coe_extWeylGroupA2NA1A1_eq_mul hN]; exact hg
    rcases Set.mem_mul.mp hmul with ⟨x, hx, r, hr, rfl⟩
    exact Set.mem_mul.mpr ⟨⟨x, weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN hx⟩, hx,
      ⟨r, subgroupR_le_extWeylGroupA2NA1A1 hN hr⟩, hr, rfl⟩

/-- Conjugation action of `subgroupR hN` on `weylGroupA2NA1A1 hN`. -/
noncomputable def subgroupRConjActionFull (hN : 1 ≤ N) :
    subgroupR (K := K) hN →* MulAut (weylGroupA2NA1A1 (K := K) hN) :=
  (weylGroupA2NA1A1 (K := K) hN).normalizerMonoidHom.comp
    (Subgroup.inclusion (subgroupR_le_normalizer_weylGroupA2NA1A1 hN))

/-- Coerced conjugation action of `subgroupR hN` on `weylGroupA2NA1A1 hN`. -/
@[simp]
theorem coe_subgroupRConjActionFull_apply (hN : 1 ≤ N)
    (r : subgroupR (K := K) hN) (x : weylGroupA2NA1A1 (K := K) hN) :
    ((subgroupRConjActionFull (K := K) hN r x : weylGroupA2NA1A1 (K := K) hN) :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) = (r : _) * (x : _) * (r : _)⁻¹ := by
  simp [subgroupRConjActionFull]

/-- Semidirect product decomposition
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \simeq
W((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \rtimes \langle r\rangle$. -/
noncomputable def extWeylGroupA2NA1A1_mulEquiv_semidirect (hN : 1 ≤ N) :
    extWeylGroupA2NA1A1 (K := K) hN ≃*
      weylGroupA2NA1A1 (K := K) hN ⋊[subgroupRConjActionFull (K := K) hN]
        subgroupR (K := K) hN :=
  let eWM := Subgroup.subgroupOfEquivOfLe (weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 (K := K) hN)
  let eR := Subgroup.subgroupOfEquivOfLe (subgroupR_le_extWeylGroupA2NA1A1 (K := K) hN)
  let e0 := (SemidirectProduct.mulEquivSubgroup
    (isComplement'_weylGroupA2NA1A1_subgroupR (K := K) hN)).symm
  let e1 := SemidirectProduct.congr eWM eR fun _ ↦ MulEquiv.ext fun _ ↦ Subtype.ext rfl
  e0.trans e1

/-- Unfolding of the inverse isomorphism of `extWeylGroupA2NA1A1_mulEquiv_semidirect`. -/
@[simp]
theorem coe_extWeylGroupA2NA1A1_mulEquiv_semidirect_symm (hN : 1 ≤ N)
    (p : weylGroupA2NA1A1 (K := K) hN ⋊[subgroupRConjActionFull (K := K) hN]
      subgroupR (K := K) hN) :
    ((extWeylGroupA2NA1A1_mulEquiv_semidirect (K := K) hN).symm p :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) = (p.left : _) * (p.right : _) := by rfl

/-- Transported conjugation action of `subgroupR hN` on the decomposed group
$(\langle s_0, \dots, s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
\langle \mu_0, \mu_1\rangle$. -/
noncomputable def subgroupRConjActionDecomp (hN : 1 ≤ N) :
    subgroupR (K := K) hN →* MulAut
      ((subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
        subgroupMu (K := K) hN) :=
  (MulAut.congr (weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN)).toMonoidHom.comp
    (subgroupRConjActionFull (K := K) hN)

/-- Full structural isomorphism (Remark 1.4):
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \simeq
\big((\langle s_0,\dots,s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
\langle \mu_0, \mu_1\rangle\big) \rtimes \langle r\rangle$. -/
noncomputable def extWeylGroupA2NA1A1_mulEquiv_full (hN : 1 ≤ N) :
    extWeylGroupA2NA1A1 (K := K) hN ≃*
      ((subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
        subgroupMu (K := K) hN) ⋊[subgroupRConjActionDecomp (K := K) hN]
        subgroupR (K := K) hN :=
  (extWeylGroupA2NA1A1_mulEquiv_semidirect (K := K) hN).trans
    (SemidirectProduct.congr (weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN)
      (MulEquiv.refl (subgroupR (K := K) hN)) fun _ ↦ MulEquiv.ext fun _ ↦ by
        simp [subgroupRConjActionDecomp])

/-- Unfolding of the inverse isomorphism of `extWeylGroupA2NA1A1_mulEquiv_full`. -/
@[simp]
theorem coe_extWeylGroupA2NA1A1_mulEquiv_full_symm (hN : 1 ≤ N)
    (p : ((subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
        subgroupMu (K := K) hN) ⋊[subgroupRConjActionDecomp (K := K) hN]
      subgroupR (K := K) hN) :
    ((extWeylGroupA2NA1A1_mulEquiv_full (K := K) hN).symm p :
      RatFuncN K N ≃ₐ[K] RatFuncN K N) =
      (p.left.1.left : _) * (p.left.1.right : _) * (p.left.2 : _) * (p.right : _) := by
  rw [extWeylGroupA2NA1A1_mulEquiv_full, MulEquiv.symm_trans_apply,
    coe_extWeylGroupA2NA1A1_mulEquiv_semidirect_symm]
  simp

/-- The reflection $r$ acts as a Dynkin-diagram reflection on all three Coxeter components
`subgroupS`, `subgroupW`, and `subgroupMu` inside `subgroupRConjActionDecomp`. -/
theorem subgroupRConjActionDecomp_generators (hN : 1 ≤ N) :
    let rEl : subgroupR (K := K) hN := ⟨rEquiv hN, rEquiv_mem_subgroupR hN⟩
    (∀ i : ZMod (2 * N + 1),
      subgroupRConjActionDecomp (K := K) hN rEl
          ((SemidirectProduct.inl ⟨sMod hN i, sMod_mem_subgroupS hN i⟩, 1)) =
        (SemidirectProduct.inl ⟨sMod hN (1 - i), sMod_mem_subgroupS hN (1 - i)⟩, 1)) ∧
    (subgroupRConjActionDecomp (K := K) hN rEl
        ((SemidirectProduct.inr ⟨w0Equiv hN, w0Equiv_mem_subgroupW hN⟩, 1)) =
      (SemidirectProduct.inr ⟨w1Equiv hN, w1Equiv_mem_subgroupW hN⟩, 1)) ∧
    (subgroupRConjActionDecomp (K := K) hN rEl
        ((SemidirectProduct.inr ⟨w1Equiv hN, w1Equiv_mem_subgroupW hN⟩, 1)) =
      (SemidirectProduct.inr ⟨w0Equiv hN, w0Equiv_mem_subgroupW hN⟩, 1)) ∧
    (subgroupRConjActionDecomp (K := K) hN rEl
        ((1, ⟨mu0Equiv hN, mu0Equiv_mem_subgroupMu hN⟩)) =
      (1, ⟨mu1Equiv hN, mu1Equiv_mem_subgroupMu hN⟩)) ∧
    (subgroupRConjActionDecomp (K := K) hN rEl
        ((1, ⟨mu1Equiv hN, mu1Equiv_mem_subgroupMu hN⟩)) =
      (1, ⟨mu0Equiv hN, mu0Equiv_mem_subgroupMu hN⟩)) := by
  intro rEl
  have hconj : ∀ (p q : (subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN]
        subgroupW (K := K) hN) × subgroupMu (K := K) hN),
      rEquiv (K := K) hN *
          ((weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN).symm p :
            RatFuncN K N ≃ₐ[K] RatFuncN K N) * rEquiv hN =
        ((weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN).symm q :
          RatFuncN K N ≃ₐ[K] RatFuncN K N) →
      subgroupRConjActionDecomp (K := K) hN rEl p = q := fun p q h ↦ by
    apply (weylGroupA2NA1A1_mulEquiv_semidirect_prod (K := K) hN).symm.injective
    apply Subtype.ext
    rw [subgroupRConjActionDecomp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply, coe_subgroupRConjActionFull_apply]
    simpa [rEl, rEquiv_inv] using h
  refine ⟨fun i ↦ hconj _ _ ?_, hconj _ _ ?_, hconj _ _ ?_, hconj _ _ ?_, hconj _ _ ?_⟩ <;>
    simp only [coe_weylGroupA2NA1A1_mulEquiv_semidirect_prod_symm,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.one_left, SemidirectProduct.one_right,
      Subgroup.coe_one, mul_one, one_mul]
  · rw [rEquiv_mul_sMod, mul_assoc, rEquiv_mul_self, mul_one]
  · rw [rEquiv_mul_w0Equiv, mul_assoc, rEquiv_mul_self, mul_one]
  · rw [rEquiv_mul_w1Equiv, mul_assoc, rEquiv_mul_self, mul_one]
  · rw [rEquiv_mul_mu0Equiv, mul_assoc, rEquiv_mul_self, mul_one]
  · rw [rEquiv_mul_mu1Equiv, mul_assoc, rEquiv_mul_self, mul_one]

end GroupExtensionsAndDecompositions

section Remark34AndMainTheorem

variable {K : Type*} [Field K] {N : ℕ}

/-- Remark 3.4 translation $\widetilde{T} = \mu_0 \mu_1 \in
\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)})$ shifting $c \mapsto \varepsilon^2 c$
while fixing $a_0, \dots, a_{2N}$, $b$, and $q$. -/
noncomputable def wTEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  mu0Equiv (K := K) hN * mu1Equiv hN

/-- Definitional formula for `wTEquiv`. -/
theorem wTEquiv_def (hN : 1 ≤ N) :
    wTEquiv (K := K) hN = mu0Equiv (K := K) hN * mu1Equiv hN := by rfl

theorem wTEquiv_mem_subgroupMu (hN : 1 ≤ N) :
    wTEquiv (K := K) hN ∈ subgroupMu (K := K) hN :=
  Subgroup.mul_mem _ (mu0Equiv_mem_subgroupMu hN) (mu1Equiv_mem_subgroupMu hN)

theorem wTEquiv_mem_weylGroupA2NA1A1 (hN : 1 ≤ N) :
    wTEquiv (K := K) hN ∈ weylGroupA2NA1A1 (K := K) hN :=
  subgroupMu_le_weylGroupA2NA1A1 hN (wTEquiv_mem_subgroupMu hN)

theorem wTEquiv_mem_extWeylGroupA2NA1A1 (hN : 1 ≤ N) :
    wTEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN :=
  weylGroupA2NA1A1_le_extWeylGroupA2NA1A1 hN (wTEquiv_mem_weylGroupA2NA1A1 hN)

@[simp] theorem wTEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    wTEquiv (K := K) hN (varA K N i) = varA K N i :=
  mem_subgroupMu_apply_varA hN (wTEquiv_mem_subgroupMu hN) i
@[simp] theorem wTEquiv_varA0 (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varA0 K N) = varA0 K N :=
  mem_subgroupMu_apply_varA0 hN (wTEquiv_mem_subgroupMu hN)
theorem wTEquiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    wTEquiv (K := K) hN (varAFin K N j) = varAFin K N j :=
  mem_subgroupMu_apply_varAFin hN (wTEquiv_mem_subgroupMu hN) j
@[simp] theorem wTEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    wTEquiv (K := K) hN (varAExt K N l) = varAExt K N l :=
  mem_subgroupMu_apply_varAExt hN (wTEquiv_mem_subgroupMu hN) l
@[simp] theorem wTEquiv_varB (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varB K N) = varB K N :=
  mem_subgroupMu_apply_varB hN (wTEquiv_mem_subgroupMu hN)
@[simp] theorem wTEquiv_varT (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varT K N) = varT K N :=
  mem_subgroupMu_apply_varT hN (wTEquiv_mem_subgroupMu hN)
@[simp] theorem wTEquiv_varQ (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varQ K N) = varQ K N :=
  mem_subgroupMu_apply_varQ hN (wTEquiv_mem_subgroupMu hN)
@[simp] theorem wTEquiv_varEps (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varEps K N) = varEps K N :=
  mem_subgroupMu_apply_varEps hN (wTEquiv_mem_subgroupMu hN)
@[simp] theorem wTEquiv_varP (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varP K N) = varP K N := by
  rw [varP_def, map_zpow₀, wTEquiv_varQ]

/-- Remark 3.4: $\widetilde{T}(c) = \varepsilon^2 c$. -/
@[simp]
theorem wTEquiv_varC (hN : 1 ≤ N) :
    wTEquiv (K := K) hN (varC K N) = varEps K N ^ 2 * varC K N := by
  simpa [wTEquiv_def] using mu0Equiv_mul_mu1Equiv_pow_varC (K := K) hN 1

/-- Power relation $\varepsilon^{1 - 2N} = q^{2N + 1}$ corresponding to
$\varepsilon = q^{\frac{2N+1}{1-2N}}$ in Remark 3.4. -/
theorem varEps_pow_eq_varQ_pow :
    varEps K N ^ (1 - 2 * (N : ℤ)) = varQ K N ^ (2 * N + 1) := by
  rw [varEps_eq, varQ_eq, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  congr 1; push_cast; ring

/-- Iterated action of `wTEquiv hN ^ k` on `varC K N`: $\widetilde{T}^k(c) = \varepsilon^{2k} c$. -/
theorem wTEquiv_pow_varC (hN : 1 ≤ N) (k : ℕ) :
    (wTEquiv (K := K) hN ^ k) (varC K N) = varEps K N ^ (2 * (k : ℤ)) * varC K N := by
  simpa [wTEquiv_def] using mu0Equiv_mul_mu1Equiv_pow_varC (K := K) hN k

/-- `wTEquiv` has infinite order in $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)})$. -/
theorem not_isOfFinOrder_wTEquiv (hN : 1 ≤ N) : ¬ IsOfFinOrder (wTEquiv (K := K) hN) := by
  simpa [wTEquiv_def] using not_isOfFinOrder_mu0_mul_mu1 (K := K) hN

/-- The translation $\widetilde{T} = \mu_0 \mu_1$ does not belong to
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$ (Section 1, lines 240–245). -/
theorem wTEquiv_not_mem_extWeylGroupA2NA1 (hN : 1 ≤ N) :
    wTEquiv (K := K) hN ∉ extWeylGroupA2NA1 (K := K) hN := fun hmem ↦ by
  rcases mem_extWeylGroupA2NA1_apply_varC hN hmem with h1 | h2
  · rw [wTEquiv_varC] at h1
    have h20 : (2 : ℤ) = 0 := (varEps_zpow_eq_one_iff hN).mp
      (mul_right_cancel₀ (varC_ne_zero (K := K) (N := N)) (by simpa using h1))
    omega
  · rw [wTEquiv_varC] at h2
    have hmul : varEps K N ^ 2 * varC K N ^ 2 = 1 := by
      have hc : varC K N ≠ 0 := varC_ne_zero
      field_simp at h2
      linear_combination h2
    have hsq : varC K N ^ 2 = varEps K N ^ (-2 : ℤ) := by
      have he2 : varEps K N ^ 2 ≠ 0 := pow_ne_zero _ varEps_ne_zero
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
      field_simp
      linear_combination hmul
    exact varC_sq_ne_varEps_zpow (K := K) hN (-2) hsq

/-- Theorem 1.2: the $2N$-th order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ has an extended affine Weyl group symmetry of type
$(A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}$, realizing
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}) \cong
\big((\langle s_0,\dots,s_{2N}\rangle \rtimes \langle w_0, w_1\rangle) \times
\langle \mu_0, \mu_1\rangle\big) \rtimes \langle r\rangle$
as birational $K$-algebra automorphisms on `RatFuncN K N`, with fundamental relations
`\eqref{eqns:fundamental_A2NA1}` and `\eqref{eqn:fundamental_mu}`, Coxeter systems of types
$A_{2N}^{(1)}$, $A_1^{(1)}$, and $A_1^{(1)}$, translation elements $T_0$, $\hat{T}$, and
$\widetilde{T}$ in the extended group, and discrete-time evolution `qPA4Evolution` generated by
$T_0$. -/
theorem theorem_main (hN : 1 ≤ N) :
    ((∀ i : ZMod (2 * N + 1), sMod (K := K) hN i ^ 2 = 1) ∧
      (∀ i : ZMod (2 * N + 1),
        (sMod (K := K) hN i * sMod hN (i + 1)) ^ 3 = 1 ∧
        (sMod (K := K) hN i * sMod hN (i - 1)) ^ 3 = 1) ∧
      (∀ i j : ZMod (2 * N + 1), j ≠ i → j ≠ i + 1 → j ≠ i - 1 →
        (sMod (K := K) hN i * sMod hN j) ^ 2 = 1) ∧
      w0Equiv (K := K) hN ^ 2 = 1 ∧
      w1Equiv (K := K) hN ^ 2 = 1 ∧
      ¬ IsOfFinOrder (w0Equiv (K := K) hN * w1Equiv hN) ∧
      (∀ i : ZMod (2 * N + 1),
        w0Equiv (K := K) hN * sMod hN i = sMod hN (2 - i) * w0Equiv hN) ∧
      (∀ i : ZMod (2 * N + 1),
        w1Equiv (K := K) hN * sMod hN i = sMod hN (-i) * w1Equiv hN) ∧
      rEquiv (K := K) hN ^ 2 = 1 ∧
      (∀ i : ZMod (2 * N + 1),
        rEquiv (K := K) hN * sMod hN i = sMod hN (1 - i) * rEquiv hN) ∧
      rEquiv (K := K) hN * w0Equiv hN = w1Equiv hN * rEquiv hN ∧
      rEquiv (K := K) hN * w1Equiv hN = w0Equiv hN * rEquiv hN) ∧
    (mu0Equiv (K := K) hN ^ 2 = 1 ∧
      mu1Equiv (K := K) hN ^ 2 = 1 ∧
      ¬ IsOfFinOrder (mu0Equiv (K := K) hN * mu1Equiv hN) ∧
      (∀ i : Fin 2, ∀ j : ZMod (2 * N + 1),
        muMod (K := K) hN i * sMod hN j = sMod hN j * muMod hN i) ∧
      (∀ i : Fin 2, muMod (K := K) hN i * w0Equiv hN = w0Equiv hN * muMod hN i) ∧
      (∀ i : Fin 2, muMod (K := K) hN i * w1Equiv hN = w1Equiv hN * muMod hN i) ∧
      rEquiv (K := K) hN * mu0Equiv hN = mu1Equiv hN * rEquiv hN ∧
      rEquiv (K := K) hN * mu1Equiv hN = mu0Equiv hN * rEquiv hN) ∧
    (Nonempty (CoxeterSystem (TauCeti.AffineDynkinType.A (2 * N)).graph.coxeterMatrix
        (subgroupS (K := K) hN)) ∧
      Nonempty (CoxeterSystem coxeterMatrixA1Affine (subgroupW (K := K) hN)) ∧
      Nonempty (CoxeterSystem coxeterMatrixA1Affine (subgroupMu (K := K) hN)) ∧
      Nonempty (extWeylGroupA2NA1A1 (K := K) hN ≃*
        ((subgroupS (K := K) hN ⋊[subgroupWConjAction (K := K) hN] subgroupW (K := K) hN) ×
          subgroupMu (K := K) hN) ⋊[subgroupRConjActionDecomp (K := K) hN]
          subgroupR (K := K) hN)) ∧
    (extWeylGroupA2NA1 (K := K) hN ≤ extWeylGroupA2NA1A1 (K := K) hN ∧
      T0Equiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN ∧
      THatEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN ∧
      wTEquiv (K := K) hN ∈ extWeylGroupA2NA1A1 (K := K) hN ∧
      wTEquiv (K := K) hN ∉ extWeylGroupA2NA1 (K := K) hN) ∧
    ((∀ i : Fin (2 * N), T0Equiv (K := K) hN (varA K N i) = varA K N i) ∧
      T0Equiv (K := K) hN (varB K N) = varP K N * varB K N ∧
      T0Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ ∧
      T0Equiv (K := K) hN (varP K N) = varP K N) ∧
    ((∀ i : Fin (2 * N), THatEquiv (K := K) hN (varA K N i) =
        if i.1 = 0 then varP K N * varA K N i else varA K N i) ∧
      THatEquiv (K := K) hN (varB K N) = varB K N ∧
      THatEquiv (K := K) hN (varC K N) = varC K N ∧
      THatEquiv (K := K) hN (varP K N) = varP K N) ∧
    ((∀ j : Fin (2 * N + 1), wTEquiv (K := K) hN (varAFin K N j) = varAFin K N j) ∧
      wTEquiv (K := K) hN (varB K N) = varB K N ∧
      wTEquiv (K := K) hN (varC K N) = varEps K N ^ 2 * varC K N ∧
      wTEquiv (K := K) hN (varQ K N) = varQ K N) ∧
    qPA4Evolution N (varA K N) (varP K N)
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varB K N))
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varC K N))
      (fun n i ↦ (T0Equiv (K := K) hN ^ n) (varF K N i)) :=
  ⟨⟨sMod_sq hN,
    fun i ↦ ⟨sMod_mul_add_one_cubed hN i, sMod_mul_sub_one_cubed hN i⟩,
    fun _ _ hij hi1 him1 ↦ sMod_mul_sq_of_nonadj hN hij hi1 him1,
    w0Equiv_sq hN, w1Equiv_sq hN, not_isOfFinOrder_w0_mul_w1 hN,
    w0Equiv_mul_sMod hN, w1Equiv_mul_sMod hN, rEquiv_sq hN,
    rEquiv_mul_sMod hN, rEquiv_mul_w0Equiv hN, rEquiv_mul_w1Equiv hN⟩,
   ⟨mu0Equiv_sq hN, mu1Equiv_sq hN, not_isOfFinOrder_mu0_mul_mu1 hN,
    muMod_mul_sMod hN, muMod_mul_w0Equiv hN, muMod_mul_w1Equiv hN,
    rEquiv_mul_mu0Equiv hN, rEquiv_mul_mu1Equiv hN⟩,
   ⟨⟨coxeterSystemS hN⟩, ⟨coxeterSystemW hN⟩, ⟨coxeterSystemMu hN⟩,
    ⟨extWeylGroupA2NA1A1_mulEquiv_full hN⟩⟩,
   ⟨extWeylGroupA2NA1_le_extWeylGroupA2NA1A1 hN, T0Equiv_mem_extWeylGroupA2NA1A1 hN,
    THatEquiv_mem_extWeylGroupA2NA1A1 hN, wTEquiv_mem_extWeylGroupA2NA1A1 hN,
    wTEquiv_not_mem_extWeylGroupA2NA1 hN⟩,
   ⟨T0Equiv_varA hN, T0Equiv_varB hN, T0Equiv_varC hN, T0Equiv_varP hN⟩,
   ⟨THatEquiv_varA hN, THatEquiv_varB hN, THatEquiv_varC hN, THatEquiv_varP hN⟩,
   ⟨wTEquiv_varAFin hN, wTEquiv_varB hN, wTEquiv_varC hN, wTEquiv_varQ hN⟩,
   qPA4Evolution_T0Equiv hN⟩

end Remark34AndMainTheorem

end Papers.arxiv_2312_16431
