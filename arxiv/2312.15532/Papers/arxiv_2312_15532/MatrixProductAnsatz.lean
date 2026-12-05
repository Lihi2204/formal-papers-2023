module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2312_15532.IntegrableChain
public import Papers.arxiv_2312_15532.MarkovErgodicity

/-!
# Matrix Product Ansatz and Closed-Form Steady-State Vectors

Formalizes Sections 4.1, 4.2, 4.4.2, and 4.4.3 of Francesco Casini, Rouven Frassek, and Cristian
Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.DehpRepresentation`,
  `Papers.arxiv_2312_15532.remark_leftBoundary_hole_of_species`,
  `Papers.arxiv_2312_15532.remark_rightBoundary_hole_of_species`,
  `Papers.arxiv_2312_15532.dehpWord`, `Papers.arxiv_2312_15532.dehpWeight`,
  `Papers.arxiv_2312_15532.dehpPartitionFunc`,
  `Papers.arxiv_2312_15532.chainHamiltonian_mulVec_dehpWeight`: abstract multispecies DEHP
  matrix product representation, linear dependence of the $N$-th boundary relation, partition sum
  identity, and telescoping master-equation stationarity $H |\Psi\rangle = 0$.
- `Papers.arxiv_2312_15532.mpaEulerOp`, `Papers.arxiv_2312_15532.mpaTildeX`,
  `Papers.arxiv_2312_15532.mpaVKet`, `Papers.arxiv_2312_15532.mpaWBra`,
  `Papers.arxiv_2312_15532.mpaOp`, `Papers.arxiv_2312_15532.polyDehpRepresentation`:
  unconditional realization of the transformed $\widetilde{X}$ algebra and full DEHP
  representation on $\mathbb{R}[X]$ with $Z_L = (L + 1)!$.
- `Papers.arxiv_2312_15532.chainPsiDoublePrime`, `Papers.arxiv_2312_15532.chainPsiPrime`,
  `Papers.arxiv_2312_15532.chainPsi`, `Papers.arxiv_2312_15532.chainPsiPrime_eq_abs1`,
  `Papers.arxiv_2312_15532.chainPsi_eq_stirringNESS`,
  `Papers.arxiv_2312_15532.isProbDist_chainPsi`: closed-form ground-state vectors
  $|\Psi''\rangle$, $|\Psi'\rangle$, and $|\Psi\rangle$, zero-eigenvector equations for $H''$,
  $H'$, and $H$, normalization $\sum_{\boldsymbol{\tau}} \Psi(\boldsymbol{\tau}) = 1$, and exact
  identification with `stirringNESS` for $L \ge 2$.

## Source correspondence

- Sections 4.1–4.2: `\eqref{definition-SteadyStateH}`–`\eqref{commLEFT2}`.
- Section 4.4.2: `\eqref{ResulsBasis}`–`\eqref{remove-exponent}`.
- Section 4.4.3: `\eqref{ABS-vect}`–`\eqref{ABS_1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory
open scoped Polynomial Topology

/-! ### 1. Abstract DEHP matrix product representation and telescoping stationarity -/

/-- Representation of the multispecies DEHP bulk and boundary algebra on an $\mathbb{R}$-module
`M` with operators $X_A \in \mathrm{End}_{\mathbb{R}}(M)$, boundary covector
$\langle\langle W | : M \to \mathbb{R}$, and boundary vector $| V \rangle\rangle \in M$. -/
structure DehpRepresentation (N : ℕ) (α β : Fin N → ℝ)
    (M : Type*) [AddCommGroup M] [Module ℝ M] where
  /-- Single-site matrix product operators $X_1, \dots, X_N$. -/
  X : Fin N → Module.End ℝ M
  /-- Left boundary linear functional $\langle\langle W |$. -/
  wBra : M →ₗ[ℝ] ℝ
  /-- Right boundary vector $| V \rangle\rangle$. -/
  vKet : M
  /-- Boundary overlap normalization $\langle\langle W | V \rangle\rangle = 1$. -/
  wBra_vKet : wBra vKet = 1
  /-- Bulk commutation $[X_A, X_B] = (\alpha_A - \beta_A) X_B - (\alpha_B - \beta_B) X_A$. -/
  comm_X (A B : Fin N) : X A ∘ₗ X B - X B ∘ₗ X A = (α A - β A) • X B - (α B - β B) • X A
  /-- Left boundary $\langle\langle W | (\alpha_A \sum_B X_B - X_A) =
  (\alpha_A - \beta_A) \langle\langle W |$. -/
  left_boundary (A : Fin N) (m : M) : wBra (α A • (∑ B : Fin N, X B m) - X A m) =
    (α A - β A) * wBra m
  /-- Right boundary $(\beta_A \sum_B X_B - X_A) | V \rangle\rangle =
  -(\alpha_A - \beta_A) | V \rangle\rangle$. -/
  right_boundary (A : Fin N) : β A • (∑ B : Fin N, X B vKet) - X A vKet = -(α A - β A) • vKet

scoped[Papers.arxiv_2312_15532] attribute [simp] DehpRepresentation.wBra_vKet

/-- When $\sum_A \alpha_A = 1$ and $\sum_A \beta_A = 1$, the hole left-boundary relation follows
from the $N - 1$ particle-species left-boundary relations by summing over $A$. -/
theorem remark_leftBoundary_hole_of_species {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (X : Fin N → Module.End ℝ M) (wBra : M →ₗ[ℝ] ℝ)
    (hsp : ∀ (a : Fin (N - 1)) (m : M),
      wBra (α (speciesIdx a) • (∑ B : Fin N, X B m) - X (speciesIdx a) m) =
        (α (speciesIdx a) - β (speciesIdx a)) * wBra m) (m : M) :
    wBra (α (holeIdx N) • (∑ B : Fin N, X B m) - X (holeIdx N) m) =
      (α (holeIdx N) - β (holeIdx N)) * wBra m := by
  set S : M := ∑ B : Fin N, X B m
  have hlhs : ∑ A : Fin N, wBra (α A • S - X A m) = 0 := by
    rw [← map_sum, sum_sub_distrib, ← sum_smul, hα, one_smul, sub_self, map_zero]
  have hrhs : ∑ A : Fin N, (α A - β A) * wBra m = 0 := by
    rw [← sum_mul, sum_sub_distrib, hα, hβ, sub_self, zero_mul]
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at hlhs hrhs
  have hsum_eq : (∑ a : Fin (N - 1), wBra (α (speciesIdx a) • S - X (speciesIdx a) m)) =
      ∑ a : Fin (N - 1), (α (speciesIdx a) - β (speciesIdx a)) * wBra m :=
    sum_congr rfl fun a _ ↦ hsp a m
  linarith

/-- When $\sum_A \alpha_A = 1$ and $\sum_A \beta_A = 1$, the hole right-boundary relation follows
from the $N - 1$ particle-species right-boundary relations by summing over $A$. -/
theorem remark_rightBoundary_hole_of_species {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1)
    {M : Type*} [AddCommGroup M] [Module ℝ M] (X : Fin N → Module.End ℝ M) (vKet : M)
    (hsp : ∀ a : Fin (N - 1),
      β (speciesIdx a) • (∑ B : Fin N, X B vKet) - X (speciesIdx a) vKet =
        -(α (speciesIdx a) - β (speciesIdx a)) • vKet) :
    β (holeIdx N) • (∑ B : Fin N, X B vKet) - X (holeIdx N) vKet =
      -(α (holeIdx N) - β (holeIdx N)) • vKet := by
  set S : M := ∑ B : Fin N, X B vKet
  have hlhs : ∑ A : Fin N, (β A • S - X A vKet) = 0 := by
    rw [sum_sub_distrib, ← sum_smul, hβ, one_smul, sub_self]
  have hrhs : ∑ A : Fin N, -(α A - β A) • vKet = 0 := by
    simp_rw [neg_smul]; rw [sum_neg_distrib, ← sum_smul, sum_sub_distrib, hα, hβ, sub_self,
      zero_smul, neg_zero]
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx, sum_congr rfl fun a _ ↦ hsp a] at hlhs
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at hrhs
  exact eq_of_sub_eq_zero (by rw [← add_sub_add_left_eq_sub, hlhs, hrhs, sub_self])

/-- Ordered operator word $X_{\tau_1} \cdots X_{\tau_L} \in \mathrm{End}_{\mathbb{R}}(M)$
associated with a chain configuration $\boldsymbol{\tau} \in \{1, \dots, N\}^L$. -/
def dehpWord {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) : Module.End ℝ M :=
  (List.ofFn fun x : Fin L ↦ rep.X (τ x)).prod

theorem dehpWord_def {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) :
    dehpWord rep τ = (List.ofFn fun x : Fin L ↦ rep.X (τ x)).prod := by rfl

/-- Unnormalized matrix product weight $\langle\langle W | X_{\tau_1} \cdots X_{\tau_L}
| V \rangle\rangle$ of configuration $\boldsymbol{\tau}$. -/
def dehpWeight {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) : ℝ :=
  rep.wBra (dehpWord rep τ rep.vKet)

theorem dehpWeight_def {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} :
    dehpWeight (L := L) rep = fun τ ↦ rep.wBra (dehpWord rep τ rep.vKet) := by rfl

@[simp, grind =]
theorem dehpWeight_apply {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) :
    dehpWeight rep τ = rep.wBra (dehpWord rep τ rep.vKet) := by rfl

/-- Matrix product partition function $Z_L = \langle\langle W | (X_1 + \dots + X_N)^L
| V \rangle\rangle$. -/
def dehpPartitionFunc {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) (L : ℕ) : ℝ :=
  rep.wBra (((∑ A : Fin N, rep.X A) ^ L) rep.vKet)

theorem dehpPartitionFunc_def {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) (L : ℕ) :
    dehpPartitionFunc rep L = rep.wBra (((∑ A : Fin N, rep.X A) ^ L) rep.vKet) := by rfl

@[simp]
theorem dehpPartitionFunc_zero {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) : dehpPartitionFunc rep 0 = 1 := by
  rw [dehpPartitionFunc_def, pow_zero, one_apply_eq_self, rep.wBra_vKet]

private lemma sum_dehpWord_eq_pow_sum {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) :
    ∀ L : ℕ, ∑ τ : ChainConfig L N, dehpWord rep τ = (∑ A : Fin N, rep.X A) ^ L
  | 0 => by rw [pow_zero, univ_unique]; simp [dehpWord_def]
  | L + 1 => by
    let e : (Fin N × ChainConfig L N) ≃ ChainConfig (L + 1) N := Fin.consEquiv fun _ ↦ Fin N
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [show ∀ A σ, dehpWord rep (e (A, σ)) = rep.X A * dehpWord rep σ from
      fun A σ ↦ by simp [e, dehpWord_def, List.ofFn_succ],
      ← mul_sum, ← sum_mul, sum_dehpWord_eq_pow_sum rep L, pow_succ']

/-- Partition sum identity $\sum_{\boldsymbol{\tau} \in \Omega'} \langle\langle W | X_{\tau_1}
\cdots X_{\tau_L} | V \rangle\rangle = Z_L$. -/
theorem sum_dehpWeight_eq_dehpPartitionFunc {N : ℕ} {α β : Fin N → ℝ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (rep : DehpRepresentation N α β M) (L : ℕ) :
    ∑ τ : ChainConfig L N, dehpWeight rep τ = dehpPartitionFunc rep L := by
  simp only [dehpWeight_apply, dehpPartitionFunc_def, ← map_sum, ← LinearMap.sum_apply,
    sum_dehpWord_eq_pow_sum]

private def dehpPrefWord {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) (k : ℕ) : Module.End ℝ M :=
  (((List.finRange L).take k).map fun x ↦ rep.X (τ x)).prod

private def dehpSuffWord {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) (k : ℕ) : Module.End ℝ M :=
  (((List.finRange L).drop k).map fun x ↦ rep.X (τ x)).prod

private lemma dehpPrefWord_mul_dehpSuffWord {N : ℕ} {α β : Fin N → ℝ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ}
    (τ : ChainConfig L N) (k : ℕ) :
    dehpPrefWord rep τ k * dehpSuffWord rep τ k = dehpWord rep τ := by
  rw [dehpPrefWord, dehpSuffWord, ← List.prod_append, ← List.map_append,
    List.take_append_drop, dehpWord_def, List.ofFn_eq_map]

private lemma dehpSuffWord_eq_mul_succ {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) {k : ℕ}
    (hk : k < L) : dehpSuffWord rep τ k = rep.X (τ ⟨k, hk⟩) * dehpSuffWord rep τ (k + 1) := by
  have hlen : k < (List.finRange L).length := by simpa using hk
  rw [dehpSuffWord, List.drop_eq_getElem_cons hlen, List.map_cons, List.prod_cons, dehpSuffWord]
  simp

private lemma dehpPrefWord_succ_eq_mul {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N) {k : ℕ}
    (hk : k < L) : dehpPrefWord rep τ (k + 1) = dehpPrefWord rep τ k * rep.X (τ ⟨k, hk⟩) := by
  have hlen : k < (List.finRange L).length := by simpa using hk
  rw [dehpPrefWord, List.take_succ_eq_append_getElem hlen, List.map_append, List.prod_append,
    dehpPrefWord]; simp

private lemma dehpPrefWord_congr {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ} {τ₁ τ₂ : ChainConfig L N} {k : ℕ}
    (h : ∀ y : Fin L, y.1 < k → τ₁ y = τ₂ y) : dehpPrefWord rep τ₁ k = dehpPrefWord rep τ₂ k := by
  rw [dehpPrefWord, dehpPrefWord]; congr 1; refine List.map_congr_left fun y hy ↦ ?_
  rcases List.mem_take_iff_getElem.mp hy with ⟨i, hi, rfl⟩
  rw [h _ (by simp at hi ⊢; omega)]

private lemma dehpSuffWord_congr {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ} {τ₁ τ₂ : ChainConfig L N} {k : ℕ}
    (h : ∀ y : Fin L, k ≤ y.1 → τ₁ y = τ₂ y) : dehpSuffWord rep τ₁ k = dehpSuffWord rep τ₂ k := by
  rw [dehpSuffWord, dehpSuffWord]; congr 1; refine List.map_congr_left fun y hy ↦ ?_
  rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
  exact congrArg rep.X (h _ (by simp))

private lemma dehpWord_update {N : ℕ} {α β : Fin N → ℝ} {M : Type*} [AddCommGroup M]
    [Module ℝ M] (rep : DehpRepresentation N α β M) {L : ℕ} (τ : ChainConfig L N)
    (x : Fin L) (A : Fin N) : dehpWord rep (Function.update τ x A) =
      dehpPrefWord rep τ x.1 * rep.X A * dehpSuffWord rep τ (x.1 + 1) := by
  rw [← dehpPrefWord_mul_dehpSuffWord rep (Function.update τ x A) x.1,
    dehpSuffWord_eq_mul_succ rep (Function.update τ x A) x.2,
    dehpPrefWord_congr (τ₂ := τ) rep fun y hy ↦ by
      rw [Function.update_of_ne]; intro e; have := congrArg Fin.val e; omega,
    dehpSuffWord_congr (τ₂ := τ) rep fun y hy ↦ by
      rw [Function.update_of_ne]; intro e; have := congrArg Fin.val e; omega]
  have hx : Function.update τ x A ⟨x.1, x.2⟩ = A := by simp
  rw [hx, mul_assoc]

private lemma sum_fin_sub_succ : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin m, f i.castSucc.succ = f i.succ.castSucc from
      fun i ↦ congrArg f (Fin.succ_castSucc i).symm]
    rw [sum_fin_sub_succ m (fun j ↦ f j.castSucc)]; simp [Fin.castSucc_zero]

/-- **Master-equation stationarity of the DEHP matrix product ansatz**: for any nonempty chain
($L \ge 1$) and any representation `rep` of the bulk and boundary DEHP algebra, the unnormalized
weight vector `dehpWeight rep` satisfies $H |\Psi\rangle = 0$. -/
theorem chainHamiltonian_mulVec_dehpWeight {L N : ℕ} [NeZero L] {α β : Fin N → ℝ}
    {M : Type*} [AddCommGroup M] [Module ℝ M] (rep : DehpRepresentation N α β M) :
    chainHamiltonian (L := L) α β *ᵥ dehpWeight rep = 0 := by
  ext τ
  change ((chainLeftHamiltonian α + chainBulkHamiltonian L N + chainRightHamiltonian β) *ᵥ
    dehpWeight rep) τ = 0
  rw [add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply]
  let hat (k : Fin L) : ℝ := (α (τ k) - β (τ k)) *
    rep.wBra ((dehpPrefWord rep τ k.1 * dehpSuffWord rep τ (k.1 + 1)) rep.vKet)
  have hleft : (chainLeftHamiltonian α *ᵥ dehpWeight rep) τ = hat ⟨0, NeZero.pos L⟩ := by
    set x0 : Fin L := ⟨0, NeZero.pos L⟩
    change (chainSiteOp x0 (boundarySiteMatrix α) *ᵥ dehpWeight rep) τ = hat x0
    rw [chainSiteOp_mulVec_apply]
    have hp0 : dehpPrefWord rep τ 0 = 1 := by simp [dehpPrefWord]
    have hterm : ∀ B : Fin N,
        boundarySiteMatrix α (τ x0) B * dehpWeight rep (Function.update τ x0 B) =
          α (τ x0) * rep.wBra (rep.X B (dehpSuffWord rep τ 1 rep.vKet)) -
            if τ x0 = B then rep.wBra (rep.X B (dehpSuffWord rep τ 1 rep.vKet)) else 0 :=
      fun B ↦ by
        rw [boundarySiteMatrix_apply, dehpWeight_apply, dehpWord_update]
        change (α (τ x0) - if τ x0 = B then 1 else 0) *
          rep.wBra ((dehpPrefWord rep τ 0 * rep.X B * dehpSuffWord rep τ 1) rep.vKet) = _
        rw [hp0, one_mul, mul_apply_eq_comp]; split_ifs <;> ring
    simp_rw [hterm]
    rw [sum_sub_distrib, ← mul_sum, sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ _) h]
    have hlin : α (τ x0) * ∑ B : Fin N, rep.wBra (rep.X B (dehpSuffWord rep τ 1 rep.vKet)) -
        rep.wBra (rep.X (τ x0) (dehpSuffWord rep τ 1 rep.vKet)) =
        rep.wBra (α (τ x0) • (∑ B : Fin N, rep.X B (dehpSuffWord rep τ 1 rep.vKet)) -
          rep.X (τ x0) (dehpSuffWord rep τ 1 rep.vKet)) := by
      rw [map_sub, map_smul, map_sum, smul_eq_mul]
    rw [hlin, rep.left_boundary]; simp [hat, x0, hp0]
  have hright : (chainRightHamiltonian β *ᵥ dehpWeight rep) τ =
      -hat ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
    set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
    have hxL1 : xL.1 + 1 = L := Nat.sub_add_cancel NeZero.one_le
    change (chainSiteOp xL (boundarySiteMatrix β) *ᵥ dehpWeight rep) τ = -hat xL
    rw [chainSiteOp_mulVec_apply]
    have hsL : dehpSuffWord rep τ L = 1 := by simp [dehpSuffWord, List.drop_eq_nil_of_le]
    have hterm : ∀ B : Fin N,
        boundarySiteMatrix β (τ xL) B * dehpWeight rep (Function.update τ xL B) =
          β (τ xL) * rep.wBra (dehpPrefWord rep τ xL.1 (rep.X B rep.vKet)) -
            if τ xL = B then rep.wBra (dehpPrefWord rep τ xL.1 (rep.X B rep.vKet)) else 0 :=
      fun B ↦ by
        rw [boundarySiteMatrix_apply, dehpWeight_apply, dehpWord_update, hxL1, hsL, mul_one,
          mul_apply_eq_comp]; split_ifs <;> ring
    simp_rw [hterm]
    rw [sum_sub_distrib, ← mul_sum, sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ _) h]
    have hlin : β (τ xL) * ∑ B : Fin N, rep.wBra (dehpPrefWord rep τ xL.1 (rep.X B rep.vKet)) -
        rep.wBra (dehpPrefWord rep τ xL.1 (rep.X (τ xL) rep.vKet)) =
        rep.wBra (dehpPrefWord rep τ xL.1
          (β (τ xL) • (∑ B : Fin N, rep.X B rep.vKet) - rep.X (τ xL) rep.vKet)) := by
      rw [map_sub, map_sub, map_smul, map_smul, map_sum, map_sum, smul_eq_mul]
    rw [hlin, rep.right_boundary, neg_smul, map_neg, map_smul, map_neg, map_smul, smul_eq_mul]
    simp [hat, xL, hxL1, hsL]
  have hsplit2 : ∀ σ : ChainConfig L N, ∀ i : Fin (L - 1), dehpWord rep σ =
      dehpPrefWord rep σ i.1 * rep.X (σ ⟨i.1, by omega⟩) *
        rep.X (σ ⟨i.1 + 1, by omega⟩) * dehpSuffWord rep σ (i.1 + 2) := fun σ i ↦ by
    rw [← dehpPrefWord_mul_dehpSuffWord rep σ i.1,
      dehpSuffWord_eq_mul_succ rep σ (by omega : i.1 < L),
      dehpSuffWord_eq_mul_succ rep σ (by omega : i.1 + 1 < L)]; simp only [mul_assoc]
  have hbond : ∀ i : Fin (L - 1), (chainTwoSiteHamiltonian i *ᵥ dehpWeight rep) τ =
      hat ⟨i.1 + 1, by omega⟩ - hat ⟨i.1, by omega⟩ := fun i ↦ by
    set x : Fin L := ⟨i.1, by omega⟩; set y : Fin L := ⟨i.1 + 1, by omega⟩
    rw [chainTwoSiteHamiltonian_mulVec_apply, dehpWeight_apply, dehpWeight_apply,
      hsplit2 (chainSwapConfig i τ) i, hsplit2 τ i]
    have hpref : dehpPrefWord rep (chainSwapConfig i τ) i.1 = dehpPrefWord rep τ i.1 :=
      dehpPrefWord_congr rep fun z hz ↦ by
        rw [chainSwapConfig_apply, Equiv.swap_apply_of_ne_of_ne
          (by intro e; subst e; dsimp [x] at hz; omega)
          (by intro e; subst e; dsimp [y] at hz; omega)]
    have hsuff : dehpSuffWord rep (chainSwapConfig i τ) (i.1 + 2) = dehpSuffWord rep τ (i.1 + 2) :=
      dehpSuffWord_congr rep fun z hz ↦ by
        rw [chainSwapConfig_apply, Equiv.swap_apply_of_ne_of_ne
          (by intro e; subst e; dsimp [x] at hz; omega)
          (by intro e; subst e; dsimp [y] at hz; omega)]
    have hswx : chainSwapConfig i τ x = τ y := by simp [chainSwapConfig_apply, x, y]
    have hswy : chainSwapConfig i τ y = τ x := by
      simp [chainSwapConfig_apply, x, y, Equiv.swap_apply_right]
    change rep.wBra ((dehpPrefWord rep (chainSwapConfig i τ) i.1 * rep.X (chainSwapConfig i τ x) *
          rep.X (chainSwapConfig i τ y) * dehpSuffWord rep (chainSwapConfig i τ) (i.1 + 2))
          rep.vKet) - rep.wBra ((dehpPrefWord rep τ i.1 * rep.X (τ x) * rep.X (τ y) *
          dehpSuffWord rep τ (i.1 + 2)) rep.vKet) = _
    rw [hpref, hsuff, hswx, hswy, ← map_sub, ← LinearMap.sub_apply]
    have hc := rep.comm_X (τ y) (τ x); simp only [← Module.End.mul_eq_comp] at hc
    have h1 : dehpPrefWord rep τ i.1 * rep.X (τ x) * dehpSuffWord rep τ (i.1 + 2) =
        dehpPrefWord rep τ y.1 * dehpSuffWord rep τ (y.1 + 1) := by
      rw [← dehpPrefWord_succ_eq_mul rep τ x.2]
    have h2 : dehpPrefWord rep τ i.1 * rep.X (τ y) * dehpSuffWord rep τ (i.1 + 2) =
        dehpPrefWord rep τ x.1 * dehpSuffWord rep τ (x.1 + 1) := by
      rw [mul_assoc, ← dehpSuffWord_eq_mul_succ rep τ y.2]
    have hcomm : dehpPrefWord rep τ i.1 * rep.X (τ y) * rep.X (τ x) * dehpSuffWord rep τ (i.1 + 2) -
        dehpPrefWord rep τ i.1 * rep.X (τ x) * rep.X (τ y) * dehpSuffWord rep τ (i.1 + 2) =
        (α (τ y) - β (τ y)) • (dehpPrefWord rep τ y.1 * dehpSuffWord rep τ (y.1 + 1)) -
          (α (τ x) - β (τ x)) • (dehpPrefWord rep τ x.1 * dehpSuffWord rep τ (x.1 + 1)) :=
      calc dehpPrefWord rep τ i.1 * rep.X (τ y) * rep.X (τ x) * dehpSuffWord rep τ (i.1 + 2) -
            dehpPrefWord rep τ i.1 * rep.X (τ x) * rep.X (τ y) * dehpSuffWord rep τ (i.1 + 2)
          = dehpPrefWord rep τ i.1 * (rep.X (τ y) * rep.X (τ x) - rep.X (τ x) * rep.X (τ y)) *
              dehpSuffWord rep τ (i.1 + 2) := by noncomm_ring
        _ = (α (τ y) - β (τ y)) •
              (dehpPrefWord rep τ i.1 * rep.X (τ x) * dehpSuffWord rep τ (i.1 + 2)) -
            (α (τ x) - β (τ x)) •
              (dehpPrefWord rep τ i.1 * rep.X (τ y) * dehpSuffWord rep τ (i.1 + 2)) := by
          rw [hc, mul_sub, sub_mul]; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        _ = _ := by rw [h1, h2]
    rw [hcomm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  have hbulk : (chainBulkHamiltonian L N *ᵥ dehpWeight rep) τ =
      hat ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ - hat ⟨0, NeZero.pos L⟩ := by
    change ((∑ i : Fin (L - 1), chainTwoSiteHamiltonian i) *ᵥ dehpWeight rep) τ = _
    rw [sum_mulVec, Finset.sum_apply]; simp_rw [hbond]
    rcases L with _ | m
    · exact (NeZero.ne 0 rfl).elim
    · exact sum_fin_sub_succ m hat
  rw [hleft, hbulk, hright]; ring

/-! ### 2. Concrete polynomial realization and transformed $\widetilde{X}$ algebra -/

/-- Polynomial Euler degree operator $X \frac{d}{dX} \in \mathrm{End}_{\mathbb{R}}(\mathbb{R}[X])$
sending $X^k \mapsto k X^k$. -/
noncomputable def mpaEulerOp : Module.End ℝ ℝ[X] :=
  LinearMap.mulLeft ℝ Polynomial.X ∘ₗ Polynomial.derivative

theorem mpaEulerOp_def :
    mpaEulerOp = LinearMap.mulLeft ℝ Polynomial.X ∘ₗ Polynomial.derivative := by rfl

@[simp, grind =]
theorem mpaEulerOp_apply (p : ℝ[X]) : mpaEulerOp p = Polynomial.X * Polynomial.derivative p := by
  rfl

theorem mpaEulerOp_X_pow (k : ℕ) : mpaEulerOp (Polynomial.X ^ k) = (k : ℝ) • Polynomial.X ^ k := by
  rcases k with _ | m
  · simp [mpaEulerOp_apply]
  · rw [mpaEulerOp_apply, Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast,
      show Polynomial.X * ((↑(m + 1) : ℝ[X]) * Polynomial.X ^ m) =
        (↑(m + 1) : ℝ[X]) * Polynomial.X ^ (m + 1) by rw [pow_succ']; ring,
      ← Polynomial.C_eq_natCast, Polynomial.smul_eq_C_mul]

theorem mpaEulerOp_monomial (k : ℕ) (c : ℝ) :
    mpaEulerOp (Polynomial.monomial k c) = Polynomial.monomial k ((k : ℝ) * c) := by
  rw [← Polynomial.smul_X_eq_monomial, map_smul, mpaEulerOp_X_pow, smul_smul, mul_comm c,
    Polynomial.smul_X_eq_monomial]

theorem mpaEulerOp_one : mpaEulerOp 1 = 0 := by
  rw [← pow_zero Polynomial.X, mpaEulerOp_X_pow, Nat.cast_zero, zero_smul]

private lemma mpaEulerOp_X_mul (p : ℝ[X]) :
    mpaEulerOp (Polynomial.X * p) = Polynomial.X * p + Polynomial.X * mpaEulerOp p := by
  rw [mpaEulerOp_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_add,
    mpaEulerOp_apply]

/-- Transformed matrix product operators $\widetilde{X}_A \in
\mathrm{End}_{\mathbb{R}}(\mathbb{R}[X])$, acting as multiplication by $X$ for $A = N$ and as
$(\alpha_a - \beta_a)(1 + X \frac{d}{dX})$ for particle species $a \in \{1, \dots, N - 1\}$. -/
noncomputable def mpaTildeX {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (A : Fin N) : Module.End ℝ ℝ[X] :=
  if A = holeIdx N then LinearMap.mulLeft ℝ Polynomial.X
  else (α A - β A) • (LinearMap.id + mpaEulerOp)

theorem mpaTildeX_def {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (A : Fin N) :
    mpaTildeX α β A = if A = holeIdx N then LinearMap.mulLeft ℝ Polynomial.X
      else (α A - β A) • (LinearMap.id + mpaEulerOp) := by rfl

@[simp, grind =]
theorem mpaTildeX_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    mpaTildeX α β (holeIdx N) = LinearMap.mulLeft ℝ Polynomial.X := by
  rw [mpaTildeX_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem mpaTildeX_of_ne_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) {A : Fin N} (hA : A ≠ holeIdx N) :
    mpaTildeX α β A = (α A - β A) • (LinearMap.id + mpaEulerOp) := by
  rw [mpaTildeX_def, ite_eq_right_iff.mpr fun h ↦ absurd h hA]

@[simp, grind =]
theorem mpaTildeX_species {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) :
    mpaTildeX α β (speciesIdx a) =
      (α (speciesIdx a) - β (speciesIdx a)) • (LinearMap.id + mpaEulerOp) :=
  mpaTildeX_of_ne_hole α β (speciesIdx_ne_holeIdx a)

/-- Right boundary vector $| V \rangle\rangle = 1 \in \mathbb{R}[X]$. -/
noncomputable def mpaVKet : ℝ[X] := 1

theorem mpaVKet_def : mpaVKet = (1 : ℝ[X]) := by rfl

/-- Left boundary linear functional $\langle\langle W | : \mathbb{R}[X] \to \mathbb{R}$ sending
each monomial $X^n \mapsto (n + 1)!$. -/
noncomputable def mpaWBra : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℝ ℝ ((n + 1).factorial : ℝ)

theorem mpaWBra_def : mpaWBra =
    Polynomial.lsum fun n : ℕ ↦ LinearMap.toSpanSingleton ℝ ℝ ((n + 1).factorial : ℝ) := by rfl

@[simp, grind =]
theorem mpaWBra_monomial (n : ℕ) (c : ℝ) :
    mpaWBra (Polynomial.monomial n c) = c * ((n + 1).factorial : ℝ) := by
  simp [mpaWBra_def, smul_eq_mul]

@[simp, grind =]
theorem mpaWBra_X_pow (n : ℕ) : mpaWBra (Polynomial.X ^ n) = ((n + 1).factorial : ℝ) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, mpaWBra_monomial, one_mul]

/-- Overlap normalization $\langle\langle W | V \rangle\rangle = 1$ on $\mathbb{R}[X]$. -/
@[simp, grind =]
theorem mpaWBra_mpaVKet : mpaWBra mpaVKet = 1 := by simpa [mpaVKet_def] using mpaWBra_X_pow 0

private lemma comm_id_add_mpaEulerOp_mulLeft_X :
    (LinearMap.id + mpaEulerOp) ∘ₗ LinearMap.mulLeft ℝ Polynomial.X -
      LinearMap.mulLeft ℝ Polynomial.X ∘ₗ (LinearMap.id + mpaEulerOp) =
      LinearMap.mulLeft ℝ Polynomial.X :=
  LinearMap.ext fun p ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply, mpaEulerOp_X_mul]; ring

/-- Transformed bulk commutation relation $[\widetilde{X}_a, \widetilde{X}_N] =
(\alpha_a - \beta_a) \widetilde{X}_N$. -/
theorem mpaTildeX_comm_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) :
    mpaTildeX α β (speciesIdx a) ∘ₗ mpaTildeX α β (holeIdx N) -
      mpaTildeX α β (holeIdx N) ∘ₗ mpaTildeX α β (speciesIdx a) =
      (α (speciesIdx a) - β (speciesIdx a)) • mpaTildeX α β (holeIdx N) := by
  rw [mpaTildeX_species, mpaTildeX_hole, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub,
    comm_id_add_mpaEulerOp_mulLeft_X]

/-- Mutual commutativity $[\widetilde{X}_a, \widetilde{X}_b] = 0$ among particle species. -/
theorem mpaTildeX_comm_species {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a b : Fin (N - 1)) :
    mpaTildeX α β (speciesIdx a) ∘ₗ mpaTildeX α β (speciesIdx b) -
      mpaTildeX α β (speciesIdx b) ∘ₗ mpaTildeX α β (speciesIdx a) = 0 := by
  rw [mpaTildeX_species, mpaTildeX_species, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul, mul_comm]; exact sub_self _

private lemma mpaWBra_X_mul_sub_id_add_mpaEulerOp (p : ℝ[X]) :
    mpaWBra (Polynomial.X * p - (p + mpaEulerOp p)) = mpaWBra p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show Polynomial.X * (p + q) - (p + q + mpaEulerOp (p + q)) =
        (Polynomial.X * p - (p + mpaEulerOp p)) + (Polynomial.X * q - (q + mpaEulerOp q)) by
      rw [map_add, mul_add]; abel, map_add, map_add, hp, hq]
  | monomial k c =>
    rw [show Polynomial.X * Polynomial.monomial k c = Polynomial.monomial (k + 1) c by
      rw [← Polynomial.smul_X_eq_monomial, ← Polynomial.smul_X_eq_monomial, mul_smul_comm,
        ← pow_succ'],
      mpaEulerOp_monomial, map_sub, map_add, mpaWBra_monomial, mpaWBra_monomial, mpaWBra_monomial,
      Nat.factorial_succ (k + 1)]; push_cast; ring

/-- Transformed left-boundary relation $\langle\langle W | ((\alpha_a - \beta_a) \widetilde{X}_N -
\widetilde{X}_a) = (\alpha_a - \beta_a) \langle\langle W |$. -/
theorem mpaTildeX_left_boundary {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) (p : ℝ[X]) :
    mpaWBra ((α (speciesIdx a) - β (speciesIdx a)) • mpaTildeX α β (holeIdx N) p -
      mpaTildeX α β (speciesIdx a) p) = (α (speciesIdx a) - β (speciesIdx a)) * mpaWBra p := by
  rw [mpaTildeX_hole, mpaTildeX_species, LinearMap.mulLeft_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, ← smul_sub, map_smul, smul_eq_mul,
    mpaWBra_X_mul_sub_id_add_mpaEulerOp]

/-- Transformed right-boundary relation $\widetilde{X}_a | V \rangle\rangle =
(\alpha_a - \beta_a) | V \rangle\rangle$. -/
theorem mpaTildeX_right_boundary {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) :
    mpaTildeX α β (speciesIdx a) mpaVKet = (α (speciesIdx a) - β (speciesIdx a)) • mpaVKet := by
  rw [mpaTildeX_species, mpaVKet_def]; simp

/-- Single-step shift identity $\widetilde{X}_a \widetilde{X}_N =
\widetilde{X}_N (\widetilde{X}_a + (\alpha_a - \beta_a) \mathbbm{1})$. -/
theorem mpaTildeX_mul_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) :
    mpaTildeX α β (speciesIdx a) * mpaTildeX α β (holeIdx N) =
      mpaTildeX α β (holeIdx N) *
        (mpaTildeX α β (speciesIdx a) + (α (speciesIdx a) - β (speciesIdx a)) • 1) := by
  have h := mpaTildeX_comm_hole α β a; simp only [← Module.End.mul_eq_comp] at h
  rw [mul_add, Algebra.mul_smul_comm, mul_one, ← sub_eq_iff_eq_add'.mp h]

/-- Iterated operator shift identity $\widetilde{X}_a^n \widetilde{X}_N^\ell =
\widetilde{X}_N^\ell (\widetilde{X}_a + \ell (\alpha_a - \beta_a) \mathbbm{1})^n$. -/
theorem mpaTildeX_pow_mul_hole_pow {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1))
    (n ℓ : ℕ) : mpaTildeX α β (speciesIdx a) ^ n * mpaTildeX α β (holeIdx N) ^ ℓ =
      mpaTildeX α β (holeIdx N) ^ ℓ *
        (mpaTildeX α β (speciesIdx a) +
          ((ℓ : ℝ) * (α (speciesIdx a) - β (speciesIdx a))) • 1) ^ n := by
  set d := α (speciesIdx a) - β (speciesIdx a)
  set XN := mpaTildeX α β (holeIdx N); set Xa := mpaTildeX α β (speciesIdx a)
  have h1 : ∀ k : ℕ, Xa * XN ^ k = XN ^ k * (Xa + ((k : ℝ) * d) • 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsc : ((k : ℝ) * d) • (1 : Module.End ℝ ℝ[X]) * XN = XN * (((k : ℝ) * d) • 1) := by
        rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm, mul_one]
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, mpaTildeX_mul_hole α β a, hsc, ← mul_add,
        ← mul_assoc, ← pow_succ, add_assoc, Nat.cast_succ, add_mul, one_mul, add_smul,
        add_comm (d • 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h1 ℓ, mul_assoc, ← pow_succ']

private lemma mulLeft_X_pow_one :
    ∀ n : ℕ, ((LinearMap.mulLeft ℝ Polynomial.X) ^ n) (1 : ℝ[X]) = Polynomial.X ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, mulLeft_X_pow_one n, LinearMap.mulLeft_apply, pow_succ']

/-- Moment formula $\langle\langle W | \widetilde{X}_N^n | V \rangle\rangle = (n + 1)!$. -/
theorem mpaWBra_hole_pow_mpaVKet {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (n : ℕ) :
    mpaWBra (((mpaTildeX α β (holeIdx N)) ^ n) mpaVKet) = ((n + 1).factorial : ℝ) := by
  rw [mpaTildeX_hole, mpaVKet_def, mulLeft_X_pow_one, mpaWBra_X_pow]

/-- Combined single-site similarity matrix $\mathcal{S} = \mathcal{S}_2 \mathcal{S}_1$. -/
noncomputable def siteS {N : ℕ} [NeZero N] (β : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  siteS2 β * siteS1 N

theorem siteS_def {N : ℕ} [NeZero N] (β : Fin N → ℝ) : siteS β = siteS2 β * siteS1 N := by rfl

/-- Combined single-site inverse similarity matrix $\mathcal{S}^{-1} =
\mathcal{S}_1^{-1} \mathcal{S}_2^{-1}$. -/
noncomputable def siteSInv {N : ℕ} [NeZero N] (β : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  siteS1Inv N * siteS2Inv β

theorem siteSInv_def {N : ℕ} [NeZero N] (β : Fin N → ℝ) :
    siteSInv β = siteS1Inv N * siteS2Inv β := by rfl

@[simp]
theorem siteS_mul_siteSInv {N : ℕ} [NeZero N] (β : Fin N → ℝ) : siteS β * siteSInv β = 1 := by
  rw [siteS_def, siteSInv_def, Matrix.mul_assoc, ← Matrix.mul_assoc (siteS1 N),
    siteS1_mul_siteS1Inv, Matrix.one_mul, siteS2_mul_siteS2Inv]

@[simp]
theorem siteSInv_mul_siteS {N : ℕ} [NeZero N] (β : Fin N → ℝ) : siteSInv β * siteS β = 1 := by
  rw [siteS_def, siteSInv_def, Matrix.mul_assoc, ← Matrix.mul_assoc (siteS2Inv β),
    siteS2Inv_mul_siteS2, Matrix.one_mul, siteS1Inv_mul_siteS1]

/-- Untransformed matrix product operators $X_A \in \mathrm{End}_{\mathbb{R}}(\mathbb{R}[X])$
defined by $X_a = \widetilde{X}_a + \beta_a \widetilde{X}_N$ for $a \in \{1, \dots, N - 1\}$ and
$X_N = \beta_N \widetilde{X}_N - \sum_{a=1}^{N-1} \widetilde{X}_a$. -/
noncomputable def mpaOp {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (A : Fin N) : Module.End ℝ ℝ[X] :=
  if A = holeIdx N then
    β (holeIdx N) • mpaTildeX α β (holeIdx N) - ∑ a : Fin (N - 1), mpaTildeX α β (speciesIdx a)
  else mpaTildeX α β A + β A • mpaTildeX α β (holeIdx N)

theorem mpaOp_def {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (A : Fin N) : mpaOp α β A =
    if A = holeIdx N then
      β (holeIdx N) • mpaTildeX α β (holeIdx N) - ∑ a : Fin (N - 1), mpaTildeX α β (speciesIdx a)
    else mpaTildeX α β A + β A • mpaTildeX α β (holeIdx N) := by rfl

@[simp, grind =]
theorem mpaOp_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) : mpaOp α β (holeIdx N) =
    β (holeIdx N) • mpaTildeX α β (holeIdx N) - ∑ a : Fin (N - 1), mpaTildeX α β (speciesIdx a) :=
  by rw [mpaOp_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem mpaOp_of_ne_hole {N : ℕ} [NeZero N] (α β : Fin N → ℝ) {A : Fin N} (hA : A ≠ holeIdx N) :
    mpaOp α β A = mpaTildeX α β A + β A • mpaTildeX α β (holeIdx N) := by
  rw [mpaOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hA]

@[simp, grind =]
theorem mpaOp_species {N : ℕ} [NeZero N] (α β : Fin N → ℝ) (a : Fin (N - 1)) :
    mpaOp α β (speciesIdx a) =
      mpaTildeX α β (speciesIdx a) + β (speciesIdx a) • mpaTildeX α β (holeIdx N) :=
  mpaOp_of_ne_hole α β (speciesIdx_ne_holeIdx a)

/-- Total sum $\sum_{A=1}^N X_A = (\sum_{A=1}^N \beta_A) \widetilde{X}_N$. -/
theorem sum_mpaOp {N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    ∑ A : Fin N, mpaOp α β A = (∑ A : Fin N, β A) • mpaTildeX α β (holeIdx N) := by
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx, sum_fin_eq_sum_speciesIdx_add_holeIdx β]
  simp_rw [mpaOp_species, mpaOp_hole]; rw [sum_add_distrib, ← sum_smul, add_smul]; abel

private lemma siteSInv_apply_eq {N : ℕ} [NeZero N] {β : Fin N → ℝ} (hβ : ∑ A : Fin N, β A = 1)
    (A B : Fin N) : siteSInv β A B =
      if A = holeIdx N then (if B = holeIdx N then β (holeIdx N) else -1)
      else (if B = A then 1 else 0) + (if B = holeIdx N then β A else 0) := by
  have hβ_hole : 1 - ∑ a : Fin (N - 1), β (speciesIdx a) = β (holeIdx N) := by
    have h := sum_fin_eq_sum_speciesIdx_add_holeIdx β; linarith
  rw [siteSInv_def, Matrix.mul_apply]
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [sum_eq_single (speciesIdx a)]
    · rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl <;>
        simp [siteS1Inv_apply, siteS2Inv_apply, speciesIdx_injective.eq_iff, eq_comm]
    · intro C _ hC; simp [siteS1Inv_apply, Ne.symm hC]
    · simp
  · rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
    rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl
    · rw [sum_eq_single b]
      · simp [siteS1Inv_apply, siteS2Inv_apply, holeIdx_ne_speciesIdx, speciesIdx_ne_holeIdx,
          speciesIdx_injective.eq_iff]
      · intro c _ hcb
        simp [siteS2Inv_apply, speciesIdx_ne_holeIdx, speciesIdx_injective.eq_iff, hcb]
      · simp
    · simp_rw [show ∀ c : Fin (N - 1),
          siteS1Inv N (holeIdx N) (speciesIdx c) * siteS2Inv β (speciesIdx c) (holeIdx N) =
            -β (speciesIdx c) from fun c ↦ by
        simp [siteS1Inv_apply, siteS2Inv_apply, holeIdx_ne_speciesIdx, speciesIdx_ne_holeIdx,
          speciesIdx_injective.eq_iff],
        show siteS1Inv N (holeIdx N) (holeIdx N) * siteS2Inv β (holeIdx N) (holeIdx N) = 1 by
          simp [siteS1Inv_apply, siteS2Inv_apply], sum_neg_distrib]
      simp only [↓reduceIte]; linarith

/-- Inverse transformation $X = \mathcal{S}^{-1} \widetilde{X}$ recovering `mpaOp` from `mpaTildeX`
when $\sum_{A=1}^N \beta_A = 1$. -/
theorem sum_siteSInv_smul_mpaTildeX {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hβ : ∑ A : Fin N, β A = 1) (A : Fin N) :
    ∑ B : Fin N, siteSInv β A B • mpaTildeX α β B = mpaOp α β A := by
  simp_rw [siteSInv_apply_eq hβ]
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · simp [mpaOp_species, add_smul, ite_smul, sum_add_distrib]
  · rw [mpaOp_hole, sum_fin_eq_sum_speciesIdx_add_holeIdx]
    simp only [↓reduceIte, speciesIdx_ne_holeIdx, neg_one_smul, sum_neg_distrib]; abel

/-- Forward similarity relation $\widetilde{X} = \mathcal{S} X$ expressing `mpaTildeX` in terms of
`mpaOp` when $\sum_{A=1}^N \beta_A = 1$. -/
theorem sum_siteS_smul_mpaOp {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hβ : ∑ A : Fin N, β A = 1) (A : Fin N) :
    ∑ B : Fin N, siteS β A B • mpaOp α β B = mpaTildeX α β A := by
  simp_rw [← sum_siteSInv_smul_mpaTildeX hβ, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, ← Matrix.mul_apply, siteS_mul_siteSInv, Matrix.one_apply]
  simp [ite_smul]

/-- Explicit expression $\widetilde{X}_a = X_a - \beta_a \sum_{B=1}^N X_B$ for particle species
$a \in \{1, \dots, N - 1\}$ when $\sum_{B=1}^N \beta_B = 1$. -/
theorem mpaTildeX_species_eq_mpaOp_sub {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hβ : ∑ B : Fin N, β B = 1) (a : Fin (N - 1)) : mpaTildeX α β (speciesIdx a) =
      mpaOp α β (speciesIdx a) - β (speciesIdx a) • ∑ B : Fin N, mpaOp α β B := by
  rw [sum_mpaOp, hβ, one_smul, mpaOp_species, add_sub_cancel_right]

private lemma mpaOp_eq_linearComb_of_sum_eq {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hsum : ∑ A : Fin N, α A = ∑ A : Fin N, β A) (A : Fin N) : mpaOp α β A =
      (α A - β A) • (LinearMap.id + mpaEulerOp) + β A • LinearMap.mulLeft ℝ Polynomial.X := by
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [mpaOp_species, mpaTildeX_species, mpaTildeX_hole]
  · rw [mpaOp_hole, mpaTildeX_hole]; simp_rw [mpaTildeX_species, ← sum_smul]
    have hα := sum_fin_eq_sum_speciesIdx_add_holeIdx α
    have hβ := sum_fin_eq_sum_speciesIdx_add_holeIdx β
    have hsub := sum_sub_distrib (s := univ) (fun a : Fin (N - 1) ↦ α (speciesIdx a))
      (fun a ↦ β (speciesIdx a))
    rw [sub_eq_neg_add, ← neg_smul, show -(∑ a : Fin (N - 1), (α (speciesIdx a) -
      β (speciesIdx a))) = α (holeIdx N) - β (holeIdx N) by linarith]

/-- Unconditional polynomial realization of the multispecies DEHP representation on $\mathbb{R}[X]$
valid for all normalized reservoir vectors $\alpha, \beta$ ($\sum_A \alpha_A = \sum_A \beta_A = 1$)
with no non-degeneracy assumption on $\alpha_a - \beta_a$. -/
noncomputable def polyDehpRepresentation {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) : DehpRepresentation N α β ℝ[X] where
  X := mpaOp α β
  wBra := mpaWBra
  vKet := mpaVKet
  wBra_vKet := mpaWBra_mpaVKet
  comm_X A B := by
    set E₁ : Module.End ℝ ℝ[X] := LinearMap.id + mpaEulerOp
    set MX : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ Polynomial.X
    have hsum : ∑ C : Fin N, α C = ∑ C : Fin N, β C := hα.trans hβ.symm
    rw [mpaOp_eq_linearComb_of_sum_eq hsum A, mpaOp_eq_linearComb_of_sum_eq hsum B]
    set dA := α A - β A; set dB := α B - β B
    refine LinearMap.ext fun p ↦ ?_
    have hEMp : E₁ (MX p) - MX (E₁ p) = MX p :=
      LinearMap.congr_fun comm_id_add_mpaEulerOp_mulLeft_X p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
    calc (dA • E₁ (dB • E₁ p + β B • MX p) + β A • MX (dB • E₁ p + β B • MX p)) -
          (dB • E₁ (dA • E₁ p + β A • MX p) + β B • MX (dA • E₁ p + β A • MX p))
        = (dA * β B - dB * β A) • (E₁ (MX p) - MX (E₁ p)) := by
          simp only [map_add, map_smul, smul_add, smul_smul]; module
      _ = dA • (dB • E₁ p + β B • MX p) - dB • (dA • E₁ p + β A • MX p) := by rw [hEMp]; module
  left_boundary A m := by
    have htot : ∑ B : Fin N, mpaOp α β B m = Polynomial.X * m := by
      rw [← LinearMap.sum_apply, sum_mpaOp, hβ, one_smul, mpaTildeX_hole, LinearMap.mulLeft_apply]
    rw [htot, mpaOp_eq_linearComb_of_sum_eq (hα.trans hβ.symm) A]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply]
    rw [show α A • (Polynomial.X * m) -
        ((α A - β A) • (m + mpaEulerOp m) + β A • (Polynomial.X * m)) =
        (α A - β A) • (Polynomial.X * m - (m + mpaEulerOp m)) by module,
      map_smul, smul_eq_mul, mpaWBra_X_mul_sub_id_add_mpaEulerOp]
  right_boundary A := by
    have htot : ∑ B : Fin N, mpaOp α β B mpaVKet = Polynomial.X * mpaVKet := by
      rw [← LinearMap.sum_apply, sum_mpaOp, hβ, one_smul, mpaTildeX_hole, LinearMap.mulLeft_apply]
    rw [htot, mpaOp_eq_linearComb_of_sum_eq (hα.trans hβ.symm) A, mpaVKet_def]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.mulLeft_apply, mpaEulerOp_one, add_zero]; module

@[simp]
theorem polyDehpRepresentation_X {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    (polyDehpRepresentation hα hβ).X = mpaOp α β := by rfl

@[simp]
theorem polyDehpRepresentation_wBra {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    (polyDehpRepresentation hα hβ).wBra = mpaWBra := by rfl

@[simp]
theorem polyDehpRepresentation_vKet {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    (polyDehpRepresentation hα hβ).vKet = mpaVKet := by rfl

/-- Partition function $Z_L = (L + 1)!$ of the polynomial DEHP representation. -/
@[simp]
theorem dehpPartitionFunc_polyDehpRepresentation {N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) (L : ℕ) :
    dehpPartitionFunc (polyDehpRepresentation hα hβ) L = ((L + 1).factorial : ℝ) := by
  rw [dehpPartitionFunc_def, polyDehpRepresentation_X, polyDehpRepresentation_wBra,
    polyDehpRepresentation_vKet, sum_mpaOp, hβ, one_smul, mpaWBra_hole_pow_mpaVKet]

/-! ### 3. Closed-form eigenvectors $|\Psi''\rangle$, $|\Psi'\rangle$, $|\Psi\rangle$ and NESS -/

private def tailBinarySum {L : ℕ} (b : Fin L → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin L ↦ k ≤ j.1), b j

private lemma tailBinarySum_eq_add_succ {L : ℕ} (b : Fin L → ℕ) {k : ℕ} (hk : k < L) :
    tailBinarySum b k = b ⟨k, hk⟩ + tailBinarySum b (k + 1) := by
  set x₀ : Fin L := ⟨k, hk⟩
  have hset : univ.filter (fun j : Fin L ↦ k ≤ j.1) =
      insert x₀ (univ.filter fun j : Fin L ↦ k + 1 ≤ j.1) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, x₀]; omega
  rw [tailBinarySum, hset, sum_insert (by simp [x₀]), tailBinarySum]

private lemma factorial_mul_prod_tailBinarySum_pow {L : ℕ} (b : Fin L → ℕ)
    (hb : ∀ x : Fin L, b x ≤ 1) :
    ((1 + ∑ x : Fin L, b x).factorial : ℝ) *
      ∏ x : Fin L, (1 + (tailBinarySum b x.1 : ℝ)) ^ (1 - b x) =
      ∏ x : Fin L, (1 + (tailBinarySum b x.1 : ℝ)) := by
  have hind : ∀ m : ℕ, m ≤ L →
      ((1 + tailBinarySum b (L - m)).factorial : ℝ) *
        ∏ x ∈ univ.filter (fun x : Fin L ↦ L - m ≤ x.1),
          (1 + (tailBinarySum b x.1 : ℝ)) ^ (1 - b x) =
      ∏ x ∈ univ.filter (fun x : Fin L ↦ L - m ≤ x.1), (1 + (tailBinarySum b x.1 : ℝ)) := by
    intro m; induction m with
    | zero =>
      intro _; have hemp : univ.filter (fun x : Fin L ↦ L ≤ x.1) = ∅ := by
        ext x; simp [Nat.not_le_of_lt x.2]
      simp [tailBinarySum, hemp]
    | succ m ih =>
      intro hm; set k := L - (m + 1); have hk : k < L := by omega
      have hk1 : k + 1 = L - m := by omega
      set x₀ : Fin L := ⟨k, hk⟩
      have hset : univ.filter (fun x : Fin L ↦ k ≤ x.1) =
          insert x₀ (univ.filter fun x : Fin L ↦ L - m ≤ x.1) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, x₀]; omega
      have hx₀ : x₀ ∉ univ.filter (fun x : Fin L ↦ L - m ≤ x.1) := by simp [x₀]; omega
      rw [hset, prod_insert hx₀, prod_insert hx₀, ← mul_assoc]
      have hstep : ((1 + tailBinarySum b k).factorial : ℝ) *
          (1 + (tailBinarySum b x₀.1 : ℝ)) ^ (1 - b x₀) =
          (1 + (tailBinarySum b x₀.1 : ℝ)) * ((1 + tailBinarySum b (L - m)).factorial : ℝ) := by
        have hbx := hb x₀; have hrec := tailBinarySum_eq_add_succ b hk; rw [hk1] at hrec
        change tailBinarySum b k = b x₀ + tailBinarySum b (L - m) at hrec
        change ((1 + tailBinarySum b k).factorial : ℝ) *
            (1 + (tailBinarySum b k : ℝ)) ^ (1 - b x₀) =
          (1 + (tailBinarySum b k : ℝ)) * ((1 + tailBinarySum b (L - m)).factorial : ℝ)
        interval_cases hval : b x₀
        · rw [Nat.zero_add] at hrec; simp [hrec, mul_comm]
        · rw [Nat.sub_self, pow_zero, mul_one,
            show 1 + tailBinarySum b k = (1 + tailBinarySum b (L - m)) + 1 by omega,
            Nat.factorial_succ, hrec]; push_cast; ring
      rw [hstep, mul_assoc, ih (by omega)]
  have hall : univ.filter (fun x : Fin L ↦ 0 ≤ x.1) = univ := by ext x; simp
  simpa only [Nat.sub_self, hall, show tailBinarySum b 0 = ∑ x : Fin L, b x by
    rw [tailBinarySum, hall]] using hind L le_rfl

/-- Closed-form ground-state vector $|\Psi''\rangle$ of the doubly transformed Hamiltonian $H''$:
$\Psi''(\boldsymbol{\tau}) = \frac{1}{(L + 1)!} \prod_{x=1}^L (\alpha_{\tau_x} -
\beta_{\tau_x})^{1 - \delta_{\tau_x, N}} (1 + \sum_{j=x}^L \delta_{\tau_j, N})$. -/
noncomputable def chainPsiDoublePrime {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) : ℝ :=
  (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
    (if τ x = holeIdx N then 1 else α (τ x) - β (τ x)) *
      (1 + ((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ))

theorem chainPsiDoublePrime_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainPsiDoublePrime (L := L) α β = fun τ ↦ (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
      (if τ x = holeIdx N then 1 else α (τ x) - β (τ x)) *
        (1 + ((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ)) := by rfl

@[simp, grind =]
theorem chainPsiDoublePrime_apply {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) (τ : ChainConfig L N) :
    chainPsiDoublePrime α β τ = (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
      (if τ x = holeIdx N then 1 else α (τ x) - β (τ x)) *
        (1 + ((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ)) := by rfl

private lemma holeTail_card_eq_tailBinarySum {L N : ℕ} [NeZero N] (τ : ChainConfig L N)
    (x : Fin L) : (univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card =
      tailBinarySum (fun j : Fin L ↦ if τ j = holeIdx N then 1 else 0) x.1 := by
  rw [tailBinarySum, sum_boole, Nat.cast_id]; congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, ← Fin.val_fin_le]

/-- Equivalence between `chainPsiDoublePrime` and the factorial-prefactor form with exponent
$1 - \delta_{\tau_x, N}$ on $(1 + \sum_{j=x}^L \delta_{\tau_j, N})$. -/
theorem chainPsiDoublePrime_eq_resulEsteady {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) : chainPsiDoublePrime α β τ =
      (((1 + (univ.filter fun x : Fin L ↦ τ x = holeIdx N).card).factorial : ℝ) /
        ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
        (α (τ x) - β (τ x)) ^ (1 - if τ x = holeIdx N then 1 else 0) *
          (1 + ((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ)) ^
            (1 - if τ x = holeIdx N then 1 else 0) := by
  let b : Fin L → ℕ := fun x ↦ if τ x = holeIdx N then 1 else 0
  have hb : ∀ x : Fin L, b x ≤ 1 := fun x ↦ by dsimp [b]; split_ifs <;> omega
  have hsum_b : ∑ x : Fin L, b x = (univ.filter fun x : Fin L ↦ τ x = holeIdx N).card := by
    simp [b, sum_boole]
  have hcoef : ∀ x : Fin L, (if τ x = holeIdx N then 1 else α (τ x) - β (τ x)) =
      (α (τ x) - β (τ x)) ^ (1 - b x) := fun x ↦ by dsimp [b]; split_ifs <;> simp
  rw [chainPsiDoublePrime_apply]; simp_rw [hcoef, holeTail_card_eq_tailBinarySum]
  change (1 / ((L + 1).factorial : ℝ)) *
      ∏ x : Fin L, (α (τ x) - β (τ x)) ^ (1 - b x) * (1 + (tailBinarySum b x.1 : ℝ)) =
    (((1 + (univ.filter fun x : Fin L ↦ τ x = holeIdx N).card).factorial : ℝ) /
      ((L + 1).factorial : ℝ)) *
      ∏ x : Fin L, (α (τ x) - β (τ x)) ^ (1 - b x) * (1 + (tailBinarySum b x.1 : ℝ)) ^ (1 - b x)
  rw [prod_mul_distrib, prod_mul_distrib, ← hsum_b, ← factorial_mul_prod_tailBinarySum_pow b hb]
  ring

/-- Operator normal-ordering factorization placing all hole operators $\widetilde{X}_N$ to the
left of the shifted species factors. -/
theorem prod_mpaTildeX_eq_hole_pow_mul_prod {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) :
    (List.ofFn fun x : Fin L ↦ mpaTildeX α β (τ x)).prod =
      mpaTildeX α β (holeIdx N) ^ (univ.filter fun x : Fin L ↦ τ x = holeIdx N).card *
        (List.ofFn fun x : Fin L ↦
          (mpaTildeX α β (τ x) +
            (((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ) *
              (α (τ x) - β (τ x))) • 1) ^ (1 - if τ x = holeIdx N then 1 else 0)).prod := by
  let b : Fin L → ℕ := fun x ↦ if τ x = holeIdx N then 1 else 0
  let XN : Module.End ℝ ℝ[X] := mpaTildeX α β (holeIdx N)
  let factor (x : Fin L) : Module.End ℝ ℝ[X] :=
    (mpaTildeX α β (τ x) + ((tailBinarySum b x.1 : ℝ) * (α (τ x) - β (τ x))) • 1) ^ (1 - b x)
  have hind : ∀ m : ℕ, m ≤ L →
      (((List.finRange L).drop (L - m)).map fun x ↦ mpaTildeX α β (τ x)).prod =
        XN ^ tailBinarySum b (L - m) * (((List.finRange L).drop (L - m)).map factor).prod := by
    intro m; induction m with
    | zero =>
      intro _; have h0 : tailBinarySum b L = 0 := by
        simp [tailBinarySum, Nat.not_le_of_lt (Fin.is_lt _)]
      rw [Nat.sub_zero, show (List.finRange L).drop L = [] by simp, h0, pow_zero, one_mul]; rfl
    | succ m ih =>
      intro hm; set k := L - (m + 1); have hk : k < L := by omega
      have hk1 : k + 1 = L - m := by omega
      have hlen : k < (List.finRange L).length := by simpa using hk
      rw [List.drop_eq_getElem_cons hlen, List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons]; simp only [List.getElem_finRange, Fin.cast_mk]
      rw [hk1, ih (by omega)]; set x₀ : Fin L := ⟨k, hk⟩
      have hrec := tailBinarySum_eq_add_succ b hk; rw [hk1] at hrec
      change tailBinarySum b k = b x₀ + tailBinarySum b (L - m) at hrec
      rcases eq_speciesIdx_or_eq_holeIdx (τ x₀) with ⟨a, ha⟩ | hhole
      · have hbx : b x₀ = 0 := by simp [b, ha]
        have htail : tailBinarySum b k = tailBinarySum b (L - m) := by omega
        have hsh := mpaTildeX_pow_mul_hole_pow α β a 1 (tailBinarySum b (L - m))
        simp only [pow_one] at hsh
        change mpaTildeX α β (speciesIdx a) * XN ^ tailBinarySum b (L - m) =
          XN ^ tailBinarySum b (L - m) * (mpaTildeX α β (speciesIdx a) +
            ((tailBinarySum b (L - m) : ℝ) * (α (speciesIdx a) - β (speciesIdx a))) • 1) at hsh
        have hfac : factor x₀ = mpaTildeX α β (speciesIdx a) +
            ((tailBinarySum b (L - m) : ℝ) * (α (speciesIdx a) - β (speciesIdx a))) • 1 := by
          dsimp [factor]; rw [ha, hbx, Nat.sub_zero, pow_one, show x₀.1 = k from rfl, htail]
        have hx0_op : mpaTildeX α β (τ x₀) = mpaTildeX α β (speciesIdx a) := congrArg _ ha
        change mpaTildeX α β (τ x₀) * _ = XN ^ tailBinarySum b k * (factor x₀ * _)
        rw [hx0_op, ← mul_assoc, hsh, mul_assoc, htail, ← hfac]
      · have hbx : b x₀ = 1 := by simp [b, hhole]
        have htail : tailBinarySum b k = tailBinarySum b (L - m) + 1 := by omega
        have hfac : factor x₀ = 1 := by dsimp [factor]; rw [hbx, Nat.sub_self, pow_zero]
        have hx0_op : mpaTildeX α β (τ x₀) = XN := congrArg _ hhole
        change mpaTildeX α β (τ x₀) * _ = XN ^ tailBinarySum b k * (factor x₀ * _)
        rw [hx0_op, ← mul_assoc, ← pow_succ', htail, hfac, one_mul]
  have hfull := hind L le_rfl
  have hsum0 : tailBinarySum b 0 = (univ.filter fun x : Fin L ↦ τ x = holeIdx N).card := by
    simp [tailBinarySum, b, sum_boole]
  simp only [Nat.sub_self, List.drop_zero, ← List.ofFn_eq_map, hsum0] at hfull
  rw [hfull]; congr 2; ext x; simp only [factor, b, holeTail_card_eq_tailBinarySum]

/-- Exact evaluation of the transformed matrix product element
$\langle\langle W | \widetilde{X}_{\tau_1} \cdots \widetilde{X}_{\tau_L} | V \rangle\rangle$. -/
theorem mpaWBra_prod_mpaTildeX {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) (τ : ChainConfig L N) :
    mpaWBra ((List.ofFn fun x : Fin L ↦ mpaTildeX α β (τ x)).prod mpaVKet) =
      ((L + 1).factorial : ℝ) * chainPsiDoublePrime α β τ := by
  let f (x : Fin L) : ℝ := (α (τ x) - β (τ x)) ^ (1 - if τ x = holeIdx N then 1 else 0) *
    (1 + ((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ)) ^
      (1 - if τ x = holeIdx N then 1 else 0)
  let g (x : Fin L) : Module.End ℝ ℝ[X] :=
    (mpaTildeX α β (τ x) + (((univ.filter fun j : Fin L ↦ x ≤ j ∧ τ j = holeIdx N).card : ℝ) *
      (α (τ x) - β (τ x))) • 1) ^ (1 - if τ x = holeIdx N then 1 else 0)
  have hg_vKet : ∀ x : Fin L, g x mpaVKet = f x • mpaVKet := fun x ↦ by
    rcases eq_speciesIdx_or_eq_holeIdx (τ x) with ⟨a, ha⟩ | hhole
    · simp only [g, f, ha, speciesIdx_ne_holeIdx, ↓reduceIte, Nat.sub_zero, pow_one,
        LinearMap.add_apply, mpaTildeX_right_boundary, LinearMap.smul_apply, one_apply_eq_self,
        ← add_smul]; congr 1; ring
    · simp [g, f, hhole]
  have hlist_act : ∀ l : List (Fin L), (l.map g).prod mpaVKet = (l.map f).prod • mpaVKet := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
        map_smul, hg_vKet, smul_smul, mul_comm]
  rw [prod_mpaTildeX_eq_hole_pow_mul_prod, mul_apply_eq_comp, List.ofFn_eq_map, hlist_act,
    map_smul, map_smul, smul_eq_mul, mpaWBra_hole_pow_mpaVKet,
    show (List.map f (List.finRange L)).prod = ∏ x : Fin L, f x by
      rw [← List.ofFn_eq_map, Fin.prod_ofFn], chainPsiDoublePrime_eq_resulEsteady, add_comm 1]
  have hfac_ne : ((L + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (∏ x : Fin L, f x) * _ =
    ((L + 1).factorial : ℝ) * (_ / ((L + 1).factorial : ℝ) * ∏ x : Fin L, f x)
  field_simp [hfac_ne]

/-- Normalized transformed matrix product weight divided by $Z_L = (L + 1)!$ equals
`chainPsiDoublePrime`. -/
theorem mpaWBra_prod_mpaTildeX_div_factorial {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (τ : ChainConfig L N) :
    mpaWBra ((List.ofFn fun x : Fin L ↦ mpaTildeX α β (τ x)).prod mpaVKet) /
      ((L + 1).factorial : ℝ) = chainPsiDoublePrime α β τ :=
  by rw [mpaWBra_prod_mpaTildeX,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

private lemma chainS_apply {L N : ℕ} [NeZero N] (β : Fin N → ℝ) (τ σ : ChainConfig L N) :
    chainS L β τ σ = ∏ x : Fin L, siteS β (τ x) (σ x) := by
  change (chainS2 L β * chainS1 L N) τ σ = _; rw [Matrix.mul_apply]
  have hS2 : ∀ η, chainS2 L β τ η = ∏ x : Fin L, siteS2 β (τ x) (η x) :=
    prod_chainSiteOp_apply (fun _ ↦ siteS2 β) τ
  have hS1 : ∀ η, chainS1 L N η σ = ∏ x : Fin L, siteS1 N (η x) (σ x) :=
    fun η ↦ prod_chainSiteOp_apply (fun _ ↦ siteS1 N) η σ
  simp_rw [hS2, hS1, siteS_def, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun x B ↦ siteS2 β (τ x) B * siteS1 N B (σ x))]
  exact sum_congr rfl fun _ _ ↦ prod_mul_distrib.symm

private lemma sum_prod_smul_list_ofFn {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (U : Fin N → Fin N → ℝ) (Y : Fin N → Module.End ℝ M) :
    ∀ {L : ℕ} (τ : ChainConfig L N),
      ∑ σ : ChainConfig L N,
        (∏ x : Fin L, U (τ x) (σ x)) • (List.ofFn fun x : Fin L ↦ Y (σ x)).prod =
        (List.ofFn fun x : Fin L ↦ ∑ B : Fin N, U (τ x) B • Y B).prod
  | 0, _ => by rw [univ_unique]; simp
  | L + 1, τ => by
    let e : (Fin N × ChainConfig L N) ≃ ChainConfig (L + 1) N := Fin.consEquiv fun _ ↦ Fin N
    rw [← e.sum_comp, Fintype.sum_prod_type, List.ofFn_succ, List.prod_cons]
    simp_rw [show ∀ (B : Fin N) (σ : ChainConfig L N),
        (∏ x : Fin (L + 1), U (τ x) (e (B, σ) x)) •
          (List.ofFn fun x : Fin (L + 1) ↦ Y (e (B, σ) x)).prod =
          (U (τ 0) B • Y B) *
            ((∏ x : Fin L, U (τ x.succ) (σ x)) • (List.ofFn fun x : Fin L ↦ Y (σ x)).prod) from
      fun B σ ↦ by
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp [e, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm],
      ← mul_sum, ← sum_mul, sum_prod_smul_list_ofFn U Y (fun x ↦ τ x.succ)]

private lemma chainS_mulVec_dehpWeight_poly {L N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    chainS L β *ᵥ dehpWeight (polyDehpRepresentation hα hβ) =
      ((L + 1).factorial : ℝ) • chainPsiDoublePrime α β := by
  ext τ; rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← mpaWBra_prod_mpaTildeX]
  simp_rw [show ∀ σ : ChainConfig L N,
      chainS L β τ σ * dehpWeight (polyDehpRepresentation hα hβ) σ =
        mpaWBra (((∏ x : Fin L, siteS β (τ x) (σ x)) •
          (List.ofFn fun x : Fin L ↦ mpaOp α β (σ x)).prod) mpaVKet) from fun σ ↦ by
    rw [chainS_apply, dehpWeight_apply, dehpWord_def, polyDehpRepresentation_X,
      polyDehpRepresentation_wBra, polyDehpRepresentation_vKet, LinearMap.smul_apply, map_smul,
      smul_eq_mul],
    ← map_sum, ← LinearMap.sum_apply, sum_prod_smul_list_ofFn (siteS β) (mpaOp α β) τ,
    sum_siteS_smul_mpaOp hβ]

/-- Ground-state equation $H'' |\Psi''\rangle = 0$ for all chain lengths $L \ge 1$ and all
boundary parameter vectors $\alpha, \beta : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem chainHDoublePrime_mulVec_chainPsiDoublePrime {L N : ℕ} [NeZero L] [NeZero N]
    (α β : Fin N → ℝ) : chainHDoublePrime (L := L) α β *ᵥ chainPsiDoublePrime α β = 0 := by
  let α' := Function.update α (holeIdx N) (1 - ∑ a : Fin (N - 1), α (speciesIdx a))
  let β' := Function.update β (holeIdx N) (1 - ∑ a : Fin (N - 1), β (speciesIdx a))
  have hα'sp : ∀ a, α' (speciesIdx a) = α (speciesIdx a) :=
    fun a ↦ Function.update_of_ne (speciesIdx_ne_holeIdx a) _ _
  have hβ'sp : ∀ a, β' (speciesIdx a) = β (speciesIdx a) :=
    fun a ↦ Function.update_of_ne (speciesIdx_ne_holeIdx a) _ _
  have hα'1 : ∑ A : Fin N, α' A = 1 := by rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]; simp [α']
  have hβ'1 : ∑ A : Fin N, β' A = 1 := by rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]; simp [β']
  have hH : chainHDoublePrime (L := L) α' β' = chainHDoublePrime α β := by
    change chainHDoublePrimeLeft α' β' + chainBulkHamiltonian L N + chainHDoublePrimeRight L N =
      chainHDoublePrimeLeft α β + chainBulkHamiltonian L N + chainHDoublePrimeRight L N
    congr 2
    change chainGlGen ⟨0, NeZero.pos L⟩ (holeIdx N) (holeIdx N) - 1 +
      ∑ a : Fin (N - 1), (α' (speciesIdx a) - β' (speciesIdx a)) •
        chainGlGen ⟨0, NeZero.pos L⟩ (speciesIdx a) (holeIdx N) = _
    simp_rw [hα'sp, hβ'sp]; rfl
  have hPsi : chainPsiDoublePrime (L := L) α' β' = chainPsiDoublePrime α β := by
    ext τ; simp only [chainPsiDoublePrime_apply]; congr 1; refine prod_congr rfl fun x _ ↦ ?_
    rcases eq_speciesIdx_or_eq_holeIdx (τ x) with ⟨a, ha⟩ | hhole
    · simp [ha, hα'sp, hβ'sp]
    · simp [hhole]
  rw [← hH, ← hPsi]
  have h0 := (chainHamiltonian_mulVec_eq_zero_iff_doublePrime hα'1 hβ'1
    (dehpWeight (L := L) (polyDehpRepresentation hα'1 hβ'1))).mp
    (chainHamiltonian_mulVec_dehpWeight (L := L) (polyDehpRepresentation hα'1 hβ'1))
  rw [chainS_mulVec_dehpWeight_poly hα'1 hβ'1, mulVec_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Closed-form ground-state vector $|\Psi'\rangle$ of the first transformed Hamiltonian $H'$:
$\Psi'(\boldsymbol{\tau}) = \frac{1}{(L + 1)!} \sum_{c_1 = \delta_{\tau_1, N}}^1 \dots
\sum_{c_L = \delta_{\tau_L, N}}^1 \prod_{x=1}^L (1 + \sum_{j=x}^L c_j)
(\alpha_{\tau_x} - \beta_{\tau_x})^{1 - c_x} \beta_{\tau_x}^{c_x - \delta_{\tau_x, N}}$. -/
noncomputable def chainPsiPrime {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) (τ : ChainConfig L N) : ℝ :=
  ∑ c ∈ univ.filter (fun c : Fin L → Fin 2 ↦
      ∀ x : Fin L, (if τ x = holeIdx N then 1 else 0) ≤ (c x).1),
    (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
      (1 + ∑ j ∈ univ.filter (x ≤ ·), ((c j).1 : ℝ)) *
        (α (τ x) - β (τ x)) ^ (1 - (c x).1) * β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0)

theorem chainPsiPrime_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainPsiPrime (L := L) α β = fun τ ↦
      ∑ c ∈ univ.filter (fun c : Fin L → Fin 2 ↦
          ∀ x : Fin L, (if τ x = holeIdx N then 1 else 0) ≤ (c x).1),
        (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
          (1 + ∑ j ∈ univ.filter (x ≤ ·), ((c j).1 : ℝ)) *
            (α (τ x) - β (τ x)) ^ (1 - (c x).1) *
              β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0) := by rfl

@[simp, grind =]
theorem chainPsiPrime_apply {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) (τ : ChainConfig L N) :
    chainPsiPrime α β τ =
      ∑ c ∈ univ.filter (fun c : Fin L → Fin 2 ↦
          ∀ x : Fin L, (if τ x = holeIdx N then 1 else 0) ≤ (c x).1),
        (1 / ((L + 1).factorial : ℝ)) * ∏ x : Fin L,
          (1 + ∑ j ∈ univ.filter (x ≤ ·), ((c j).1 : ℝ)) *
            (α (τ x) - β (τ x)) ^ (1 - (c x).1) *
              β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0) := by rfl

/-- Similarity transformation identity $S_2^{-1} |\Psi''\rangle = |\Psi'\rangle$. -/
theorem chainS2Inv_mulVec_chainPsiDoublePrime {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainS2Inv L β *ᵥ chainPsiDoublePrime α β = chainPsiPrime α β := by
  ext τ; rw [mulVec, dotProduct, chainPsiPrime_apply]
  let ValidSigma := univ.filter fun σ : ChainConfig L N ↦ ∀ x, σ x = τ x ∨ σ x = holeIdx N
  rw [show ∑ σ, chainS2Inv L β τ σ * chainPsiDoublePrime α β σ =
      ∑ σ ∈ ValidSigma, chainS2Inv L β τ σ * chainPsiDoublePrime α β σ from
    (sum_subset (subset_univ ValidSigma) fun σ _ hσ ↦ by
      simp only [ValidSigma, mem_filter, mem_univ, true_and, not_forall, not_or] at hσ
      obtain ⟨x, hx1, hx2⟩ := hσ
      rw [chainS2Inv_apply, prod_eq_zero (mem_univ x), zero_mul]; simp [Ne.symm hx1, hx2]).symm]
  refine sum_bij' (fun σ _ x ↦ if σ x = holeIdx N then 1 else 0)
    (fun c _ x ↦ if (c x).1 = 1 then holeIdx N else τ x) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ; simp only [ValidSigma, mem_filter, mem_univ, true_and] at hσ ⊢
    intro x; rcases hσ x with hEq | hHole <;> by_cases hτ : τ x = holeIdx N <;> simp [*]
  · intro c _; simp only [ValidSigma, mem_filter, mem_univ, true_and]; intro x; split_ifs <;> simp
  · intro σ hσ; simp only [ValidSigma, mem_filter, mem_univ, true_and] at hσ
    ext x; rcases hσ x with hEq | hHole <;> by_cases hτ : τ x = holeIdx N <;> simp [*]
  · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc; ext x; have := (c x).2
    rcases (by omega : (c x).1 = 0 ∨ (c x).1 = 1) with h0 | h1
    · have hτ : τ x ≠ holeIdx N := fun hEq ↦ by have := hc x; simp [hEq, h0] at this
      simp [h0, hτ]
    · simp [h1]
  · intro σ hσ; simp only [ValidSigma, mem_filter, mem_univ, true_and] at hσ
    rw [chainS2Inv_apply, chainPsiDoublePrime_apply, ← mul_assoc,
      mul_comm _ (1 / ((L + 1).factorial : ℝ)), mul_assoc, ← prod_mul_distrib]
    congr 1; refine prod_congr rfl fun x _ ↦ ?_
    have htail : ((univ.filter fun j : Fin L ↦ x ≤ j ∧ σ j = holeIdx N).card : ℝ) =
        ∑ j ∈ univ.filter (x ≤ ·), ((if σ j = holeIdx N then (1 : Fin 2) else 0).1 : ℝ) := by
      simp_rw [show ∀ j : Fin L, ((if σ j = holeIdx N then (1 : Fin 2) else 0).1 : ℝ) =
        if σ j = holeIdx N then 1 else 0 from fun j ↦ by split_ifs <;> simp, sum_boole]
      congr 2; ext j; simp
    rw [htail]
    rcases hσ x with hEq | hHole <;> by_cases hτ : τ x = holeIdx N <;> simp [*] <;> ring

/-- Forward similarity relation $S_2 |\Psi'\rangle = |\Psi''\rangle$. -/
theorem chainS2_mulVec_chainPsiPrime {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainS2 L β *ᵥ chainPsiPrime α β = chainPsiDoublePrime α β := by
  rw [← chainS2Inv_mulVec_chainPsiDoublePrime, mulVec_mulVec, chainS2_mul_chainS2Inv, one_mulVec]

/-- Ground-state equation $H' |\Psi'\rangle = 0$ for all chain lengths $L \ge 1$ and all boundary
parameter vectors $\alpha, \beta : \mathrm{Fin}\,N \to \mathbb{R}$. -/
theorem chainHPrime_mulVec_chainPsiPrime {L N : ℕ} [NeZero L] [NeZero N] (α β : Fin N → ℝ) :
    chainHPrime (L := L) α β *ᵥ chainPsiPrime α β = 0 := by
  rw [← chainS2Inv_mulVec_chainPsiDoublePrime, chainHPrime_mulVec_chainS2Inv_eq_zero_iff]
  exact chainHDoublePrime_mulVec_chainPsiDoublePrime α β

/-- Complemented summation-index representation of $|\Psi'\rangle$ via $c'_x = 1 - c_x \in
\{0, 1 - \delta_{\tau_x, N}\}$. -/
theorem chainPsiPrime_eq_abs1 {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) (τ : ChainConfig L N) :
    chainPsiPrime α β τ =
      ∑ c' ∈ univ.filter (fun c' : Fin L → Fin 2 ↦
          ∀ x : Fin L, (c' x).1 ≤ 1 - if τ x = holeIdx N then 1 else 0),
        (((L + 1 - ∑ x : Fin L, (c' x).1).factorial : ℝ) / ((L + 1).factorial : ℝ)) *
          ∏ x : Fin L,
            ((α (τ x) - β (τ x)) *
              ((1 + (L - x.1 : ℝ)) - ∑ j ∈ univ.filter (x ≤ ·), ((c' j).1 : ℝ))) ^ (c' x).1 *
              β (τ x) ^ (1 - (c' x).1 - if τ x = holeIdx N then 1 else 0) := by
  rw [chainPsiPrime_apply]
  let flip (c : Fin L → Fin 2) : Fin L → Fin 2 := fun x ↦ ⟨1 - (c x).1, by omega⟩
  refine sum_bij' (fun c _ ↦ flip c) (fun c' _ ↦ flip c') ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢
    intro x; have := hc x; have := (c x).2; dsimp [flip]; split_ifs at * <;> omega
  · intro c' hc'; simp only [mem_filter, mem_univ, true_and] at hc' ⊢
    intro x; have := hc' x; have := (c' x).2; dsimp [flip]; split_ifs at * <;> omega
  · intro c _; ext x; have := (c x).2; dsimp [flip]; omega
  · intro c' _; ext x; have := (c' x).2; dsimp [flip]; omega
  · intro c _
    let b : Fin L → ℕ := fun x ↦ (c x).1
    have hb : ∀ x : Fin L, b x ≤ 1 := fun x ↦ by have := (c x).2; dsimp [b]; omega
    have hsum_flip : L + 1 - ∑ x : Fin L, (flip c x).1 = 1 + ∑ x : Fin L, b x := by
      have h1 : ∑ x : Fin L, (flip c x).1 + ∑ x : Fin L, b x = L := by
        rw [← sum_add_distrib]
        simp [show ∀ x : Fin L, (flip c x).1 + b x = 1 from
          fun x ↦ by have := (c x).2; dsimp [flip, b]; omega]
      omega
    have htail_eq : ∀ x : Fin L,
        (1 + ∑ j ∈ univ.filter (x ≤ ·), ((c j).1 : ℝ)) = 1 + (tailBinarySum b x.1 : ℝ) := by
      intro x; congr 1; rw [tailBinarySum, Nat.cast_sum]; congr 2
    have htail_flip : ∀ x : Fin L,
        (1 + (L - x.1 : ℝ)) - ∑ j ∈ univ.filter (x ≤ ·), ((flip c j).1 : ℝ) =
          1 + (tailBinarySum b x.1 : ℝ) := fun x ↦ by
      have hcard : (univ.filter (x ≤ ·)).card = L - x.1 := by
        rw [show univ.filter (x ≤ ·) = Ici x by ext j; simp, Fin.card_Ici]
      have hadd : ∑ j ∈ univ.filter (x ≤ ·), ((flip c j).1 : ℝ) +
          ∑ j ∈ univ.filter (x ≤ ·), ((c j).1 : ℝ) = (L - x.1 : ℝ) := by
        rw [← sum_add_distrib]
        simp_rw [show ∀ j : Fin L, ((flip c j).1 : ℝ) + ((c j).1 : ℝ) = 1 from fun j ↦ by
          have := (c j).2; dsimp [flip]; exact_mod_cast (by omega : 1 - (c j).1 + (c j).1 = 1),
          sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub x.2.le]
      rw [← htail_eq x]; linarith
    simp_rw [hsum_flip, htail_eq, htail_flip]
    have hprod_split : (∏ x : Fin L,
          ((α (τ x) - β (τ x)) * (1 + (tailBinarySum b x.1 : ℝ))) ^ (flip c x).1 *
            β (τ x) ^ (1 - (flip c x).1 - if τ x = holeIdx N then 1 else 0)) =
        (∏ x : Fin L, (1 + (tailBinarySum b x.1 : ℝ)) ^ (1 - b x)) *
          ∏ x : Fin L, (α (τ x) - β (τ x)) ^ (1 - (c x).1) *
            β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0) := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun x _ ↦ ?_
      have hcx := (c x).2
      have h2 : 1 - (flip c x).1 - (if τ x = holeIdx N then 1 else 0) =
          (c x).1 - if τ x = holeIdx N then 1 else 0 := by dsimp [flip]; split_ifs <;> omega
      rw [show (flip c x).1 = 1 - b x from rfl, h2, mul_pow]; dsimp [b]; ring
    have hlhs : (∏ x : Fin L,
        (1 + (tailBinarySum b x.1 : ℝ)) * (α (τ x) - β (τ x)) ^ (1 - (c x).1) *
          β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0)) =
        (∏ x : Fin L, (1 + (tailBinarySum b x.1 : ℝ))) *
          ∏ x : Fin L, (α (τ x) - β (τ x)) ^ (1 - (c x).1) *
            β (τ x) ^ ((c x).1 - if τ x = holeIdx N then 1 else 0) := by
      simp_rw [mul_assoc]; exact prod_mul_distrib
    rw [hprod_split, hlhs, ← factorial_mul_prod_tailBinarySum_pow b hb]; ring

/-- Closed-form steady-state vector $|\Psi\rangle := S^{-1} |\Psi''\rangle$ on the single-occupancy
chain $\Omega' = \{1, \dots, N\}^L$. -/
noncomputable def chainPsi {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) : ChainConfig L N → ℝ :=
  chainSInv L β *ᵥ chainPsiDoublePrime α β

theorem chainPsi_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainPsi (L := L) α β = chainSInv L β *ᵥ chainPsiDoublePrime α β := by rfl

/-- Decomposition $|\Psi\rangle = S_1^{-1} |\Psi'\rangle$. -/
theorem chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainPsi (L := L) α β = chainS1Inv L N *ᵥ chainPsiPrime α β := by
  rw [chainPsi_def]
  change (chainS1Inv L N * chainS2Inv L β) *ᵥ chainPsiDoublePrime α β = _
  rw [← mulVec_mulVec, chainS2Inv_mulVec_chainPsiDoublePrime]

/-- Forward relation $S |\Psi\rangle = |\Psi''\rangle$. -/
theorem chainS_mulVec_chainPsi {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainS L β *ᵥ chainPsi α β = chainPsiDoublePrime α β := by
  rw [chainPsi_def, mulVec_mulVec, chainS_mul_chainSInv, one_mulVec]

/-- Forward relation $S_1 |\Psi\rangle = |\Psi'\rangle$. -/
theorem chainS1_mulVec_chainPsi {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    chainS1 L N *ᵥ chainPsi α β = chainPsiPrime α β := by
  rw [chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime, mulVec_mulVec, chainS1_mul_chainS1Inv,
    one_mulVec]

/-- When $\sum_A \alpha_A = \sum_A \beta_A = 1$, `chainPsi` coincides entrywise with the normalized
weight $\frac{1}{Z_L} \langle\langle W | X_{\tau_1} \cdots X_{\tau_L} | V \rangle\rangle$ of the
polynomial DEHP representation. -/
theorem chainPsi_eq_dehp {L N : ℕ} [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) (τ : ChainConfig L N) :
    chainPsi α β τ = dehpWeight (polyDehpRepresentation hα hβ) τ / ((L + 1).factorial : ℝ) := by
  have h := congrFun (congrArg (chainSInv L β *ᵥ ·) (chainS_mulVec_dehpWeight_poly hα hβ)) τ
  rw [mulVec_mulVec, chainSInv_mul_chainS, one_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← chainPsi_def] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr (by linarith)

/-- Summing $S_1^{-1} v$ over all chain configurations $\boldsymbol{\tau} \in \Omega'$ extracts the
all-hole component $v(N, \dots, N)$. -/
theorem sum_chainS1Inv_mulVec {L N : ℕ} [NeZero N] (v : ChainConfig L N → ℝ) :
    ∑ τ : ChainConfig L N, (chainS1Inv L N *ᵥ v) τ = v (fun _ ↦ holeIdx N) := by
  simp only [mulVec, dotProduct]; rw [sum_comm]
  have hcol_site : ∀ B : Fin N, ∑ A, siteS1Inv N A B = if B = holeIdx N then 1 else 0 := fun B ↦ by
    rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
    rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl <;>
      simp [siteS1Inv_apply, speciesIdx_ne_holeIdx, holeIdx_ne_speciesIdx,
        speciesIdx_injective.eq_iff]
  have hcol : ∀ σ : ChainConfig L N,
      ∑ τ, chainS1Inv L N τ σ = if σ = (fun _ ↦ holeIdx N) then 1 else 0 := fun σ ↦ by
    have hent : ∀ τ : ChainConfig L N,
        chainS1Inv L N τ σ = ∏ x : Fin L, siteS1Inv N (τ x) (σ x) :=
      fun τ ↦ prod_chainSiteOp_apply (fun _ ↦ siteS1Inv N) τ σ
    simp_rw [hent, ← Fintype.prod_sum (fun x A ↦ siteS1Inv N A (σ x)), hcol_site]
    by_cases hσ : σ = fun _ ↦ holeIdx N
    · subst hσ; simp
    · obtain ⟨x, hx⟩ : ∃ x, σ x ≠ holeIdx N := by simpa [funext_iff] using hσ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      exact prod_eq_zero (mem_univ x) (by simp [hx])
  simp_rw [← sum_mul, hcol]; simp

/-- Total-mass normalization $\sum_{\boldsymbol{\tau} \in \Omega'} \Psi(\boldsymbol{\tau}) = 1$. -/
theorem sum_chainPsi_eq_one {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    ∑ τ : ChainConfig L N, chainPsi (L := L) α β τ = 1 := by
  rw [chainPsi_eq_chainS1Inv_mulVec_chainPsiPrime, sum_chainS1Inv_mulVec, chainPsiPrime_apply]
  let c1 : Fin L → Fin 2 := fun _ ↦ 1
  have hfilt : univ.filter (fun c : Fin L → Fin 2 ↦
      ∀ x : Fin L, (if (fun _ : Fin L ↦ holeIdx N) x = holeIdx N then 1 else 0) ≤ (c x).1) =
      {c1} := by
    ext c; simp only [mem_filter, mem_univ, true_and, ↓reduceIte, mem_singleton, funext_iff, c1]
    refine ⟨fun h x ↦ Fin.ext ?_, fun h x ↦ by rw [h x]; decide⟩
    have h1 := h x; have h2 := (c x).2; change (c x).1 = 1; omega
  rw [hfilt, sum_singleton]
  let b : Fin L → ℕ := fun _ ↦ 1
  have hfac := factorial_mul_prod_tailBinarySum_pow b fun _ ↦ le_rfl
  rw [show (∏ x : Fin L, (1 + (tailBinarySum b x.1 : ℝ)) ^ (1 - b x)) = 1 by simp [b], mul_one,
    show 1 + ∑ x : Fin L, b x = L + 1 by simp [b, add_comm]] at hfac
  have hprod : (∏ x : Fin L, (1 + ∑ j ∈ univ.filter (x ≤ ·), ((c1 j).1 : ℝ)) *
      (α (holeIdx N) - β (holeIdx N)) ^ (1 - (c1 x).1) *
        β (holeIdx N) ^ ((c1 x).1 - if holeIdx N = holeIdx N then 1 else 0)) =
      ((L + 1).factorial : ℝ) := by
    rw [hfac]; refine prod_congr rfl fun x _ ↦ ?_
    have hc1 : ∀ j : Fin L, ((c1 j).1 : ℝ) = 1 := fun _ ↦ by simp [c1]
    have htail : ∑ j ∈ univ.filter (x ≤ ·), ((c1 j).1 : ℝ) = (tailBinarySum b x.1 : ℝ) := by
      simp only [hc1, tailBinarySum, b, Nat.cast_sum, Nat.cast_one]; congr 1
    have hc1_nat : (c1 x).1 = 1 := rfl
    rw [htail, hc1_nat]; simp
  rw [hprod, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Master-equation stationarity $H |\Psi\rangle = 0$ when $\sum_A \alpha_A = 1$ and
$\sum_A \beta_A = 1$. -/
theorem chainHamiltonian_mulVec_chainPsi {L N : ℕ} [NeZero L] [NeZero N] {α β : Fin N → ℝ}
    (hα : ∑ A : Fin N, α A = 1) (hβ : ∑ A : Fin N, β A = 1) :
    chainHamiltonian (L := L) α β *ᵥ chainPsi α β = 0 := by
  rw [chainPsi_def, chainHamiltonian_mulVec_chainSInv_eq_zero_iff hα hβ]
  exact chainHDoublePrime_mulVec_chainPsiDoublePrime α β

private lemma chainActiveReservoir {L N : ℕ} (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα1 : ∑ A : Fin N, α A = 1) : ∃ x₀ : Fin L,
      0 < chainBoundaryCoupling L x₀ ∧ 0 < totalReservoirRate (chainReservoirRates α β x₀) := by
  let x0 : Fin L := ⟨0, by omega⟩
  refine ⟨x0, by simp [x0], ?_⟩
  rw [totalReservoirRate_apply]
  simp_rw [show ∀ A : Fin N, chainReservoirRates α β x0 A = α A from fun A ↦ by simp [x0]]
  linarith

/-- **Identification of the closed-form MPA steady state with `stirringNESS`**: for any chain of
length $L \ge 2$ with nonnegative normalized reservoir rates $\alpha, \beta$, `chainPsi α β`
coincides under `chainConfigEquiv L N` with the unique stationary probability measure
`stirringNESS` of the $\nu = 1$ open multispecies stirring process. -/
theorem chainPsi_eq_stirringNESS {L N : ℕ} [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1) (τ : ChainConfig L N) :
    chainPsi α β τ =
      stirringNESS (ν := 1) (chainGraph L) (chainConductance L) (chainBoundaryCoupling L)
        (chainReservoirRates α β) (chainConfigEquiv L N τ) := by
  have : NeZero L := ⟨by omega⟩
  set e := chainConfigEquiv L N
  set Q := stirringGeneratorMatrix (ν := 1) (chainGraph L) (chainConductance L)
    (chainBoundaryCoupling L) (chainReservoirRates α β)
  set π := stirringNESS (ν := 1) (chainGraph L) (chainConductance L) (chainBoundaryCoupling L)
    (chainReservoirRates α β)
  let v : StirringConfig (Fin L) N 1 → ℝ := fun n ↦ chainPsi α β (e.symm n)
  have hω : ∀ ed ∈ (chainGraph L).edgeFinset, 0 < chainConductance L ed := fun _ _ ↦ by simp
  have hΓ : ∀ x : Fin L, 0 ≤ chainBoundaryCoupling L x := fun x ↦ by
    rw [chainBoundaryCoupling_apply]; split_ifs <;> norm_num
  have hrate_nn : ∀ x : Fin L, ∀ A : Fin N, 0 ≤ chainReservoirRates α β x A := fun x A ↦ by
    rw [chainReservoirRates_apply]; split_ifs; · exact hα_nn A
    · exact hβ_nn A
    · exact le_rfl
  have hv_sum : ∑ n : StirringConfig (Fin L) N 1, v n = 1 := by
    dsimp [v]; rw [e.symm.sum_comp, sum_chainPsi_eq_one]
  have hvQ : v ᵥ* Q = 0 := by
    rw [← Matrix.mulVec_transpose,
      ← chainHamiltonian_reindex_eq_stirringGeneratorMatrix_transpose hL hα1 hβ1]
    ext n; simp only [Pi.zero_apply, mulVec, dotProduct, reindex_apply, submatrix_apply, v]
    change ∑ m, chainHamiltonian α β (e.symm n) (e.symm m) * chainPsi α β (e.symm m) = 0
    rw [e.symm.sum_comp (fun σ ↦ chainHamiltonian α β (e.symm n) σ * chainPsi α β σ)]
    exact congrFun (chainHamiltonian_mulVec_chainPsi hα1 hβ1) (e.symm n)
  have hlim := tendsto_exp_stirringGeneratorMatrix_stirringNESS (ν := 1)
    connected_chainGraph hω hΓ hrate_nn (chainActiveReservoir hL hα1)
  have hconst : ∀ t : ℝ, ∑ n, v n * NormedSpace.exp (t • Q) n (e τ) = v (e τ) := fun t ↦ by
    simpa [Matrix.vecMul, dotProduct] using
      congrFun (Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hvQ t) (e τ)
  have htend : Filter.Tendsto (fun t : ℝ ↦ ∑ n, v n * NormedSpace.exp (t • Q) n (e τ))
      Filter.atTop (𝓝 (∑ n, v n * π (e τ))) :=
    tendsto_finsetSum univ fun n _ ↦ (hlim n (e τ)).const_mul (v n)
  have huniq := tendsto_nhds_unique (htend.congr hconst) tendsto_const_nhds
  rw [← sum_mul, hv_sum, one_mul] at huniq
  simpa [v] using huniq.symm

/-- Pointwise nonnegativity $\Psi(\boldsymbol{\tau}) \ge 0$ of the MPA steady-state weights for
$L \ge 2$ and normalized nonnegative reservoir rates. -/
theorem chainPsi_nonneg {L N : ℕ} [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1) (τ : ChainConfig L N) :
    0 ≤ chainPsi α β τ := by
  have : NeZero L := ⟨by omega⟩
  rw [chainPsi_eq_stirringNESS hL hα_nn hβ_nn hα1 hβ1 τ]
  exact (isProbDist_stirringNESS (ν := 1) connected_chainGraph (fun _ _ ↦ by simp)
    (fun x ↦ by rw [chainBoundaryCoupling_apply]; split_ifs <;> norm_num)
    (fun x A ↦ by rw [chainReservoirRates_apply]; split_ifs <;> [exact hα_nn A; exact hβ_nn A;
      exact le_rfl]) (chainActiveReservoir hL hα1)).nonneg _

/-- `chainPsi α β` is a genuine probability distribution (`ProbabilityTheory.IsProbDist`) for
$L \ge 2$ and nonnegative normalized reservoir rates. -/
theorem isProbDist_chainPsi {L N : ℕ} [NeZero N] (hL : 2 ≤ L) {α β : Fin N → ℝ}
    (hα_nn : ∀ A : Fin N, 0 ≤ α A) (hβ_nn : ∀ A : Fin N, 0 ≤ β A)
    (hα1 : ∑ A : Fin N, α A = 1) (hβ1 : ∑ A : Fin N, β A = 1) :
    IsProbDist (chainPsi (L := L) α β) :=
  isProbDist_iff.mpr ⟨chainPsi_nonneg hL hα_nn hβ_nn hα1 hβ1, sum_chainPsi_eq_one α β⟩

end Papers.arxiv_2312_15532
