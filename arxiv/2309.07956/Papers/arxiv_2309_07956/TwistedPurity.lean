module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Papers.arxiv_2309_07956.FermionicFock
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Plücker Operator, Correlated State Classes, Twisted Purity, and Twisted $k$-RDMs

This module formalizes the two-copy fermionic Fock space $\mathcal{H} \otimes \mathcal{H}$, the
Plücker operator $\Omega = \sum_{r=1}^l \psi_r \otimes \psi^\dagger_r$ and its $k$-th power
$\Omega^k$, generalized Plücker components, the nested hierarchy of correlated state classes
$\mathcal{G}_k$, the order-$k$ twisted purity $\omega_k$, the $k$-body and twisted $k$-body
reduced density matrices $\rho_k$ and $\tilde{\rho}_k$, the trace identities
$\omega_k = \mathrm{Tr}[\rho_k \tilde{\rho}_k]$ and $\omega_1 = \mathrm{Tr}(\rho_1 - \rho_1^2)$,
the classical $(4, 2)$ Plücker relation, and the normal-ordered expansion of $\tilde{\rho}_k$ in
terms of lower-order RDMs (including explicit real-carrier counterexamples to the printed sign in
Appendix B) from *Classifying fermionic states via many-body correlation measures*
(`arXiv:2309.07956v1`). All results are proved under standard Lean axioms.

## Main declarations

* `TwoCopyFock`, `twoCopyBasis`, `twoCopyState`, `twoCopyInner`, `twoCopyNormSq`, `tensorLiftOp`,
  `twoCopyEquivTensor`: two-copy Fock space $\mathcal{H} \otimes \mathcal{H}$, occupation basis,
  product states $\ket{u} \otimes \ket{v}$, inner product, squared norm, operator lift
  $f \otimes g$, and canonical linear equivalence to
  `TensorProduct ℂ (FockSpace l) (FockSpace l)`.
* `pluckerOp`, `pluckerOp_pow_eq_sum_monomials`, `pluckerComponent`,
  `pluckerOp_pow_twoCopyState_apply`: Plücker operator $\Omega$, monomial expansion of $\Omega^k$
  with exact phase $(-1)^{k(k-1)/2} k!$, and generalized Plücker components.
* `InCorrelatedClass`, `inCorrelatedClass_iff_pluckerComponent`, `InCorrelatedClass.mono`,
  `inCorrelatedClass_of_gt`, `inCorrelatedClass_succ`: correlated classes $\mathcal{G}_k$,
  nestedness $\mathcal{G}_{k_1} \subseteq \mathcal{G}_{k_2}$, and
  $\mathcal{G}_{n+1} = \mathcal{H}_n$.
* `twistedPurity`, `twistedPurity_eq_sum_pluckerComponent`, `twistedPurity_zero`,
  `twistedPurity_eq_zero_iff`: twisted purity $\omega_k(\ket{v})$ and vanishing criterion.
* `pluckerComponent_one_four_two`, `pluckerOp_four_two_eq_zero_iff`,
  `inCorrelatedClass_one_four_two_iff`: the classical $(4, 2)$ Plücker relation.
* `rdm`, `twistedRdm`, `oneRdm`, `twistedPurity_eq_trace_rdm_mul_twistedRdm`,
  `twistedPurity_one_eq_trace_sub_sq`: $k$-RDMs $\rho_k$, twisted $k$-RDMs $\tilde{\rho}_k$,
  single-particle 1-RDM $\rho_1$, $\omega_k = \mathrm{Tr}[\rho_k \tilde{\rho}_k]$, and
  $\omega_1 = \mathrm{Tr}(\rho_1 - \rho_1^2)$.
* `annihMonomial_comp_createMonomial_eq_sum`, `twistedRdm_eq_sum_rdm`, `twistedRdmPrinted`,
  `twistedRdmPrinted_ne_twistedRdm_k1`, `twistedRdmPrinted_ne_twistedRdm_k2`: exact normal-ordered
  expansion of $\Psi_Q \Psi^\dagger_P$ and $\tilde{\rho}_k$, plus normalized $n$-fermion
  counterexamples refuting the printed $(-1)^{|P|}$ sign in Appendix B.

## Source correspondence

* Eq. (2) (`\label{eq:Plücker_op}`, line 120): `pluckerOp`.
* Eqs. (3), (7) (`\label{eq:Plücker_rel}`, lines 124, 165–170):
  `InCorrelatedClass`, `InCorrelatedClass.mono`, `inCorrelatedClass_of_gt`,
  `inCorrelatedClass_succ`.
* Eq. (4) (`\label{eq:4_2_Plücker}`, lines 131–136): `pluckerComponent_one_four_two`,
  `pluckerOp_four_two_eq_zero_iff`, `inCorrelatedClass_one_four_two_iff`.
* Eqs. (5)–(6) (`\label{eq:scalar_Plücker}`, lines 142–145): `oneRdm`,
  `twistedPurity_one_eq_trace_oneRdm`, `twistedPurity_one_eq_trace_sub_sq`.
* Eq. (8) (`\label{eq:omega_def}`, line 175) & Fig. 2 caption (line 253): `twistedPurity`,
  `twistedPurity_eq_sum_pluckerComponent`, `twistedPurity_zero`, `twistedPurity_eq_zero_iff`.
* Eqs. (9)–(11) (`\label{eq:omega_rho_def}`, lines 179–190): `rdm`,
  `twistedRdm`, `twistedPurity_eq_trace_rdm_mul_twistedRdm`,
  `twistedPurity_eq_re_trace_rdm_mul_twistedRdm`.
* Eq. (17) (`\label{eq:hi_Plücker_components}`, lines 280–285): `pluckerComponent`,
  `pluckerOp_pow_eq_sum_monomials`, `pluckerOp_pow_twoCopyState_apply`,
  `inCorrelatedClass_iff_pluckerComponent`.
* Appendix B (`\label{app:twisted_RDM}`, Eqs. (30)–(31), lines 549–562):
  `annihMonomial_comp_createMonomial_eq_sum`, `twistedRdm_eq_sum_rdm`, `twistedRdmPrinted`,
  `twistedRdmPrinted_ne_twistedRdm_k1`, `twistedRdmPrinted_ne_twistedRdm_k2`.

## Formalization Notes

* Appendix B (`\label{app:twisted_RDM}`, Eqs. (30)–(31), lines 554–560): contracting
  $\Psi_{Q'} \Psi^\dagger_{P'}$ for $Q' = P' = S$ gives $+1$ rather than $(-1)^{|P'|}$, so for
  $|P| = |Q| = k$ the sign factor is $(-1)^{|P \setminus S|}$ rather than $(-1)^{|P|}$.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators TensorProduct

/-! ### 1. Two-copy fermionic Fock space and tensor-product operator lifts -/

section TwoCopyFock

/-- Two-copy fermionic Fock space $\mathcal{H} \otimes \mathcal{H}$ on `l` modes. -/
abbrev TwoCopyFock (l : ℕ) : Type := Finset (Fin l) × Finset (Fin l) → ℂ

/-- Joint occupation basis vector $\ket{A} \otimes \ket{B}$ in `TwoCopyFock l`. -/
def twoCopyBasis {l : ℕ} (A B : Finset (Fin l)) : TwoCopyFock l := Pi.single (A, B) 1

theorem twoCopyBasis_def {l : ℕ} (A B : Finset (Fin l)) :
    twoCopyBasis A B = Pi.single (A, B) (1 : ℂ) := by rfl

@[simp] theorem twoCopyBasis_apply {l : ℕ} (A B : Finset (Fin l))
    (p : Finset (Fin l) × Finset (Fin l)) :
    twoCopyBasis A B p = if p = (A, B) then 1 else 0 := by
  simp [twoCopyBasis_def, Pi.single_apply]

/-- Product state $\ket{u} \otimes \ket{v}$ in `TwoCopyFock l`. -/
def twoCopyState {l : ℕ} (u v : FockSpace l) : TwoCopyFock l := fun p ↦ u p.1 * v p.2

theorem twoCopyState_def {l : ℕ} (u v : FockSpace l) :
    twoCopyState u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp] theorem twoCopyState_apply {l : ℕ} (u v : FockSpace l)
    (p : Finset (Fin l) × Finset (Fin l)) :
    twoCopyState u v p = u p.1 * v p.2 := by rfl

@[simp] theorem twoCopyState_fockBasis {l : ℕ} (A B : Finset (Fin l)) :
    twoCopyState (fockBasis A) (fockBasis B) = twoCopyBasis A B := by
  ext ⟨C, D⟩; by_cases hC : C = A <;> by_cases hD : D = B <;> simp [hC, hD]

@[simp] theorem twoCopyState_zero_left {l : ℕ} (v : FockSpace l) :
    twoCopyState 0 v = 0 := by ext; simp

@[simp] theorem twoCopyState_zero_right {l : ℕ} (u : FockSpace l) :
    twoCopyState u 0 = 0 := by ext; simp

theorem twoCopyState_add_left {l : ℕ} (u₁ u₂ v : FockSpace l) :
    twoCopyState (u₁ + u₂) v = twoCopyState u₁ v + twoCopyState u₂ v := by ext; simp [add_mul]

theorem twoCopyState_add_right {l : ℕ} (u v₁ v₂ : FockSpace l) :
    twoCopyState u (v₁ + v₂) = twoCopyState u v₁ + twoCopyState u v₂ := by ext; simp [mul_add]

theorem twoCopyState_smul_left {l : ℕ} (c : ℂ) (u v : FockSpace l) :
    twoCopyState (c • u) v = c • twoCopyState u v := by ext; simp [mul_assoc]

theorem twoCopyState_smul_right {l : ℕ} (c : ℂ) (u v : FockSpace l) :
    twoCopyState u (c • v) = c • twoCopyState u v := by ext; simp [mul_left_comm]

theorem twoCopyState_sum_left {l : ℕ} {α : Type*} (s : Finset α) (f : α → FockSpace l)
    (v : FockSpace l) :
    twoCopyState (∑ a ∈ s, f a) v = ∑ a ∈ s, twoCopyState (f a) v := by
  ext p; simp [Finset.sum_apply, Finset.sum_mul]

theorem twoCopyState_sum_right {l : ℕ} {α : Type*} (u : FockSpace l) (s : Finset α)
    (f : α → FockSpace l) :
    twoCopyState u (∑ a ∈ s, f a) = ∑ a ∈ s, twoCopyState u (f a) := by
  ext p; simp [Finset.sum_apply, Finset.mul_sum]

/-- Expansion of any state $\Psi \in \mathcal{H} \otimes \mathcal{H}$ in `twoCopyBasis`. -/
theorem twoCopyExpand {l : ℕ} (Ψ : TwoCopyFock l) :
    Ψ = ∑ A : Finset (Fin l), ∑ B : Finset (Fin l), Ψ (A, B) • twoCopyBasis A B := by
  ext ⟨C, D⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twoCopyBasis_apply]
  rw [Finset.sum_eq_single C]
  · rw [Finset.sum_eq_single D]
    · simp
    · intro B _ hBD; simp [hBD.symm]
    · intro hD; exact False.elim (hD (Finset.mem_univ D))
  · intro A _ hAC; exact Finset.sum_eq_zero fun B _ ↦ by simp [hAC.symm]
  · intro hC; exact False.elim (hC (Finset.mem_univ C))

/-- Two linear maps on `TwoCopyFock l` agree iff they agree on every `twoCopyBasis A B`. -/
theorem twoCopyLinearMap_ext_of_twoCopyBasis {l : ℕ} {F G : TwoCopyFock l →ₗ[ℂ] TwoCopyFock l}
    (h : ∀ A B : Finset (Fin l), F (twoCopyBasis A B) = G (twoCopyBasis A B)) : F = G :=
  LinearMap.ext fun Ψ ↦ by
    rw [twoCopyExpand Ψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [map_smul, map_smul, h]

/-- Standard Hermitian inner product on `TwoCopyFock l`. -/
def twoCopyInner {l : ℕ} (Φ Ψ : TwoCopyFock l) : ℂ :=
  ∑ p : Finset (Fin l) × Finset (Fin l), star (Φ p) * Ψ p

theorem twoCopyInner_def {l : ℕ} (Φ Ψ : TwoCopyFock l) :
    twoCopyInner Φ Ψ = ∑ p : Finset (Fin l) × Finset (Fin l), star (Φ p) * Ψ p := by rfl

theorem twoCopyInner_eq_sum_sum {l : ℕ} (Φ Ψ : TwoCopyFock l) :
    twoCopyInner Φ Ψ =
      ∑ A : Finset (Fin l), ∑ B : Finset (Fin l), star (Φ (A, B)) * Ψ (A, B) := by
  rw [twoCopyInner_def, Fintype.sum_prod_type]

@[simp] theorem twoCopyInner_zero_left {l : ℕ} (Ψ : TwoCopyFock l) :
    twoCopyInner 0 Ψ = 0 := by simp [twoCopyInner_def]

@[simp] theorem twoCopyInner_zero_right {l : ℕ} (Φ : TwoCopyFock l) :
    twoCopyInner Φ 0 = 0 := by simp [twoCopyInner_def]

theorem twoCopyInner_add_left {l : ℕ} (Φ₁ Φ₂ Ψ : TwoCopyFock l) :
    twoCopyInner (Φ₁ + Φ₂) Ψ = twoCopyInner Φ₁ Ψ + twoCopyInner Φ₂ Ψ := by
  simp only [twoCopyInner_def, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem twoCopyInner_add_right {l : ℕ} (Φ Ψ₁ Ψ₂ : TwoCopyFock l) :
    twoCopyInner Φ (Ψ₁ + Ψ₂) = twoCopyInner Φ Ψ₁ + twoCopyInner Φ Ψ₂ := by
  simp only [twoCopyInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem twoCopyInner_smul_left {l : ℕ} (c : ℂ) (Φ Ψ : TwoCopyFock l) :
    twoCopyInner (c • Φ) Ψ = star c * twoCopyInner Φ Ψ := by
  simp only [twoCopyInner_def, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc, ← Finset.mul_sum]

theorem twoCopyInner_smul_right {l : ℕ} (c : ℂ) (Φ Ψ : TwoCopyFock l) :
    twoCopyInner Φ (c • Ψ) = c * twoCopyInner Φ Ψ := by
  simp only [twoCopyInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem star_twoCopyInner {l : ℕ} (Φ Ψ : TwoCopyFock l) :
    star (twoCopyInner Φ Ψ) = twoCopyInner Ψ Φ := by
  simp only [twoCopyInner_def, star_sum, star_mul', star_star, mul_comm]

theorem twoCopyInner_sum_left {l : ℕ} {α : Type*} (s : Finset α) (f : α → TwoCopyFock l)
    (Ψ : TwoCopyFock l) :
    twoCopyInner (∑ a ∈ s, f a) Ψ = ∑ a ∈ s, twoCopyInner (f a) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoCopyInner_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, twoCopyInner_add_left, ih, Finset.sum_insert ha]

theorem twoCopyInner_sum_right {l : ℕ} {α : Type*} (Φ : TwoCopyFock l) (s : Finset α)
    (f : α → TwoCopyFock l) :
    twoCopyInner Φ (∑ a ∈ s, f a) = ∑ a ∈ s, twoCopyInner Φ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoCopyInner_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, twoCopyInner_add_right, ih, Finset.sum_insert ha]

@[simp] theorem twoCopyInner_twoCopyState {l : ℕ} (u₁ v₁ u₂ v₂ : FockSpace l) :
    twoCopyInner (twoCopyState u₁ v₁) (twoCopyState u₂ v₂) =
      fockInner u₁ u₂ * fockInner v₁ v₂ := by
  rw [twoCopyInner_eq_sum_sum, fockInner_def, fockInner_def, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by
    simp only [twoCopyState_apply, star_mul']; ring

@[simp] theorem twoCopyInner_twoCopyBasis {l : ℕ} (A₁ B₁ A₂ B₂ : Finset (Fin l)) :
    twoCopyInner (twoCopyBasis A₁ B₁) (twoCopyBasis A₂ B₂) =
      if A₁ = A₂ ∧ B₁ = B₂ then 1 else 0 := by
  rw [← twoCopyState_fockBasis, ← twoCopyState_fockBasis, twoCopyInner_twoCopyState,
    fockInner_fockBasis, fockInner_fockBasis]
  by_cases hA : A₁ = A₂ <;> by_cases hB : B₁ = B₂ <;> simp [hA, hB]

/-- Squared Euclidean norm $\|\Psi\|^2 = \sum_{A, B} |\Psi(A, B)|^2$ on `TwoCopyFock l`. -/
def twoCopyNormSq {l : ℕ} (Ψ : TwoCopyFock l) : ℝ :=
  ∑ p : Finset (Fin l) × Finset (Fin l), Complex.normSq (Ψ p)

theorem twoCopyNormSq_def {l : ℕ} (Ψ : TwoCopyFock l) :
    twoCopyNormSq Ψ = ∑ p : Finset (Fin l) × Finset (Fin l), Complex.normSq (Ψ p) := by rfl

theorem twoCopyNormSq_eq_sum_norm_sq {l : ℕ} (Ψ : TwoCopyFock l) :
    twoCopyNormSq Ψ = ∑ A : Finset (Fin l), ∑ B : Finset (Fin l), ‖Ψ (A, B)‖ ^ 2 := by
  rw [twoCopyNormSq_def, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦
    Complex.normSq_eq_norm_sq (Ψ (A, B))

theorem twoCopyInner_self_eq_twoCopyNormSq {l : ℕ} (Ψ : TwoCopyFock l) :
    twoCopyInner Ψ Ψ = (twoCopyNormSq Ψ : ℂ) := by
  simp only [twoCopyInner_def, twoCopyNormSq_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm, Complex.star_def, Complex.mul_conj]

theorem twoCopyNormSq_nonneg {l : ℕ} (Ψ : TwoCopyFock l) : 0 ≤ twoCopyNormSq Ψ :=
  Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg (Ψ p)

@[simp] theorem twoCopyNormSq_eq_zero_iff {l : ℕ} (Ψ : TwoCopyFock l) :
    twoCopyNormSq Ψ = 0 ↔ Ψ = 0 := by
  rw [twoCopyNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ Complex.normSq_nonneg (Ψ p))]
  simp [funext_iff]

@[simp] theorem twoCopyNormSq_zero {l : ℕ} : twoCopyNormSq (0 : TwoCopyFock l) = 0 := by simp

theorem twoCopyNormSq_smul {l : ℕ} (c : ℂ) (Ψ : TwoCopyFock l) :
    twoCopyNormSq (c • Ψ) = ‖c‖ ^ 2 * twoCopyNormSq Ψ := by
  simp only [twoCopyNormSq_def, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum,
    Complex.normSq_eq_norm_sq]

@[simp] theorem twoCopyNormSq_twoCopyState {l : ℕ} (u v : FockSpace l) :
    twoCopyNormSq (twoCopyState u v) = fockNormSq u * fockNormSq v := by
  have h := twoCopyInner_twoCopyState u v u v
  rw [twoCopyInner_self_eq_twoCopyNormSq, fockInner_self_eq_fockNormSq,
    fockInner_self_eq_fockNormSq, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Tensor-product lift $f \otimes g$ of single-copy linear operators to `TwoCopyFock l`. -/
def tensorLiftOp {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l) :
    TwoCopyFock l →ₗ[ℂ] TwoCopyFock l where
  toFun Ψ p := g (fun B ↦ f (fun A ↦ Ψ (A, B)) p.1) p.2
  map_add' Ψ₁ Ψ₂ := by
    ext p
    have h₁ : (fun B ↦ f (fun A ↦ (Ψ₁ + Ψ₂) (A, B)) p.1) =
        (fun B ↦ f (fun A ↦ Ψ₁ (A, B)) p.1) + (fun B ↦ f (fun A ↦ Ψ₂ (A, B)) p.1) := by
      ext B; change f ((fun A ↦ Ψ₁ (A, B)) + (fun A ↦ Ψ₂ (A, B))) p.1 = _; rw [map_add]; rfl
    rw [h₁, map_add]; rfl
  map_smul' c Ψ := by
    ext p
    have h₁ : (fun B ↦ f (fun A ↦ (c • Ψ) (A, B)) p.1) =
        c • (fun B ↦ f (fun A ↦ Ψ (A, B)) p.1) := by
      ext B; change f (c • (fun A ↦ Ψ (A, B))) p.1 = _; rw [map_smul]; rfl
    rw [h₁, map_smul]; rfl

@[simp] theorem tensorLiftOp_apply {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l)
    (Ψ : TwoCopyFock l) (p : Finset (Fin l) × Finset (Fin l)) :
    tensorLiftOp f g Ψ p = g (fun B ↦ f (fun A ↦ Ψ (A, B)) p.1) p.2 := by rfl

@[simp] theorem tensorLiftOp_twoCopyState {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l)
    (u v : FockSpace l) :
    tensorLiftOp f g (twoCopyState u v) = twoCopyState (f u) (g v) := by
  ext ⟨C, D⟩
  simp only [tensorLiftOp_apply, twoCopyState_apply]
  have h₁ : (fun B ↦ f (fun A ↦ u A * v B) C) = f u C • v := by
    ext B
    have hB : (fun A ↦ u A * v B) = v B • u := by ext A; simp [mul_comm]
    rw [hB, map_smul]; simp [mul_comm]
  rw [h₁, map_smul]; rfl

@[simp] theorem tensorLiftOp_twoCopyBasis {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l)
    (A B : Finset (Fin l)) :
    tensorLiftOp f g (twoCopyBasis A B) = twoCopyState (f (fockBasis A)) (g (fockBasis B)) := by
  rw [← twoCopyState_fockBasis, tensorLiftOp_twoCopyState]

theorem tensorLiftOp_comp {l : ℕ} (f₁ g₁ f₂ g₂ : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f₁ g₁ ∘ₗ tensorLiftOp f₂ g₂ = tensorLiftOp (f₁ ∘ₗ f₂) (g₁ ∘ₗ g₂) :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by
    simp [LinearMap.comp_apply, ← twoCopyState_fockBasis]

theorem tensorLiftOp_mul {l : ℕ} (f₁ g₁ f₂ g₂ : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f₁ g₁ * tensorLiftOp f₂ g₂ = tensorLiftOp (f₁ * f₂) (g₁ * g₂) :=
  tensorLiftOp_comp f₁ g₁ f₂ g₂

@[simp] theorem tensorLiftOp_id {l : ℕ} :
    tensorLiftOp (LinearMap.id : FockSpace l →ₗ[ℂ] FockSpace l) LinearMap.id = LinearMap.id :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp

@[simp] theorem tensorLiftOp_zero_left {l : ℕ} (g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp 0 g = 0 :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp

@[simp] theorem tensorLiftOp_zero_right {l : ℕ} (f : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f 0 = 0 :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp

theorem tensorLiftOp_smul_left {l : ℕ} (c : ℂ) (f g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp (c • f) g = c • tensorLiftOp f g :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp [twoCopyState_smul_left]

theorem tensorLiftOp_smul_right {l : ℕ} (c : ℂ) (f g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f (c • g) = c • tensorLiftOp f g :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp [twoCopyState_smul_right]

theorem tensorLiftOp_add_left {l : ℕ} (f₁ f₂ g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp (f₁ + f₂) g = tensorLiftOp f₁ g + tensorLiftOp f₂ g :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp [twoCopyState_add_left]

theorem tensorLiftOp_add_right {l : ℕ} (f g₁ g₂ : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f (g₁ + g₂) = tensorLiftOp f g₁ + tensorLiftOp f g₂ :=
  twoCopyLinearMap_ext_of_twoCopyBasis fun A B ↦ by simp [twoCopyState_add_right]

theorem tensorLiftOp_neg_left {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp (-f) g = -tensorLiftOp f g := by
  rw [← neg_one_smul ℂ f, tensorLiftOp_smul_left, neg_one_smul]

theorem tensorLiftOp_neg_right {l : ℕ} (f g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f (-g) = -tensorLiftOp f g := by
  rw [← neg_one_smul ℂ g, tensorLiftOp_smul_right, neg_one_smul]

theorem twoCopyInner_tensorLiftOp_left {l : ℕ} {f f' g g' : FockSpace l →ₗ[ℂ] FockSpace l}
    (hf : ∀ u v, fockInner (f u) v = fockInner u (f' v))
    (hg : ∀ u v, fockInner (g u) v = fockInner u (g' v)) (Φ Ψ : TwoCopyFock l) :
    twoCopyInner (tensorLiftOp f g Φ) Ψ = twoCopyInner Φ (tensorLiftOp f' g' Ψ) := by
  conv_lhs => rw [twoCopyExpand Φ, twoCopyExpand Ψ]
  conv_rhs => rw [twoCopyExpand Φ, twoCopyExpand Ψ]
  simp only [map_sum, map_smul, twoCopyInner_sum_left, twoCopyInner_sum_right,
    twoCopyInner_smul_left, twoCopyInner_smul_right, tensorLiftOp_twoCopyBasis]
  refine Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun B₁ _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun A₂ _ ↦ Finset.sum_congr rfl fun B₂ _ ↦ ?_
  simp only [← twoCopyState_fockBasis, twoCopyInner_twoCopyState, hf, hg]

/-- Canonical linear equivalence between `TwoCopyFock l` and the genuine algebraic tensor product
`TensorProduct ℂ (FockSpace l) (FockSpace l)`. -/
noncomputable def twoCopyEquivTensor (l : ℕ) :
    TwoCopyFock l ≃ₗ[ℂ] FockSpace l ⊗[ℂ] FockSpace l :=
  ((Pi.basisFun ℂ (Finset (Fin l))).tensorProduct
    (Pi.basisFun ℂ (Finset (Fin l)))).equivFun.symm

@[simp] theorem twoCopyEquivTensor_twoCopyBasis (l : ℕ) (A B : Finset (Fin l)) :
    twoCopyEquivTensor l (twoCopyBasis A B) = fockBasis A ⊗ₜ[ℂ] fockBasis B := by
  rw [twoCopyEquivTensor, Module.Basis.equivFun_symm_apply, Finset.sum_eq_single (A, B)]
  · simp [twoCopyBasis_apply, Pi.basisFun_apply, fockBasis_def]
  · intro p _ hp; simp [twoCopyBasis_apply, hp]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] theorem twoCopyEquivTensor_twoCopyState (l : ℕ) (u v : FockSpace l) :
    twoCopyEquivTensor l (twoCopyState u v) = u ⊗ₜ[ℂ] v := by
  conv_lhs => rw [fockExpand u, fockExpand v]
  conv_rhs => rw [fockExpand u, fockExpand v]
  simp only [twoCopyState_sum_left, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [twoCopyState_sum_right, twoCopyState_smul_left, twoCopyState_smul_right,
    twoCopyState_fockBasis, map_sum, map_smul, twoCopyEquivTensor_twoCopyBasis,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]

@[simp] theorem twoCopyEquivTensor_symm_tmul (l : ℕ) (u v : FockSpace l) :
    (twoCopyEquivTensor l).symm (u ⊗ₜ[ℂ] v) = twoCopyState u v := by
  apply (twoCopyEquivTensor l).injective; simp

theorem twoCopyEquivTensor_tensorLiftOp (l : ℕ) (f g : FockSpace l →ₗ[ℂ] FockSpace l)
    (Ψ : TwoCopyFock l) :
    twoCopyEquivTensor l (tensorLiftOp f g Ψ) =
      TensorProduct.map f g (twoCopyEquivTensor l Ψ) := by
  conv_lhs => rw [twoCopyExpand Ψ]
  conv_rhs => rw [twoCopyExpand Ψ]
  simp only [map_sum, map_smul, tensorLiftOp_twoCopyBasis, twoCopyEquivTensor_twoCopyState,
    twoCopyEquivTensor_twoCopyBasis, TensorProduct.map_tmul]

end TwoCopyFock

/-! ### 2. Plücker operator $\Omega$, monomial expansion of $\Omega^k$, and components -/

section PluckerOperator

/-- The Plücker operator $\Omega = \sum_{r=1}^l \psi_r \otimes \psi^\dagger_r$ acting on
`TwoCopyFock l`. -/
def pluckerOp (l : ℕ) : TwoCopyFock l →ₗ[ℂ] TwoCopyFock l :=
  ∑ r : Fin l, tensorLiftOp (annih r) (create r)

theorem pluckerOp_def (l : ℕ) :
    pluckerOp l = ∑ r : Fin l, tensorLiftOp (annih r) (create r) := by rfl

theorem pluckerOp_twoCopyState {l : ℕ} (u v : FockSpace l) :
    pluckerOp l (twoCopyState u v) =
      ∑ r : Fin l, twoCopyState (annih r u) (create r v) := by
  simp [pluckerOp_def, LinearMap.sum_apply]

/-- Summands $\psi_{r_1} \otimes \psi^\dagger_{r_1}$ and $\psi_{r_2} \otimes \psi^\dagger_{r_2}$
of `pluckerOp` pairwise commute because both factors anticommute. -/
theorem pluckerOp_summand_comm {l : ℕ} (r₁ r₂ : Fin l) :
    Commute (tensorLiftOp (annih r₁) (create r₁))
      (tensorLiftOp (annih r₂) (create r₂)) := by
  change tensorLiftOp (annih r₁) (create r₁) * tensorLiftOp (annih r₂) (create r₂) =
    tensorLiftOp (annih r₂) (create r₂) * tensorLiftOp (annih r₁) (create r₁)
  rw [tensorLiftOp_mul, tensorLiftOp_mul]
  change tensorLiftOp (annih r₁ ∘ₗ annih r₂) (create r₁ ∘ₗ create r₂) =
    tensorLiftOp (annih r₂ ∘ₗ annih r₁) (create r₂ ∘ₗ create r₁)
  rw [annih_comp_annih r₁ r₂, create_comp_create r₁ r₂, tensorLiftOp_neg_left,
    tensorLiftOp_neg_right, neg_neg]

private lemma pluckerOp_mul_monomial_sum (l k : ℕ) :
    pluckerOp l *
        (∑ R ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
          tensorLiftOp (annihMonomial R) (createMonomial R)) =
      (((-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) •
        ∑ T ∈ (Finset.univ : Finset (Fin l)).powersetCard (k + 1),
          tensorLiftOp (annihMonomial T) (createMonomial T) := by
  rw [pluckerOp_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, tensorLiftOp_mul]
  have hterm : ∀ (r : Fin l) (R : Finset (Fin l)),
      R ∈ (Finset.univ : Finset (Fin l)).powersetCard k →
      tensorLiftOp (annih r * annihMonomial R) (create r * createMonomial R) =
        if r ∈ R then 0 else ((-1 : ℤ) ^ k : ℂ) •
          tensorLiftOp (annihMonomial (insert r R)) (createMonomial (insert r R)) := by
    intro r R hR
    have hcard : R.card = k := (Finset.mem_powersetCard.mp hR).2
    change tensorLiftOp (annih r ∘ₗ annihMonomial R) (create r ∘ₗ createMonomial R) = _
    rw [← annihMonomial_singleton r, ← createMonomial_singleton r]
    by_cases hrR : r ∈ R
    · have hnd : ¬ Disjoint ({r} : Finset (Fin l)) R := by
        rw [Finset.disjoint_singleton_left]; exact not_not.mpr hrR
      rw [annihMonomial_comp_annihMonomial_of_not_disjoint hnd, tensorLiftOp_zero_left]
      simp [hrR]
    · have hd : Disjoint ({r} : Finset (Fin l)) R := Finset.disjoint_singleton_left.mpr hrR
      have hunion₁ : ({r} : Finset (Fin l)) ∪ R = insert r R := by ext; simp
      have hunion₂ : R ∪ ({r} : Finset (Fin l)) = insert r R := by ext; simp
      have hsign : shuffleSign ({r} : Finset (Fin l)) R * shuffleSign R {r} = (-1 : ℤ) ^ k := by
        rw [shuffleSign_comm hd, Finset.card_singleton, one_mul, hcard, mul_assoc,
          shuffleSign_mul_self, mul_one]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrR h),
        annihMonomial_comp_annihMonomial hd, createMonomial_comp_createMonomial hd.symm,
        hunion₁, hunion₂, tensorLiftOp_smul_left, tensorLiftOp_smul_right, smul_smul,
        ← Int.cast_mul, hsign]
      push_cast; rfl
  have hsum₁ :
      (∑ r : Fin l, ∑ R ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
        tensorLiftOp (annih r * annihMonomial R) (create r * createMonomial R)) =
      ∑ r ∈ (Finset.univ : Finset (Fin l)),
        ∑ R ∈ ((Finset.univ : Finset (Fin l)).powersetCard k).filter (r ∉ ·),
          ((-1 : ℤ) ^ k : ℂ) •
            tensorLiftOp (annihMonomial (insert r R)) (createMonomial (insert r R)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    rw [hterm r R hR]; by_cases hrR : r ∈ R <;> simp [hrR]
  rw [hsum₁, ← Finset.sum_sigma (Finset.univ : Finset (Fin l))
      (fun r ↦ ((Finset.univ : Finset (Fin l)).powersetCard k).filter (r ∉ ·))
      (fun x ↦ ((-1 : ℤ) ^ k : ℂ) •
        tensorLiftOp (annihMonomial (insert x.1 x.2)) (createMonomial (insert x.1 x.2)))]
  have hbij :
      (∑ x ∈ (Finset.univ : Finset (Fin l)).sigma
          (fun r ↦ ((Finset.univ : Finset (Fin l)).powersetCard k).filter (r ∉ ·)),
        ((-1 : ℤ) ^ k : ℂ) •
          tensorLiftOp (annihMonomial (insert x.1 x.2)) (createMonomial (insert x.1 x.2))) =
      ∑ y ∈ ((Finset.univ : Finset (Fin l)).powersetCard (k + 1)).sigma (fun T ↦ T),
        ((-1 : ℤ) ^ k : ℂ) •
          tensorLiftOp (annihMonomial y.1) (createMonomial y.1) := by
    refine Finset.sum_bij (fun x _ ↦ ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, R⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        Finset.mem_powersetCard, true_and] at hx ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hx.2, hx.1.2]⟩,
        Finset.mem_insert_self r R⟩
    · rintro ⟨r₁, R₁⟩ hx₁ ⟨r₂, R₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx₁ hx₂
      simp only [Sigma.mk.injEq] at heq; rcases heq with ⟨hins, rfl⟩
      have hR := congrArg (·.erase r₁) hins
      rw [Finset.erase_insert hx₁.2.2, Finset.erase_insert hx₂.2.2] at hR
      exact Sigma.ext rfl (heq_of_eq hR)
    · rintro ⟨T, r⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hy
      refine ⟨⟨r, T.erase r⟩, ?_, Sigma.ext (Finset.insert_erase hy.2) (HEq.refl r)⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨by have := Finset.card_erase_add_one hy.2; omega, Finset.notMem_erase r T⟩
    · rintro ⟨r, R⟩ _; rfl
  rw [hbij, Finset.sum_sigma ((Finset.univ : Finset (Fin l)).powersetCard (k + 1)) (fun T ↦ T)
      (fun y ↦ ((-1 : ℤ) ^ k : ℂ) • tensorLiftOp (annihMonomial y.1) (createMonomial y.1)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  dsimp only
  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1; push_cast; ring

/-- Exact monomial expansion of $\Omega^k$:
$$\Omega^k = (-1)^{k(k-1)/2}\, k! \sum_{|R| = k} \Psi_R \otimes \Psi^\dagger_R.$$ -/
theorem pluckerOp_pow_eq_sum_monomials (l k : ℕ) :
    pluckerOp l ^ k =
      (((-1 : ℤ) ^ (k * (k - 1) / 2) * (k.factorial : ℤ) : ℤ) : ℂ) •
        ∑ R ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
          tensorLiftOp (annihMonomial R) (createMonomial R) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.zero_mul, Nat.zero_div, Nat.factorial_zero, Nat.cast_one, mul_one,
      Int.cast_one, one_smul, Finset.powersetCard_zero, Finset.sum_singleton,
      annihMonomial_empty, createMonomial_empty, tensorLiftOp_id]
    rfl
  | succ k ih =>
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
    rw [pow_succ' (pluckerOp l) k, ih, mul_smul_comm, pluckerOp_mul_monomial_sum, smul_smul]
    congr 1
    simp only [Nat.add_sub_cancel, htri, pow_add, Nat.factorial_succ]
    push_cast; ring

/-- The $(A, B)$ component of the generalized order-$k$ Plücker relation for $\ket{v}$:
$$\sum_{R \subseteq B \setminus A,\, |R| = k} \sigma(A, R)\,\sigma(B \setminus R, R)\,
  v(A \cup R)\,v(B \setminus R).$$ -/
def pluckerComponent {l : ℕ} (k : ℕ) (v : FockSpace l) (A B : Finset (Fin l)) : ℂ :=
  ∑ R ∈ (B \ A).powersetCard k,
    (shuffleSign A R : ℂ) * (shuffleSign (B \ R) R : ℂ) * v (A ∪ R) * v (B \ R)

theorem pluckerComponent_def {l : ℕ} (k : ℕ) (v : FockSpace l) (A B : Finset (Fin l)) :
    pluckerComponent k v A B =
      ∑ R ∈ (B \ A).powersetCard k,
        (shuffleSign A R : ℂ) * (shuffleSign (B \ R) R : ℂ) * v (A ∪ R) * v (B \ R) := by rfl

@[simp] theorem pluckerComponent_zero {l : ℕ} (v : FockSpace l) (A B : Finset (Fin l)) :
    pluckerComponent 0 v A B = v A * v B := by
  simp [pluckerComponent_def, Finset.powersetCard_zero]

@[simp] theorem pluckerComponent_zero_state {l : ℕ} (k : ℕ) (A B : Finset (Fin l)) :
    pluckerComponent k (0 : FockSpace l) A B = 0 := by simp [pluckerComponent_def]

theorem pluckerComponent_smul {l : ℕ} (k : ℕ) (c : ℂ) (v : FockSpace l)
    (A B : Finset (Fin l)) :
    pluckerComponent k (c • v) A B = c ^ 2 * pluckerComponent k v A B := by
  simp only [pluckerComponent_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ ↦ by ring

/-- Matrix elements of $\Omega^k (\ket{v} \otimes \ket{v})$ in the two-copy occupation basis equal
$(-1)^{k(k-1)/2} k!$ times `pluckerComponent k v A B`. -/
theorem pluckerOp_pow_twoCopyState_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (A B : Finset (Fin l)) :
    ((pluckerOp l ^ k) (twoCopyState v v)) (A, B) =
      (((-1 : ℤ) ^ (k * (k - 1) / 2) * (k.factorial : ℤ) : ℤ) : ℂ) *
        pluckerComponent k v A B := by
  rw [pluckerOp_pow_eq_sum_monomials, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [LinearMap.sum_apply, Finset.sum_apply, pluckerComponent_def]
  have hsub : (B \ A).powersetCard k =
      ((Finset.univ : Finset (Fin l)).powersetCard k).filter (fun R ↦ Disjoint A R ∧ R ⊆ B) := by
    ext R
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and,
      Finset.subset_sdiff, disjoint_comm]
    tauto
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  simp only [tensorLiftOp_twoCopyState, twoCopyState_apply, annihMonomial_apply,
    createMonomial_apply]
  by_cases h : Disjoint A R ∧ R ⊆ B
  · simp only [h.1, h.2, and_self, ite_true]; ring
  · rcases not_and_or.mp h with hAR | hRB <;> [simp [hAR]; simp [hRB]]

end PluckerOperator

/-! ### 3. Correlated state classes $\mathcal{G}_k$ and twisted purity $\omega_k$ -/

section CorrelatedClassesAndPurity

/-- An $n$-fermion state $\ket{v}$ belongs to the correlated class $\mathcal{G}_k$ if it lies in
the $n$-particle sector and satisfies $\Omega^k (\ket{v} \otimes \ket{v}) = 0$. -/
def InCorrelatedClass {l : ℕ} (k n : ℕ) (v : FockSpace l) : Prop :=
  IsNParticleState n v ∧ (pluckerOp l ^ k) (twoCopyState v v) = 0

theorem inCorrelatedClass_def {l : ℕ} (k n : ℕ) (v : FockSpace l) :
    InCorrelatedClass k n v =
      (IsNParticleState n v ∧ (pluckerOp l ^ k) (twoCopyState v v) = 0) := by rfl

@[simp, grind =] theorem inCorrelatedClass_iff {l : ℕ} (k n : ℕ) (v : FockSpace l) :
    InCorrelatedClass k n v ↔
      IsNParticleState n v ∧ (pluckerOp l ^ k) (twoCopyState v v) = 0 := Iff.rfl

private lemma pluckerPhase_ne_zero (k : ℕ) :
    (((-1 : ℤ) ^ (k * (k - 1) / 2) * (k.factorial : ℤ) : ℤ) : ℂ) ≠ 0 := by
  rw [Int.cast_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Equivalence between $\Omega^k (\ket{v} \otimes \ket{v}) = 0$ and the vanishing of all
`pluckerComponent k v A B`. -/
theorem inCorrelatedClass_iff_pluckerComponent {l : ℕ} (k n : ℕ) (v : FockSpace l) :
    InCorrelatedClass k n v ↔
      IsNParticleState n v ∧ ∀ A B : Finset (Fin l), pluckerComponent k v A B = 0 := by
  rw [inCorrelatedClass_iff]
  refine and_congr_right' ⟨fun h A B ↦ ?_, fun h ↦ ?_⟩
  · have hAB : ((pluckerOp l ^ k) (twoCopyState v v)) (A, B) = 0 := by rw [h]; rfl
    rw [pluckerOp_pow_twoCopyState_apply, mul_eq_zero] at hAB
    exact hAB.resolve_left (pluckerPhase_ne_zero k)
  · ext ⟨A, B⟩; rw [pluckerOp_pow_twoCopyState_apply, h A B, mul_zero, Pi.zero_apply]

/-- Nestedness of correlated state classes: $\mathcal{G}_{k_1} \subseteq \mathcal{G}_{k_2}$ for
$k_1 \le k_2$. -/
theorem InCorrelatedClass.mono {l k₁ k₂ n : ℕ} {v : FockSpace l} (hk : k₁ ≤ k₂)
    (hv : InCorrelatedClass k₁ n v) : InCorrelatedClass k₂ n v := by
  refine ⟨hv.1, ?_⟩
  rw [← Nat.sub_add_cancel hk, pow_add]
  change (pluckerOp l ^ (k₂ - k₁)) ((pluckerOp l ^ k₁) (twoCopyState v v)) = 0
  rw [hv.2, map_zero]

/-- Scalar-multiple closure of $\mathcal{G}_k$. -/
theorem InCorrelatedClass.smul {l k n : ℕ} {v : FockSpace l} (c : ℂ)
    (hv : InCorrelatedClass k n v) : InCorrelatedClass k n (c • v) := by
  obtain ⟨hv1, hv2⟩ := hv
  rw [isNParticleState_iff] at hv1
  refine ⟨(isNParticleState_iff n (c • v)).mpr fun S hS ↦ hv1 S (right_ne_zero_of_mul hS), ?_⟩
  rw [twoCopyState_smul_left, twoCopyState_smul_right, smul_smul, map_smul, hv2, smul_zero]

/-- Every $n$-fermion state belongs to $\mathcal{G}_k$ whenever $n < k$. -/
theorem inCorrelatedClass_of_gt {l k n : ℕ} {v : FockSpace l} (hk : n < k)
    (hv : IsNParticleState n v) : InCorrelatedClass k n v := by
  rw [inCorrelatedClass_iff_pluckerComponent]
  refine ⟨hv, fun A B ↦ Finset.sum_eq_zero fun R hR ↦ ?_⟩
  have hsub : R ⊆ B \ A := (Finset.mem_powersetCard.mp hR).1
  have hcard : R.card = k := (Finset.mem_powersetCard.mp hR).2
  have hdisj : Disjoint A R := (Finset.subset_sdiff.mp hsub).2.symm
  have hv' := (isNParticleState_iff n v).mp hv
  have hvAR : v (A ∪ R) = 0 := by
    by_contra hne
    have hc := hv' (A ∪ R) hne
    rw [Finset.card_union_of_disjoint hdisj, hcard] at hc; omega
  simp [hvAR]

/-- Full-sector saturation $\mathcal{G}_{n+1} = \mathcal{H}_n$: a state lies in the $n$-particle
sector if and only if it belongs to $\mathcal{G}_{n+1}$. -/
theorem inCorrelatedClass_succ {l n : ℕ} {v : FockSpace l} :
    IsNParticleState n v ↔ InCorrelatedClass (n + 1) n v :=
  ⟨inCorrelatedClass_of_gt (Nat.lt_succ_self n), fun h ↦ h.1⟩

/-- Every occupation basis state $\ket{S}$ with $|S| = n$ belongs to $\mathcal{G}_k$ for
$k \ge 1$. -/
theorem inCorrelatedClass_fockBasis {l k n : ℕ} (hk : 1 ≤ k) (S : Finset (Fin l))
    (hS : S.card = n) : InCorrelatedClass k n (fockBasis S) := by
  refine InCorrelatedClass.mono hk ?_
  rw [inCorrelatedClass_iff_pluckerComponent]
  refine ⟨hS ▸ isNParticleState_fockBasis S, fun A B ↦ Finset.sum_eq_zero fun R hR ↦ ?_⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hR).2
  subst hr; rw [Finset.union_singleton]
  by_cases h1 : insert r A = S
  · have hrS : r ∈ S := h1 ▸ Finset.mem_insert_self r A
    have h2 : B \ {r} ≠ S := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ hrS)).2 (Finset.mem_singleton_self r)
    simp [fockBasis_apply, h2]
  · simp [fockBasis_apply, h1]

/-- The order-$k$ twisted purity
$\omega_k(\ket{v}) = \|\Omega^k (\ket{v} \otimes \ket{v}) / k!\|^2$. -/
noncomputable def twistedPurity {l : ℕ} (k : ℕ) (v : FockSpace l) : ℝ :=
  twoCopyNormSq ((1 / (k.factorial : ℂ)) • ((pluckerOp l ^ k) (twoCopyState v v)))

theorem twistedPurity_def {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedPurity k v =
      twoCopyNormSq ((1 / (k.factorial : ℂ)) • ((pluckerOp l ^ k) (twoCopyState v v))) := by rfl

/-- Component expansion
$\omega_k(\ket{v}) = \sum_{A, B} |\mathrm{pluckerComponent}_k(v, A, B)|^2$. -/
theorem twistedPurity_eq_sum_pluckerComponent {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedPurity k v =
      ∑ A : Finset (Fin l), ∑ B : Finset (Fin l), ‖pluckerComponent k v A B‖ ^ 2 := by
  rw [twistedPurity_def, twoCopyNormSq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [Pi.smul_apply, smul_eq_mul, pluckerOp_pow_twoCopyState_apply, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hcancel :
      1 / (k.factorial : ℂ) *
          ((-1 : ℂ) ^ (k * (k - 1) / 2) * (k.factorial : ℂ) * pluckerComponent k v A B) =
        (-1 : ℂ) ^ (k * (k - 1) / 2) * pluckerComponent k v A B := by field_simp [hfk]
  rw [hcancel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Non-negativity of the twisted purity $\omega_k(\ket{v}) \ge 0$. -/
theorem twistedPurity_nonneg {l : ℕ} (k : ℕ) (v : FockSpace l) : 0 ≤ twistedPurity k v :=
  twoCopyNormSq_nonneg _

/-- Order-$0$ twisted purity equals $\|v\|^4$ (hence $1$ for normalized states). -/
@[simp] theorem twistedPurity_zero {l : ℕ} (v : FockSpace l) :
    twistedPurity 0 v = fockNormSq v ^ 2 := by
  rw [twistedPurity_def, pow_zero]
  change twoCopyNormSq ((1 / ((0 : ℕ).factorial : ℂ)) • (twoCopyState v v)) = _
  simp [sq]

theorem twistedPurity_zero_of_norm_one {l : ℕ} {v : FockSpace l} (hv : fockNormSq v = 1) :
    twistedPurity 0 v = 1 := by simp [hv]

@[simp] theorem twistedPurity_zero_state {l : ℕ} (k : ℕ) :
    twistedPurity k (0 : FockSpace l) = 0 := by simp [twistedPurity_def]

theorem twistedPurity_smul {l : ℕ} (k : ℕ) (c : ℂ) (v : FockSpace l) :
    twistedPurity k (c • v) = ‖c‖ ^ 4 * twistedPurity k v := by
  simp only [twistedPurity_eq_sum_pluckerComponent, pluckerComponent_smul, norm_mul, norm_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ ↦ by ring

/-- Vanishing of the twisted purity $\omega_k(\ket{v})$ is equivalent to membership in
$\mathcal{G}_k$ for any $n$-particle state $\ket{v}$. -/
theorem twistedPurity_eq_zero_iff {l k n : ℕ} {v : FockSpace l} (hv : IsNParticleState n v) :
    twistedPurity k v = 0 ↔ InCorrelatedClass k n v := by
  have hfk : (1 / (k.factorial : ℂ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [twistedPurity_def, twoCopyNormSq_eq_zero_iff, smul_eq_zero_iff_right hfk,
    inCorrelatedClass_iff, and_iff_right hv]

end CorrelatedClassesAndPurity

/-! ### 4. Classical Plücker relation for $(l, n) = (4, 2)$ -/

section ClassicalPlucker42

private lemma shuffleSign_eval {l : ℕ} (A B : Finset (Fin l)) :
    shuffleSign A B = (-1 : ℤ) ^ ((A ×ˢ B).filter (fun p : Fin l × Fin l ↦ p.2 < p.1)).card := by
  rw [shuffleSign_def, inversions_def]

private lemma pluckerComponent_one_three {l : ℕ} (v : FockSpace l)
    (A B : Finset (Fin l)) (r₁ r₂ r₃ : Fin l) (s₁ s₂ s₃ : ℤ)
    (U₁ V₁ U₂ V₂ U₃ V₃ : Finset (Fin l))
    (h : (B \ A).powersetCard 1 = {{r₁}, {r₂}, {r₃}} ∧
      ({r₁} : Finset (Fin l)) ∉ ({{r₂}, {r₃}} : Finset (Finset (Fin l))) ∧
      ({r₂} : Finset (Fin l)) ∉ ({{r₃}} : Finset (Finset (Fin l))) ∧
      (-1 : ℤ) ^ ((A ×ˢ {r₁}).filter (fun p ↦ p.2 < p.1)).card *
        (-1 : ℤ) ^ (((B \ {r₁}) ×ˢ {r₁}).filter (fun p ↦ p.2 < p.1)).card = s₁ ∧
      (-1 : ℤ) ^ ((A ×ˢ {r₂}).filter (fun p ↦ p.2 < p.1)).card *
        (-1 : ℤ) ^ (((B \ {r₂}) ×ˢ {r₂}).filter (fun p ↦ p.2 < p.1)).card = s₂ ∧
      (-1 : ℤ) ^ ((A ×ˢ {r₃}).filter (fun p ↦ p.2 < p.1)).card *
        (-1 : ℤ) ^ (((B \ {r₃}) ×ˢ {r₃}).filter (fun p ↦ p.2 < p.1)).card = s₃ ∧
      A ∪ {r₁} = U₁ ∧ B \ {r₁} = V₁ ∧ A ∪ {r₂} = U₂ ∧ B \ {r₂} = V₂ ∧
      A ∪ {r₃} = U₃ ∧ B \ {r₃} = V₃) :
    pluckerComponent 1 v A B =
      (s₁ : ℂ) * v U₁ * v V₁ + (s₂ : ℂ) * v U₂ * v V₂ + (s₃ : ℂ) * v U₃ * v V₃ := by
  rcases h with ⟨hpow, h12, h23, hs1, hs2, hs3, hu1, hv1, hu2, hv2, hu3, hv3⟩
  rw [pluckerComponent_def, hpow, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_singleton]
  simp only [shuffleSign_eval, ← Int.cast_mul]
  rw [hs1, hs2, hs3, hu1, hv1, hu2, hv2, hu3, hv3]; ring

/-- Projection of the $k = 1$ Plücker relation onto $\bra{\{0\}} \otimes \bra{\{1, 2, 3\}}$ for
$4$ modes gives $v(\{0, 1\}) v(\{2, 3\}) - v(\{0, 2\}) v(\{1, 3\}) + v(\{0, 3\}) v(\{1, 2\})$. -/
theorem pluckerComponent_one_four_two (v : FockSpace 4) :
    pluckerComponent 1 v {0} {1, 2, 3} =
      v {0, 1} * v {2, 3} - v {0, 2} * v {1, 3} + v {0, 3} * v {1, 2} := by
  rw [pluckerComponent_one_three v {0} {1, 2, 3} 1 2 3 1 (-1) 1
    {0, 1} {2, 3} {0, 2} {1, 3} {0, 3} {1, 2} (by decide)]
  push_cast; ring

private lemma pluckerComponent_one_eq_zero_of_card_ne {l : ℕ} {v : FockSpace l}
    (hv : IsNParticleState 2 v) {A B : Finset (Fin l)} (h : A.card ≠ 1 ∨ B.card ≠ 3) :
    pluckerComponent 1 v A B = 0 := by
  have hv' := (isNParticleState_iff 2 v).mp hv
  refine Finset.sum_eq_zero fun R hR ↦ ?_
  have hsub : R ⊆ B \ A := (Finset.mem_powersetCard.mp hR).1
  have hcard : R.card = 1 := (Finset.mem_powersetCard.mp hR).2
  have hdisj : Disjoint A R := (Finset.subset_sdiff.mp hsub).2.symm
  have hRB : R ⊆ B := (Finset.subset_sdiff.mp hsub).1
  rcases h with hA | hB
  · have hvAR : v (A ∪ R) = 0 := by
      by_contra hne; have hc := hv' (A ∪ R) hne
      rw [Finset.card_union_of_disjoint hdisj, hcard] at hc; omega
    simp [hvAR]
  · have hvBR : v (B \ R) = 0 := by
      by_contra hne; have hc := hv' (B \ R) hne
      have := Finset.card_sdiff_add_card_eq_card hRB; omega
    simp [hvBR]

private lemma pluckerComponent_one_subset_cancel {l : ℕ} (v : FockSpace l)
    {a : Fin l} {B : Finset (Fin l)} (haB : a ∈ B) (hB : B.card = 3) :
    pluckerComponent 1 v {a} B = 0 := by
  have hc2 : (B \ {a}).card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haB)
    rw [Finset.card_singleton, hB] at h; omega
  obtain ⟨x, y, hxy, hBA⟩ := Finset.card_eq_two.mp hc2
  have hax : a ≠ x := fun h ↦ by
    have : x ∈ B \ {a} := hBA ▸ Finset.mem_insert_self x {y}
    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_singleton.mpr h.symm)
  have hay : a ≠ y := fun h ↦ by
    have : y ∈ B \ {a} := hBA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_singleton.mpr h.symm)
  have hpow : (B \ {a}).powersetCard 1 = {{x}, {y}} := by
    rw [hBA, Finset.powersetCard_one]; ext S
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
      Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨z, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl],
      by rintro (rfl | rfl) <;> [exact ⟨x, Or.inl rfl, rfl⟩; exact ⟨y, Or.inr rfl, rfl⟩]⟩
  have hB_eq : B = {a} ∪ ({x, y} : Finset (Fin l)) := by
    rw [← hBA, Finset.union_comm,
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr haB)]
  have hBx : B \ {x} = {a} ∪ {y} := by
    rw [hB_eq]; ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne z x with rfl | hzx <;> [simp [hax.symm, hxy]; tauto]
  have hBy : B \ {y} = {a} ∪ {x} := by
    rw [hB_eq]; ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne z y with rfl | hzy <;> [simp [hay.symm, hxy.symm]; tauto]
  have hne : ({x} : Finset (Fin l)) ≠ {y} := fun h ↦ hxy (Finset.singleton_injective h)
  rw [pluckerComponent_def, hpow, Finset.sum_pair hne, hBx, hBy]
  have hcastx : (shuffleSign ({a} : Finset (Fin l)) {x} : ℂ) *
      (shuffleSign ({a} ∪ {y}) {x} : ℂ) = (shuffleSign ({y} : Finset (Fin l)) {x} : ℂ) := by
    exact_mod_cast (by
      rw [shuffleSign_union_left (Finset.disjoint_singleton.mpr hay) {x}, ← mul_assoc,
        shuffleSign_mul_self, one_mul])
  have hcasty : (shuffleSign ({a} : Finset (Fin l)) {y} : ℂ) *
      (shuffleSign ({a} ∪ {x}) {y} : ℂ) = -(shuffleSign ({y} : Finset (Fin l)) {x} : ℂ) := by
    exact_mod_cast (by
      rw [shuffleSign_union_left (Finset.disjoint_singleton.mpr hax) {y}, ← mul_assoc,
        shuffleSign_mul_self, one_mul, shuffleSign_singleton_comm hxy])
  rw [hcastx, hcasty]; ring

private lemma pluckerComponent_one_four_two_compl (v : FockSpace 4) (a : Fin 4) :
    pluckerComponent 1 v {a} (Finset.univ.erase a) =
      (-1 : ℂ) ^ (a : ℕ) *
        (v {0, 1} * v {2, 3} - v {0, 2} * v {1, 3} + v {0, 3} * v {1, 2}) := by
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases ha with rfl | rfl | rfl | rfl
  · have he : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [he, pluckerComponent_one_four_two]; simp
  · rw [pluckerComponent_one_three v {1} ((Finset.univ : Finset (Fin 4)).erase 1) 0 2 3
      (-1) (-1) 1 {0, 1} {2, 3} {1, 2} {0, 3} {1, 3} {0, 2} (by decide)]
    norm_num; ring
  · rw [pluckerComponent_one_three v {2} ((Finset.univ : Finset (Fin 4)).erase 2) 0 1 3
      (-1) 1 1 {0, 2} {1, 3} {1, 2} {0, 3} {2, 3} {0, 1} (by decide)]
    norm_num; ring
  · rw [pluckerComponent_one_three v {3} ((Finset.univ : Finset (Fin 4)).erase 3) 0 1 2
      (-1) 1 (-1) {0, 3} {1, 2} {1, 3} {0, 2} {2, 3} {0, 1} (by decide)]
    norm_num; ring

/-- For $(l, n) = (4, 2)$, the classical Plücker relation
$v(\{0, 1\}) v(\{2, 3\}) - v(\{0, 2\}) v(\{1, 3\}) + v(\{0, 3\}) v(\{1, 2\}) = 0$ is the unique
independent component of $\Omega(\ket{v} \otimes \ket{v}) = 0$. -/
theorem pluckerOp_four_two_eq_zero_iff {v : FockSpace 4} (hv : IsNParticleState 2 v) :
    pluckerOp 4 (twoCopyState v v) = 0 ↔
      v {0, 1} * v {2, 3} - v {0, 2} * v {1, 3} + v {0, 3} * v {1, 2} = 0 := by
  have h1 : pluckerOp 4 (twoCopyState v v) = (pluckerOp 4 ^ 1) (twoCopyState v v) := by
    rw [pow_one]
  have heqv : InCorrelatedClass 1 2 v ↔ (pluckerOp 4 ^ 1) (twoCopyState v v) = 0 := by
    rw [inCorrelatedClass_iff, and_iff_right hv]
  rw [h1, ← heqv, inCorrelatedClass_iff_pluckerComponent, and_iff_right hv]
  refine ⟨fun h ↦ ?_, fun hrel A B ↦ ?_⟩
  · rw [← pluckerComponent_one_four_two]; exact h {0} {1, 2, 3}
  · by_cases hcards : A.card = 1 ∧ B.card = 3
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcards.1
      by_cases haB : a ∈ B
      · exact pluckerComponent_one_subset_cancel v haB hcards.2
      · have hBsub : B ⊆ (Finset.univ : Finset (Fin 4)).erase a := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxa ↦ haB (hxa ▸ hx), Finset.mem_univ x⟩
        have hce : ((Finset.univ : Finset (Fin 4)).erase a).card ≤ B.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), hcards.2]; simp
        have hBeq : B = (Finset.univ : Finset (Fin 4)).erase a :=
          Finset.eq_of_subset_of_card_le hBsub hce
        rw [hBeq, pluckerComponent_one_four_two_compl, hrel, mul_zero]
    · rw [not_and_or] at hcards
      exact pluckerComponent_one_eq_zero_of_card_ne hv hcards

/-- Membership in the Slater class $\mathcal{G}_1$ for $(l, n) = (4, 2)$ reduces to the single
quadric $v(\{0, 1\}) v(\{2, 3\}) - v(\{0, 2\}) v(\{1, 3\}) + v(\{0, 3\}) v(\{1, 2\}) = 0$. -/
theorem inCorrelatedClass_one_four_two_iff {v : FockSpace 4} (hv : IsNParticleState 2 v) :
    InCorrelatedClass 1 2 v ↔
      v {0, 1} * v {2, 3} - v {0, 2} * v {1, 3} + v {0, 3} * v {1, 2} = 0 := by
  rw [inCorrelatedClass_iff, pow_one, and_iff_right hv, pluckerOp_four_two_eq_zero_iff hv]

end ClassicalPlucker42

/-! ### 5. $k$-RDMs, twisted $k$-RDMs, 1-RDM, and trace identities -/

section ReducedDensityMatrices

/-- Order-$k$ reduced density matrix $\rho_k$ of $\ket{v}$, with entries
$\rho_k^{Q, P} = \langle v | \Psi^\dagger_P \Psi_Q | v \rangle$ for $|P| = |Q| = k$. -/
def rdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    Matrix {P : Finset (Fin l) // P.card = k} {P : Finset (Fin l) // P.card = k} ℂ :=
  fun Q P ↦ fockInner v (createMonomial P.1 (annihMonomial Q.1 v))

theorem rdm_def {l : ℕ} (k : ℕ) (v : FockSpace l) :
    rdm k v = fun Q P ↦ fockInner v (createMonomial P.1 (annihMonomial Q.1 v)) := by rfl

@[simp] theorem rdm_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    rdm k v Q P = fockInner v (createMonomial P.1 (annihMonomial Q.1 v)) := by rfl

theorem rdm_eq_fockInner_annihMonomial {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    rdm k v Q P = fockInner (annihMonomial P.1 v) (annihMonomial Q.1 v) := by
  rw [rdm_apply]; exact (fockInner_annihMonomial_left P.1 v (annihMonomial Q.1 v)).symm

theorem star_rdm_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    star (rdm k v Q P) = rdm k v P Q := by
  rw [rdm_eq_fockInner_annihMonomial, rdm_eq_fockInner_annihMonomial, star_fockInner]

/-- Twisted order-$k$ reduced density matrix $\tilde{\rho}_k$ of $\ket{v}$, with entries
$\tilde{\rho}_k^{Q, P} = \langle v | \Psi_Q \Psi^\dagger_P | v \rangle$ for $|P| = |Q| = k$. -/
def twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    Matrix {P : Finset (Fin l) // P.card = k} {P : Finset (Fin l) // P.card = k} ℂ :=
  fun Q P ↦ fockInner v (annihMonomial Q.1 (createMonomial P.1 v))

theorem twistedRdm_def {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedRdm k v = fun Q P ↦ fockInner v (annihMonomial Q.1 (createMonomial P.1 v)) := by rfl

@[simp] theorem twistedRdm_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdm k v Q P = fockInner v (annihMonomial Q.1 (createMonomial P.1 v)) := by rfl

theorem twistedRdm_eq_fockInner_createMonomial {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdm k v Q P = fockInner (createMonomial Q.1 v) (createMonomial P.1 v) := by
  rw [twistedRdm_apply]; exact (fockInner_createMonomial_left Q.1 v (createMonomial P.1 v)).symm

theorem star_twistedRdm_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    star (twistedRdm k v Q P) = twistedRdm k v P Q := by
  rw [twistedRdm_eq_fockInner_createMonomial, twistedRdm_eq_fockInner_createMonomial,
    star_fockInner]

/-- Single-particle reduced density matrix $\rho_1^{p, q} = \langle v | \psi^\dagger_q \psi_p | v
\rangle$ on `Fin l`. -/
def oneRdm {l : ℕ} (v : FockSpace l) : Matrix (Fin l) (Fin l) ℂ :=
  fun p q ↦ fockInner v (create q (annih p v))

theorem oneRdm_def {l : ℕ} (v : FockSpace l) :
    oneRdm v = fun p q ↦ fockInner v (create q (annih p v)) := by rfl

@[simp] theorem oneRdm_apply {l : ℕ} (v : FockSpace l) (p q : Fin l) :
    oneRdm v p q = fockInner v (create q (annih p v)) := by rfl

theorem oneRdm_eq_fockInner_annih {l : ℕ} (v : FockSpace l) (p q : Fin l) :
    oneRdm v p q = fockInner (annih q v) (annih p v) := by
  rw [oneRdm_apply]; exact (fockInner_annih_left q v (annih p v)).symm

theorem star_oneRdm_apply {l : ℕ} (v : FockSpace l) (p q : Fin l) :
    star (oneRdm v p q) = oneRdm v q p := by
  rw [oneRdm_eq_fockInner_annih, oneRdm_eq_fockInner_annih, star_fockInner]

/-- Trace identity $\omega_k(\ket{v}) = \mathrm{Tr}[\rho_k \tilde{\rho}_k]$ in `ℂ`. -/
theorem twistedPurity_eq_trace_rdm_mul_twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (twistedPurity k v : ℂ) = ((rdm k v) * (twistedRdm k v)).trace := by
  let Φ : TwoCopyFock l :=
    ∑ P : {P : Finset (Fin l) // P.card = k},
      twoCopyState (annihMonomial P.1 v) (createMonomial P.1 v)
  have hΦsum :
      (∑ R ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
        tensorLiftOp (annihMonomial R) (createMonomial R)) (twoCopyState v v) = Φ := by
    rw [LinearMap.sum_apply]
    simp only [tensorLiftOp_twoCopyState, Φ]
    refine Finset.sum_bij (fun R hR ↦ ⟨R, (Finset.mem_powersetCard.mp hR).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun P _ ↦ ⟨P.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, P.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hvec :
      (1 / (k.factorial : ℂ)) • ((pluckerOp l ^ k) (twoCopyState v v)) =
        ((-1 : ℂ) ^ (k * (k - 1) / 2)) • Φ := by
    rw [pluckerOp_pow_eq_sum_monomials, LinearMap.smul_apply, hΦsum, smul_smul]
    congr 1
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp [hfk]
  have hnorm : twistedPurity k v = twoCopyNormSq Φ := by
    rw [twistedPurity_def, hvec, twoCopyNormSq_smul, norm_pow, norm_neg, norm_one, one_pow,
      one_pow, one_mul]
  rw [hnorm, ← twoCopyInner_self_eq_twoCopyNormSq]
  simp only [Φ, twoCopyInner_sum_left, twoCopyInner_sum_right, twoCopyInner_twoCopyState,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rdm_eq_fockInner_annihMonomial,
    twistedRdm_eq_fockInner_createMonomial]

/-- Real-part form $\omega_k(\ket{v}) = \mathrm{Re}\,\mathrm{Tr}[\rho_k \tilde{\rho}_k]$. -/
theorem twistedPurity_eq_re_trace_rdm_mul_twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedPurity k v = ((rdm k v) * (twistedRdm k v)).trace.re := by
  have h := congrArg Complex.re (twistedPurity_eq_trace_rdm_mul_twistedRdm k v)
  simpa using h

/-- General unnormalized single-body purity identity
$\omega_1(\ket{v}) = \|v\|^2 \mathrm{Tr}(\rho_1) - \mathrm{Tr}(\rho_1^2)$. -/
theorem twistedPurity_one_eq_trace_oneRdm {l : ℕ} (v : FockSpace l) :
    (twistedPurity 1 v : ℂ) =
      (fockNormSq v : ℂ) * (oneRdm v).trace - (oneRdm v * oneRdm v).trace := by
  rw [twistedPurity_eq_trace_rdm_mul_twistedRdm]
  let e : Fin l ≃ {P : Finset (Fin l) // P.card = 1} :=
    { toFun := fun p ↦ ⟨{p}, Finset.card_singleton p⟩
      invFun := fun P ↦ (Finset.card_eq_one.mp P.2).choose
      left_inv := fun p ↦ by
        have hp : ({p} : Finset (Fin l)).card = 1 := Finset.card_singleton p
        exact Finset.singleton_injective (Finset.card_eq_one.mp hp).choose_spec.symm
      right_inv := fun P ↦ Subtype.ext (Finset.card_eq_one.mp P.2).choose_spec.symm }
  have hep : ∀ p : Fin l, (e p).1 = {p} := fun _ ↦ rfl
  have htr : ((rdm 1 v) * (twistedRdm 1 v)).trace =
      ∑ p : Fin l, ∑ q : Fin l, rdm 1 v (e p) (e q) * twistedRdm 1 v (e q) (e p) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv e
      (fun p ↦ ∑ q : Fin l, rdm 1 v (e p) (e q) * twistedRdm 1 v (e q) (e p))
      (fun Q ↦ ∑ P, rdm 1 v Q P * twistedRdm 1 v P Q) fun p ↦
      Fintype.sum_equiv e
        (fun q ↦ rdm 1 v (e p) (e q) * twistedRdm 1 v (e q) (e p))
        (fun P ↦ rdm 1 v (e p) P * twistedRdm 1 v P (e p)) fun _ ↦ rfl).symm
  have hrdm : ∀ p q : Fin l, rdm 1 v (e p) (e q) = oneRdm v p q := fun p q ↦ by
    rw [rdm_apply, hep, hep, createMonomial_singleton, annihMonomial_singleton, oneRdm_apply]
  have htw : ∀ q p : Fin l,
      twistedRdm 1 v (e q) (e p) =
        (if q = p then (fockNormSq v : ℂ) else 0) - oneRdm v q p := by
    intro q p
    have hcar := LinearMap.congr_fun (annih_create_anticomm q p) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hcar
    have hqp : annih q (create p v) = (if q = p then v else 0) - create p (annih q v) := by
      rw [eq_sub_iff_add_eq]; refine hcar.trans ?_; split_ifs <;> rfl
    rw [twistedRdm_apply, hep, hep, annihMonomial_singleton, createMonomial_singleton, hqp,
      sub_eq_add_neg, fockInner_add_right]
    have hneg : fockInner v (-create p (annih q v)) = -oneRdm v q p := by
      rw [← neg_one_smul ℂ (create p (annih q v)), fockInner_smul_right, oneRdm_apply]; ring
    rw [hneg, ← sub_eq_add_neg]
    by_cases h : q = p
    · subst h; simp [fockInner_self_eq_fockNormSq]
    · simp [h]
  rw [htr]
  simp only [hrdm, htw, mul_sub, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro q _ hqp; simp [hqp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Single-body purity identity $\omega_1(\ket{v}) = \mathrm{Tr}(\rho_1 - \rho_1^2)$ for any
normalized state $\|v\|^2 = 1$. -/
theorem twistedPurity_one_eq_trace_sub_sq {l : ℕ} {v : FockSpace l} (hv : fockNormSq v = 1) :
    (twistedPurity 1 v : ℂ) = (oneRdm v - oneRdm v * oneRdm v).trace := by
  rw [twistedPurity_one_eq_trace_oneRdm, hv, Complex.ofReal_one, one_mul, Matrix.trace_sub]

end ReducedDensityMatrices

/-! ### 6. Appendix B: Normal-ordered decomposition of $\tilde{\rho}_k$ and sign errata -/

section AppendixBTwistedRdm

private lemma neg_one_pow_sq_eq (m : ℕ) : (-1 : ℤ) ^ (m * m) = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rw [show (r + r) * (r + r) = 2 * (2 * r * r) by ring, show r + r = 2 * r by ring]
    simp [pow_mul]
  · subst hr
    rw [show (2 * r + 1) * (2 * r + 1) = 2 * (2 * r * r + 2 * r) + 1 by ring]
    simp [pow_add, pow_mul]

/-- Diagonal normal-ordering identity
$\Psi_I \Psi^\dagger_I = \sum_{S \subseteq I} (-1)^{|I \setminus S|}
\Psi^\dagger_{I \setminus S} \Psi_{I \setminus S}$. -/
theorem annihMonomial_comp_createMonomial_self {l : ℕ} (I : Finset (Fin l)) :
    annihMonomial I ∘ₗ createMonomial I =
      ∑ S ∈ I.powerset,
        ((-1 : ℤ) ^ (I \ S).card : ℂ) •
          (createMonomial (I \ S) ∘ₗ annihMonomial (I \ S)) := by
  refine linearMap_ext_of_fockBasis fun B ↦ ?_
  have hlhs : (annihMonomial I ∘ₗ createMonomial I) (fockBasis B) =
      if Disjoint B I then fockBasis B else 0 := by
    simp only [LinearMap.comp_apply, createMonomial_fockBasis]
    by_cases hBI : Disjoint B I
    · simp only [hBI, ite_true, map_smul, annihMonomial_fockBasis, Finset.subset_union_right,
        Finset.union_sdiff_cancel_right hBI, smul_smul, ← Int.cast_mul, shuffleSign_mul_self,
        Int.cast_one, one_smul]
    · simp [hBI]
  have hterm : ∀ T : Finset (Fin l),
      (createMonomial T ∘ₗ annihMonomial T) (fockBasis B) =
        if T ⊆ B then fockBasis B else 0 := fun T ↦ by
    simp only [LinearMap.comp_apply, annihMonomial_fockBasis]
    by_cases hTB : T ⊆ B
    · simp only [hTB, ite_true, map_smul, createMonomial_fockBasis, Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hTB, smul_smul, ← Int.cast_mul, shuffleSign_mul_self,
        Int.cast_one, one_smul]
    · simp [hTB]
  rw [hlhs, LinearMap.sum_apply]; simp only [LinearMap.smul_apply, hterm]
  have hrev :
      (∑ S ∈ I.powerset, ((-1 : ℤ) ^ (I \ S).card : ℂ) •
        (if I \ S ⊆ B then fockBasis B else 0)) =
      ∑ T ∈ I.powerset, ((-1 : ℤ) ^ T.card : ℂ) • (if T ⊆ B then fockBasis B else 0) :=
    Finset.sum_bij (fun S _ ↦ I \ S)
      (fun S _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S₁ hS₁ S₂ hS₂ h ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁),
          ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂), h])
      (fun T hT ↦ ⟨I \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
      (fun _ _ ↦ rfl)
  have hfilt :
      (∑ T ∈ I.powerset, ((-1 : ℤ) ^ T.card : ℂ) • (if T ⊆ B then fockBasis B else 0)) =
      (∑ T ∈ (I ∩ B).powerset, ((-1 : ℤ) ^ T.card : ℂ)) • fockBasis B := by
    have hpow : (I ∩ B).powerset = I.powerset.filter (· ⊆ B) := by
      ext T; simp [Finset.subset_inter_iff]
    rw [Finset.sum_smul, hpow, Finset.sum_filter]
    exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
  have halt : (∑ T ∈ (I ∩ B).powerset, ((-1 : ℤ) ^ T.card : ℂ)) =
      if I ∩ B = ∅ then 1 else 0 := by
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card (x := I ∩ B)
  rw [hrev, hfilt, halt]
  by_cases hBI : Disjoint B I
  · simp [hBI, Finset.disjoint_iff_inter_eq_empty.mp hBI.symm]
  · simp [hBI, show I ∩ B ≠ ∅ from fun h ↦ hBI (Finset.disjoint_iff_inter_eq_empty.mpr h).symm]

private lemma comp_sum_comp {M : Type*} [AddCommMonoid M] [Module ℂ M] {α : Type*}
    (f h : M →ₗ[ℂ] M) (s : Finset α) (g : α → M →ₗ[ℂ] M) :
    f ∘ₗ (∑ a ∈ s, g a) ∘ₗ h = ∑ a ∈ s, f ∘ₗ g a ∘ₗ h := by
  ext x; simp [LinearMap.sum_apply, map_sum]

/-- Exact normal-ordered expansion of $\Psi_Q \Psi^\dagger_P$ for arbitrary
`P Q : Finset (Fin l)`:
$$\Psi_Q \Psi^\dagger_P = \sum_{S \subseteq P \cap Q}
  (-1)^{|P \setminus S|\,|Q \setminus S|}\,\sigma(Q \setminus S, S)\,\sigma(P \setminus S, S)\,
  \Psi^\dagger_{P \setminus S} \Psi_{Q \setminus S}.$$ -/
theorem annihMonomial_comp_createMonomial_eq_sum {l : ℕ} (P Q : Finset (Fin l)) :
    annihMonomial Q ∘ₗ createMonomial P =
      ∑ S ∈ (P ∩ Q).powerset,
        ((-1 : ℤ) ^ ((P \ S).card * (Q \ S).card) *
          shuffleSign (Q \ S) S * shuffleSign (P \ S) S : ℂ) •
          (createMonomial (P \ S) ∘ₗ annihMonomial (Q \ S)) := by
  let I := P ∩ Q; let P₀ := P \ Q; let Q₀ := Q \ P
  have hP₀I : Disjoint P₀ I :=
    Disjoint.mono_right Finset.inter_subset_right Finset.sdiff_disjoint
  have hQ₀I : Disjoint Q₀ I :=
    Disjoint.mono_right Finset.inter_subset_left Finset.sdiff_disjoint
  have hQ : Q₀ ∪ I = Q := by
    change Q \ P ∪ (P ∩ Q) = Q; rw [Finset.inter_comm P Q, Finset.sdiff_union_inter]
  have hP : P₀ ∪ I = P := Finset.sdiff_union_inter P Q
  have hAQ : annihMonomial Q =
      (shuffleSign Q₀ I : ℂ) • (annihMonomial Q₀ ∘ₗ annihMonomial I) := by
    rw [annihMonomial_comp_annihMonomial hQ₀I, hQ, smul_smul, ← Int.cast_mul,
      shuffleSign_mul_self, Int.cast_one, one_smul]
  have hCP : createMonomial P =
      (shuffleSign P₀ I : ℂ) • (createMonomial I ∘ₗ createMonomial P₀) := by
    rw [createMonomial_comp_createMonomial hP₀I, hP, smul_smul, ← Int.cast_mul,
      shuffleSign_mul_self, Int.cast_one, one_smul]
  rw [hAQ, hCP, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  have hassoc : (annihMonomial Q₀ ∘ₗ annihMonomial I) ∘ₗ (createMonomial I ∘ₗ createMonomial P₀) =
      annihMonomial Q₀ ∘ₗ (annihMonomial I ∘ₗ createMonomial I) ∘ₗ createMonomial P₀ := by
    simp only [LinearMap.comp_assoc]
  rw [hassoc, annihMonomial_comp_createMonomial_self I, comp_sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSI : S ⊆ I := Finset.mem_powerset.mp hS
  let T := I \ S
  have hQ₀T : Disjoint Q₀ T := Disjoint.mono_right Finset.sdiff_subset hQ₀I
  have hP₀T : Disjoint P₀ T := Disjoint.mono_right Finset.sdiff_subset hP₀I
  have hTS : Disjoint T S := Finset.sdiff_disjoint
  have hTI : T ∪ S = I := Finset.sdiff_union_of_subset hSI
  have hQS_eq : Q₀ ∪ T = Q \ S := by
    ext x; have hxI : x ∈ S → x ∈ P ∧ x ∈ Q := fun hx ↦ Finset.mem_inter.mp (hSI hx)
    simp only [Q₀, T, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hPS_eq : P₀ ∪ T = P \ S := by
    ext x; have hxI : x ∈ S → x ∈ P ∧ x ∈ Q := fun hx ↦ Finset.mem_inter.mp (hSI hx)
    simp only [P₀, T, I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hQSP₀ : Disjoint (Q \ S) P₀ := Finset.disjoint_left.mpr fun _ hxQS hxP₀ ↦
    (Finset.mem_sdiff.mp hxP₀).2 (Finset.mem_sdiff.mp hxQS).1
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  have hstep :
      annihMonomial Q₀ ∘ₗ ((createMonomial T ∘ₗ annihMonomial T) ∘ₗ createMonomial P₀) =
        ((-1 : ℤ) ^ (Q₀.card * T.card) * shuffleSign Q₀ T *
          (-1 : ℤ) ^ ((Q \ S).card * P₀.card) * shuffleSign P₀ T : ℂ) •
          (createMonomial (P \ S) ∘ₗ annihMonomial (Q \ S)) := by
    calc annihMonomial Q₀ ∘ₗ ((createMonomial T ∘ₗ annihMonomial T) ∘ₗ createMonomial P₀)
        = (annihMonomial Q₀ ∘ₗ createMonomial T) ∘ₗ (annihMonomial T ∘ₗ createMonomial P₀) := by
            simp only [LinearMap.comp_assoc]
      _ = ((-1 : ℤ) ^ (Q₀.card * T.card) : ℂ) •
            (createMonomial T ∘ₗ ((annihMonomial Q₀ ∘ₗ annihMonomial T) ∘ₗ
              createMonomial P₀)) := by
            rw [annihMonomial_comp_createMonomial hQ₀T, LinearMap.smul_comp]
            simp only [LinearMap.comp_assoc]
      _ = ((-1 : ℤ) ^ (Q₀.card * T.card) * shuffleSign Q₀ T *
            (-1 : ℤ) ^ ((Q \ S).card * P₀.card) : ℂ) •
            ((createMonomial T ∘ₗ createMonomial P₀) ∘ₗ annihMonomial (Q \ S)) := by
            rw [annihMonomial_comp_annihMonomial hQ₀T, hQS_eq, LinearMap.smul_comp,
              LinearMap.comp_smul, annihMonomial_comp_createMonomial hQSP₀, LinearMap.comp_smul,
              smul_smul, smul_smul]
            simp only [LinearMap.comp_assoc, Int.cast_neg, Int.cast_one]
      _ = _ := by
            rw [createMonomial_comp_createMonomial hP₀T, hPS_eq, LinearMap.smul_comp, smul_smul]
  change ((shuffleSign Q₀ I : ℂ) * (shuffleSign P₀ I : ℂ) * ((-1 : ℤ) ^ T.card : ℂ)) •
      (annihMonomial Q₀ ∘ₗ ((createMonomial T ∘ₗ annihMonomial T) ∘ₗ createMonomial P₀)) = _
  rw [hstep, smul_smul]; congr 1
  have hexp :
      (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ (Q₀.card * T.card) * (-1 : ℤ) ^ ((Q \ S).card * P₀.card) =
        (-1 : ℤ) ^ ((P \ S).card * (Q \ S).card) := by
    rw [← neg_one_pow_sq_eq T.card, ← pow_add, ← pow_add,
      show (Q \ S).card = Q₀.card + T.card by rw [← hQS_eq, Finset.card_union_of_disjoint hQ₀T],
      show (P \ S).card = P₀.card + T.card by rw [← hPS_eq, Finset.card_union_of_disjoint hP₀T]]
    congr 1; ring
  have hshuf :
      shuffleSign Q₀ I * shuffleSign P₀ I * shuffleSign Q₀ T * shuffleSign P₀ T =
        shuffleSign (Q \ S) S * shuffleSign (P \ S) S := by
    have hQI : shuffleSign Q₀ I * shuffleSign Q₀ T = shuffleSign Q₀ S := by
      rw [← hTI, shuffleSign_union_right Q₀ hTS]
      calc shuffleSign Q₀ T * shuffleSign Q₀ S * shuffleSign Q₀ T
          = shuffleSign Q₀ S * (shuffleSign Q₀ T * shuffleSign Q₀ T) := by ring
        _ = shuffleSign Q₀ S := by rw [shuffleSign_mul_self, mul_one]
    have hPI : shuffleSign P₀ I * shuffleSign P₀ T = shuffleSign P₀ S := by
      rw [← hTI, shuffleSign_union_right P₀ hTS]
      calc shuffleSign P₀ T * shuffleSign P₀ S * shuffleSign P₀ T
          = shuffleSign P₀ S * (shuffleSign P₀ T * shuffleSign P₀ T) := by ring
        _ = shuffleSign P₀ S := by rw [shuffleSign_mul_self, mul_one]
    rw [← hQS_eq, ← hPS_eq, shuffleSign_union_left hQ₀T S, shuffleSign_union_left hP₀T S]
    calc shuffleSign Q₀ I * shuffleSign P₀ I * shuffleSign Q₀ T * shuffleSign P₀ T
        = (shuffleSign Q₀ I * shuffleSign Q₀ T) * (shuffleSign P₀ I * shuffleSign P₀ T) := by ring
      _ = shuffleSign Q₀ S * shuffleSign P₀ S * (shuffleSign T S * shuffleSign T S) := by
          rw [hQI, hPI, shuffleSign_mul_self, mul_one]
      _ = (shuffleSign Q₀ S * shuffleSign T S) * (shuffleSign P₀ S * shuffleSign T S) := by ring
  exact_mod_cast (by
    calc shuffleSign Q₀ I * shuffleSign P₀ I * (-1 : ℤ) ^ T.card *
          ((-1 : ℤ) ^ (Q₀.card * T.card) * shuffleSign Q₀ T *
            (-1 : ℤ) ^ ((Q \ S).card * P₀.card) * shuffleSign P₀ T)
        = ((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ (Q₀.card * T.card) *
            (-1 : ℤ) ^ ((Q \ S).card * P₀.card)) *
          (shuffleSign Q₀ I * shuffleSign P₀ I * shuffleSign Q₀ T * shuffleSign P₀ T) := by ring
      _ = (-1 : ℤ) ^ ((P \ S).card * (Q \ S).card) *
          shuffleSign (Q \ S) S * shuffleSign (P \ S) S := by rw [hexp, hshuf]; ring)

/-- Equal-cardinality specialization $|P| = |Q|$ of the normal-ordered expansion:
$(-1)^{|P \setminus S| \, |Q \setminus S|} = (-1)^{|P \setminus S|}$. -/
theorem annihMonomial_comp_createMonomial_eq_sum_of_card_eq {l : ℕ} {P Q : Finset (Fin l)}
    (hPQ : P.card = Q.card) :
    annihMonomial Q ∘ₗ createMonomial P =
      ∑ S ∈ (P ∩ Q).powerset,
        ((-1 : ℤ) ^ (P \ S).card * shuffleSign (Q \ S) S * shuffleSign (P \ S) S : ℂ) •
          (createMonomial (P \ S) ∘ₗ annihMonomial (Q \ S)) := by
  rw [annihMonomial_comp_createMonomial_eq_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSP : S ⊆ P := (Finset.subset_inter_iff.mp (Finset.mem_powerset.mp hS)).1
  have hSQ : S ⊆ Q := (Finset.subset_inter_iff.mp (Finset.mem_powerset.mp hS)).2
  have hc : (Q \ S).card = (P \ S).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hSP
    have h2 := Finset.card_sdiff_add_card_eq_card hSQ; omega
  congr 1
  exact_mod_cast (by
    rw [hc, neg_one_pow_sq_eq] :
    (-1 : ℤ) ^ ((P \ S).card * (Q \ S).card) * shuffleSign (Q \ S) S * shuffleSign (P \ S) S =
      (-1 : ℤ) ^ (P \ S).card * shuffleSign (Q \ S) S * shuffleSign (P \ S) S)

/-- Repaired decomposition of the twisted $k$-RDM $\tilde{\rho}_k^{Q, P}$ into lower-order RDMs
with the true contraction sign $(-1)^{|P \setminus S|}$. -/
theorem twistedRdm_eq_sum_rdm {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdm k v Q P =
      ∑ S ∈ (P.1 ∩ Q.1).powerset,
        ((-1 : ℤ) ^ (P.1 \ S).card * shuffleSign (Q.1 \ S) S * shuffleSign (P.1 \ S) S : ℂ) *
          fockInner v (createMonomial (P.1 \ S) (annihMonomial (Q.1 \ S) v)) := by
  have hop := LinearMap.congr_fun
    (annihMonomial_comp_createMonomial_eq_sum_of_card_eq (P.2.trans Q.2.symm)) v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hop
  rw [twistedRdm_apply, hop, fockInner_sum_right]
  exact Finset.sum_congr rfl fun S _ ↦ fockInner_smul_right _ _ _

/-- Diagonal entry of $\tilde{\rho}_k$ on the Fock vacuum equals $+1$ for every $k$ and $P$. -/
theorem twistedRdm_fockVacuum_diag {l : ℕ} (k : ℕ) (P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdm k (fockVacuum l) P P = 1 := by
  rw [twistedRdm_eq_fockInner_createMonomial, createMonomial_fockVacuum, fockInner_fockBasis]
  simp

/-- Literal printed right-hand side of the twisted $k$-RDM decomposition with the sign
$(-1)^{|P|}$ instead of $(-1)^{|P \setminus S|}$. -/
def twistedRdmPrinted {l : ℕ} (k : ℕ) (v : FockSpace l) :
    Matrix {P : Finset (Fin l) // P.card = k} {P : Finset (Fin l) // P.card = k} ℂ :=
  fun Q P ↦ ∑ S ∈ (P.1 ∩ Q.1).powerset,
    ((-1 : ℤ) ^ P.1.card * shuffleSign (Q.1 \ S) S * shuffleSign (P.1 \ S) S : ℂ) *
      fockInner v (createMonomial (P.1 \ S) (annihMonomial (Q.1 \ S) v))

theorem twistedRdmPrinted_def {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedRdmPrinted k v = fun Q P ↦ ∑ S ∈ (P.1 ∩ Q.1).powerset,
      ((-1 : ℤ) ^ P.1.card * shuffleSign (Q.1 \ S) S * shuffleSign (P.1 \ S) S : ℂ) *
        fockInner v (createMonomial (P.1 \ S) (annihMonomial (Q.1 \ S) v)) := by rfl

@[simp] theorem twistedRdmPrinted_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (Q P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdmPrinted k v Q P = ∑ S ∈ (P.1 ∩ Q.1).powerset,
      ((-1 : ℤ) ^ P.1.card * shuffleSign (Q.1 \ S) S * shuffleSign (P.1 \ S) S : ℂ) *
        fockInner v (createMonomial (P.1 \ S) (annihMonomial (Q.1 \ S) v)) := by rfl

/-- On the Fock vacuum, `twistedRdmPrinted` evaluates on the diagonal to $(-1)^k$ instead of $1$.
-/
theorem twistedRdmPrinted_fockVacuum_diag {l : ℕ} (k : ℕ)
    (P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdmPrinted k (fockVacuum l) P P = (-1 : ℂ) ^ k := by
  rw [twistedRdmPrinted_apply, Finset.inter_self, Finset.sum_eq_single P.1]
  · simp [P.2, fockVacuum_def]
  · intro S hS hne
    have hsub : ¬ P.1 \ S ⊆ ∅ := by
      rw [Finset.subset_empty, Finset.sdiff_eq_empty_iff_subset]
      exact fun hPS ↦ hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hPS)
    simp [fockVacuum_def, annihMonomial_fockBasis, hsub]
  · intro hP; exact False.elim (hP (Finset.mem_powerset.mpr (Finset.Subset.refl P.1)))

/-- First normalized $1$-fermion counterexample at $(l, n, k) = (2, 1, 1)$: for $v = \ket{\{1\}}$
and $P = Q = \{0\}$, `twistedRdm 1 v P P = 1` whereas `twistedRdmPrinted 1 v P P = -1`. -/
theorem twistedRdmPrinted_ne_twistedRdm_k1 :
    let v : FockSpace 2 := fockBasis {1}
    let P : {R : Finset (Fin 2) // R.card = 1} := ⟨{0}, by decide⟩
    IsNParticleState 1 v ∧ fockNormSq v = 1 ∧
      twistedRdm 1 v P P = 1 ∧ twistedRdmPrinted 1 v P P = -1 ∧
      twistedRdmPrinted 1 v P P ≠ twistedRdm 1 v P P := by
  dsimp only
  have hv : IsNParticleState 1 (fockBasis ({1} : Finset (Fin 2))) :=
    isNParticleState_fockBasis ({1} : Finset (Fin 2))
  have hnorm : fockNormSq (fockBasis ({1} : Finset (Fin 2))) = 1 := by
    have h := fockInner_self_eq_fockNormSq (fockBasis ({1} : Finset (Fin 2)))
    rw [fockInner_fockBasis] at h; simp at h
    exact Complex.ofReal_injective h.symm
  have htrue :
      twistedRdm 1 (fockBasis ({1} : Finset (Fin 2))) ⟨{0}, by decide⟩ ⟨{0}, by decide⟩ = 1 := by
    rw [twistedRdm_eq_fockInner_createMonomial]
    simp [fockInner_smul_left, fockInner_smul_right, ← Int.cast_mul]
  have hpow : (({0} : Finset (Fin 2)) ∩ {0}).powerset = {∅, {0}} := by decide
  have hprint :
      twistedRdmPrinted 1 (fockBasis ({1} : Finset (Fin 2)))
        ⟨{0}, by decide⟩ ⟨{0}, by decide⟩ = -1 := by
    rw [twistedRdmPrinted_apply]; dsimp only
    rw [hpow, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]; simp
  exact ⟨hv, hnorm, htrue, hprint, by rw [hprint, htrue]; norm_num⟩

/-- Second normalized $1$-fermion counterexample at $(l, n, k) = (3, 1, 2)$: for $v = \ket{\{0\}}$
and $P = Q = \{0, 1\}$, `twistedRdm 2 v P P = 0` whereas `twistedRdmPrinted 2 v P P = 2`. -/
theorem twistedRdmPrinted_ne_twistedRdm_k2 :
    let v : FockSpace 3 := fockBasis {0}
    let P : {R : Finset (Fin 3) // R.card = 2} := ⟨{0, 1}, by decide⟩
    IsNParticleState 1 v ∧ fockNormSq v = 1 ∧
      twistedRdm 2 v P P = 0 ∧ twistedRdmPrinted 2 v P P = 2 ∧
      twistedRdmPrinted 2 v P P ≠ twistedRdm 2 v P P := by
  dsimp only
  have hv : IsNParticleState 1 (fockBasis ({0} : Finset (Fin 3))) :=
    isNParticleState_fockBasis ({0} : Finset (Fin 3))
  have hnorm : fockNormSq (fockBasis ({0} : Finset (Fin 3))) = 1 := by
    have h := fockInner_self_eq_fockNormSq (fockBasis ({0} : Finset (Fin 3)))
    rw [fockInner_fockBasis] at h; simp at h
    exact Complex.ofReal_injective h.symm
  have htrue :
      twistedRdm 2 (fockBasis ({0} : Finset (Fin 3)))
        ⟨{0, 1}, by decide⟩ ⟨{0, 1}, by decide⟩ = 0 := by
    rw [twistedRdm_eq_fockInner_createMonomial]; simp
  have hpow : (({0, 1} : Finset (Fin 3)) ∩ {0, 1}).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have hprint :
      twistedRdmPrinted 2 (fockBasis ({0} : Finset (Fin 3)))
        ⟨{0, 1}, by decide⟩ ⟨{0, 1}, by decide⟩ = 2 := by
    rw [twistedRdmPrinted_apply]; dsimp only
    rw [hpow,
      Finset.sum_insert (by decide : (∅ : Finset (Fin 3)) ∉ ({{0}, {1}, {0, 1}} : Finset _)),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 3)) ∉ ({{1}, {0, 1}} : Finset _)),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 3)) ∉ ({{0, 1}} : Finset _)),
      Finset.sum_singleton]
    have hs1 : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
    have hs2 : ({0, 1} : Finset (Fin 3)) \ {1} = {0} := by decide
    have hs3 : ({0, 1} : Finset (Fin 3)) \ {0, 1} = ∅ := by decide
    have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [Finset.sdiff_empty, hs1, hs2, hs3, hc]
    have hnsub0 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
    have hnsub1 : ¬ ({1} : Finset (Fin 3)) ⊆ {0} := by decide
    simp only [annihMonomial_fockBasis, hnsub0, hnsub1, ite_false, map_zero,
      fockInner_zero_right, mul_zero, zero_add, Finset.Subset.refl, Finset.empty_subset, ite_true,
      Finset.sdiff_self, Finset.sdiff_empty, shuffleSign_empty_left, shuffleSign_empty_right,
      Int.cast_one, one_smul, createMonomial_fockBasis, Finset.disjoint_empty_left,
      Finset.empty_union, createMonomial_empty, LinearMap.id_apply, fockInner_fockBasis, mul_one]
    norm_num
  exact ⟨hv, hnorm, htrue, hprint, by rw [hprint, htrue]; norm_num⟩

end AppendixBTwistedRdm

end Papers.arxiv_2309_07956
