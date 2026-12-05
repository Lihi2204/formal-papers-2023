module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_11439.Flattenings
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Permutation Matrices $U_{N,\eta}$, Trace $\Phi_N$, and Conditional Expectation $\mathcal{E}_N$

Unitary representation $U_{N,\eta}$, normalized expected trace $\Phi_N$, finite-$N$ conditional
expectation $\mathcal{E}_N$ (in both matrix and $\mathbb{C}[\mathfrak{S}_k]$ coefficient form),
cycle counts, linear independence for $k \le N$, $\mathbb{C}[\mathfrak{S}_k]$-bimodule laws,
asymptotic unitality and trace preservation, and the left/right action on tensor flattenings.

## Main declarations

- `permMatrix`: unitary matrix representation $U_{N,\eta} \in M_{N^k}(\mathbb{C})$.
- `normTrace`, `phiN`: normalized trace and expected trace $\Phi_N$.
- `condExpMat`, `condExpCoeff`, `condExpN`: finite-$N$ conditional expectation $\mathcal{E}_N$.
- `cycleCount`, `normTrace_permMatrix`, `linearIndependent_permMatrix`.
- `condExpMat_bimodule`, `condExpN_bimodule`, `condExpCoeff_mul_permMatrix_left_right`.
- `tendsto_condExpCoeff_one`, `tendsto_normTrace_condExpN_sub`.
- `permMatrix_mul_flattening_mul_conjTranspose`,
  `permMatrix_mul_flattening_conjTranspose_mul_conjTranspose`.

## Source correspondence

Formalizes Definition `\label{OVstructure}`, Lemma `\label{PrelimBasic1}`,
Lemma `\label{PrelimBasic2}` (`\eqref{CE}`, `\eqref{EtoTrace}`), and the finite-$N$ part of
Lemma `\label{MainLemma}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2307_11439

section PermMatrixAndCondExp

/-- Unitary permutation matrix $U_{N,\eta} \in M_{N^k}(\mathbb{C})$ acting on
$(\mathbb{C}^N)^{\otimes k}$ by $(U_{N,\eta})_{i,j} = \mathbf{1}_{i \circ \eta = j}$. -/
def permMatrix (N k : ℕ) (η : Equiv.Perm (Fin k)) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  Matrix.of fun i j ↦ if i ∘ η = j then 1 else 0

@[simp] theorem permMatrix_apply (N k : ℕ) (η : Equiv.Perm (Fin k)) (i j : Fin k → Fin N) :
    permMatrix N k η i j = if i ∘ η = j then 1 else 0 := by rw [permMatrix]; rfl

@[simp] theorem permMatrix_one (N k : ℕ) : permMatrix N k 1 = 1 := by
  classical
  ext i j; simp [permMatrix_apply, Matrix.one_apply]

@[simp] theorem permMatrix_mul (N k : ℕ) (η η' : Equiv.Perm (Fin k)) :
    permMatrix N k η * permMatrix N k η' = permMatrix N k (η * η') := by
  classical
  ext i j; rw [Matrix.mul_apply, permMatrix_apply]
  refine (Finset.sum_eq_single (i ∘ η) (fun x _ hx ↦ by simp [hx.symm]) (by simp)).trans ?_
  simp only [permMatrix_apply, ↓reduceIte, one_mul, Equiv.Perm.coe_mul]; rfl

@[simp] theorem permMatrix_conjTranspose (N k : ℕ) (η : Equiv.Perm (Fin k)) :
    (permMatrix N k η)ᴴ = permMatrix N k η⁻¹ := by
  classical
  ext i j; simp only [Matrix.conjTranspose_apply, permMatrix_apply, apply_ite, star_one, star_zero]
  have heq : (j ∘ ⇑η = i) = (i ∘ ⇑η⁻¹ = j) := propext ⟨fun h ↦ by
    funext x; simpa using (congr_fun h (η⁻¹ x)).symm, fun h ↦ by
    funext x; simpa using (congr_fun h (η x)).symm⟩
  simp [heq]

theorem permMatrix_mul_conjTranspose (N k : ℕ) (η : Equiv.Perm (Fin k)) :
    permMatrix N k η * (permMatrix N k η)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permMatrix_conjTranspose_mul (N k : ℕ) (η : Equiv.Perm (Fin k)) :
    (permMatrix N k η)ᴴ * permMatrix N k η = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Normalized trace $\frac{1}{N^k} \mathrm{Tr}(A)$ on $M_{N^k}(\mathbb{C})$. -/
noncomputable def normTrace (N k : ℕ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) : ℂ :=
  ((N : ℂ) ^ k)⁻¹ * A.trace

theorem normTrace_def (N k : ℕ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k A = ((N : ℂ) ^ k)⁻¹ * A.trace := by rw [normTrace]

@[simp] theorem normTrace_zero (N k : ℕ) : normTrace N k 0 = 0 := by simp [normTrace_def]

@[simp] theorem normTrace_add (N k : ℕ) (A B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (A + B) = normTrace N k A + normTrace N k B := by simp [normTrace_def, mul_add]

@[simp] theorem normTrace_sub (N k : ℕ) (A B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (A - B) = normTrace N k A - normTrace N k B := by simp [normTrace_def, mul_sub]

@[simp] theorem normTrace_smul (N k : ℕ) (c : ℂ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (c • A) = c * normTrace N k A := by simp [normTrace_def]; ring

@[simp] theorem normTrace_one {N k : ℕ} (hN : 1 ≤ N) : normTrace N k 1 = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [normTrace_def, Matrix.trace_one, Fintype.card_fin, hN0]

/-- Traciality of the normalized trace `normTrace`. -/
theorem normTrace_mul_comm (N k : ℕ) (A B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (A * B) = normTrace N k (B * A) := by
  rw [normTrace_def, Matrix.trace_mul_comm, normTrace_def]

/-- Cyclic invariance of `normTrace` on three-fold products. -/
theorem normTrace_mul_cycle (N k : ℕ) (A B C : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (A * B * C) = normTrace N k (C * A * B) := by
  rw [normTrace_mul_comm, Matrix.mul_assoc]

/-- Normalized expected trace $\Phi_N(A) = \mathbb{E}[\frac{1}{N^k} \mathrm{Tr}(A)]$. -/
noncomputable def phiN {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) : ℂ :=
  ∫ ω, normTrace N k (A ω) ∂μ

theorem phiN_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    phiN μ N k A = ∫ ω, normTrace N k (A ω) ∂μ := by rw [phiN]

/-- Deterministic conditional expectation $\sum_{\eta \in \mathfrak{S}_k}
\mathrm{normTrace}(A U_{N,\eta}^*) U_{N,\eta}$ on $M_{N^k}(\mathbb{C})$. -/
noncomputable def condExpMat (N k : ℕ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ∑ η : Equiv.Perm (Fin k), normTrace N k (A * (permMatrix N k η)ᴴ) • permMatrix N k η

theorem condExpMat_def (N k : ℕ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpMat N k A =
      ∑ η : Equiv.Perm (Fin k), normTrace N k (A * (permMatrix N k η)ᴴ) • permMatrix N k η := by
  rw [condExpMat]

/-- Coefficient representation of $\mathcal{E}_N(A)$ in $\mathbb{C}[\mathfrak{S}_k]$:
$\sum_{\eta \in \mathfrak{S}_k} \Phi_N(A U_{N,\eta}^*) u_\eta$. -/
noncomputable def condExpCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  ∑ η : Equiv.Perm (Fin k),
    MonoidAlgebra.single η (phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ))

theorem condExpCoeff_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpCoeff μ N k A = ∑ η : Equiv.Perm (Fin k),
      MonoidAlgebra.single η (phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ)) := by
  rw [condExpCoeff]

@[simp] theorem condExpCoeff_coeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) (η : Equiv.Perm (Fin k)) :
    (condExpCoeff μ N k A).coeff η = phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ) := by
  classical
  simp [condExpCoeff_def, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Matrix-valued finite-$N$ conditional expectation $\mathcal{E}_N(A) =
\sum_{\eta \in \mathfrak{S}_k} \Phi_N(A U_{N,\eta}^*) U_{N,\eta}$. -/
noncomputable def condExpN {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ :=
  ∑ η : Equiv.Perm (Fin k), phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ) • permMatrix N k η

theorem condExpN_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpN μ N k A = ∑ η : Equiv.Perm (Fin k),
      phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ) • permMatrix N k η := by rw [condExpN]

/-- Number of cycles (including fixed points) of $\eta \in \mathfrak{S}_k$. -/
noncomputable def cycleCount {k : ℕ} (η : Equiv.Perm (Fin k)) : ℕ := TauCeti.orbitCount η

theorem cycleCount_def {k : ℕ} (η : Equiv.Perm (Fin k)) :
    cycleCount η = TauCeti.orbitCount η := by rw [cycleCount]

/-- The number of cycles of $\eta \in \mathfrak{S}_k$ is at most $k$. -/
theorem cycleCount_le {k : ℕ} (η : Equiv.Perm (Fin k)) : cycleCount η ≤ k := by
  simpa [cycleCount_def, Nat.card_eq_fintype_card, Fintype.card_fin] using η.orbitCount_le_card

theorem cycleCount_eq_iff {k : ℕ} (η : Equiv.Perm (Fin k)) : cycleCount η = k ↔ η = 1 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, by rintro rfl; simp [cycleCount_def]⟩
  have hlt := TauCeti.orbitCount_lt_card_of_ne_one hne
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← cycleCount_def] at hlt; exact hlt.ne h

@[simp] theorem cycleCount_inv {k : ℕ} (η : Equiv.Perm (Fin k)) : cycleCount η⁻¹ = cycleCount η :=
  η.orbitCount_inv

/-- Number of fixed tuples `x : Fin m → Fin N` under right composition with `π` equals
$N^{\#\pi}$. -/
theorem card_fixed_by_perm {N m : ℕ} (π : Equiv.Perm (Fin m)) :
    ({x : Fin m → Fin N | x ∘ ⇑π = x} : Finset (Fin m → Fin N)).card =
      N ^ TauCeti.orbitCount π := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  let _ : Fintype Q := Quotient.fintype (Equiv.Perm.SameCycle.setoid π)
  have hconst : ∀ {i : Fin m → Fin N}, i ∘ π = i →
      ∀ {a b : Fin m}, π.SameCycle a b → i a = i b := by
    intro i hi a b ⟨n, hn⟩; subst hn
    have hpow : ∀ t : ℤ, i ((π ^ t) a) = i a := fun t ↦ by
      induction t using Int.induction_on with
      | zero => rfl
      | succ s hs =>
        have hc : (π ^ (s : ℤ)) * π = π * (π ^ (s : ℤ)) := by
          rw [← zpow_add_one, ← zpow_one_add, add_comm]
        rw [zpow_add, zpow_one, hc, Equiv.Perm.mul_apply]; exact (congr_fun hi _).trans hs
      | pred s hs =>
        have h1 : i (π ((π ^ (-s : ℤ)) (π⁻¹ a))) = i ((π ^ (-s : ℤ)) (π⁻¹ a)) := congr_fun hi _
        have hc : π * (π ^ (-s : ℤ) * π⁻¹) = (π ^ (-s : ℤ)) := by
          rw [← mul_assoc, show π * π ^ (-s : ℤ) = π ^ (-s : ℤ) * π by
            rw [← zpow_one_add, ← zpow_add_one, add_comm], mul_assoc, mul_inv_cancel, mul_one]
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_assoc, hc] at h1
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; exact h1.symm.trans hs
    exact (hpow n).symm
  let e : {i : Fin m → Fin N // i ∘ π = i} ≃ (Q → Fin N) :=
    { toFun i q := Quotient.liftOn q i.1 fun _ _ hab ↦ hconst i.2 hab
      invFun f := ⟨fun a ↦ f (Quotient.mk _ a), funext fun a ↦
        congrArg f (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr .rfl))⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    TauCeti.orbitCount_def, Nat.card_eq_fintype_card]

/-- Normalized trace of a permutation matrix:
$\mathrm{normTrace}(U_{N,\eta}) = N^{\#\eta} / N^k$. -/
theorem normTrace_permMatrix (N k : ℕ) (η : Equiv.Perm (Fin k)) :
    normTrace N k (permMatrix N k η) = ((N : ℂ) ^ (cycleCount η)) / ((N : ℂ) ^ k) := by
  classical
  rw [normTrace_def, div_eq_inv_mul, Matrix.trace]
  simp only [Matrix.diag_apply, permMatrix_apply, Finset.sum_boole, card_fixed_by_perm,
    cycleCount_def, Nat.cast_pow]

/-- Linear independence of the permutation matrices $(U_{N,\eta})_{\eta \in \mathfrak{S}_k}$
when $k \le N$. -/
theorem linearIndependent_permMatrix {N k : ℕ} (hkN : k ≤ N) :
    LinearIndependent ℂ (permMatrix N k) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun a ha η ↦ ?_
  let i₀ : Fin k → Fin N := fun r ↦ ⟨r.1, lt_of_lt_of_le r.isLt hkN⟩
  have hi₀_inj : Function.Injective i₀ := fun _ _ h ↦
    Fin.ext (by simpa [i₀] using congrArg Fin.val h)
  have hval := congr_fun (congr_fun ha i₀) (i₀ ∘ η)
  simp only [Matrix.sum_apply, Matrix.smul_apply, permMatrix_apply, Matrix.zero_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at hval
  have hsingle : ∀ μ : Equiv.Perm (Fin k),
      (if i₀ ∘ μ = i₀ ∘ η then a μ else 0) = if μ = η then a μ else 0 := fun μ ↦
    if_congr ⟨fun h ↦ Equiv.ext fun r ↦ hi₀_inj (congr_fun h r), fun h ↦ h ▸ rfl⟩ rfl rfl
  simp_rw [hsingle, Finset.sum_ite_eq'] at hval; simpa using hval

end PermMatrixAndCondExp

section CondExpProperties

/-- Cyclic trace shift under left/right multiplication by permutation matrices. -/
theorem normTrace_conj_permMatrix (N k : ℕ) (η₁ η₂ η : Equiv.Perm (Fin k))
    (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    normTrace N k (permMatrix N k η₁ * A * permMatrix N k η₂ * (permMatrix N k η)ᴴ) =
      normTrace N k (A * (permMatrix N k (η₁⁻¹ * η * η₂⁻¹))ᴴ) := by
  rw [permMatrix_conjTranspose, Matrix.mul_assoc (permMatrix N k η₁) A,
    Matrix.mul_assoc (permMatrix N k η₁), normTrace_mul_comm N k (permMatrix N k η₁),
    Matrix.mul_assoc A, Matrix.mul_assoc A, permMatrix_mul, permMatrix_mul,
    permMatrix_conjTranspose, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]

private lemma condExpMat_add (N k : ℕ) (A B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpMat N k (A + B) = condExpMat N k A + condExpMat N k B := by
  simp only [condExpMat_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [← add_smul, ← normTrace_add, Matrix.add_mul]

private lemma condExpMat_smul (N k : ℕ) (c : ℂ) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpMat N k (c • A) = c • condExpMat N k A := by
  simp only [condExpMat_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [smul_smul, ← normTrace_smul, Matrix.smul_mul]

/-- Bimodule property of `condExpMat` with respect to left and right multiplication by permutation
matrices. -/
theorem condExpMat_mul_permMatrix_left_right (N k : ℕ)
    (η₁ η₂ : Equiv.Perm (Fin k)) (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpMat N k (permMatrix N k η₁ * A * permMatrix N k η₂) =
      permMatrix N k η₁ * condExpMat N k A * permMatrix N k η₂ := by
  rw [condExpMat_def, condExpMat_def, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv ((Equiv.mulLeft η₁⁻¹).trans (Equiv.mulRight η₂⁻¹)) _ _ fun η ↦ ?_
  change _ = permMatrix N k η₁ * (normTrace N k (A * (permMatrix N k (η₁⁻¹ * η * η₂⁻¹))ᴴ) •
    permMatrix N k (η₁⁻¹ * η * η₂⁻¹)) * permMatrix N k η₂
  have hgrp : η₁ * (η₁⁻¹ * η * η₂⁻¹) * η₂ = η := by group
  rw [normTrace_conj_permMatrix, Matrix.mul_smul, Matrix.smul_mul, permMatrix_mul, permMatrix_mul,
    hgrp]

/-- Bimodule property of `condExpMat` over `Submodule.span ℂ (Set.range (permMatrix N k))`. -/
theorem condExpMat_bimodule (N k : ℕ)
    {B₁ B₂ : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hB₁ : B₁ ∈ Submodule.span ℂ (Set.range (permMatrix N k)))
    (hB₂ : B₂ ∈ Submodule.span ℂ (Set.range (permMatrix N k)))
    (A : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpMat N k (B₁ * A * B₂) = B₁ * condExpMat N k A * B₂ := by
  induction hB₁ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨η₁, rfl⟩ := hx
    induction hB₂ using Submodule.span_induction with
    | mem _ hy => obtain ⟨η₂, rfl⟩ := hy; exact condExpMat_mul_permMatrix_left_right N k η₁ η₂ A
    | zero => simp [condExpMat_def]
    | add _ _ _ _ hu hv => rw [Matrix.mul_add, condExpMat_add, hu, hv, Matrix.mul_add]
    | smul _ _ _ hu => rw [Matrix.mul_smul, condExpMat_smul, hu, Matrix.mul_smul]
  | zero => simp [condExpMat_def]
  | add _ _ _ _ hu hv =>
    rw [Matrix.add_mul, Matrix.add_mul, condExpMat_add, hu, hv, Matrix.add_mul, Matrix.add_mul]
  | smul _ _ _ hu =>
    rw [Matrix.smul_mul, Matrix.smul_mul, condExpMat_smul, hu, Matrix.smul_mul, Matrix.smul_mul]

/-- Entrywise integrability implies integrability of `normTrace (A ω * B)`. -/
theorem integrable_normTrace_mul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N k : ℕ} {A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ)
    (B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    Integrable (fun ω ↦ normTrace N k (A ω * B)) μ := by
  simp only [normTrace_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hA i j).mul_const _) _

/-- Entrywise integrability is preserved by right multiplication with a constant matrix. -/
theorem integrable_matrix_mul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N k : ℕ} {A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) (B : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    ∀ i j, Integrable (fun ω ↦ (A ω * B) i j) μ := fun i j ↦ by
  simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun r _ ↦ (hA i r).mul_const _

/-- Entrywise integrability is preserved by left multiplication with a constant matrix. -/
theorem integrable_const_mul_matrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N k : ℕ} (C : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    {A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) :
    ∀ i j, Integrable (fun ω ↦ (C * A ω) i j) μ := fun i j ↦ by
  simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun r _ ↦ (hA r j).const_mul _

private lemma condExpN_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N k : ℕ}
    {A B : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) μ) :
    condExpN μ N k (fun ω ↦ A ω + B ω) = condExpN μ N k A + condExpN μ N k B := by
  simp only [condExpN_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← add_smul]; congr 1; simp only [phiN_def, Matrix.add_mul, normTrace_add]
  exact integral_add (integrable_normTrace_mul_const hA _) (integrable_normTrace_mul_const hB _)

private lemma condExpN_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N k : ℕ}
    (c : ℂ) (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpN μ N k (fun ω ↦ c • A ω) = c • condExpN μ N k A := by
  simp only [condExpN_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [smul_smul]; congr 1; simp only [phiN_def, Matrix.smul_mul, normTrace_smul]
  exact integral_const_mul c _

/-- Bimodule property of `condExpN` with respect to left and right multiplication by permutation
matrices. -/
theorem condExpN_mul_permMatrix_left_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpN μ N k (fun ω ↦ permMatrix N k η₁ * A ω * permMatrix N k η₂) =
      permMatrix N k η₁ * condExpN μ N k A * permMatrix N k η₂ := by
  rw [condExpN_def, condExpN_def, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv ((Equiv.mulLeft η₁⁻¹).trans (Equiv.mulRight η₂⁻¹)) _ _ fun η ↦ ?_
  change _ = permMatrix N k η₁ * (phiN μ N k (fun ω ↦ A ω * (permMatrix N k (η₁⁻¹ * η * η₂⁻¹))ᴴ) •
    permMatrix N k (η₁⁻¹ * η * η₂⁻¹)) * permMatrix N k η₂
  have hphi : phiN μ N k (fun ω ↦ permMatrix N k η₁ * A ω * permMatrix N k η₂ *
        (permMatrix N k η)ᴴ) =
      phiN μ N k (fun ω ↦ A ω * (permMatrix N k (η₁⁻¹ * η * η₂⁻¹))ᴴ) :=
    integral_congr_ae (ae_of_all μ fun ω ↦ normTrace_conj_permMatrix N k η₁ η₂ η (A ω))
  have hgrp : η₁ * (η₁⁻¹ * η * η₂⁻¹) * η₂ = η := by group
  rw [hphi, Matrix.mul_smul, Matrix.smul_mul, permMatrix_mul, permMatrix_mul, hgrp]

/-- Bimodule property of `condExpN` over `Submodule.span ℂ (Set.range (permMatrix N k))` under
entrywise integrability. -/
theorem condExpN_bimodule {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N k : ℕ)
    {B₁ B₂ : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    (hB₁ : B₁ ∈ Submodule.span ℂ (Set.range (permMatrix N k)))
    (hB₂ : B₂ ∈ Submodule.span ℂ (Set.range (permMatrix N k)))
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (hA : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) :
    condExpN μ N k (fun ω ↦ B₁ * A ω * B₂) = B₁ * condExpN μ N k A * B₂ := by
  induction hB₁ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨η₁, rfl⟩ := hx
    have hL := integrable_const_mul_matrix (permMatrix N k η₁) hA
    induction hB₂ using Submodule.span_induction with
    | mem _ hy => obtain ⟨η₂, rfl⟩ := hy; exact condExpN_mul_permMatrix_left_right μ N k η₁ η₂ A
    | zero => simp [condExpN_def, phiN_def]
    | add u v _ _ hu hv =>
      rw [show (fun ω ↦ permMatrix N k η₁ * A ω * (u + v)) =
          fun ω ↦ permMatrix N k η₁ * A ω * u + permMatrix N k η₁ * A ω * v from
          funext fun _ ↦ Matrix.mul_add _ u v,
        condExpN_add (integrable_matrix_mul_const hL u) (integrable_matrix_mul_const hL v),
        hu, hv, Matrix.mul_add]
    | smul c u _ hu =>
      rw [show (fun ω ↦ permMatrix N k η₁ * A ω * (c • u)) =
          fun ω ↦ c • (permMatrix N k η₁ * A ω * u) from funext fun _ ↦ by simp,
        condExpN_smul, hu, Matrix.mul_smul]
  | zero => simp [condExpN_def, phiN_def]
  | add u v _ _ hu hv =>
    rw [show (fun ω ↦ (u + v) * A ω * B₂) = fun ω ↦ u * A ω * B₂ + v * A ω * B₂ from
        funext fun _ ↦ by simp [Matrix.add_mul],
      condExpN_add (integrable_matrix_mul_const (integrable_const_mul_matrix u hA) B₂)
        (integrable_matrix_mul_const (integrable_const_mul_matrix v hA) B₂),
      hu, hv, Matrix.add_mul, Matrix.add_mul]
  | smul c u _ hu =>
    rw [show (fun ω ↦ (c • u) * A ω * B₂) = fun ω ↦ c • (u * A ω * B₂) from
        funext fun _ ↦ by simp,
      condExpN_smul, hu, Matrix.smul_mul, Matrix.smul_mul]

/-- Bimodule property of `condExpCoeff` with respect to left and right multiplication by
permutation matrices. -/
theorem condExpCoeff_mul_permMatrix_left_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N k : ℕ) (η₁ η₂ : Equiv.Perm (Fin k))
    (A : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :
    condExpCoeff μ N k (fun ω ↦ permMatrix N k η₁ * A ω * permMatrix N k η₂) =
      MonoidAlgebra.single η₁ 1 * condExpCoeff μ N k A * MonoidAlgebra.single η₂ 1 := by
  rw [condExpCoeff_def, condExpCoeff_def, Finset.mul_sum, Finset.sum_mul]
  refine (Fintype.sum_equiv ((Equiv.mulLeft η₁).trans (Equiv.mulRight η₂)) _ _ fun η ↦ ?_).symm
  change MonoidAlgebra.single η₁ 1 * MonoidAlgebra.single η
      (phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ)) * MonoidAlgebra.single η₂ 1 =
    MonoidAlgebra.single (η₁ * η * η₂) (phiN μ N k (fun ω ↦
      permMatrix N k η₁ * A ω * permMatrix N k η₂ * (permMatrix N k (η₁ * η * η₂))ᴴ))
  have hphi : phiN μ N k (fun ω ↦ permMatrix N k η₁ * A ω * permMatrix N k η₂ *
        (permMatrix N k (η₁ * η * η₂))ᴴ) =
      phiN μ N k (fun ω ↦ A ω * (permMatrix N k η)ᴴ) :=
    integral_congr_ae (ae_of_all μ fun ω ↦ by
      have hc := normTrace_conj_permMatrix N k η₁ η₂ (η₁ * η * η₂) (A ω)
      have hgrp : η₁⁻¹ * (η₁ * η * η₂) * η₂⁻¹ = η := by group
      rwa [hgrp] at hc)
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hphi, one_mul, mul_one]

/-- For $d < k$, $N^d / N^k \to 0$ as $N \to \infty$. -/
theorem tendsto_natCast_pow_div_pow {d k : ℕ} (hd : d < k) :
    Tendsto (fun N : ℕ ↦ ((N : ℂ) ^ d) / ((N : ℂ) ^ k)) atTop (𝓝 0) := by
  have hrew : ∀ N : ℕ, 1 ≤ N → ((N : ℂ) ^ d) / ((N : ℂ) ^ k) = (1 : ℂ) / ((N : ℂ) ^ (k - d)) := by
    intro N hN; have hadd : d + (k - d) = k := by omega
    conv_lhs => rw [← hadd, pow_add, div_mul_eq_div_div,
      div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))]
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hrew N hN).symm⟩) ?_
  have hpow : Tendsto (fun N : ℕ ↦ ((1 : ℂ) / (N : ℂ)) ^ (k - d)) atTop (𝓝 (0 ^ (k - d))) :=
    Tendsto.pow (((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat 1)).congr fun N ↦ by simp) _
  rw [zero_pow (by omega)] at hpow; simpa [one_div, inv_pow] using hpow

/-- Asymptotic unitality of `condExpCoeff`: for probability measures `μ N`, the $\eta$-coefficient
of $\mathcal{E}_N(1)$ converges to `if η = 1 then 1 else 0` as $N \to \infty$. -/
theorem tendsto_condExpCoeff_one {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    (k : ℕ) (η : Equiv.Perm (Fin k)) :
    Tendsto (fun N ↦ (condExpCoeff (μ N) N k (fun _ ↦ 1)).coeff η)
      atTop (𝓝 (if η = 1 then 1 else 0)) := by
  have hcoeff : ∀ N ≥ 1, (condExpCoeff (μ N) N k (fun _ ↦ 1)).coeff η =
      ((N : ℂ) ^ (cycleCount η⁻¹)) / ((N : ℂ) ^ k) := fun N hN ↦ by
    rw [condExpCoeff_coeff, phiN_def]
    simp only [one_mul, permMatrix_conjTranspose, integral_const, probReal_univ, one_smul]
    exact normTrace_permMatrix N k η⁻¹
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hcoeff N hN).symm⟩) ?_
  by_cases hη : η = 1
  · subst hη; simp only [inv_one, (cycleCount_eq_iff (1 : Equiv.Perm (Fin k))).mpr rfl, ↓reduceIte]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) tendsto_const_nhds
    exact (div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega)))).symm
  · have hlt : cycleCount η⁻¹ < k := by
      have hle := cycleCount_le η⁻¹
      have hne : cycleCount η⁻¹ ≠ k := by rw [ne_eq, cycleCount_eq_iff, inv_eq_one]; exact hη
      omega
    simp only [hη, ↓reduceIte]; exact tendsto_natCast_pow_div_pow hlt

/-- Asymptotic trace preservation: if the coefficients of $\mathcal{E}_N(A_N)$ are uniformly
bounded in $N$, then $\Phi_N(\mathcal{E}_N(A_N)) - \Phi_N(A_N) \to 0$ as $N \to \infty$. -/
theorem tendsto_normTrace_condExpN_sub {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (k : ℕ)
    (A : ∀ N, Ω N → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (hbd : ∀ η : Equiv.Perm (Fin k), ∃ C : ℝ, ∀ N,
      ‖phiN (μ N) N k (fun ω ↦ A N ω * (permMatrix N k η)ᴴ)‖ ≤ C) :
    Tendsto (fun N ↦ normTrace N k (condExpN (μ N) N k (A N)) - phiN (μ N) N k (A N))
      atTop (𝓝 0) := by
  have hexpand : ∀ N : ℕ, 1 ≤ N →
      normTrace N k (condExpN (μ N) N k (A N)) - phiN (μ N) N k (A N) =
        ∑ η ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
          phiN (μ N) N k (fun ω ↦ A N ω * (permMatrix N k η)ᴴ) *
            (((N : ℂ) ^ (cycleCount η)) / ((N : ℂ) ^ k)) := fun N hN ↦ by
    rw [condExpN_def, normTrace_def, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    have hterm : ∀ η : Equiv.Perm (Fin k),
        ((N : ℂ) ^ k)⁻¹ * (phiN (μ N) N k (fun ω ↦ A N ω * (permMatrix N k η)ᴴ) *
            (permMatrix N k η).trace) =
          phiN (μ N) N k (fun ω ↦ A N ω * (permMatrix N k η)ᴴ) *
            (((N : ℂ) ^ (cycleCount η)) / ((N : ℂ) ^ k)) := fun η ↦ by
      rw [← normTrace_permMatrix N k η, normTrace_def]; ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k))),
      (cycleCount_eq_iff (1 : Equiv.Perm (Fin k))).mpr rfl,
      div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))), mul_one,
      permMatrix_one, Matrix.conjTranspose_one]
    simp only [Matrix.mul_one]; exact add_sub_cancel_left _ _
  refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hexpand N hN).symm⟩) ?_
  have hsum0 : Tendsto (fun N : ℕ ↦ ∑ η ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)),
      phiN (μ N) N k (fun ω ↦ A N ω * (permMatrix N k η)ᴴ) *
        (((N : ℂ) ^ (cycleCount η)) / ((N : ℂ) ^ k)))
      atTop (𝓝 (∑ _η ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), (0 : ℂ))) := by
    refine tendsto_finsetSum _ fun η hη ↦ ?_
    obtain ⟨C, hC⟩ := hbd η
    have hlt : cycleCount η < k := by
      have hle := cycleCount_le η
      have hne : cycleCount η ≠ k := by
        rw [ne_eq, cycleCount_eq_iff]; exact (Finset.mem_erase.mp hη).1
      omega
    have hlim0 := (tendsto_natCast_pow_div_pow hlt).norm
    rw [norm_zero] at hlim0; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun N : ℕ ↦ C * ‖((N : ℂ) ^ cycleCount η) / ((N : ℂ) ^ k)‖)
      (fun N : ℕ ↦ (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hC N) (norm_nonneg _))) ?_
    simpa using (tendsto_const_nhds (x := C)).mul hlim0
  simpa using hsum0

/-- Left/right action of permutation matrices on a tensor flattening shifts $\sigma$ by
$(\eta \sqcup \eta')$ on the left:
$U_{N,\eta} M_\sigma U_{N,\eta'}^* = M_{(\eta \sqcup \eta')\sigma}$. -/
theorem permMatrix_mul_flattening_mul_conjTranspose {N k : ℕ}
    (M : (Fin (2 * k) → Fin N) → ℂ) (σ : Equiv.Perm (Fin (2 * k)))
    (η η' : Equiv.Perm (Fin k)) :
    permMatrix N k η * flattening M σ * (permMatrix N k η')ᴴ =
      flattening M (permGluing η η' * σ) := by
  classical
  ext i j; rw [Matrix.mul_apply, permMatrix_conjTranspose]
  have hright : ∀ x : Fin k → Fin N,
      (permMatrix N k η * flattening M σ) i x = flattening M σ (i ∘ η) x := fun x ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i ∘ η) (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
    simp
  simp_rw [hright, permMatrix_apply]
  have hsum : (∑ x : Fin k → Fin N,
      flattening M σ (i ∘ η) x * (if x ∘ ⇑η'⁻¹ = j then (1 : ℂ) else 0)) =
      flattening M σ (i ∘ η) (j ∘ η') := by
    rw [Finset.sum_eq_single (j ∘ η') (fun x _ hx ↦ by
        rw [ite_eq_right (fun h ↦ hx (by funext r; simpa using congr_fun h (η' r))), mul_zero])
      (by simp), ite_eq_left (by funext r; simp : (j ∘ ⇑η') ∘ ⇑η'⁻¹ = j), mul_one]
  rw [hsum, flattening_apply, flattening_apply]; congr 1; funext r
  simp only [Function.comp_apply, Equiv.Perm.coe_mul]
  rw [← Function.comp_apply (f := joinIdx i j) (g := permGluing η η'), joinIdx_comp_permGluing]

/-- Adjoint action of permutation matrices on a tensor flattening:
$U_{N,\eta} M_\sigma^* U_{N,\eta'}^* = M_{(\eta' \sqcup \eta)\sigma}^*$. -/
theorem permMatrix_mul_flattening_conjTranspose_mul_conjTranspose {N k : ℕ}
    (M : (Fin (2 * k) → Fin N) → ℂ) (σ : Equiv.Perm (Fin (2 * k)))
    (η η' : Equiv.Perm (Fin k)) :
    permMatrix N k η * (flattening M σ)ᴴ * (permMatrix N k η')ᴴ =
      (flattening M (permGluing η' η * σ))ᴴ := by
  have h := congrArg Matrix.conjTranspose (permMatrix_mul_flattening_mul_conjTranspose M σ η' η)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using h

end CondExpProperties

end Papers.arxiv_2307_11439
