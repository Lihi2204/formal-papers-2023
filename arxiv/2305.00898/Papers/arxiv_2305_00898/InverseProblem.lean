module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. P. Duggal, "On strict isometric and
   strict symmetric commuting $d$-tuples of Banach space operators", arXiv:2305.00898,
   https://arxiv.org/abs/2305.00898. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00898.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The Inverse Problem for Tensor Products of $m$-Isometric and $m$-Symmetric Tuples

This module formalizes Section 4 of B. P. Duggal, *"On strict isometric and strict symmetric
commuting $d$-tuples of Banach space operators"* (`arXiv:2305.00898`), proved completely under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00898.tensorEnd_splitting`: general algebraic splitting theorem (Paul–Gu
  2017, Theorem 1.1) for arbitrary linear endomorphisms on a nontrivial $\mathbb{C}$-algebra.
- `Papers.arxiv_2305_00898.tensorEnd_splitting_strict`: strict version of the algebraic
  splitting theorem.
- `Papers.arxiv_2305_00898.proposition_4_1`: Proposition 4.1 (Paul–Gu 2017, Theorem 1.1) for
  single Banach space operators.
- `Papers.arxiv_2305_00898.theorem_4_2`, `Papers.arxiv_2305_00898.theorem_4_2_nonstrict`:
  Theorem 4.2 and its non-strict remark for tensor products of $d$-tuples.
- `Papers.arxiv_2305_00898.proposition_4_3`: Proposition 4.3 (Banach space analogue of
  Paul–Gu 2017, Theorem 1.2) for $m$-symmetric tensor products with invertible left factors.
- `Papers.arxiv_2305_00898.proposition_4_4`, `Papers.arxiv_2305_00898.proposition_4_4_sum`:
  Proposition 4.4 (strict $m$-symmetric tensor products, both predicate and explicit-sum forms).
- `Papers.arxiv_2305_00898.theorem_4_5`, `Papers.arxiv_2305_00898.theorem_4_5_nonstrict`:
  Theorem 4.5 for strict $m$-symmetric tensor products of invertible $d$-tuples.
- `Papers.arxiv_2305_00898.remark_4_6_power_expansion`,
  `Papers.arxiv_2305_00898.remark_4_6_left_right_invertible`,
  `Papers.arxiv_2305_00898.remark_4_6_isUnit_of_leftInv_rightInv`,
  `Papers.arxiv_2305_00898.remark_4_6_tensor_isUnit`: valid algebraic identities and
  invertibility results from Remark 4.6.
- `Papers.arxiv_2305_00898.remark_4_6_counterexample`,
  `Papers.arxiv_2305_00898.remark_4_6_disproof`: explicit counterexample on $\ell^2(\mathbb{N})$
  refuting the false asymptotic reduction at the end of Remark 4.6 (`main.tex` lines 690–698).
-/

public section

namespace Papers.arxiv_2305_00898

open scoped TensorProduct
open Finset

/-! ### Private Linear-Algebraic Infrastructure for the Splitting Theorem -/

section SplittingInfrastructure

private def tensorEval {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (Φ Ψ : 𝒜 →ₗ[ℂ] ℂ) : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] ℂ :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℂ (fun x y => Φ x * Ψ y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm])

private lemma tensorEval_tmul {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (Φ Ψ : 𝒜 →ₗ[ℂ] ℂ) (x y : 𝒜) :
    tensorEval Φ Ψ (x ⊗ₜ[ℂ] y) = Φ x * Ψ y := by
  simp [tensorEval]

private lemma exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual ℂ V, φ v = 1 := by
  have hnot : v ∉ (⊥ : Submodule ℂ V) := by
    simpa [Submodule.mem_bot] using hv
  obtain ⟨φ, _, hφv⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℂ V) →ₗ[ℂ] ℂ) hnot 1
  exact ⟨φ, hφv⟩

private lemma tmul_ne_zero_of_ne_zero {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    {x y : 𝒜} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_dual_apply_eq_one hx
  obtain ⟨Ψ, hΨ⟩ := exists_dual_apply_eq_one hy
  intro hzero
  have h := congrArg (tensorEval Φ Ψ) hzero
  rw [tensorEval_tmul, hΦ, hΨ, map_zero, mul_one] at h
  exact one_ne_zero h

private lemma tensorMap_pow_tmul {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) (x y : 𝒜) (j : ℕ) :
    ((TensorProduct.map E₁ E₂) ^ j) (x ⊗ₜ[ℂ] y) = ((E₁ ^ j) x) ⊗ₜ[ℂ] ((E₂ ^ j) y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, ih, TensorProduct.map_tmul]

private lemma one_sub_tensorMap_pow_tmul {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) (m : ℕ) (x y : 𝒜) :
    ((1 - TensorProduct.map E₁ E₂) ^ m) (x ⊗ₜ[ℂ] y) =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (((E₁ ^ j) x) ⊗ₜ[ℂ] ((E₂ ^ j) y))) := by
  have hcomm : Commute (-TensorProduct.map E₁ E₂) (1 : Module.End ℂ (𝒜 ⊗[ℂ] 𝒜)) :=
    Commute.one_right _
  have hpow : (1 - TensorProduct.map E₁ E₂) ^ m =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (TensorProduct.map E₁ E₂) ^ j) := by
    rw [sub_eq_neg_add, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-TensorProduct.map E₁ E₂) ^ j =
        (-1 : ℂ) ^ j • (TensorProduct.map E₁ E₂) ^ j := by
      rw [← neg_one_smul ℂ (TensorProduct.map E₁ E₂), smul_pow]
    rw [one_pow, mul_one, hneg, ← nsmul_eq_mul', smul_comm]
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma end_pow_apply_eq_zero_of_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {v : V} {m t : ℕ} (hm : (T ^ m) v = 0) (hmt : m ≤ t) :
    (T ^ t) v = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmt
  rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_zero]

private lemma linearIndependent_of_forall_notMem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (u : ℕ → V) : ∀ n : ℕ, u 0 ≠ 0 →
      (∀ p : ℕ, 1 ≤ p → p ≤ n →
        u p ∉ Submodule.span ℂ (Set.range fun j : Fin p => u j)) →
      LinearIndependent ℂ (fun j : Fin (n + 1) => u j)
  | 0, h0, _ => by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right h0
  | n + 1, h0, h => by
    have ih : LinearIndependent ℂ (fun j : Fin (n + 1) => u j) :=
      linearIndependent_of_forall_notMem_span u n h0 fun p hp1 hpn =>
        h p hp1 (Nat.le_succ_of_le hpn)
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hlast : g (Fin.last (n + 1)) = 0 := by
      by_contra hne
      have hu : u (n + 1) =
          ∑ j : Fin (n + 1), (-(g (Fin.last (n + 1)))⁻¹ * g j.castSucc) • u j := by
        have h1 : g (Fin.last (n + 1)) • u (n + 1) =
            -(∑ j : Fin (n + 1), g j.castSucc • u j) := eq_neg_of_add_eq_zero_right hg
        have h2 := congrArg ((g (Fin.last (n + 1)))⁻¹ • ·) h1
        rw [inv_smul_smul₀ hne, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, neg_mul, neg_smul]
      have hmem : u (n + 1) ∈ Submodule.span ℂ (Set.range fun j : Fin (n + 1) => u j) := by
        rw [hu]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨j, rfl⟩
      exact h (n + 1) (by omega) le_rfl hmem
    rw [hlast, zero_smul, add_zero] at hg
    have hprev := ih (fun j => g j.castSucc) hg
    intro i
    refine Fin.lastCases hlast (fun j => hprev j) i

private lemma not_linearIndependent_left {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (u v : ℕ → 𝒜) {m : ℕ} (hv0 : v 0 ≠ 0)
    (h0 : ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (u j ⊗ₜ[ℂ] v j)) = 0) :
    ¬ LinearIndependent ℂ (fun j : Fin (m + 1) => u j) := by
  intro hlin
  let p : Submodule ℂ 𝒜 := Submodule.span ℂ (Set.range fun j : Fin m => u (j + 1))
  have hu0_notMem : u 0 ∉ p := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f, hf⟩ := hmem
    let g : Fin (m + 1) → ℂ := Fin.cons (-1 : ℂ) f
    have hsum : ∑ j : Fin (m + 1), g j • u j = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [g, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, neg_one_smul]
      rw [hf, neg_add_cancel]
    have hg0 := Fintype.linearIndependent_iff.mp hlin g hsum 0
    simp [g] at hg0
  obtain ⟨Φ, hΦp, hΦ0⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℂ] ℂ) hu0_notMem 1
  obtain ⟨Ψ, hΨ0⟩ := exists_dual_apply_eq_one hv0
  have hΦ_pos : ∀ j : ℕ, 1 ≤ j → j ≤ m → Φ (u j) = 0 := by
    intro j hj1 hjm
    let idx : Fin m := ⟨j - 1, by omega⟩
    have hmem : u j ∈ p := Submodule.subset_span ⟨idx, by simp [idx]; congr 1; omega⟩
    have h := LinearMap.congr_fun hΦp ⟨u j, hmem⟩
    simpa using h
  have happly := congrArg (tensorEval Φ Ψ) h0
  rw [map_zero, map_sum, Finset.sum_range_succ'] at happly
  have hrest : ∑ k ∈ range m,
      tensorEval Φ Ψ
        ((-1 : ℂ) ^ (k + 1) • ((m.choose (k + 1) : ℕ) • (u (k + 1) ⊗ₜ[ℂ] v (k + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rw [map_smul, map_nsmul, tensorEval_tmul, hΦ_pos (k + 1) (by omega) (by omega), zero_mul,
      smul_zero, smul_zero]
  rw [hrest, zero_add] at happly
  simp only [pow_zero, one_smul, Nat.choose_zero_right, tensorEval_tmul, hΦ0, hΨ0,
    mul_one] at happly
  exact one_ne_zero happly

private lemma not_linearIndependent_right {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    (u v : ℕ → 𝒜) {m : ℕ} (hu0 : u 0 ≠ 0)
    (h0 : ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (u j ⊗ₜ[ℂ] v j)) = 0) :
    ¬ LinearIndependent ℂ (fun j : Fin (m + 1) => v j) := by
  have h0' : ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (v j ⊗ₜ[ℂ] u j)) = 0 := by
    have h := congrArg (TensorProduct.comm ℂ 𝒜 𝒜) h0
    simpa [map_sum, map_smul, map_nsmul] using h
  exact not_linearIndependent_left v u hu0 h0'

private lemma exists_invariant_cyclic_subspace {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    (E : Module.End ℂ 𝒜) {m : ℕ}
    (hdep : ¬ LinearIndependent ℂ (fun j : Fin (m + 1) => (E ^ (j : ℕ)) 1)) :
    ∃ (p : ℕ), 1 ≤ p ∧ p ≤ m ∧
      (E ^ p) 1 ∈ Submodule.span ℂ (Set.range fun j : Fin p => (E ^ (j : ℕ)) 1) := by
  by_contra h
  push Not at h
  exact hdep (linearIndependent_of_forall_notMem_span (fun j => (E ^ j) 1) m one_ne_zero h)

private lemma restrict_pow_coe {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
    {E : Module.End ℂ 𝒜} {U : Submodule ℂ 𝒜} (hU : ∀ x ∈ U, E x ∈ U)
    (u : U) (j : ℕ) :
    (((E.restrict hU) ^ j) u : 𝒜) = (E ^ j) (u : 𝒜) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change E (((E.restrict hU) ^ j) u : 𝒜) = E ((E ^ j) (u : 𝒜))
    rw [ih]

private lemma dualMap_sub_smul_pow_apply {U : Type*} [AddCommGroup U] [Module ℂ U]
    (T : Module.End ℂ U) (c : ℂ) (k : ℕ) (φ : Module.Dual ℂ U) (u : U) :
    (((T.dualMap - c • (1 : Module.End ℂ (Module.Dual ℂ U))) ^ k) φ) u =
      φ (((T - c • (1 : Module.End ℂ U)) ^ k) u) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp [LinearMap.dualMap_apply]

private lemma hasEigenvalue_of_maxGenEigenspace_ne_bot {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f : Module.End ℂ W} {lam : ℂ} (hne : f.maxGenEigenspace lam ≠ ⊥) :
    f.HasEigenvalue lam := by
  classical
  have hex_w : ∃ w ∈ f.maxGenEigenspace lam, w ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    rw [eq_bot_iff]
    intro w hw
    exact (Submodule.mem_bot ℂ).mpr (h w hw)
  obtain ⟨w, hw_mem, hw_ne⟩ := hex_w
  rw [Module.End.mem_maxGenEigenspace] at hw_mem
  let k := Nat.find hw_mem
  have hk_zero : ((f - lam • (1 : Module.End ℂ W)) ^ k) w = 0 := Nat.find_spec hw_mem
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_apply_eq_self] at hk_zero
    exact hw_ne hk_zero
  let v := ((f - lam • (1 : Module.End ℂ W)) ^ (k - 1)) w
  have hv_ne : v ≠ 0 := Nat.find_min hw_mem (by omega)
  have hv_eig : f v = lam • v := by
    have hstep : (f - lam • (1 : Module.End ℂ W)) v = 0 := by
      change (f - lam • (1 : Module.End ℂ W))
        (((f - lam • (1 : Module.End ℂ W)) ^ (k - 1)) w) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hk_pos]
      exact hk_zero
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hstep
    exact hstep
  have hv_mem : v ∈ f.eigenspace lam := Module.End.mem_eigenspace_iff.mpr hv_eig
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hv_mem, hv_ne⟩

private lemma exists_pow_sub_smul_eq_zero_of_unique_eigenvalue
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : Module.End ℂ W) (α : ℂ) (huniq : ∀ lam : ℂ, f.HasEigenvalue lam → lam = α) :
    ∃ K : ℕ, (f - α • (1 : Module.End ℂ W)) ^ K = 0 := by
  have htop : f.maxGenEigenspace α = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun lam => ?_
    by_cases hlam : lam = α
    · subst hlam; exact le_rfl
    · have hbot : f.maxGenEigenspace lam = ⊥ := by
        by_contra hne
        exact hlam (huniq lam (hasEigenvalue_of_maxGenEigenspace_ne_bot hne))
      rw [hbot]
      exact bot_le
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at htop
  refine ⟨Module.finrank ℂ W, ?_⟩
  ext w
  simp only [LinearMap.zero_apply]
  have hw : w ∈ f.genEigenspace α (Module.finrank ℂ W) := by
    rw [htop]
    trivial
  obtain ⟨l, hl, hker⟩ := Module.End.mem_genEigenspace.mp hw
  have hle : l ≤ Module.finrank ℂ W := by exact_mod_cast hl
  exact end_pow_apply_eq_zero_of_le (LinearMap.mem_ker.mp hker) hle

private lemma one_sub_tensorMap_binomial_split {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    ((1 - TensorProduct.map E₁ E₂) ^ n) (1 ⊗ₜ[ℂ] 1) =
      ∑ j ∈ range (n + 1),
        (n.choose j : ℕ) •
          (((((c⁻¹ • E₁) ^ (n - j)) (((1 - c⁻¹ • E₁) ^ j) 1)) ⊗ₜ[ℂ]
            (((1 - c • E₂) ^ (n - j)) 1))) := by
  let E₁' : Module.End ℂ 𝒜 := c⁻¹ • E₁
  let E₂' : Module.End ℂ 𝒜 := c • E₂
  let A : Module.End ℂ (𝒜 ⊗[ℂ] 𝒜) := TensorProduct.map E₁' (1 - E₂')
  let B : Module.End ℂ (𝒜 ⊗[ℂ] 𝒜) := TensorProduct.map (1 - E₁') 1
  have hmap_eq : TensorProduct.map E₁' E₂' = TensorProduct.map E₁ E₂ := by
    apply TensorProduct.ext'
    intro x y
    simp only [E₁', E₂', TensorProduct.map_tmul, LinearMap.smul_apply, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hsplit : (1 : Module.End ℂ (𝒜 ⊗[ℂ] 𝒜)) - TensorProduct.map E₁ E₂ = B + A := by
    rw [← hmap_eq]
    apply TensorProduct.ext'
    intro x y
    simp only [A, B, LinearMap.sub_apply, LinearMap.add_apply, one_apply_eq_self,
      TensorProduct.map_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  have hcomm : Commute B A := by
    have hE₁ : Commute (1 - E₁') E₁' :=
      (Commute.one_left E₁').sub_left (Commute.refl E₁')
    apply TensorProduct.ext'
    intro x y
    simp only [A, B, mul_apply_eq_comp, TensorProduct.map_tmul, one_apply_eq_self]
    have hx : ((1 - E₁') * E₁') x = (E₁' * (1 - E₁')) x := by rw [hE₁.eq]
    simp only [mul_apply_eq_comp] at hx
    rw [hx]
  have hpow : (1 - TensorProduct.map E₁ E₂) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : ℕ) • (B ^ j * A ^ (n - j)) := by
    rw [hsplit, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul']
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  have hA : (A ^ (n - j)) (1 ⊗ₜ[ℂ] 1) =
      ((E₁' ^ (n - j)) 1) ⊗ₜ[ℂ] (((1 - E₂') ^ (n - j)) 1) :=
    tensorMap_pow_tmul E₁' (1 - E₂') 1 1 (n - j)
  have hB : (B ^ j) (((E₁' ^ (n - j)) 1) ⊗ₜ[ℂ] (((1 - E₂') ^ (n - j)) 1)) =
      (((1 - E₁') ^ j) ((E₁' ^ (n - j)) 1)) ⊗ₜ[ℂ] (((1 - E₂') ^ (n - j)) 1) := by
    rw [tensorMap_pow_tmul, one_pow, one_apply_eq_self]
  rw [hA, hB]
  have hcomm_j : Commute ((1 - E₁') ^ j) (E₁' ^ (n - j)) :=
    ((Commute.one_left E₁').sub_left (Commute.refl E₁')).pow_left j |>.pow_right (n - j)
  have hswap : ((1 - E₁') ^ j) ((E₁' ^ (n - j)) 1) =
      (E₁' ^ (n - j)) (((1 - E₁') ^ j) 1) := by
    change (((1 - E₁') ^ j) * (E₁' ^ (n - j))) 1 = ((E₁' ^ (n - j)) * ((1 - E₁') ^ j)) 1
    rw [hcomm_j.eq]
  rw [hswap]

private lemma end_pow_fix_of_one_sub_pow_succ_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {E : Module.End ℂ V} {v : V} {k : ℕ} (h : ((1 - E) ^ (k + 1)) v = 0) (t : ℕ) :
    (E ^ t) (((1 - E) ^ k) v) = ((1 - E) ^ k) v := by
  have h1 : E (((1 - E) ^ k) v) = ((1 - E) ^ k) v := by
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h
    exact h.symm
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', mul_apply_eq_comp, ih, h1]

private lemma tensorEnd_splitting_core {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) {m : ℕ} (_hm : 1 ≤ m)
    (h0 : ((1 - TensorProduct.map E₁ E₂) ^ m) (1 ⊗ₜ[ℂ] 1) = 0) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ - 1 ≤ m ∧ c ≠ 0 ∧
      ((1 - c⁻¹ • E₁) ^ m₁) 1 = 0 ∧
      ((1 - c⁻¹ • E₁) ^ (m₁ - 1)) 1 ≠ 0 ∧
      ((1 - c • E₂) ^ m₂) 1 = 0 ∧
      ((1 - c • E₂) ^ (m₂ - 1)) 1 ≠ 0 ∧
      ((1 - TensorProduct.map E₁ E₂) ^ (m₁ + m₂ - 1)) (1 ⊗ₜ[ℂ] 1) = 0 := by
  classical
  have hsum0 : ∑ j ∈ range (m + 1),
      (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (((E₁ ^ j) 1) ⊗ₜ[ℂ] ((E₂ ^ j) 1))) = 0 := by
    rw [← one_sub_tensorMap_pow_tmul]
    exact h0
  have hdep₁ : ¬ LinearIndependent ℂ (fun j : Fin (m + 1) => (E₁ ^ (j : ℕ)) 1) :=
    not_linearIndependent_left (fun j => (E₁ ^ j) 1) (fun j => (E₂ ^ j) 1) one_ne_zero hsum0
  have hdep₂ : ¬ LinearIndependent ℂ (fun j : Fin (m + 1) => (E₂ ^ (j : ℕ)) 1) :=
    not_linearIndependent_right (fun j => (E₁ ^ j) 1) (fun j => (E₂ ^ j) 1) one_ne_zero hsum0
  obtain ⟨p, hp1, _, hp_mem⟩ := exists_invariant_cyclic_subspace E₁ hdep₁
  obtain ⟨q, hq1, _, hq_mem⟩ := exists_invariant_cyclic_subspace E₂ hdep₂
  let U : Submodule ℂ 𝒜 := Submodule.span ℂ (Set.range fun j : Fin p => (E₁ ^ (j : ℕ)) 1)
  let V : Submodule ℂ 𝒜 := Submodule.span ℂ (Set.range fun j : Fin q => (E₂ ^ (j : ℕ)) 1)
  have hU_fin : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h1U : (1 : 𝒜) ∈ U := Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
  have h1V : (1 : 𝒜) ∈ V := Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩
  have hU_inv : ∀ x ∈ U, E₁ x ∈ U := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => E₁ y ∈ U) ?_ (by simp)
      (fun a b _ _ ha hb => by simpa [map_add] using U.add_mem ha hb)
      (fun r a _ ha => by simpa [map_smul] using U.smul_mem r ha) hx
    rintro y ⟨j, rfl⟩
    have hpow : E₁ ((E₁ ^ (j : ℕ)) 1) = (E₁ ^ ((j : ℕ) + 1)) 1 := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    by_cases hlt : (j : ℕ) + 1 < p
    · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hlt⟩, rfl⟩
    · have heq : (j : ℕ) + 1 = p := by omega
      rw [heq]
      exact hp_mem
  have hV_inv : ∀ y ∈ V, E₂ y ∈ V := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ => E₂ z ∈ V) ?_ (by simp)
      (fun a b _ _ ha hb => by simpa [map_add] using V.add_mem ha hb)
      (fun r a _ ha => by simpa [map_smul] using V.smul_mem r ha) hy
    rintro z ⟨j, rfl⟩
    have hpow : E₂ ((E₂ ^ (j : ℕ)) 1) = (E₂ ^ ((j : ℕ) + 1)) 1 := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    by_cases hlt : (j : ℕ) + 1 < q
    · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, hlt⟩, rfl⟩
    · have heq : (j : ℕ) + 1 = q := by omega
      rw [heq]
      exact hq_mem
  let T₁ : Module.End ℂ U := E₁.restrict hU_inv
  let T₂ : Module.End ℂ V := E₂.restrict hV_inv
  let T₁' : Module.End ℂ (Module.Dual ℂ U) := T₁.dualMap
  let T₂' : Module.End ℂ (Module.Dual ℂ V) := T₂.dualMap
  let u₀ : U := ⟨1, h1U⟩
  let v₀ : V := ⟨1, h1V⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  have hDualU_nontriv : Nontrivial (Module.Dual ℂ U) := by
    obtain ⟨φ, hφ⟩ := exists_dual_apply_eq_one hu₀_ne
    exact ⟨⟨φ, 0, fun h => one_ne_zero (by rw [← hφ, h]; rfl)⟩⟩
  have hDualV_nontriv : Nontrivial (Module.Dual ℂ V) := by
    obtain ⟨ψ, hψ⟩ := exists_dual_apply_eq_one hv₀_ne
    exact ⟨⟨ψ, 0, fun h => one_ne_zero (by rw [← hψ, h]; rfl)⟩⟩
  have heig_prod : ∀ lam mu : ℂ,
      T₁'.HasEigenvalue lam → T₂'.HasEigenvalue mu → lam * mu = 1 := by
    intro lam mu hlam hmu
    obtain ⟨φ, hφ_eig, hφ_ne⟩ := hlam.exists_hasEigenvector
    obtain ⟨ψ, hψ_eig, hψ_ne⟩ := hmu.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hφ_eig hψ_eig
    have hφ_pow : ∀ j : ℕ, φ ((T₁ ^ j) u₀) = lam ^ j * φ u₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp]
        have hstep : φ (T₁ ((T₁ ^ j) u₀)) = lam * φ ((T₁ ^ j) u₀) := by
          have h := LinearMap.congr_fun hφ_eig ((T₁ ^ j) u₀)
          simpa [T₁', LinearMap.dualMap_apply, smul_eq_mul] using h
        rw [hstep, ih, pow_succ', mul_assoc]
    have hψ_pow : ∀ j : ℕ, ψ ((T₂ ^ j) v₀) = mu ^ j * ψ v₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp]
        have hstep : ψ (T₂ ((T₂ ^ j) v₀)) = mu * ψ ((T₂ ^ j) v₀) := by
          have h := LinearMap.congr_fun hψ_eig ((T₂ ^ j) v₀)
          simpa [T₂', LinearMap.dualMap_apply, smul_eq_mul] using h
        rw [hstep, ih, pow_succ', mul_assoc]
    have hφu₀_ne : φ u₀ ≠ 0 := by
      intro hz
      apply hφ_ne
      ext ⟨x, hx⟩
      simp only [LinearMap.zero_apply]
      refine Submodule.span_induction
        (p := fun y (hy : y ∈ U) => φ ⟨y, hy⟩ = 0) ?_ (map_zero φ)
        (fun a b ha hb iha ihb => by
          change φ (⟨a, ha⟩ + ⟨b, hb⟩) = 0
          rw [map_add, iha, ihb, add_zero])
        (fun r a ha iha => by
          change φ (r • ⟨a, ha⟩) = 0
          rw [map_smul, iha, smul_zero]) hx
      rintro y ⟨j, rfl⟩
      have hcoe : ((T₁ ^ (j : ℕ)) u₀ : 𝒜) = (E₁ ^ (j : ℕ)) 1 := restrict_pow_coe hU_inv u₀ j
      have hsub : (⟨(E₁ ^ (j : ℕ)) 1, Submodule.subset_span ⟨j, rfl⟩⟩ : U) = (T₁ ^ (j : ℕ)) u₀ :=
        Subtype.ext hcoe.symm
      rw [hsub, hφ_pow, hz, mul_zero]
    have hψv₀_ne : ψ v₀ ≠ 0 := by
      intro hz
      apply hψ_ne
      ext ⟨y, hy⟩
      simp only [LinearMap.zero_apply]
      refine Submodule.span_induction
        (p := fun z (hz' : z ∈ V) => ψ ⟨z, hz'⟩ = 0) ?_ (map_zero ψ)
        (fun a b ha hb iha ihb => by
          change ψ (⟨a, ha⟩ + ⟨b, hb⟩) = 0
          rw [map_add, iha, ihb, add_zero])
        (fun r a ha iha => by
          change ψ (r • ⟨a, ha⟩) = 0
          rw [map_smul, iha, smul_zero]) hy
      rintro z ⟨j, rfl⟩
      have hcoe : ((T₂ ^ (j : ℕ)) v₀ : 𝒜) = (E₂ ^ (j : ℕ)) 1 := restrict_pow_coe hV_inv v₀ j
      have hsub : (⟨(E₂ ^ (j : ℕ)) 1, Submodule.subset_span ⟨j, rfl⟩⟩ : V) = (T₂ ^ (j : ℕ)) v₀ :=
        Subtype.ext hcoe.symm
      rw [hsub, hψ_pow, hz, mul_zero]
    obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend ψ
    have hΦ_eval : ∀ j : ℕ, Φ ((E₁ ^ j) 1) = lam ^ j * φ u₀ := by
      intro j
      rw [← restrict_pow_coe hU_inv u₀ j]
      have h := LinearMap.congr_fun hΦ ((T₁ ^ j) u₀)
      simpa using h.trans (hφ_pow j)
    have hΨ_eval : ∀ j : ℕ, Ψ ((E₂ ^ j) 1) = mu ^ j * ψ v₀ := by
      intro j
      rw [← restrict_pow_coe hV_inv v₀ j]
      have h := LinearMap.congr_fun hΨ ((T₂ ^ j) v₀)
      simpa using h.trans (hψ_pow j)
    have happly := congrArg (tensorEval Φ Ψ) hsum0
    rw [map_zero, map_sum] at happly
    have hfactor : (-(lam * mu) + 1) ^ m * (φ u₀ * ψ v₀) = 0 := by
      rw [add_pow, Finset.sum_mul]
      rw [← happly]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_nsmul, tensorEval_tmul, hΦ_eval, hΨ_eval]
      simp only [smul_eq_mul, nsmul_eq_mul, one_pow, mul_one]
      have hpow_neg : (-(lam * mu)) ^ j = (-1 : ℂ) ^ j * lam ^ j * mu ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_assoc]
      rw [hpow_neg]
      ring
    have hpow0 : (-(lam * mu) + 1) ^ m = 0 :=
      (mul_eq_zero.mp hfactor).resolve_right (mul_ne_zero hφu₀_ne hψv₀_ne)
    have hlin0 : -(lam * mu) + 1 = 0 := eq_zero_of_pow_eq_zero hpow0
    linear_combination -hlin0
  obtain ⟨c, hc_eig⟩ := Module.End.exists_eigenvalue T₁'
  obtain ⟨μ₀, hμ₀_eig⟩ := Module.End.exists_eigenvalue T₂'
  have hcμ₀ : c * μ₀ = 1 := heig_prod c μ₀ hc_eig hμ₀_eig
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one hcμ₀
  have hμ₀_ne : μ₀ ≠ 0 := right_ne_zero_of_mul_eq_one hcμ₀
  have hμ₀_eq : μ₀ = c⁻¹ := by
    calc μ₀ = c⁻¹ * (c * μ₀) := by rw [inv_mul_cancel_left₀ hc_ne]
      _ = c⁻¹ := by rw [hcμ₀, mul_one]
  have huniq₁ : ∀ lam : ℂ, T₁'.HasEigenvalue lam → lam = c := by
    intro lam hlam
    have h1 := heig_prod lam μ₀ hlam hμ₀_eig
    exact mul_right_cancel₀ hμ₀_ne (h1.trans hcμ₀.symm)
  have huniq₂ : ∀ mu : ℂ, T₂'.HasEigenvalue mu → mu = c⁻¹ := by
    intro mu hmu
    have h1 := heig_prod c mu hc_eig hmu
    rw [← hμ₀_eq]
    exact mul_left_cancel₀ hc_ne (h1.trans hcμ₀.symm)
  obtain ⟨K₁, hK₁⟩ := exists_pow_sub_smul_eq_zero_of_unique_eigenvalue T₁' c huniq₁
  obtain ⟨K₂, hK₂⟩ := exists_pow_sub_smul_eq_zero_of_unique_eigenvalue T₂' c⁻¹ huniq₂
  have hnil₁ : ((1 - c⁻¹ • E₁) ^ K₁) 1 = 0 := by
    have hT₁_nil : ((T₁ - c • (1 : Module.End ℂ U)) ^ K₁) u₀ = 0 := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := exists_dual_apply_eq_one hne
      have h0' := LinearMap.congr_fun (LinearMap.congr_fun hK₁ φ) u₀
      rw [dualMap_sub_smul_pow_apply, hφ] at h0'
      exact one_ne_zero h0'
    have hscale : (1 : Module.End ℂ U) - c⁻¹ • T₁ = (-c⁻¹) • (T₁ - c • (1 : Module.End ℂ U)) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc_ne, neg_smul, neg_smul, one_smul,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hT₁' : (((1 : Module.End ℂ U) - c⁻¹ • T₁) ^ K₁) u₀ = 0 := by
      rw [hscale, smul_pow, LinearMap.smul_apply, hT₁_nil, smul_zero]
    have hU_inv' : ∀ x ∈ U, ((1 : Module.End ℂ 𝒜) - c⁻¹ • E₁) x ∈ U := fun x hx =>
      U.sub_mem hx (U.smul_mem c⁻¹ (hU_inv x hx))
    have hres_eq : ((1 : Module.End ℂ 𝒜) - c⁻¹ • E₁).restrict hU_inv' =
        (1 : Module.End ℂ U) - c⁻¹ • T₁ := by
      ext ⟨x, hx⟩; rfl
    have hcoe := restrict_pow_coe hU_inv' u₀ K₁
    rw [hres_eq, hT₁'] at hcoe
    exact hcoe.symm
  have hnil₂ : ((1 - c • E₂) ^ K₂) 1 = 0 := by
    have hT₂_nil : ((T₂ - c⁻¹ • (1 : Module.End ℂ V)) ^ K₂) v₀ = 0 := by
      by_contra hne
      obtain ⟨ψ, hψ⟩ := exists_dual_apply_eq_one hne
      have h0' := LinearMap.congr_fun (LinearMap.congr_fun hK₂ ψ) v₀
      rw [dualMap_sub_smul_pow_apply, hψ] at h0'
      exact one_ne_zero h0'
    have hscale : (1 : Module.End ℂ V) - c • T₂ = (-c) • (T₂ - c⁻¹ • (1 : Module.End ℂ V)) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc_ne, neg_smul, neg_smul, one_smul,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    have hT₂' : (((1 : Module.End ℂ V) - c • T₂) ^ K₂) v₀ = 0 := by
      rw [hscale, smul_pow, LinearMap.smul_apply, hT₂_nil, smul_zero]
    have hV_inv' : ∀ y ∈ V, ((1 : Module.End ℂ 𝒜) - c • E₂) y ∈ V := fun y hy =>
      V.sub_mem hy (V.smul_mem c (hV_inv y hy))
    have hres_eq : ((1 : Module.End ℂ 𝒜) - c • E₂).restrict hV_inv' =
        (1 : Module.End ℂ V) - c • T₂ := by
      ext ⟨y, hy⟩; rfl
    have hcoe := restrict_pow_coe hV_inv' v₀ K₂
    rw [hres_eq, hT₂'] at hcoe
    exact hcoe.symm
  have hex₁ : ∃ k : ℕ, ((1 - c⁻¹ • E₁) ^ k) 1 = 0 := ⟨K₁, hnil₁⟩
  have hex₂ : ∃ k : ℕ, ((1 - c • E₂) ^ k) 1 = 0 := ⟨K₂, hnil₂⟩
  let m₁ := Nat.find hex₁
  let m₂ := Nat.find hex₂
  have hm₁_zero : ((1 - c⁻¹ • E₁) ^ m₁) 1 = 0 := Nat.find_spec hex₁
  have hm₂_zero : ((1 - c • E₂) ^ m₂) 1 = 0 := Nat.find_spec hex₂
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0'; have : m₁ = 0 := by omega
    rw [this, pow_zero, one_apply_eq_self] at hm₁_zero
    exact one_ne_zero hm₁_zero
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0'; have : m₂ = 0 := by omega
    rw [this, pow_zero, one_apply_eq_self] at hm₂_zero
    exact one_ne_zero hm₂_zero
  have hm₁_prev : ((1 - c⁻¹ • E₁) ^ (m₁ - 1)) 1 ≠ 0 := Nat.find_min hex₁ (by omega)
  have hm₂_prev : ((1 - c • E₂) ^ (m₂ - 1)) 1 ≠ 0 := Nat.find_min hex₂ (by omega)
  have hprod_zero : ((1 - TensorProduct.map E₁ E₂) ^ (m₁ + m₂ - 1)) (1 ⊗ₜ[ℂ] 1) = 0 := by
    rw [one_sub_tensorMap_binomial_split E₁ E₂ hc_ne]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    by_cases hjm₁ : m₁ ≤ j
    · rw [end_pow_apply_eq_zero_of_le hm₁_zero hjm₁, map_zero, TensorProduct.zero_tmul, smul_zero]
    · have hsub : m₂ ≤ m₁ + m₂ - 1 - j := by omega
      rw [end_pow_apply_eq_zero_of_le hm₂_zero hsub, TensorProduct.tmul_zero, smul_zero]
  have hprod_prev : ((1 - TensorProduct.map E₁ E₂) ^ (m₁ + m₂ - 2)) (1 ⊗ₜ[ℂ] 1) ≠ 0 := by
    rw [one_sub_tensorMap_binomial_split E₁ E₂ hc_ne]
    have hmem : m₁ - 1 ∈ range (m₁ + m₂ - 2 + 1) := by
      rw [mem_range]; omega
    rw [Finset.sum_eq_single (m₁ - 1)]
    · have hsub : m₁ + m₂ - 2 - (m₁ - 1) = m₂ - 1 := by omega
      rw [hsub]
      have hm₁_succ : ((1 - c⁻¹ • E₁) ^ ((m₁ - 1) + 1)) 1 = 0 := by
        rwa [Nat.sub_add_cancel hm₁_pos]
      rw [end_pow_fix_of_one_sub_pow_succ_eq_zero hm₁_succ]
      have hchoose_pos : 0 < (m₁ + m₂ - 2).choose (m₁ - 1) :=
        Nat.choose_pos (by omega)
      have htmul_ne :
          (((1 - c⁻¹ • E₁) ^ (m₁ - 1)) 1) ⊗ₜ[ℂ] (((1 - c • E₂) ^ (m₂ - 1)) 1) ≠ 0 :=
        tmul_ne_zero_of_ne_zero hm₁_prev hm₂_prev
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hchoose_pos)) htmul_ne
    · intro j hj hne
      rw [mem_range] at hj
      by_cases hjm₁ : m₁ ≤ j
      · rw [end_pow_apply_eq_zero_of_le hm₁_zero hjm₁, map_zero, TensorProduct.zero_tmul, smul_zero]
      · have hsub : m₂ ≤ m₁ + m₂ - 2 - j := by omega
        rw [end_pow_apply_eq_zero_of_le hm₂_zero hsub, TensorProduct.tmul_zero, smul_zero]
    · intro hnot; exact absurd hmem hnot
  have hle : m₁ + m₂ - 1 ≤ m := by
    by_contra hgt
    have hle' : m ≤ m₁ + m₂ - 2 := by omega
    exact hprod_prev (end_pow_apply_eq_zero_of_le h0 hle')
  exact ⟨m₁, m₂, c, hm₁_pos, hm₂_pos, hle, hc_ne, hm₁_zero, hm₁_prev, hm₂_zero, hm₂_prev,
    hprod_zero⟩

end SplittingInfrastructure

/-! ### General Algebraic Splitting Theorem (Paul–Gu 2017, Theorem 1.1) -/

section AlgebraicSplitting

/-- Strict algebraic splitting theorem for tensor products of linear endomorphisms on a nontrivial
$\mathbb{C}$-algebra (Paul–Gu 2017, Theorem 1.1; `main.tex` lines 516–527, 560–569). -/
theorem tensorEnd_splitting_strict {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) {m : ℕ} (hm : 1 ≤ m)
    (h0 : ((1 - TensorProduct.map E₁ E₂) ^ m) (1 ⊗ₜ[ℂ] 1) = 0)
    (hprev : ((1 - TensorProduct.map E₁ E₂) ^ (m - 1)) (1 ⊗ₜ[ℂ] 1) ≠ 0) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧ c ≠ 0 ∧
      ((1 - c⁻¹ • E₁) ^ m₁) 1 = 0 ∧
      ((1 - c⁻¹ • E₁) ^ (m₁ - 1)) 1 ≠ 0 ∧
      ((1 - c • E₂) ^ m₂) 1 = 0 ∧
      ((1 - c • E₂) ^ (m₂ - 1)) 1 ≠ 0 := by
  obtain ⟨m₁, m₂, c, hm₁, hm₂, hle, hc, h10, h1p, h20, h2p, hprod⟩ :=
    tensorEnd_splitting_core E₁ E₂ hm h0
  have heq : m = m₁ + m₂ - 1 := by
    by_contra hne
    have hlt : m₁ + m₂ - 1 ≤ m - 1 := by omega
    exact hprev (end_pow_apply_eq_zero_of_le hprod hlt)
  exact ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h10, h1p, h20, h2p⟩

/-- Non-strict algebraic splitting theorem for tensor products of linear endomorphisms on a
nontrivial $\mathbb{C}$-algebra (Paul–Gu 2017, Theorem 1.1; `main.tex` lines 516–527). -/
theorem tensorEnd_splitting {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    (E₁ E₂ : Module.End ℂ 𝒜) {m : ℕ} (hm : 1 ≤ m)
    (h0 : ((1 - TensorProduct.map E₁ E₂) ^ m) (1 ⊗ₜ[ℂ] 1) = 0) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧ c ≠ 0 ∧
      ((1 - c⁻¹ • E₁) ^ m₁) 1 = 0 ∧
      ((1 - c • E₂) ^ m₂) 1 = 0 := by
  obtain ⟨m₁, m₂, c, hm₁, hm₂, hle, hc, h10, _, h20, _, _⟩ :=
    tensorEnd_splitting_core E₁ E₂ hm h0
  let m₁' := m - m₂ + 1
  have hm₁'_pos : 1 ≤ m₁' := by omega
  have hm₁_le : m₁ ≤ m₁' := by omega
  have heq : m = m₁' + m₂ - 1 := by omega
  exact ⟨m₁', m₂, c, hm₁'_pos, hm₂, heq, hc,
    end_pow_apply_eq_zero_of_le h10 hm₁_le, h20⟩

end AlgebraicSplitting

/-! ### Helper Lemmas Linking Banach Operators, Tensor Products, and Difference Operators -/

section BanachHelpers

private lemma nontrivial_banachOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] : Nontrivial (BanachOp X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine ⟨⟨1, 0, fun h => hx ?_⟩⟩
  have hx' := congrArg (fun f : BanachOp X => f x) h
  simpa using hx'

private lemma isoDelta_tupleTensor_one_eq_tensorMap {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {d : ℕ} (S₁ T₁ S₂ T₂ : Fin d → 𝒜) (m : ℕ) :
    isoDelta (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) m 1 =
      ((1 - TensorProduct.map (elemOp S₁ T₁) (elemOp S₂ T₂)) ^ m) (1 ⊗ₜ[ℂ] 1) := by
  change isoDelta (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) m (1 ⊗ₜ[ℂ] 1) = _
  rw [isoDelta_eq_sum, one_sub_tensorMap_pow_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [elemOp_tupleTensor_pow_tmul]

private lemma isoDelta_fin_one_one_eq_sum {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (S T : 𝒜) (m : ℕ) :
    isoDelta (fun _ : Fin 1 => S) (fun _ : Fin 1 => T) m 1 =
      ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (S ^ j * T ^ j)) := by
  rw [isoDelta_one_eq_sum_bracketPow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bracketPow_fin_one]

private lemma scaleTuple_fin_one {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (c : ℂ) (T : 𝒜) :
    scaleTuple c (fun _ : Fin 1 => T) = fun _ : Fin 1 => c • T := by
  funext i; exact scaleTuple_apply c _ i

private lemma tupleTensor_fin_one {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (A B : 𝒜) :
    tupleTensor (fun _ : Fin 1 => A) (fun _ : Fin 1 => B) = fun _ : Fin 1 => A ⊗ₜ[ℂ] B := by
  funext ik; exact tupleTensor_apply _ _ ik

private lemma isoDelta_fin_one_scale_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (S T : 𝒜) (c : ℂ) (m : ℕ) :
    ((1 - c • elemOp (fun _ : Fin 1 => S) (fun _ : Fin 1 => T)) ^ m) 1 =
      isoDelta (fun _ : Fin 1 => S) (fun _ : Fin 1 => c • T) m 1 := by
  rw [isoDelta_def, ← scaleTuple_fin_one, elemOp_scaleTuple_right]

private lemma isoDelta_scaleTuple_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {d : ℕ} (S T : Fin d → 𝒜) (c : ℂ) (m : ℕ) :
    ((1 - c • elemOp S T) ^ m) 1 = isoDelta S (scaleTuple c T) m 1 := by
  rw [isoDelta_def, elemOp_scaleTuple_right]

private lemma symDelta_eq_fin_one_tupleSum {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B n =
      symDelta (fun _ : Fin 1 => tupleSum A) (fun _ : Fin 1 => tupleSum B) n := by
  rw [symDelta_def, symDelta_def, tupleLeftMul_eq_leftMul_tupleSum,
    tupleRightMul_eq_rightMul_tupleSum, tupleLeftMul_eq_leftMul_tupleSum,
    tupleRightMul_eq_rightMul_tupleSum]
  simp [tupleSum_def]

private def tmulUnit {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (u₁ u₂ : 𝒜ˣ) : (𝒜 ⊗[ℂ] 𝒜)ˣ where
  val := (u₁ : 𝒜) ⊗ₜ[ℂ] (u₂ : 𝒜)
  inv := ((u₁⁻¹ : 𝒜ˣ) : 𝒜) ⊗ₜ[ℂ] ((u₂⁻¹ : 𝒜ˣ) : 𝒜)
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, Units.mul_inv]
    rfl
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, Units.inv_mul]
    rfl

private lemma units_pow_mul_inv_pow {𝒜 : Type*} [Ring 𝒜] (u : 𝒜ˣ) (j : ℕ) :
    (u : 𝒜) ^ j * ((u⁻¹ : 𝒜ˣ) : 𝒜) ^ j = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    inv_pow, mul_inv_cancel, Units.val_one]

private lemma leftMul_pow_isoDelta_inv_eq_symDelta {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (u : 𝒜ˣ) (T : 𝒜) (m : ℕ) :
    (u : 𝒜) ^ m * isoDelta (fun _ : Fin 1 => ((u⁻¹ : 𝒜ˣ) : 𝒜)) (fun _ : Fin 1 => T) m 1 =
      symDelta (fun _ : Fin 1 => (u : 𝒜)) (fun _ : Fin 1 => T) m 1 := by
  rw [isoDelta_fin_one_one_eq_sum, symDelta_one_eq_sum, mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
  rw [mul_smul_comm, mul_smul_comm]
  congr 2
  have hsub : m - j + j = m := Nat.sub_add_cancel (by omega)
  calc (u : 𝒜) ^ m * (((u⁻¹ : 𝒜ˣ) : 𝒜) ^ j * T ^ j)
      = (u : 𝒜) ^ (m - j) * ((u : 𝒜) ^ j * ((u⁻¹ : 𝒜ˣ) : 𝒜) ^ j) * T ^ j := by
        conv_lhs => rw [← hsub, pow_add]
        simp only [mul_assoc]
    _ = (u : 𝒜) ^ (m - j) * T ^ j := by rw [units_pow_mul_inv_pow, mul_one]

/-- For an invertible operator $u$, $\delta_{u, T}^m(I) = 0 \iff \triangle_{u^{-1}, T}^m(I) = 0$
(`main.tex` lines 578–599). -/
lemma symDelta_eq_zero_iff_isoDelta_inv {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (u : 𝒜ˣ) (T : 𝒜) (m : ℕ) :
    symDelta (fun _ : Fin 1 => (u : 𝒜)) (fun _ : Fin 1 => T) m 1 = 0 ↔
      isoDelta (fun _ : Fin 1 => ((u⁻¹ : 𝒜ˣ) : 𝒜)) (fun _ : Fin 1 => T) m 1 = 0 := by
  rw [← leftMul_pow_isoDelta_inv_eq_symDelta u T m]
  have hunit : IsUnit ((u : 𝒜) ^ m) := ⟨u ^ m, Units.val_pow_eq_pow_val u m⟩
  exact hunit.mul_right_eq_zero

private lemma isMSymmetric_iff_isMIsometric_inv {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (u : 𝒜ˣ) (T : 𝒜) (m : ℕ) :
    IsMSymmetric m (fun _ : Fin 1 => (u : 𝒜)) (fun _ : Fin 1 => T) ↔
      IsMIsometric m (fun _ : Fin 1 => ((u⁻¹ : 𝒜ˣ) : 𝒜)) (fun _ : Fin 1 => T) := by
  rw [isMSymmetric_iff, isMIsometric_iff]
  exact symDelta_eq_zero_iff_isoDelta_inv u T m

private lemma isStrictMSymmetric_iff_isStrictMIsometric_inv {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (u : 𝒜ˣ) (T : 𝒜) (m : ℕ) :
    IsStrictMSymmetric m (fun _ : Fin 1 => (u : 𝒜)) (fun _ : Fin 1 => T) ↔
      IsStrictMIsometric m (fun _ : Fin 1 => ((u⁻¹ : 𝒜ˣ) : 𝒜)) (fun _ : Fin 1 => T) := by
  simp only [isStrictMSymmetric_iff, isStrictMIsometric_iff, ne_eq,
    symDelta_eq_zero_iff_isoDelta_inv]

private lemma symDelta_tmul_one_eq_sum {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (S₁ S₂ T₁ T₂ : 𝒜) (m : ℕ) :
    symDelta (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) m 1 =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j • ((m.choose j : ℕ) •
          ((S₁ ^ (m - j) * T₁ ^ j) ⊗ₜ[ℂ] (S₂ ^ (m - j) * T₂ ^ j))) := by
  rw [symDelta_one_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul]

end BanachHelpers

/-! ### Section 4 Main Theorems: Propositions 4.1, 4.3, 4.4 and Theorems 4.2, 4.5 -/

section Section4Results

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]

/-- **Proposition 4.1** (, `main.tex` lines 518–527; Paul–Gu 2017, Theorem 1.1):
If $(S_1 \otimes S_2, T_1 \otimes T_2)$ is $m$-isometric ($m \ge 1$), then there exist positive
integers $m_1, m_2$ with $m = m_1 + m_2 - 1$ and a nonzero scalar $c \in \mathbb{C}$ such that
$(S_1, c^{-1} T_1)$ is $m_1$-isometric and $(S_2, c T_2)$ is $m_2$-isometric. -/
theorem proposition_4_1 {S₁ T₁ S₂ T₂ : BanachOp X} {m : ℕ} (hm : 1 ≤ m)
    (h0 : ∑ j ∈ range (m + 1),
      (-1 : ℂ) ^ j • ((m.choose j : ℕ) •
        ((S₁ ^ j * T₁ ^ j) ⊗ₜ[ℂ] (S₂ ^ j * T₂ ^ j))) = 0) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧ c ≠ 0 ∧
      ∑ j ∈ range (m₁ + 1),
        (-1 : ℂ) ^ j • ((m₁.choose j : ℕ) • (S₁ ^ j * (c⁻¹ • T₁) ^ j)) = 0 ∧
      ∑ j ∈ range (m₂ + 1),
        (-1 : ℂ) ^ j • ((m₂.choose j : ℕ) • (S₂ ^ j * (c • T₂) ^ j)) = 0 := by
  have : Nontrivial (BanachOp X) := nontrivial_banachOp
  let E₁ : Module.End ℂ (BanachOp X) := elemOp (fun _ : Fin 1 => S₁) (fun _ : Fin 1 => T₁)
  let E₂ : Module.End ℂ (BanachOp X) := elemOp (fun _ : Fin 1 => S₂) (fun _ : Fin 1 => T₂)
  have h0' : ((1 - TensorProduct.map E₁ E₂) ^ m) (1 ⊗ₜ[ℂ] 1) = 0 := by
    rw [one_sub_tensorMap_pow_tmul]
    convert h0 using 2 with j _
    rw [← bracketPow_eq_elemOp_pow, ← bracketPow_eq_elemOp_pow,
      bracketPow_fin_one, bracketPow_fin_one]
  obtain ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h1, h2⟩ := tensorEnd_splitting E₁ E₂ hm h0'
  rw [isoDelta_fin_one_scale_eq, isoDelta_fin_one_one_eq_sum] at h1 h2
  exact ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h1, h2⟩

/-- **Theorem 4.2** (, `main.tex` lines 529–569):
If $(\mathbb{S}_1 \otimes \mathbb{S}_2, \mathbb{T}_1 \otimes \mathbb{T}_2)$ is strict
$m$-isometric, then there exist integers $m_1, m_2 \ge 1$ with $m = m_1 + m_2 - 1$ and a nonzero
scalar $c \in \mathbb{C}$ such that $(\mathbb{S}_1, c^{-1} \mathbb{T}_1)$ is strict
$m_1$-isometric and $(\mathbb{S}_2, c \mathbb{T}_2)$ is strict $m_2$-isometric.
(The algebraic proof holds for arbitrary $d$-tuples, hence in particular for commuting
$d$-tuples.) -/
theorem theorem_4_2 {d m : ℕ} {S₁ T₁ S₂ T₂ : Fin d → BanachOp X}
    (hstrict : IsStrictMIsometric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂)) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧ c ≠ 0 ∧
      IsStrictMIsometric m₁ S₁ (scaleTuple c⁻¹ T₁) ∧
      IsStrictMIsometric m₂ S₂ (scaleTuple c T₂) := by
  have : Nontrivial (BanachOp X) := nontrivial_banachOp
  rw [isStrictMIsometric_iff] at hstrict
  rcases hstrict with ⟨hm, h0, hprev⟩
  rw [isoDelta_tupleTensor_one_eq_tensorMap] at h0 hprev
  obtain ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h10, h1p, h20, h2p⟩ :=
    tensorEnd_splitting_strict (elemOp S₁ T₁) (elemOp S₂ T₂) hm h0 hprev
  rw [isoDelta_scaleTuple_eq] at h10 h1p h20 h2p
  exact ⟨m₁, m₂, c, hm₁, hm₂, heq, hc,
    (isStrictMIsometric_iff _ _ _).mpr ⟨hm₁, h10, h1p⟩,
    (isStrictMIsometric_iff _ _ _).mpr ⟨hm₂, h20, h2p⟩⟩

/-- Non-strict version of Theorem 4.2 (`main.tex` line 571):
If $m \ge 1$ and $(\mathbb{S}_1 \otimes \mathbb{S}_2, \mathbb{T}_1 \otimes \mathbb{T}_2)$ is
$m$-isometric, then there exist $m_1, m_2 \ge 1$ with $m = m_1 + m_2 - 1$ and $c \ne 0$ such that
$(\mathbb{S}_1, c^{-1} \mathbb{T}_1)$ is $m_1$-isometric and $(\mathbb{S}_2, c \mathbb{T}_2)$ is
$m_2$-isometric. -/
theorem theorem_4_2_nonstrict {d m : ℕ} {S₁ T₁ S₂ T₂ : Fin d → BanachOp X} (hm : 1 ≤ m)
    (hiso : IsMIsometric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂)) :
    ∃ m₁ m₂ : ℕ, ∃ c : ℂ,
      1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧ c ≠ 0 ∧
      IsMIsometric m₁ S₁ (scaleTuple c⁻¹ T₁) ∧
      IsMIsometric m₂ S₂ (scaleTuple c T₂) := by
  have : Nontrivial (BanachOp X) := nontrivial_banachOp
  rw [isMIsometric_iff, isoDelta_tupleTensor_one_eq_tensorMap] at hiso
  obtain ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h10, h20⟩ :=
    tensorEnd_splitting (elemOp S₁ T₁) (elemOp S₂ T₂) hm hiso
  rw [isoDelta_scaleTuple_eq] at h10 h20
  exact ⟨m₁, m₂, c, hm₁, hm₂, heq, hc,
    (isMIsometric_iff _ _ _).mpr h10, (isMIsometric_iff _ _ _).mpr h20⟩

/-- **Proposition 4.3** (, `main.tex` lines 601–602; Banach space analogue of
Paul–Gu 2017, Theorem 1.2):
If $S_1, S_2 \in B(\mathcal{X})$ are invertible, $m \ge 1$, and
$(S_1 \otimes S_2, T_1 \otimes T_2)$ is $m$-symmetric, then there exist $c \ne 0$ and
$m_1, m_2 \ge 1$ with $m = m_1 + m_2 - 1$ such that $(S_1, c^{-1} T_1)$ is $m_1$-symmetric and
$(S_2, c T_2)$ is $m_2$-symmetric. -/
theorem proposition_4_3 {S₁ S₂ T₁ T₂ : BanachOp X} {m : ℕ}
    (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂) (hm : 1 ≤ m)
    (hsym : IsMSymmetric m
      (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂)) :
    ∃ c : ℂ, ∃ m₁ m₂ : ℕ,
      c ≠ 0 ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧
      IsMSymmetric m₁ (fun _ : Fin 1 => S₁) (fun _ : Fin 1 => c⁻¹ • T₁) ∧
      IsMSymmetric m₂ (fun _ : Fin 1 => S₂) (fun _ : Fin 1 => c • T₂) := by
  have : Nontrivial (BanachOp X) := nontrivial_banachOp
  rcases hS₁ with ⟨u₁, rfl⟩
  rcases hS₂ with ⟨u₂, rfl⟩
  have hiso : IsMIsometric m
      (fun _ : Fin 1 => ((u₁⁻¹ : (BanachOp X)ˣ) : BanachOp X) ⊗ₜ[ℂ]
        ((u₂⁻¹ : (BanachOp X)ˣ) : BanachOp X))
      (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) :=
    (isMSymmetric_iff_isMIsometric_inv (tmulUnit u₁ u₂) (T₁ ⊗ₜ[ℂ] T₂) m).mp hsym
  have hiso' : IsMIsometric m
      (tupleTensor (fun _ : Fin 1 => ((u₁⁻¹ : (BanachOp X)ˣ) : BanachOp X))
        (fun _ : Fin 1 => ((u₂⁻¹ : (BanachOp X)ˣ) : BanachOp X)))
      (tupleTensor (fun _ : Fin 1 => T₁) (fun _ : Fin 1 => T₂)) := by
    rw [tupleTensor_fin_one, tupleTensor_fin_one]
    exact hiso
  obtain ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h1, h2⟩ := theorem_4_2_nonstrict hm hiso'
  rw [scaleTuple_fin_one] at h1 h2
  have h1' : IsMSymmetric m₁ (fun _ : Fin 1 => (u₁ : BanachOp X)) (fun _ : Fin 1 => c⁻¹ • T₁) :=
    (isMSymmetric_iff_isMIsometric_inv u₁ (c⁻¹ • T₁) m₁).mpr h1
  have h2' : IsMSymmetric m₂ (fun _ : Fin 1 => (u₂ : BanachOp X)) (fun _ : Fin 1 => c • T₂) :=
    (isMSymmetric_iff_isMIsometric_inv u₂ (c • T₂) m₂).mpr h2
  exact ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1', h2'⟩

/-- **Proposition 4.4** (, `main.tex` lines 610–627):
Strict version of Proposition 4.3: if $S_1, S_2 \in B(\mathcal{X})$ are invertible and
$(S_1 \otimes S_2, T_1 \otimes T_2)$ is strict $m$-symmetric, then there exist $c \ne 0$ and
$m_1, m_2 \ge 1$ with $m = m_1 + m_2 - 1$ such that $(S_1, c^{-1} T_1)$ is strict $m_1$-symmetric
and $(S_2, c T_2)$ is strict $m_2$-symmetric.
(Note: `main.tex` line 620 has a typographical exponent $S_2^{m-j}$ where $S_2^{m_2-j}$ is proved
on line 594.) -/
theorem proposition_4_4 {S₁ S₂ T₁ T₂ : BanachOp X} {m : ℕ}
    (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂)
    (hsym : IsStrictMSymmetric m
      (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂)) :
    ∃ c : ℂ, ∃ m₁ m₂ : ℕ,
      c ≠ 0 ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧
      IsStrictMSymmetric m₁ (fun _ : Fin 1 => S₁) (fun _ : Fin 1 => c⁻¹ • T₁) ∧
      IsStrictMSymmetric m₂ (fun _ : Fin 1 => S₂) (fun _ : Fin 1 => c • T₂) := by
  have : Nontrivial (BanachOp X) := nontrivial_banachOp
  rcases hS₁ with ⟨u₁, rfl⟩
  rcases hS₂ with ⟨u₂, rfl⟩
  have hiso : IsStrictMIsometric m
      (fun _ : Fin 1 => ((u₁⁻¹ : (BanachOp X)ˣ) : BanachOp X) ⊗ₜ[ℂ]
        ((u₂⁻¹ : (BanachOp X)ˣ) : BanachOp X))
      (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) :=
    (isStrictMSymmetric_iff_isStrictMIsometric_inv (tmulUnit u₁ u₂) (T₁ ⊗ₜ[ℂ] T₂) m).mp hsym
  have hiso' : IsStrictMIsometric m
      (tupleTensor (fun _ : Fin 1 => ((u₁⁻¹ : (BanachOp X)ˣ) : BanachOp X))
        (fun _ : Fin 1 => ((u₂⁻¹ : (BanachOp X)ˣ) : BanachOp X)))
      (tupleTensor (fun _ : Fin 1 => T₁) (fun _ : Fin 1 => T₂)) := by
    rw [tupleTensor_fin_one, tupleTensor_fin_one]
    exact hiso
  obtain ⟨m₁, m₂, c, hm₁, hm₂, heq, hc, h1, h2⟩ := theorem_4_2 hiso'
  rw [scaleTuple_fin_one] at h1 h2
  have h1' : IsStrictMSymmetric m₁
      (fun _ : Fin 1 => (u₁ : BanachOp X)) (fun _ : Fin 1 => c⁻¹ • T₁) :=
    (isStrictMSymmetric_iff_isStrictMIsometric_inv u₁ (c⁻¹ • T₁) m₁).mpr h1
  have h2' : IsStrictMSymmetric m₂
      (fun _ : Fin 1 => (u₂ : BanachOp X)) (fun _ : Fin 1 => c • T₂) :=
    (isStrictMSymmetric_iff_isStrictMIsometric_inv u₂ (c • T₂) m₂).mpr h2
  exact ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1', h2'⟩

/-- Explicit binomial-sum formulation of **Proposition 4.4** (,
`main.tex` lines 610–627). -/
theorem proposition_4_4_sum {S₁ S₂ T₁ T₂ : BanachOp X} {m : ℕ}
    (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂) (hm : 1 ≤ m)
    (h0 : ∑ j ∈ range (m + 1),
      (-1 : ℂ) ^ j • ((m.choose j : ℕ) •
        ((S₁ ^ (m - j) * T₁ ^ j) ⊗ₜ[ℂ] (S₂ ^ (m - j) * T₂ ^ j))) = 0)
    (hprev : ∑ j ∈ range (m - 1 + 1),
      (-1 : ℂ) ^ j • (((m - 1).choose j : ℕ) •
        ((S₁ ^ (m - 1 - j) * T₁ ^ j) ⊗ₜ[ℂ] (S₂ ^ (m - 1 - j) * T₂ ^ j))) ≠ 0) :
    ∃ c : ℂ, ∃ m₁ m₂ : ℕ,
      c ≠ 0 ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧
      ∑ j ∈ range (m₁ + 1),
        (-1 : ℂ) ^ j • ((m₁.choose j : ℕ) • (S₁ ^ (m₁ - j) * (c⁻¹ • T₁) ^ j)) = 0 ∧
      ∑ j ∈ range (m₂ + 1),
        (-1 : ℂ) ^ j • ((m₂.choose j : ℕ) • (S₂ ^ (m₂ - j) * (c • T₂) ^ j)) = 0 ∧
      ∑ j ∈ range (m₁ - 1 + 1),
        (-1 : ℂ) ^ j • (((m₁ - 1).choose j : ℕ) •
          (S₁ ^ (m₁ - 1 - j) * (c⁻¹ • T₁) ^ j)) ≠ 0 ∧
      ∑ j ∈ range (m₂ - 1 + 1),
        (-1 : ℂ) ^ j • (((m₂ - 1).choose j : ℕ) •
          (S₂ ^ (m₂ - 1 - j) * (c • T₂) ^ j)) ≠ 0 := by
  have hstrict : IsStrictMSymmetric m
      (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) := by
    rw [isStrictMSymmetric_iff, symDelta_tmul_one_eq_sum, symDelta_tmul_one_eq_sum]
    exact ⟨hm, h0, hprev⟩
  obtain ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1, h2⟩ := proposition_4_4 hS₁ hS₂ hstrict
  rw [isStrictMSymmetric_iff, symDelta_one_eq_sum, symDelta_one_eq_sum] at h1 h2
  simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton] at h1 h2
  exact ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩

/-- **Theorem 4.5** (, `main.tex` lines 631–657):
If $\mathbb{S}_1, \mathbb{S}_2$ are invertible $d$-tuples (i.e. $\sum_i S_{1i}$ and $\sum_i S_{2i}$
are invertible) and $(\mathbb{S}_1 \otimes \mathbb{S}_2, \mathbb{T}_1 \otimes \mathbb{T}_2)$ is
strict $m$-symmetric, then there exist $c \ne 0$ and $m_1, m_2 \ge 1$ with $m = m_1 + m_2 - 1$
such that $(\mathbb{S}_1, c^{-1} \mathbb{T}_1)$ is strict $m_1$-symmetric and
$(\mathbb{S}_2, c \mathbb{T}_2)$ is strict $m_2$-symmetric.
(The algebraic proof holds for arbitrary $d$-tuples, hence in particular for commuting
$d$-tuples.) -/
theorem theorem_4_5 {d m : ℕ} {S₁ T₁ S₂ T₂ : Fin d → BanachOp X}
    (hS₁ : IsTupleInvertible S₁) (hS₂ : IsTupleInvertible S₂)
    (hsym : IsStrictMSymmetric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂)) :
    ∃ c : ℂ, ∃ m₁ m₂ : ℕ,
      c ≠ 0 ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧
      IsStrictMSymmetric m₁ S₁ (scaleTuple c⁻¹ T₁) ∧
      IsStrictMSymmetric m₂ S₂ (scaleTuple c T₂) := by
  have hsym₁ : IsStrictMSymmetric m
      (fun _ : Fin 1 => tupleSum S₁ ⊗ₜ[ℂ] tupleSum S₂)
      (fun _ : Fin 1 => tupleSum T₁ ⊗ₜ[ℂ] tupleSum T₂) := by
    rw [isStrictMSymmetric_iff] at hsym ⊢
    rw [symDelta_eq_fin_one_tupleSum (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) m,
      symDelta_eq_fin_one_tupleSum (tupleTensor S₁ S₂) (tupleTensor T₁ T₂) (m - 1),
      tupleSum_tupleTensor, tupleSum_tupleTensor] at hsym
    exact hsym
  obtain ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1, h2⟩ :=
    proposition_4_4 ((isTupleInvertible_def S₁).mp hS₁) ((isTupleInvertible_def S₂).mp hS₂) hsym₁
  have h1' : IsStrictMSymmetric m₁ S₁ (scaleTuple c⁻¹ T₁) := by
    rw [isStrictMSymmetric_iff] at h1 ⊢
    rw [symDelta_eq_fin_one_tupleSum S₁ (scaleTuple c⁻¹ T₁) m₁,
      symDelta_eq_fin_one_tupleSum S₁ (scaleTuple c⁻¹ T₁) (m₁ - 1), tupleSum_scaleTuple]
    exact h1
  have h2' : IsStrictMSymmetric m₂ S₂ (scaleTuple c T₂) := by
    rw [isStrictMSymmetric_iff] at h2 ⊢
    rw [symDelta_eq_fin_one_tupleSum S₂ (scaleTuple c T₂) m₂,
      symDelta_eq_fin_one_tupleSum S₂ (scaleTuple c T₂) (m₂ - 1), tupleSum_scaleTuple]
    exact h2
  exact ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1', h2'⟩

/-- Non-strict version of Theorem 4.5 for invertible $d$-tuples. -/
theorem theorem_4_5_nonstrict {d m : ℕ} {S₁ T₁ S₂ T₂ : Fin d → BanachOp X}
    (hS₁ : IsTupleInvertible S₁) (hS₂ : IsTupleInvertible S₂) (hm : 1 ≤ m)
    (hsym : IsMSymmetric m (tupleTensor S₁ S₂) (tupleTensor T₁ T₂)) :
    ∃ c : ℂ, ∃ m₁ m₂ : ℕ,
      c ≠ 0 ∧ 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m = m₁ + m₂ - 1 ∧
      IsMSymmetric m₁ S₁ (scaleTuple c⁻¹ T₁) ∧
      IsMSymmetric m₂ S₂ (scaleTuple c T₂) := by
  have hsym₁ : IsMSymmetric m
      (fun _ : Fin 1 => tupleSum S₁ ⊗ₜ[ℂ] tupleSum S₂)
      (fun _ : Fin 1 => tupleSum T₁ ⊗ₜ[ℂ] tupleSum T₂) := by
    rw [isMSymmetric_iff] at hsym ⊢
    rw [symDelta_eq_fin_one_tupleSum, tupleSum_tupleTensor, tupleSum_tupleTensor] at hsym
    exact hsym
  obtain ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1, h2⟩ :=
    proposition_4_3 ((isTupleInvertible_def S₁).mp hS₁) ((isTupleInvertible_def S₂).mp hS₂) hm hsym₁
  have h1' : IsMSymmetric m₁ S₁ (scaleTuple c⁻¹ T₁) := by
    rw [isMSymmetric_iff] at h1 ⊢
    rw [symDelta_eq_fin_one_tupleSum, tupleSum_scaleTuple]
    exact h1
  have h2' : IsMSymmetric m₂ S₂ (scaleTuple c T₂) := by
    rw [isMSymmetric_iff] at h2 ⊢
    rw [symDelta_eq_fin_one_tupleSum, tupleSum_scaleTuple]
    exact h2
  exact ⟨c, m₁, m₂, hc, hm₁, hm₂, heq, h1', h2'⟩

end Section4Results

/-! ### Remark 4.6: Valid Algebraic Results and Disproof of the False Asymptotic Reduction -/

section Remark46

private lemma pow_left_inv_mul_pow {𝒜 : Type*} [Ring 𝒜] {E S : 𝒜} (hES : E * S = 1) (k : ℕ) :
    E ^ k * S ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc E ^ (k + 1) * S ^ (k + 1)
        = E ^ k * (E * S) * S ^ k := by rw [pow_succ, pow_succ']; noncomm_ring
      _ = 1 := by rw [hES, mul_one, ih]

private lemma isUnit_of_left_right_inv {𝒜 : Type*} [Ring 𝒜] {A E F : 𝒜}
    (hEA : E * A = 1) (hAF : A * F = 1) : IsUnit A := by
  have hEF : E = F := by
    calc E = E * (A * F) := by rw [hAF, mul_one]
      _ = (E * A) * F := by rw [mul_assoc]
      _ = F := by rw [hEA, one_mul]
  exact ⟨⟨A, F, hAF, hEF ▸ hEA⟩, rfl⟩

private lemma isUnit_components_of_isUnit_tmul {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    {A B : 𝒜} (h : IsUnit (A ⊗ₜ[ℂ] B)) : IsUnit A ∧ IsUnit B := by
  rcases h with ⟨u, hu⟩
  obtain ⟨ψ, hψ⟩ := exists_dual_apply_eq_one (one_ne_zero : (1 : 𝒜) ≠ 0)
  let L₁ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ b • a)
      (fun a₁ a₂ b => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
      (fun a b₁ b₂ => by simp [add_smul])
      (fun c a b => by simp [smul_smul])
  let M₁ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ (B * b) • a)
      (fun a₁ a₂ b => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
      (fun a b₁ b₂ => by simp [mul_add, add_smul])
      (fun c a b => by simp [smul_smul])
  let N₁ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ (b * B) • a)
      (fun a₁ a₂ b => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
      (fun a b₁ b₂ => by simp [add_mul, add_smul])
      (fun c a b => by simp [smul_smul])
  let L₂ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ a • b)
      (fun a₁ a₂ b => by simp [add_smul])
      (fun c a b => by simp [smul_smul])
      (fun a b₁ b₂ => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
  let M₂ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ (A * a) • b)
      (fun a₁ a₂ b => by simp [mul_add, add_smul])
      (fun c a b => by simp [smul_smul])
      (fun a b₁ b₂ => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
  let N₂ : 𝒜 ⊗[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => ψ (a * A) • b)
      (fun a₁ a₂ b => by simp [add_mul, add_smul])
      (fun c a b => by simp [smul_smul])
      (fun a b₁ b₂ => by simp [smul_add])
      (fun c a b => by rw [smul_comm])
  have hR₁ : ∀ z : 𝒜 ⊗[ℂ] 𝒜, L₁ ((A ⊗ₜ[ℂ] B) * z) = A * M₁ z := by
    intro z
    refine TensorProduct.inductionOn z (fun a b => ?_)
      (fun z₁ z₂ ih₁ ih₂ => by rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add])
    simp [L₁, M₁, Algebra.TensorProduct.tmul_mul_tmul]
  have hL₁ : ∀ z : 𝒜 ⊗[ℂ] 𝒜, L₁ (z * (A ⊗ₜ[ℂ] B)) = N₁ z * A := by
    intro z
    refine TensorProduct.inductionOn z (fun a b => ?_)
      (fun z₁ z₂ ih₁ ih₂ => by rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul])
    simp [L₁, N₁, Algebra.TensorProduct.tmul_mul_tmul]
  have hR₂ : ∀ z : 𝒜 ⊗[ℂ] 𝒜, L₂ ((A ⊗ₜ[ℂ] B) * z) = B * M₂ z := by
    intro z
    refine TensorProduct.inductionOn z (fun a b => ?_)
      (fun z₁ z₂ ih₁ ih₂ => by rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add])
    simp [L₂, M₂, Algebra.TensorProduct.tmul_mul_tmul]
  have hL₂ : ∀ z : 𝒜 ⊗[ℂ] 𝒜, L₂ (z * (A ⊗ₜ[ℂ] B)) = N₂ z * B := by
    intro z
    refine TensorProduct.inductionOn z (fun a b => ?_)
      (fun z₁ z₂ ih₁ ih₂ => by rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul])
    simp [L₂, N₂, Algebra.TensorProduct.tmul_mul_tmul]
  have hAR : A * M₁ ↑u⁻¹ = 1 := by
    rw [← hR₁, ← hu, Units.mul_inv]
    change L₁ (1 ⊗ₜ[ℂ] 1) = 1
    simp [L₁, hψ]
  have hAL : N₁ ↑u⁻¹ * A = 1 := by
    rw [← hL₁, ← hu, Units.inv_mul]
    change L₁ (1 ⊗ₜ[ℂ] 1) = 1
    simp [L₁, hψ]
  have hBR : B * M₂ ↑u⁻¹ = 1 := by
    rw [← hR₂, ← hu, Units.mul_inv]
    change L₂ (1 ⊗ₜ[ℂ] 1) = 1
    simp [L₂, hψ]
  have hBL : N₂ ↑u⁻¹ * B = 1 := by
    rw [← hL₂, ← hu, Units.inv_mul]
    change L₂ (1 ⊗ₜ[ℂ] 1) = 1
    simp [L₂, hψ]
  exact ⟨isUnit_of_left_right_inv hAL hAR, isUnit_of_left_right_inv hBL hBR⟩

/-- **Remark 4.6 (power expansion)** (`main.tex` lines 665–681):
With $\nabla_{A,B} = L_A R_B - I$, if $(A, B)$ is $m$-isometric, then for every $n \ge m$,
$(L_A R_B)^n(I) = \sum_{j=0}^{m-1} \binom{n}{j} \nabla_{A,B}^j(I)$. -/
theorem remark_4_6_power_expansion {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {A B : 𝒜} {m n : ℕ} (hmn : m ≤ n)
    (hiso : IsMIsometric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    ((leftMul A * rightMul B) ^ n) 1 =
      ∑ j ∈ range m, (n.choose j : ℕ) • (((leftMul A * rightMul B - 1) ^ j) 1) := by
  let D : Module.End ℂ 𝒜 := leftMul A * rightMul B - 1
  have hneg : isoStep (fun _ : Fin 1 => A) (fun _ : Fin 1 => B) = -D := by
    ext X
    simp [D, isoStep_apply, elemOp_apply, mul_assoc]
  have hDm : (D ^ m) 1 = 0 := by
    rw [isMIsometric_iff, isoDelta_eq_isoStep_pow] at hiso
    have hpow : (isoStep (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) ^ m =
        (-1 : ℂ) ^ m • D ^ m := by
      rw [hneg, ← neg_one_smul ℂ D, smul_pow]
    rw [hpow, LinearMap.smul_apply] at hiso
    exact (smul_eq_zero.mp hiso).resolve_left (pow_ne_zero m (by norm_num))
  have hadd : leftMul A * rightMul B = D + 1 := by
    simp [D]
  have hcomm : Commute D (1 : Module.End ℂ 𝒜) := Commute.one_right D
  have hpow : (leftMul A * rightMul B) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : ℕ) • D ^ j := by
    rw [hadd, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul']
  rw [hpow, LinearMap.sum_apply]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
  rw [mem_range] at hj hnot
  rw [end_pow_apply_eq_zero_of_le hDm (by omega), smul_zero]

/-- **Remark 4.6 (left/right invertibility from $m$-isometry)** (`main.tex` line 682):
If $m \ge 1$ and $(A, B)$ is $m$-isometric, then $A$ is right invertible and $B$ is left
invertible. -/
theorem remark_4_6_left_right_invertible {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {A B : 𝒜} {m : ℕ} (_hm : 1 ≤ m)
    (hiso : IsMIsometric m (fun _ : Fin 1 => A) (fun _ : Fin 1 => B)) :
    (∃ R : 𝒜, A * R = 1) ∧ (∃ L : 𝒜, L * B = 1) := by
  rw [isMIsometric_iff, isoDelta_fin_one_one_eq_sum, Finset.sum_range_succ'] at hiso
  simp only [pow_zero, one_smul, Nat.choose_zero_right, mul_one] at hiso
  have h1 : (1 : 𝒜) =
      ∑ k ∈ range m,
        (-1 : ℂ) ^ k • ((m.choose (k + 1) : ℕ) • (A ^ (k + 1) * B ^ (k + 1))) := by
    have hneg := eq_neg_of_add_eq_zero_right hiso
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul, neg_neg]
  refine ⟨⟨∑ k ∈ range m,
      (-1 : ℂ) ^ k • ((m.choose (k + 1) : ℕ) • (A ^ k * B ^ (k + 1))), ?_⟩,
    ⟨∑ k ∈ range m,
      (-1 : ℂ) ^ k • ((m.choose (k + 1) : ℕ) • (A ^ (k + 1) * B ^ k)), ?_⟩⟩
  · rw [mul_sum, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_succ']
  · rw [sum_mul, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, ← pow_succ]

/-- **Remark 4.6 (invertibility from left/right invertibility and $m$-symmetry)**
(`main.tex` lines 658–687):
If $m \ge 1$, $S$ is left invertible, $T$ is right invertible, and $(S, T)$ is $m$-symmetric,
then both $S$ and $T$ are invertible. -/
theorem remark_4_6_isUnit_of_leftInv_rightInv {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {S T : 𝒜} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∃ E : 𝒜, E * S = 1) (hT : ∃ F : 𝒜, T * F = 1)
    (hsym : IsMSymmetric m (fun _ : Fin 1 => S) (fun _ : Fin 1 => T)) :
    IsUnit S ∧ IsUnit T := by
  rcases hS with ⟨E, hES⟩
  rcases hT with ⟨F, hTF⟩
  have hiso_ET : IsMIsometric m (fun _ : Fin 1 => E) (fun _ : Fin 1 => T) := by
    rw [isMIsometric_iff, isoDelta_fin_one_one_eq_sum]
    have h0 := congrArg (E ^ m * ·) ((isMSymmetric_iff _ _ _).mp hsym)
    rw [mul_zero, symDelta_one_eq_sum, mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
    rw [mul_smul_comm, mul_smul_comm]
    congr 2
    have hpowE : E ^ j * E ^ (m - j) = E ^ m := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc E ^ j * T ^ j
        = E ^ j * (E ^ (m - j) * S ^ (m - j)) * T ^ j := by
          rw [pow_left_inv_mul_pow hES, mul_one]
      _ = (E ^ j * E ^ (m - j)) * (S ^ (m - j) * T ^ j) := by
          simp only [mul_assoc]
      _ = E ^ m * (S ^ (m - j) * T ^ j) := by rw [hpowE]
  obtain ⟨_, ⟨L, hLT⟩⟩ := remark_4_6_left_right_invertible hm hiso_ET
  have huT : IsUnit T := isUnit_of_left_right_inv hLT hTF
  rcases huT with ⟨uT, rfl⟩
  have hiso_STinv : IsMIsometric m (fun _ : Fin 1 => S)
      (fun _ : Fin 1 => ((uT⁻¹ : 𝒜ˣ) : 𝒜)) := by
    rw [isMIsometric_iff, isoDelta_fin_one_one_eq_sum]
    have h0 := congrArg (· * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ m) ((isMSymmetric_iff _ _ _).mp hsym)
    rw [zero_mul, symDelta_one_eq_sum, sum_mul] at h0
    have hreflect :
        (-1 : ℂ) ^ m •
          ∑ k ∈ range (m + 1),
            (-1 : ℂ) ^ k • ((m.choose k : ℕ) • (S ^ k * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ k)) = 0 := by
      rw [← h0, Finset.smul_sum]
      rw [← Finset.sum_range_reflect (fun k =>
        (-1 : ℂ) ^ m • ((-1 : ℂ) ^ k • ((m.choose k : ℕ) • (S ^ k * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ k))))
        (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hjle : j ≤ m := by omega
      have hsub : m + 1 - 1 - j = m - j := by omega
      rw [hsub, Nat.choose_symm hjle, smul_smul, ← pow_add]
      have hpow_neg : (-1 : ℂ) ^ (m + (m - j)) = (-1 : ℂ) ^ j := by
        have hsum : m + (m - j) = 2 * (m - j) + j := by omega
        rw [hsum, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow_neg]
      simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
      rw [smul_mul_assoc, smul_mul_assoc]
      congr 2
      have hpowU : ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ j * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ (m - j) =
          ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ m := by rw [← pow_add, Nat.add_sub_of_le hjle]
      have hinv : (uT : 𝒜) ^ j * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ j = 1 :=
        units_pow_mul_inv_pow uT j
      calc S ^ (m - j) * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ (m - j)
          = S ^ (m - j) * ((uT : 𝒜) ^ j * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ j) *
              ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ (m - j) := by rw [hinv, mul_one]
        _ = (S ^ (m - j) * (uT : 𝒜) ^ j) *
              (((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ j * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ (m - j)) := by
            simp only [mul_assoc]
        _ = (S ^ (m - j) * (uT : 𝒜) ^ j) * ((uT⁻¹ : 𝒜ˣ) : 𝒜) ^ m := by rw [hpowU]
    exact (smul_eq_zero.mp hreflect).resolve_left (pow_ne_zero m (by norm_num))
  obtain ⟨⟨R, hSR⟩, _⟩ := remark_4_6_left_right_invertible hm hiso_STinv
  exact ⟨isUnit_of_left_right_inv hES hSR, uT.isUnit⟩

/-- **Remark 4.6 (tensor-product invertibility)** (`main.tex` lines 658–687):
In a nontrivial $\mathbb{C}$-algebra $\mathcal{A}$, if $S_1, S_2$ are left invertible, $T_1, T_2$
are right invertible, $m \ge 1$, and $(S_1 \otimes S_2, T_1 \otimes T_2)$ is $m$-symmetric,
then $S_1, S_2, T_1, T_2$ are all invertible. -/
theorem remark_4_6_tensor_isUnit {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    {S₁ S₂ T₁ T₂ : 𝒜} {m : ℕ} (hm : 1 ≤ m)
    (hS₁ : ∃ E₁ : 𝒜, E₁ * S₁ = 1) (hS₂ : ∃ E₂ : 𝒜, E₂ * S₂ = 1)
    (hT₁ : ∃ F₁ : 𝒜, T₁ * F₁ = 1) (hT₂ : ∃ F₂ : 𝒜, T₂ * F₂ = 1)
    (hsym : IsMSymmetric m (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂)) :
    IsUnit S₁ ∧ IsUnit S₂ ∧ IsUnit T₁ ∧ IsUnit T₂ := by
  rcases hS₁ with ⟨E₁, hE₁⟩
  rcases hS₂ with ⟨E₂, hE₂⟩
  rcases hT₁ with ⟨F₁, hF₁⟩
  rcases hT₂ with ⟨F₂, hF₂⟩
  have hS_left : ∃ E : 𝒜 ⊗[ℂ] 𝒜, E * (S₁ ⊗ₜ[ℂ] S₂) = 1 :=
    ⟨E₁ ⊗ₜ[ℂ] E₂, by rw [Algebra.TensorProduct.tmul_mul_tmul, hE₁, hE₂]; rfl⟩
  have hT_right : ∃ F : 𝒜 ⊗[ℂ] 𝒜, (T₁ ⊗ₜ[ℂ] T₂) * F = 1 :=
    ⟨F₁ ⊗ₜ[ℂ] F₂, by rw [Algebra.TensorProduct.tmul_mul_tmul, hF₁, hF₂]; rfl⟩
  obtain ⟨hS_unit, hT_unit⟩ := remark_4_6_isUnit_of_leftInv_rightInv hm hS_left hT_right hsym
  obtain ⟨hS₁_u, hS₂_u⟩ := isUnit_components_of_isUnit_tmul hS_unit
  obtain ⟨hT₁_u, hT₂_u⟩ := isUnit_components_of_isUnit_tmul hT_unit
  exact ⟨hS₁_u, hS₂_u, hT₁_u, hT₂_u⟩

private abbrev L2Seq : Type := lp (fun _ : ℕ => ℂ) 2

private lemma fact_one_le_two : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

private lemma l2Seq_not_finiteDimensional : ¬ FiniteDimensional ℂ L2Seq := by
  intro hfin
  have hlin : LinearIndependent ℂ (fun n : ℕ => lp.single (2 : ENNReal) n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hcoord : (∑ k ∈ s, g k • lp.single (2 : ENNReal) k (1 : ℂ)) i = 0 := by
      rw [hsum]; rfl
    have hsum_apply : (∑ k ∈ s, g k • lp.single (2 : ENNReal) k (1 : ℂ)) i =
        ∑ k ∈ s, g k * ((lp.single (2 : ENNReal) k (1 : ℂ) : L2Seq) i) := by
      clear hsum hi hcoord
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a • (lp.single (2 : ENNReal) a (1 : ℂ) : L2Seq)) i +
          (∑ k ∈ s, g k • lp.single (2 : ENNReal) k (1 : ℂ)) i = _
        rw [ih]; rfl
    rw [hsum_apply] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · rw [lp.single_apply_self, mul_one] at hcoord
      exact hcoord
    · intro j _ hji
      rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) (2 : ENNReal) j (1 : ℂ) hji.symm, mul_zero]
    · intro hnot; exact absurd hi hnot
  have : Finite ℕ := hlin.finite
  exact not_finite ℕ

private noncomputable def l2Nilpotent : BanachOp L2Seq :=
  have : Fact (1 ≤ (2 : ENNReal)) := fact_one_le_two
  let eval1 : L2Seq →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x => x 1
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
      1
      (fun x => by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x 1)
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp eval1

private lemma l2Nilpotent_apply (x : L2Seq) :
    l2Nilpotent x = lp.single (2 : ENNReal) 0 (x 1) := by
  have : Fact (1 ≤ (2 : ENNReal)) := fact_one_le_two
  rfl

private lemma l2Nilpotent_sq : l2Nilpotent ^ 2 = 0 := by
  ext x j
  rw [sq, mul_apply_eq_comp, l2Nilpotent_apply, l2Nilpotent_apply]
  have h0 : (lp.single (2 : ENNReal) 0 (x 1 : ℂ) : L2Seq) 1 = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) (2 : ENNReal) 0 (x 1 : ℂ) (by decide : (1 : ℕ) ≠ 0)
  rw [h0, lp.single_zero]
  rfl

private lemma l2Nilpotent_ne_zero : l2Nilpotent ≠ 0 := by
  intro h
  have h0 := congrArg (fun T : BanachOp L2Seq => (T (lp.single (2 : ENNReal) 1 (1 : ℂ))) 0) h
  rw [l2Nilpotent_apply, lp.single_apply_self, lp.single_apply_self] at h0
  exact one_ne_zero h0

/-- **Remark 4.6 (explicit counterexample on $\ell^2(\mathbb{N})$)** (`main.tex` lines 690–698):
On the infinite-dimensional complex Banach space $\ell^2(\mathbb{N})$, there exist invertible
operators $S_1, S_2, T_1, T_2 \in B(\ell^2(\mathbb{N}))$ such that
$(S_1 \otimes S_2, T_1 \otimes T_2)$ is strict $2$-symmetric, yet
$S_1 \otimes S_2 \ne T_1 \otimes T_2$ and no scalar $c \in \mathbb{C}$ satisfies
$S_1 = c T_1$ and $S_2 = c^{-1} T_2$. This refutes the asymptotic reduction claimed at the end
of Remark 4.6 (`main.tex` lines 690–698). -/
theorem remark_4_6_counterexample :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) ∧
    ∃ S₁ S₂ T₁ T₂ : BanachOp (lp (fun _ : ℕ => ℂ) 2),
      IsUnit S₁ ∧ IsUnit S₂ ∧ IsUnit T₁ ∧ IsUnit T₂ ∧
      IsStrictMSymmetric 2
        (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) ∧
      S₁ ⊗ₜ[ℂ] S₂ ≠ T₁ ⊗ₜ[ℂ] T₂ ∧
      ¬ ∃ c : ℂ, S₁ = c • T₁ ∧ S₂ = c⁻¹ • T₂ := by
  refine ⟨l2Seq_not_finiteDimensional, 1, 1, 1, 1 + l2Nilpotent,
    isUnit_one, isUnit_one, isUnit_one, ?_, ?_, ?_, ?_⟩
  · refine isUnit_of_left_right_inv (E := 1 - l2Nilpotent) (F := 1 - l2Nilpotent) ?_ ?_
    · calc (1 - l2Nilpotent) * (1 + l2Nilpotent) = 1 - l2Nilpotent ^ 2 := by noncomm_ring
        _ = 1 := by rw [l2Nilpotent_sq, sub_zero]
    · calc (1 + l2Nilpotent) * (1 - l2Nilpotent) = 1 - l2Nilpotent ^ 2 := by noncomm_ring
        _ = 1 := by rw [l2Nilpotent_sq, sub_zero]
  · have hstep1 :
        symDelta (fun _ : Fin 1 => (1 : BanachOp L2Seq) ⊗ₜ[ℂ] 1)
          (fun _ : Fin 1 => (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (1 + l2Nilpotent)) 1 1 =
        (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (-l2Nilpotent) := by
      rw [symDelta_one, ← symStep_def, symStep_apply]
      simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton]
      rw [mul_one, one_mul, ← TensorProduct.tmul_sub, sub_add_cancel_left]
    have hstep2 :
        symDelta (fun _ : Fin 1 => (1 : BanachOp L2Seq) ⊗ₜ[ℂ] 1)
          (fun _ : Fin 1 => (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (1 + l2Nilpotent)) 2 1 = 0 := by
      rw [symDelta_succ, mul_apply_eq_comp, hstep1, symStep_apply]
      simp only [tupleSum_def, Finset.univ_unique, Finset.sum_singleton,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [← TensorProduct.tmul_sub]
      have hcalc : -l2Nilpotent - -l2Nilpotent * (1 + l2Nilpotent) = l2Nilpotent ^ 2 := by
        noncomm_ring
      rw [hcalc, l2Nilpotent_sq, TensorProduct.tmul_zero]
    have h1_ne : (1 : BanachOp L2Seq) ≠ 0 := by
      intro h
      have h0 := congrArg (fun T : BanachOp L2Seq => (T (lp.single (2 : ENNReal) 0 (1 : ℂ))) 0) h
      simp at h0
    rw [isStrictMSymmetric_iff]
    refine ⟨by omega, hstep2, ?_⟩
    rw [show 2 - 1 = 1 by rfl, hstep1]
    exact tmul_ne_zero_of_ne_zero h1_ne (neg_ne_zero.mpr l2Nilpotent_ne_zero)
  · intro heq
    have hsub : (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (-l2Nilpotent) = 0 := by
      calc (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (-l2Nilpotent)
          = (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (1 - (1 + l2Nilpotent)) := by abel_nf
        _ = (1 : BanachOp L2Seq) ⊗ₜ[ℂ] 1 -
            (1 : BanachOp L2Seq) ⊗ₜ[ℂ] (1 + l2Nilpotent) := TensorProduct.tmul_sub _ _ _
        _ = 0 := sub_eq_zero.mpr heq
    have h1_ne : (1 : BanachOp L2Seq) ≠ 0 := by
      intro h
      have h0 := congrArg (fun T : BanachOp L2Seq => (T (lp.single (2 : ENNReal) 0 (1 : ℂ))) 0) h
      simp at h0
    exact tmul_ne_zero_of_ne_zero h1_ne (neg_ne_zero.mpr l2Nilpotent_ne_zero) hsub
  · rintro ⟨c, hc1, hc2⟩
    have hc_eq : c = 1 := by
      have h0 := congrArg (fun T : BanachOp L2Seq => (T (lp.single (2 : ENNReal) 0 (1 : ℂ))) 0) hc1
      simp at h0
      exact h0.symm
    rw [hc_eq, inv_one, one_smul] at hc2
    have hN0 : l2Nilpotent = 0 := by
      have h := congrArg (· - (1 : BanachOp L2Seq)) hc2
      simpa using h.symm
    exact l2Nilpotent_ne_zero hN0

/-- **Disproof of Remark 4.6's concluding claim** (`main.tex` lines 693–698):
Even on infinite-dimensional complex Banach spaces and even when all four operators
$S_1, S_2, T_1, T_2$ are invertible, $m$-symmetry of $(S_1 \otimes S_2, T_1 \otimes T_2)$ does
not imply $S_1 \otimes S_2 = T_1 \otimes T_2$. -/
theorem remark_4_6_disproof :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (_hinf : ¬ FiniteDimensional ℂ X) (m : ℕ) (_hm : 1 ≤ m)
        (S₁ S₂ T₁ T₂ : BanachOp X),
        (∃ E₁, E₁ * S₁ = 1) → (∃ E₂, E₂ * S₂ = 1) →
        (∃ F₁, T₁ * F₁ = 1) → (∃ F₂, T₂ * F₂ = 1) →
        IsMSymmetric m (fun _ : Fin 1 => S₁ ⊗ₜ[ℂ] S₂) (fun _ : Fin 1 => T₁ ⊗ₜ[ℂ] T₂) →
        S₁ ⊗ₜ[ℂ] S₂ = T₁ ⊗ₜ[ℂ] T₂ := by
  intro hall
  obtain ⟨hinf, S₁, S₂, T₁, T₂, hS₁, hS₂, hT₁, hT₂, hstrict, hne, _⟩ :=
    remark_4_6_counterexample
  rcases hS₁ with ⟨u₁, rfl⟩
  rcases hS₂ with ⟨u₂, rfl⟩
  rcases hT₁ with ⟨v₁, rfl⟩
  rcases hT₂ with ⟨v₂, rfl⟩
  exact hne (hall L2Seq hinf 2 (by omega) u₁ u₂ v₁ v₂
    ⟨↑u₁⁻¹, Units.inv_mul u₁⟩ ⟨↑u₂⁻¹, Units.inv_mul u₂⟩
    ⟨↑v₁⁻¹, Units.mul_inv v₁⟩ ⟨↑v₂⁻¹, Units.mul_inv v₂⟩
    hstrict.isMSymmetric)

end Remark46

end Papers.arxiv_2305_00898
