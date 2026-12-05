module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v1), https://arxiv.org/abs/2309.00335v1, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00335.Basic
public import Papers.arxiv_2309_00335.MainTheorem
public import Papers.arxiv_2309_00335.PauliAlgebra
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Tight-Binding Models with Bulk Dephasing and Strong $U(1)$ Symmetry

This module formalizes Subsection 4.4 (`sec:tb`) and Remark 9 (`eq:tb_general`) of Yoshida
(`arXiv:2309.00335v1`), establishing the strong $U(1)$ particle-number symmetry
$S = e^{i N_{\mathrm{tot}}}$ and proving that the Hamiltonian and bulk dephasing operators
generate the full $U(1)$ commutant both on general connected graphs and on periodic 1D
tight-binding chains.

## Main declarations

* `Papers.arxiv_2309_00335.particleCount`, `totalFermionNumber`, `u1ParticleSymmetry`:
  configuration particle count, total fermion number $N_{\mathrm{tot}} = \sum_j n_j$, and strong
  $U(1)$ symmetry $S = \exp(i N_{\mathrm{tot}})$, with diagonal forms, unitarity, and
  distinctness of the eigenvalues $e^{i\alpha}$ for $\alpha \in \mathbb{N}$
  (`exp_I_natCast_injective`).
* `Papers.arxiv_2309_00335.adjoin_hopping_eq_commutant`: generation of the $U(1)$ commutant
  $\{X \mid [S, X] = 0\}$ by the fermionic hopping operators $\{c_j^\dagger c_k\}_{j,k \in V}$.
* `Papers.arxiv_2309_00335.generalTightBindingHamiltonian`, `dephasingFermionLindblad`, and
  `generalTightBinding_adjoin_eq_commutant`: Remark 9 (`eq:tb_general`), extracting nearest-neighbor
  hopping terms via nested number-operator commutators and concatenating along graph walks.
* `Papers.arxiv_2309_00335.tightBindingChainHamiltonian` and
  `tightBindingChain_adjoin_eq_commutant`: Subsection 4.4 (`sec:tb`, `eq:spinless_dephasing`),
  generating the $U(1)$ commutant for the periodic 1D tight-binding chain for every $N \ge 1$.

## Source correspondence

* Section 4.4 (`sec:tb`, `eq:spinless_dephasing`): periodic 1D tight-binding chain with bulk
  dephasing $L_j = \sqrt{\gamma} n_j$, strong symmetry $S = e^{i N_{\mathrm{tot}}}$, and
  commutant generation.
* Remark 9 (`eq:tb_general`): tight-binding model with bulk dephasing on a general connected
  lattice $(\Lambda, B)$.
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2309_00335

section U1Symmetry

/-- Number of occupied sites (`s j = 0`) in a fermionic configuration `s : V → Fin 2`. -/
def particleCount {V : Type*} [Fintype V] (s : V → Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ s j = 0).card

lemma particleCount_apply {V : Type*} [Fintype V] (s : V → Fin 2) :
    particleCount s = (Finset.univ.filter fun j ↦ s j = 0).card :=
  rfl

/-- Total fermion number operator $N_{\mathrm{tot}} = \sum_{j \in V} n_j$. -/
noncomputable def totalFermionNumber (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ j : V, fermionNumber j

/-- Strong $U(1)$ particle-number symmetry operator $S = \exp(i N_{\mathrm{tot}})$. -/
noncomputable def u1ParticleSymmetry (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  NormedSpace.exp (Complex.I • totalFermionNumber V)

private lemma pauliNumber_apply (a b : Fin 2) :
    pauliNumber a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma fermionNumber_diagonal {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (j : V) :
    fermionNumber j = Matrix.diagonal fun s : V → Fin 2 ↦ if s j = 0 then (1 : ℂ) else 0 := by
  ext s t
  simp only [fermionNumber_eq_siteOp, siteOp_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pauliNumber_apply]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    split_ifs with hall
    · have hsj : s j ≠ t j := fun h ↦
        hst (funext fun k ↦ if hk : k = j then hk ▸ h else hall k hk)
      rw [pauliNumber_apply]
      exact ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ absurd (h0.trans h1.symm) hsj
    · rfl

/-- `totalFermionNumber V` is diagonal with eigenvalue `particleCount s` on configuration `s`. -/
theorem totalFermionNumber_diagonal (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    totalFermionNumber V =
      Matrix.diagonal fun s : V → Fin 2 ↦ ((Finset.univ.filter fun j ↦ s j = 0).card : ℂ) := by
  ext s t
  simp only [totalFermionNumber, fermionNumber_diagonal, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-- `u1ParticleSymmetry V` is diagonal with eigenvalue `exp (I * particleCount s)` on `s`. -/
theorem u1ParticleSymmetry_diagonal (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    u1ParticleSymmetry V =
      Matrix.diagonal fun s : V → Fin 2 ↦
        Complex.exp (Complex.I * ((Finset.univ.filter fun j ↦ s j = 0).card : ℂ)) := by
  rw [u1ParticleSymmetry, totalFermionNumber_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

/-- The strong $U(1)$ symmetry operator `u1ParticleSymmetry V` is unitary. -/
theorem u1ParticleSymmetry_mem_unitary (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    u1ParticleSymmetry V ∈ unitary (Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  rw [u1ParticleSymmetry_diagonal, Unitary.mem_iff]
  simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Pi.star_apply]
  have hunit : ∀ s : V → Fin 2,
      star (Complex.exp (Complex.I * ((Finset.univ.filter fun j ↦ s j = 0).card : ℂ))) *
        Complex.exp (Complex.I * ((Finset.univ.filter fun j ↦ s j = 0).card : ℂ)) = 1 := by
    intro s
    change starRingEnd ℂ _ * _ = 1
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_natCast, ← Complex.exp_add]
    simp
  refine ⟨?_, ?_⟩
  · ext s t
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hst
    · exact hunit s
    · rfl
  · ext s t
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hst
    · rw [mul_comm, hunit s]
    · rfl

/-- `u1ParticleSymmetry V` commutes with every single-site number operator `fermionNumber j`. -/
theorem commute_u1ParticleSymmetry_fermionNumber {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (j : V) :
    Commute (u1ParticleSymmetry V) (fermionNumber j) := by
  rw [u1ParticleSymmetry_diagonal, fermionNumber_diagonal]
  simp only [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal]
  congr 1
  ext s
  exact mul_comm _ _

/-- The eigenvalues `exp (i α)` for `α : ℕ` are pairwise distinct because `π` is irrational. -/
theorem exp_I_natCast_injective :
    Function.Injective fun α : ℕ ↦ Complex.exp (Complex.I * (α : ℂ)) := by
  intro α β h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hk' : (α : ℂ) = (β : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hk
  have hre : (α : ℝ) = (β : ℝ) + 2 * Real.pi * (k : ℝ) := by
    simpa using congr_arg Complex.re hk'
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, mul_zero, add_zero, Nat.cast_inj] at hre
    exact hre
  · exfalso
    have h2k : ((2 * k : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero hk0)
    have hpi : Real.pi = (((α : ℤ) - (β : ℤ) : ℤ) : ℝ) / ((2 * k : ℤ) : ℝ) := by
      rw [eq_div_iff h2k]
      push_cast
      linarith
    exact Irrational.ne_rational irrational_pi ((α : ℤ) - (β : ℤ)) (2 * k) hpi

end U1Symmetry

section HoppingCommutant

private noncomputable def jwSign {V : Type*} [Fintype V] [LinearOrder V]
    (m : V) (s : V → Fin 2) : ℂ :=
  ∏ l ∈ Finset.univ.filter (· < m), if s l = 0 then 1 else -1

private lemma jwSign_sq {V : Type*} [Fintype V] [LinearOrder V]
    (m : V) (s : V → Fin 2) : (jwSign m s) ^ 2 = 1 := by
  rw [jwSign, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  split_ifs <;> norm_num

private lemma pauliZ_apply (a b : Fin 2) :
    pauliZ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma pauliPlus_apply (a b : Fin 2) :
    pauliPlus a b = if a = 0 ∧ b = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma pauliMinus_apply (a b : Fin 2) :
    pauliMinus a b = if a = 1 ∧ b = 0 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma sigmaZ_eq_siteOp {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    sigmaZ j = siteOp j pauliZ :=
  rfl

private lemma fermionCreate_eq_jwString_mul {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (j : V) :
    fermionCreate j = jwString j * siteOp j pauliPlus :=
  rfl

private lemma fermionAnnihilate_eq_jwString_mul {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (j : V) :
    fermionAnnihilate j = jwString j * siteOp j pauliMinus :=
  rfl

private lemma jwString_diagonal {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (m : V) :
    jwString m = Matrix.diagonal (jwSign m) := by
  have hprod : ∀ S : Finset V,
      S.noncommProd sigmaZ (pairwise_commute_sigmaZ _) =
        Matrix.diagonal fun s : V → Fin 2 ↦ ∏ l ∈ S, if s l = 0 then 1 else -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      ext s t
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    | @insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
      have hZ : sigmaZ a = Matrix.diagonal fun s : V → Fin 2 ↦ if s a = 0 then 1 else -1 := by
        ext s t
        simp only [sigmaZ_eq_siteOp, siteOp_apply, Matrix.diagonal_apply]
        by_cases hst : s = t
        · subst hst
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pauliZ_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
          split_ifs with hall
          · have hsa : s a ≠ t a := fun h ↦
              hst (funext fun k ↦ if hk : k = a then hk ▸ h else hall k hk)
            rw [pauliZ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hsa]
          · rfl
      rw [hZ, Matrix.diagonal_mul_diagonal]
      congr 1
      ext s
      rw [Finset.prod_insert ha]
  exact hprod (Finset.univ.filter (· < m))

private lemma siteOp_pauliPlus_apply {V : Type*} [Fintype V] [DecidableEq V]
    (j : V) (s u : V → Fin 2) :
    siteOp j pauliPlus s u = if s j = 0 ∧ u = Function.update s j 1 then 1 else 0 := by
  rw [siteOp_apply]
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨hsj, rfl⟩
    rw [pauliPlus_apply]
    simp [hsj]
  · by_cases h01 : s j = 0 ∧ u j = 1
    · exfalso
      apply h2
      refine ⟨h01.1, funext fun l ↦ ?_⟩
      by_cases hlj : l = j
      · subst hlj; simp [h01.2]
      · simp [hlj, (h1 l hlj).symm]
    · rw [pauliPlus_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h01
  · exfalso
    rcases h2 with ⟨_, rfl⟩
    refine h1 fun l hlj ↦ by simp [hlj]
  · rfl

private lemma siteOp_pauliMinus_apply {V : Type*} [Fintype V] [DecidableEq V]
    (k : V) (u t : V → Fin 2) :
    siteOp k pauliMinus u t = if u k = 1 ∧ t = Function.update u k 0 then 1 else 0 := by
  rw [siteOp_apply]
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨huk, rfl⟩
    rw [pauliMinus_apply]
    simp [huk]
  · by_cases h10 : u k = 1 ∧ t k = 0
    · exfalso
      apply h2
      refine ⟨h10.1, funext fun l ↦ ?_⟩
      by_cases hlk : l = k
      · subst hlk; simp [h10.2]
      · simp [hlk, (h1 l hlk).symm]
    · rw [pauliMinus_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h10
  · exfalso
    rcases h2 with ⟨_, rfl⟩
    refine h1 fun l hlk ↦ by simp [hlk]
  · rfl

private lemma hop_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {j k : V} (hjk : j ≠ k) (s t : V → Fin 2) :
    (fermionCreate j * fermionAnnihilate k) s t =
      if s j = 0 ∧ s k = 1 ∧ t = Function.update (Function.update s j 1) k 0 then
        jwSign j s * jwSign k (Function.update s j 1)
      else 0 := by
  rw [fermionCreate_eq_jwString_mul, fermionAnnihilate_eq_jwString_mul,
    jwString_diagonal, jwString_diagonal, Matrix.mul_apply]
  have hterm : ∀ u : V → Fin 2,
      (Matrix.diagonal (jwSign j) * siteOp j pauliPlus) s u *
        (Matrix.diagonal (jwSign k) * siteOp k pauliMinus) u t =
      if s j = 0 ∧ u = Function.update s j 1 ∧ s k = 1 ∧
          t = Function.update (Function.update s j 1) k 0 then
        jwSign j s * jwSign k (Function.update s j 1)
      else 0 := by
    intro u
    simp only [Matrix.diagonal_mul, siteOp_pauliPlus_apply, siteOp_pauliMinus_apply]
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · rcases h3 with ⟨_, rfl, _, _⟩
      ring
    · exfalso
      obtain ⟨hsj, rfl⟩ := h1
      obtain ⟨huk, rfl⟩ := h2
      rw [Function.update_of_ne hjk.symm] at huk
      exact h3 ⟨hsj, rfl, huk, rfl⟩
    · exfalso
      obtain ⟨_, rfl, hsk, rfl⟩ := h3
      exact h2 ⟨by simpa [Function.update_of_ne hjk.symm] using hsk, rfl⟩
    · simp
    · exfalso
      obtain ⟨hsj, rfl, _, _⟩ := h3
      exact h1 ⟨hsj, rfl⟩
    · simp
    · exfalso
      obtain ⟨hsj, rfl, _, _⟩ := h3
      exact h1 ⟨hsj, rfl⟩
    · simp
  simp_rw [hterm]
  split_ifs with hcond
  · obtain ⟨hsj, hsk, ht⟩ := hcond
    rw [Finset.sum_eq_single (Function.update s j 1)]
    · simp [hsj, hsk, ht]
    · intro u _ hu
      simp [hu]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with hu
    · exact absurd ⟨hu.1, hu.2.2.1, hu.2.2.2⟩ hcond
    · rfl

private lemma particleCount_hop_step {V : Type*} [Fintype V] [DecidableEq V]
    {j k : V} (hjk : j ≠ k) {s : V → Fin 2} (hsj : s j = 0) (hsk : s k = 1) :
    particleCount (Function.update (Function.update s j 1) k 0) = particleCount s := by
  let S := Finset.univ.filter fun l ↦ s l = 0
  let S' := Finset.univ.filter fun l ↦ Function.update (Function.update s j 1) k 0 l = 0
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩
  have hkS : k ∉ S := by simp [S, hsk]
  have hk_erase : k ∉ S.erase j := fun h ↦ hkS (Finset.mem_of_mem_erase h)
  have hS'_eq : S' = insert k (S.erase j) := by
    ext l
    simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hlk : l = k
    · subst hlk
      simp [hsk]
    · by_cases hlj : l = j
      · subst hlj
        simp [hlk, hsj]
      · simp [hlk, hlj]
  change S'.card = S.card
  rw [hS'_eq, Finset.card_insert_of_notMem hk_erase, Finset.card_erase_add_one hjS]

/-- `u1ParticleSymmetry V` commutes with every fermionic hopping operator $c_j^\dagger c_k$. -/
theorem commute_u1ParticleSymmetry_hop {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (j k : V) :
    Commute (u1ParticleSymmetry V) (fermionCreate j * fermionAnnihilate k) := by
  by_cases hjk : j = k
  · subst hjk
    exact commute_u1ParticleSymmetry_fermionNumber j
  · rw [u1ParticleSymmetry_diagonal]
    ext s t
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hop_apply_of_ne hjk]
    split_ifs with hcond
    · obtain ⟨hsj, hsk, rfl⟩ := hcond
      have hcnt := particleCount_hop_step hjk hsj hsk
      simp only [particleCount_apply] at hcnt
      rw [hcnt, mul_comm]
    · simp

private lemma single_mem_adjoin_of_eq_particleCount {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] :
    ∀ (m : ℕ) (s t : V → Fin 2),
      particleCount s = particleCount t →
      (Finset.univ.filter fun l ↦ s l = 0 ∧ t l = 1).card = m →
      Matrix.single s t (1 : ℂ) ∈
        Algebra.adjoin ℂ
          ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
            ∃ j k : V, M = fermionCreate j * fermionAnnihilate k}) := by
  set A := Algebra.adjoin ℂ
    ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
      ∃ j k : V, M = fermionCreate j * fermionAnnihilate k})
  have hdiag : ∀ t : V → Fin 2, Matrix.single t t (1 : ℂ) ∈ A := by
    intro t
    rw [single_eq_noncommProd_siteOp t t]
    refine A.toSubmonoid.noncommProd_mem Finset.univ _ _ fun j _ ↦ ?_
    match ht : t j with
    | 0 =>
      have hn : fermionNumber j ∈ A := Algebra.subset_adjoin ⟨j, j, rfl⟩
      rwa [fermionNumber_eq_siteOp] at hn
    | 1 =>
      have hn : fermionNumber j ∈ A := Algebra.subset_adjoin ⟨j, j, rfl⟩
      have h1 : (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - fermionNumber j ∈ A :=
        A.sub_mem A.one_mem hn
      have hsite : (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) - fermionNumber j =
          siteOp j (Matrix.single 1 1 1) := by
        rw [fermionNumber_eq_siteOp, ← siteOp_one j, ← siteOp_sub]
        congr 1
        ext a b
        simp only [Matrix.sub_apply, Matrix.one_apply, pauliNumber_apply, Matrix.single_apply]
        fin_cases a <;> fin_cases b <;> simp
      rwa [hsite] at h1
  intro m
  induction m with
  | zero =>
    intro s t hcnt hm
    have hempty : (Finset.univ.filter fun l ↦ s l = 0 ∧ t l = 1) = ∅ :=
      Finset.card_eq_zero.mp hm
    have hsub : (Finset.univ.filter fun l ↦ s l = 0) ⊆ (Finset.univ.filter fun l ↦ t l = 0) := by
      intro l hl
      have hsl : s l = 0 := (Finset.mem_filter.mp hl).2
      have hnot1 : t l ≠ 1 := fun ht1 ↦ by
        have hmem : l ∈ Finset.univ.filter fun x ↦ s x = 0 ∧ t x = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ l, hsl, ht1⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty l hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
      rcases Fin.exists_fin_two.mp ⟨t l, rfl⟩ with htl | htl
      · exact htl
      · exact absurd htl hnot1
    have heq_set :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [particleCount_apply] using hcnt.ge)
    have hst : s = t := by
      ext l
      have hiff : s l = 0 ↔ t l = 0 := by
        have := Finset.ext_iff.mp heq_set l
        simpa using this
      rcases Fin.exists_fin_two.mp ⟨s l, rfl⟩ with hsl | hsl <;>
        rcases Fin.exists_fin_two.mp ⟨t l, rfl⟩ with htl | htl <;> simp_all
    subst hst
    exact hdiag s
  | succ d ih =>
    intro s t hcnt hm
    have hpos : 0 < (Finset.univ.filter fun l ↦ s l = 0 ∧ t l = 1).card := by omega
    obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hsj, htj⟩ := Finset.mem_filter.mp hj_mem
    have hex_k : ∃ k : V, s k = 1 ∧ t k = 0 := by
      by_contra! hall
      have hsub : (Finset.univ.filter fun l ↦ t l = 0) ⊆
          (Finset.univ.filter fun l ↦ s l = 0) := by
        intro l hl
        have htl : t l = 0 := (Finset.mem_filter.mp hl).2
        have hsl : s l = 0 := by
          rcases Fin.exists_fin_two.mp ⟨s l, rfl⟩ with h | h
          · exact h
          · exact absurd htl (hall l h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, hsl⟩
      have heq_set :=
        Finset.eq_of_subset_of_card_le hsub (by simpa [particleCount_apply] using hcnt.le)
      have hmem_t : j ∈ Finset.univ.filter fun l ↦ t l = 0 :=
        heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsj⟩
      have htj0 : t j = 0 := (Finset.mem_filter.mp hmem_t).2
      rw [htj] at htj0
      exact one_ne_zero htj0
    obtain ⟨k, hsk, htk⟩ := hex_k
    have hjk : j ≠ k := fun h ↦ by rw [h, hsk] at hsj; exact one_ne_zero hsj
    let s' := Function.update (Function.update s j 1) k 0
    have hs'_cnt : particleCount s' = particleCount t :=
      (particleCount_hop_step hjk hsj hsk).trans hcnt
    have hs'_card : (Finset.univ.filter fun l ↦ s' l = 0 ∧ t l = 1).card = d := by
      have hfilt : (Finset.univ.filter fun l ↦ s' l = 0 ∧ t l = 1) =
          (Finset.univ.filter fun l ↦ s l = 0 ∧ t l = 1).erase j := by
        ext l
        simp only [s', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hlj : l = j
        · subst hlj
          simp [Function.update_of_ne hjk]
        · by_cases hlk : l = k
          · subst hlk
            simp [htk]
          · simp [hlj, hlk]
      rw [hfilt, Finset.card_erase_of_mem hj_mem, hm, Nat.add_sub_cancel]
    have hs'_mem : Matrix.single s' t (1 : ℂ) ∈ A := ih s' t hs'_cnt hs'_card
    let c : ℂ := jwSign j s * jwSign k (Function.update s j 1)
    have hc_sq : c ^ 2 = 1 := by
      dsimp only [c]
      rw [mul_pow, jwSign_sq, jwSign_sq, one_mul]
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_sq
    have hmul : (fermionCreate j * fermionAnnihilate k) * Matrix.single s' t (1 : ℂ) =
        c • Matrix.single s t (1 : ℂ) := by
      ext a b
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hbt : b = t
      · subst hbt
        rw [Finset.sum_eq_single s']
        · simp only [Matrix.single_apply, and_true, ↓reduceIte, mul_one]
          rw [hop_apply_of_ne hjk a s']
          split_ifs with hcond hba hba
          · subst hba
            exact (mul_one c).symm
          · exfalso
            obtain ⟨haj, hak, hs'_eq⟩ := hcond
            apply hba
            refine funext fun l ↦ ?_
            by_cases hlk : l = k
            · subst hlk
              exact hsk.trans hak.symm
            · by_cases hlj : l = j
              · subst hlj
                exact hsj.trans haj.symm
              · have hl := congr_fun hs'_eq l
                simp only [s', Function.update_of_ne hlk, Function.update_of_ne hlj] at hl
                exact hl
          · exfalso
            subst hba
            exact hcond ⟨hsj, hsk, rfl⟩
          · simp
        · intro x _ hx
          simp [hx.symm]
        · intro hmem
          exact absurd (Finset.mem_univ s') hmem
      · simp only [Matrix.single_apply, Ne.symm hbt, and_false, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp
    have hhop_mem : fermionCreate j * fermionAnnihilate k ∈ A :=
      Algebra.subset_adjoin ⟨j, k, rfl⟩
    have hprod_mem : c • Matrix.single s t (1 : ℂ) ∈ A := by
      rw [← hmul]
      exact A.mul_mem hhop_mem hs'_mem
    have hinv : c⁻¹ • (c • Matrix.single s t (1 : ℂ)) ∈ A := A.smul_mem hprod_mem c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv

private noncomputable def commutantSubalgebra (V : Type*) [Fintype V] [DecidableEq V]
    [LinearOrder V] : Subalgebra ℂ (Matrix (V → Fin 2) (V → Fin 2) ℂ) where
  carrier := {Y : Matrix (V → Fin 2) (V → Fin 2) ℂ | Commute (u1ParticleSymmetry V) Y}
  mul_mem' ha hb := ha.mul_right hb
  one_mem' := Commute.one_right _
  add_mem' ha hb := ha.add_right hb
  zero_mem' := Commute.zero_right _
  algebraMap_mem' c := (Algebra.commutes c _).symm

/-- **Characterization of the $U(1)$ commutant**: the subalgebra generated by the fermionic
hopping operators $\{c_j^\dagger c_k\}_{j,k \in V}$ equals the commutant of
`u1ParticleSymmetry V`. -/
theorem adjoin_hopping_eq_commutant (V : Type*) [Fintype V] [DecidableEq V] [LinearOrder V] :
    (Algebra.adjoin ℂ
        ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
          ∃ j k : V, M = fermionCreate j * fermionAnnihilate k}) :
      Set (Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
      {X : Matrix (V → Fin 2) (V → Fin 2) ℂ | Commute (u1ParticleSymmetry V) X} := by
  set A := Algebra.adjoin ℂ
    ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
      ∃ j k : V, M = fermionCreate j * fermionAnnihilate k})
  ext X
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hle : A ≤ commutantSubalgebra V := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, k, rfl⟩
      exact commute_u1ParticleSymmetry_hop j k
    exact hle hX
  · have hdecomp : X = ∑ s : V → Fin 2, ∑ t : V → Fin 2, X s t • Matrix.single s t (1 : ℂ) := by
      ext s' t'
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single s']
      · rw [Finset.sum_eq_single t']
        · simp
        · intro b _ hb
          simp [hb]
        · intro hmem
          exact absurd (Finset.mem_univ t') hmem
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha]
      · intro hmem
        exact absurd (Finset.mem_univ s') hmem
    rw [hdecomp]
    refine A.sum_mem fun s _ ↦ A.sum_mem fun t _ ↦ ?_
    by_cases hst : X s t = 0
    · simp [hst, A.zero_mem]
    · have hentry := congr_fun (congr_fun hX.eq s) t
      rw [u1ParticleSymmetry_diagonal] at hentry
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have hexp_eq :
          Complex.exp (Complex.I * ((Finset.univ.filter fun j ↦ s j = 0).card : ℂ)) =
            Complex.exp (Complex.I * ((Finset.univ.filter fun j ↦ t j = 0).card : ℂ)) :=
        mul_right_cancel₀ hst (hentry.trans (mul_comm _ _))
      have hcnt : particleCount s = particleCount t := exp_I_natCast_injective hexp_eq
      exact A.smul_mem (single_mem_adjoin_of_eq_particleCount _ s t hcnt rfl) (X s t)

end HoppingCommutant

section GeneralTightBinding

/-- Tight-binding Hamiltonian $H = \sum_{j,k \in V} t_{j,k} c_j^\dagger c_k + \delta \mathbb{I}$
on a general vertex set `V` (Remark 9, Equation 22 of `arXiv:2309.00335v1`). -/
noncomputable def generalTightBindingHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (t : V → V → ℂ) (δ : ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ j : V, ∑ k : V, t j k • (fermionCreate j * fermionAnnihilate k) + (δ : ℂ) • 1

/-- Bulk dephasing Lindblad operator $L_j = \sqrt{\gamma_j} n_j$ at site `j : V`. -/
noncomputable def dephasingFermionLindblad {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (γ : V → ℝ) (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (Real.sqrt (γ j) : ℂ) • fermionNumber j

/-- When $t_{j,k} = t_{k,j}^*$, `generalTightBindingHamiltonian t δ` is Hermitian. -/
theorem generalTightBindingHamiltonian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {t : V → V → ℂ} (ht : ∀ j k, t j k = star (t k j)) (δ : ℝ) :
    (generalTightBindingHamiltonian t δ).IsHermitian := by
  change (generalTightBindingHamiltonian t δ)ᴴ = generalTightBindingHamiltonian t δ
  simp only [generalTightBindingHamiltonian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, fermionCreate_conjTranspose,
    fermionAnnihilate_conjTranspose, Matrix.conjTranspose_one]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ht j k]
  · simp

/-- Every bulk dephasing operator `dephasingFermionLindblad γ j` is Hermitian. -/
theorem dephasingFermionLindblad_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (γ : V → ℝ) (j : V) :
    (dephasingFermionLindblad γ j).IsHermitian := by
  change (dephasingFermionLindblad γ j)ᴴ = dephasingFermionLindblad γ j
  simp [dephasingFermionLindblad, Matrix.conjTranspose_smul, (fermionNumber_isHermitian j).eq]

/-- `u1ParticleSymmetry V` is a strong symmetry of `(generalTightBindingHamiltonian t δ,
dephasingFermionLindblad γ)`. -/
theorem generalTightBinding_isStrongSymmetry {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (t : V → V → ℂ) (δ : ℝ) (γ : V → ℝ) :
    u1ParticleSymmetry V ∈ unitary (Matrix (V → Fin 2) (V → Fin 2) ℂ) ∧
      Commute (u1ParticleSymmetry V) (generalTightBindingHamiltonian t δ) ∧
      ∀ j : V, Commute (u1ParticleSymmetry V) (dephasingFermionLindblad γ j) := by
  refine ⟨u1ParticleSymmetry_mem_unitary V, ?_, fun j ↦ ?_⟩
  · unfold generalTightBindingHamiltonian
    refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
    refine Commute.sum_right Finset.univ _ _ fun j _ ↦
      Commute.sum_right Finset.univ _ _ fun k _ ↦ ?_
    exact (commute_u1ParticleSymmetry_hop j k).smul_right _
  · exact (commute_u1ParticleSymmetry_fermionNumber j).smul_right _

/-- Single commutator $[n_j, H]$ for `generalTightBindingHamiltonian t δ` (Equation 18 of
`arXiv:2309.00335v1`). -/
theorem comm_fermionNumber_generalTightBindingHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] (t : V → V → ℂ) (δ : ℝ) (j : V) :
    fermionNumber j * generalTightBindingHamiltonian t δ -
      generalTightBindingHamiltonian t δ * fermionNumber j =
        ∑ k ∈ Finset.univ.erase j,
          (t j k • (fermionCreate j * fermionAnnihilate k) -
            t k j • (fermionCreate k * fermionAnnihilate j)) := by
  unfold generalTightBindingHamiltonian
  have h1 : fermionNumber j * ((δ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) -
      ((δ : ℂ) • (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ)) * fermionNumber j = 0 := by
    simp
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, h1, add_zero, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsplit_outer : ∀ a : V,
      fermionNumber j * ∑ b : V, t a b • (fermionCreate a * fermionAnnihilate b) -
        (∑ b : V, t a b • (fermionCreate a * fermionAnnihilate b)) * fermionNumber j =
      ∑ b : V, t a b •
        (fermionNumber j * (fermionCreate a * fermionAnnihilate b) -
          (fermionCreate a * fermionAnnihilate b) * fermionNumber j) := by
    intro a
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  simp_rw [hsplit_outer]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag_j : ∑ b : V, t j b •
      (fermionNumber j * (fermionCreate j * fermionAnnihilate b) -
        (fermionCreate j * fermionAnnihilate b) * fermionNumber j) =
      ∑ k ∈ Finset.univ.erase j, t j k • (fermionCreate j * fermionAnnihilate k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hjj : fermionNumber j * (fermionCreate j * fermionAnnihilate j) -
        (fermionCreate j * fermionAnnihilate j) * fermionNumber j = 0 := sub_self _
    rw [hjj, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [comm_fermionNumber_hop_left (Finset.ne_of_mem_erase hk).symm]
  have hoff_j : ∑ a ∈ Finset.univ.erase j, ∑ b : V, t a b •
      (fermionNumber j * (fermionCreate a * fermionAnnihilate b) -
        (fermionCreate a * fermionAnnihilate b) * fermionNumber j) =
      ∑ k ∈ Finset.univ.erase j, -(t k j • (fermionCreate k * fermionAnnihilate j)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haj : a ≠ j := Finset.ne_of_mem_erase ha
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∑ b ∈ Finset.univ.erase j, t a b •
        (fermionNumber j * (fermionCreate a * fermionAnnihilate b) -
          (fermionCreate a * fermionAnnihilate b) * fermionNumber j) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hjb : j ≠ b := (Finset.ne_of_mem_erase hb).symm
      rw [sub_eq_zero.mpr (commute_fermionNumber_hop_of_ne haj.symm hjb).eq, smul_zero]
    rw [hrest, add_zero, comm_fermionNumber_hop_right haj.symm, smul_neg]
  rw [hdiag_j, hoff_j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sub_eq_add_neg]

/-- Double commutator $[n_k, [n_j, H]] = -(t_{j,k} c_j^\dagger c_k + t_{k,j} c_k^\dagger c_j)$
for distinct sites `j ≠ k` (Equation 19 of `arXiv:2309.00335v1`). -/
theorem double_comm_fermionNumber_generalTightBindingHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] (t : V → V → ℂ) (δ : ℝ) {j k : V} (hjk : j ≠ k) :
    fermionNumber k *
        (fermionNumber j * generalTightBindingHamiltonian t δ -
          generalTightBindingHamiltonian t δ * fermionNumber j) -
      (fermionNumber j * generalTightBindingHamiltonian t δ -
        generalTightBindingHamiltonian t δ * fermionNumber j) * fermionNumber k =
        -(t j k • (fermionCreate j * fermionAnnihilate k) +
          t k j • (fermionCreate k * fermionAnnihilate j)) := by
  rw [comm_fermionNumber_generalTightBindingHamiltonian t δ j, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hk_mem]
  have hrest : ∑ l ∈ (Finset.univ.erase j).erase k,
      (fermionNumber k *
          (t j l • (fermionCreate j * fermionAnnihilate l) -
            t l j • (fermionCreate l * fermionAnnihilate j)) -
        (t j l • (fermionCreate j * fermionAnnihilate l) -
          t l j • (fermionCreate l * fermionAnnihilate j)) * fermionNumber k) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have hc1 := (commute_fermionNumber_hop_of_ne hjk.symm hlk.symm).eq
    have hc2 := (commute_fermionNumber_hop_of_ne hlk.symm hjk.symm).eq
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hc1, hc2,
      sub_self]
  rw [hrest, add_zero]
  have hc_right := comm_fermionNumber_hop_right hjk.symm
  have hc_left := comm_fermionNumber_hop_left hjk.symm
  calc
    fermionNumber k *
        (t j k • (fermionCreate j * fermionAnnihilate k) -
          t k j • (fermionCreate k * fermionAnnihilate j)) -
      (t j k • (fermionCreate j * fermionAnnihilate k) -
        t k j • (fermionCreate k * fermionAnnihilate j)) * fermionNumber k
        = t j k • (fermionNumber k * (fermionCreate j * fermionAnnihilate k) -
            (fermionCreate j * fermionAnnihilate k) * fermionNumber k) -
          t k j • (fermionNumber k * (fermionCreate k * fermionAnnihilate j) -
            (fermionCreate k * fermionAnnihilate j) * fermionNumber k) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          abel
    _ = t j k • (-(fermionCreate j * fermionAnnihilate k)) -
          t k j • (fermionCreate k * fermionAnnihilate j) := by
          rw [hc_right, hc_left]
    _ = -(t j k • (fermionCreate j * fermionAnnihilate k) +
          t k j • (fermionCreate k * fermionAnnihilate j)) := by
          rw [smul_neg, neg_add, sub_eq_add_neg]

/-- Triple commutator $[n_j, [n_k, [n_j, H]]] = -(t_{j,k} c_j^\dagger c_k - t_{k,j} c_k^\dagger
c_j)$ for distinct sites `j ≠ k` (Equation 20 of `arXiv:2309.00335v1`). -/
theorem triple_comm_fermionNumber_generalTightBindingHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] (t : V → V → ℂ) (δ : ℝ) {j k : V} (hjk : j ≠ k) :
    fermionNumber j *
        (fermionNumber k *
            (fermionNumber j * generalTightBindingHamiltonian t δ -
              generalTightBindingHamiltonian t δ * fermionNumber j) -
          (fermionNumber j * generalTightBindingHamiltonian t δ -
            generalTightBindingHamiltonian t δ * fermionNumber j) * fermionNumber k) -
      (fermionNumber k *
          (fermionNumber j * generalTightBindingHamiltonian t δ -
            generalTightBindingHamiltonian t δ * fermionNumber j) -
        (fermionNumber j * generalTightBindingHamiltonian t δ -
          generalTightBindingHamiltonian t δ * fermionNumber j) * fermionNumber k) *
        fermionNumber j =
        -(t j k • (fermionCreate j * fermionAnnihilate k) -
          t k j • (fermionCreate k * fermionAnnihilate j)) := by
  rw [double_comm_fermionNumber_generalTightBindingHamiltonian t δ hjk]
  have hc_left := comm_fermionNumber_hop_left hjk
  have hc_right := comm_fermionNumber_hop_right hjk
  calc
    fermionNumber j *
        (-(t j k • (fermionCreate j * fermionAnnihilate k) +
          t k j • (fermionCreate k * fermionAnnihilate j))) -
      (-(t j k • (fermionCreate j * fermionAnnihilate k) +
        t k j • (fermionCreate k * fermionAnnihilate j))) * fermionNumber j
        = -(t j k • (fermionNumber j * (fermionCreate j * fermionAnnihilate k) -
              (fermionCreate j * fermionAnnihilate k) * fermionNumber j) +
            t k j • (fermionNumber j * (fermionCreate k * fermionAnnihilate j) -
              (fermionCreate k * fermionAnnihilate j) * fermionNumber j)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_add]
          abel
    _ = -(t j k • (fermionCreate j * fermionAnnihilate k) +
          t k j • (-(fermionCreate k * fermionAnnihilate j))) := by
          rw [hc_left, hc_right]
    _ = -(t j k • (fermionCreate j * fermionAnnihilate k) -
          t k j • (fermionCreate k * fermionAnnihilate j)) := by
          rw [smul_neg, sub_eq_add_neg]

/-- Explicit extraction of the identity operator $\mathbb{I}$ from
`generalTightBindingHamiltonian t δ` when $\delta \neq 0$ (Section 4.4 of
`arXiv:2309.00335v1`). -/
theorem one_eq_inv_delta_smul_sub_hopping {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (t : V → V → ℂ) {δ : ℝ} (hδ : δ ≠ 0) :
    ((δ : ℂ)⁻¹) •
        (generalTightBindingHamiltonian t δ -
          ∑ j : V, ∑ k : V, t j k • (fermionCreate j * fermionAnnihilate k)) = 1 := by
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  rw [generalTightBindingHamiltonian, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδC,
    one_smul]

/-- **Remark 9 (`eq:tb_general`)**: For a Hermitian tight-binding Hamiltonian on a connected
graph `G` with nonzero nearest-neighbor hoppings and positive bulk dephasing rates `γ j > 0`,
the algebra generated by `H` and `{L_j}` equals the full $U(1)$ commutant. -/
theorem generalTightBinding_adjoin_eq_commutant {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} (hG : G.Connected)
    {t : V → V → ℂ} (ht_herm : ∀ j k, t j k = star (t k j))
    (ht_adj : ∀ j k, G.Adj j k → t j k ≠ 0) (δ : ℝ)
    {γ : V → ℝ} (hγ : ∀ j, 0 < γ j) :
    (Algebra.adjoin ℂ
        (insert (generalTightBindingHamiltonian t δ)
          (Set.range (dephasingFermionLindblad γ))) :
      Set (Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
      {X : Matrix (V → Fin 2) (V → Fin 2) ℂ | Commute (u1ParticleSymmetry V) X} := by
  set H := generalTightBindingHamiltonian t δ
  set A := Algebra.adjoin ℂ (insert H (Set.range (dephasingFermionLindblad γ)))
  have hH_mem : H ∈ A := Algebra.subset_adjoin (Set.mem_insert H _)
  have hn_mem : ∀ j : V, fermionNumber j ∈ A := by
    intro j
    have hLj : dephasingFermionLindblad γ j ∈ A :=
      Algebra.subset_adjoin (Set.mem_insert_of_mem H ⟨j, rfl⟩)
    have hsqrt_ne : (Real.sqrt (γ j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ j)).ne'
    have hsmul : ((Real.sqrt (γ j) : ℂ)⁻¹) • dephasingFermionLindblad γ j ∈ A :=
      A.smul_mem hLj _
    rwa [dephasingFermionLindblad, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at hsmul
  have hedge : ∀ j k : V, G.Adj j k → fermionCreate j * fermionAnnihilate k ∈ A := by
    intro j k hadj
    have hjk : j ≠ k := G.ne_of_adj hadj
    let D2 := fermionNumber k * (fermionNumber j * H - H * fermionNumber j) -
      (fermionNumber j * H - H * fermionNumber j) * fermionNumber k
    let D3 := fermionNumber j * D2 - D2 * fermionNumber j
    have hD2_mem : D2 ∈ A := by
      have hD1 : fermionNumber j * H - H * fermionNumber j ∈ A :=
        A.sub_mem (A.mul_mem (hn_mem j) hH_mem) (A.mul_mem hH_mem (hn_mem j))
      exact A.sub_mem (A.mul_mem (hn_mem k) hD1) (A.mul_mem hD1 (hn_mem k))
    have hD3_mem : D3 ∈ A :=
      A.sub_mem (A.mul_mem (hn_mem j) hD2_mem) (A.mul_mem hD2_mem (hn_mem j))
    have hD2_eq : D2 = -(t j k • (fermionCreate j * fermionAnnihilate k) +
        t k j • (fermionCreate k * fermionAnnihilate j)) :=
      double_comm_fermionNumber_generalTightBindingHamiltonian t δ hjk
    have hD3_eq : D3 = -(t j k • (fermionCreate j * fermionAnnihilate k) -
        t k j • (fermionCreate k * fermionAnnihilate j)) :=
      triple_comm_fermionNumber_generalTightBindingHamiltonian t δ hjk
    have hsum_mem : (-((1 : ℂ) / 2)) • (D2 + D3) ∈ A :=
      A.smul_mem (A.add_mem hD2_mem hD3_mem) _
    have hlin : (-((1 : ℂ) / 2)) • (D2 + D3) =
        t j k • (fermionCreate j * fermionAnnihilate k) := by
      rw [hD2_eq, hD3_eq]
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
        smul_eq_mul]
      ring
    rw [hlin] at hsum_mem
    have htjk : t j k ≠ 0 := ht_adj j k hadj
    have htkj : t k j ≠ 0 := by
      rw [ht_herm k j]
      exact star_ne_zero.mpr htjk
    have _ := htkj
    have hhop := A.smul_mem hsum_mem (t j k)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ htjk, one_smul] at hhop
  have hwalk : ∀ {j k : V}, G.Walk j k → fermionCreate j * fermionAnnihilate k ∈ A := by
    intro j k p
    induction p with
    | nil => exact hn_mem _
    | @cons u v w hadj p' ih =>
      by_cases huw : u = w
      · subst huw
        exact hn_mem u
      · rw [← comm_hop_hop_of_ne huw]
        exact A.sub_mem (A.mul_mem (hedge u v hadj) ih) (A.mul_mem ih (hedge u v hadj))
  have hall_hop : ∀ j k : V, fermionCreate j * fermionAnnihilate k ∈ A := fun j k ↦
    let ⟨p⟩ := hG.preconnected j k
    hwalk p
  ext X
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hle : A ≤ commutantSubalgebra V := by
      refine Algebra.adjoin_le ?_
      intro Y hY
      obtain ⟨_, hSH, hSL⟩ := generalTightBinding_isStrongSymmetry t δ γ
      rcases Set.mem_insert_iff.mp hY with rfl | ⟨j, rfl⟩
      · exact hSH
      · exact hSL j
    exact hle hX
  · have hX_hop : X ∈ Algebra.adjoin ℂ
        ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
          ∃ j k : V, M = fermionCreate j * fermionAnnihilate k}) := by
      rw [← SetLike.mem_coe, adjoin_hopping_eq_commutant V]
      exact hX
    have hle : Algebra.adjoin ℂ
        ({M : Matrix (V → Fin 2) (V → Fin 2) ℂ |
          ∃ j k : V, M = fermionCreate j * fermionAnnihilate k}) ≤ A := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, k, rfl⟩
      exact hall_hop j k
    exact hle hX_hop

end GeneralTightBinding

section PeriodicTightBindingChain

/-- Periodic 1D tight-binding chain Hamiltonian
$H = t \sum_{j=1}^N (c_j^\dagger c_{j+1} + c_{j+1}^\dagger c_j) + \delta \mathbb{I}_{2^N}$
(Subsection 4.4, Equation 17 of `arXiv:2309.00335v1`). -/
noncomputable def tightBindingChainHamiltonian (N : ℕ) [NeZero N] (t δ : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (t : ℂ) • ∑ j : Fin N,
    (fermionCreate j *
      fermionAnnihilate ⟨(j.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ +
    fermionCreate ⟨(j.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ *
      fermionAnnihilate j) + (δ : ℂ) • 1

lemma tightBindingChainHamiltonian_isHermitian (N : ℕ) [NeZero N] (t δ : ℝ) :
    (tightBindingChainHamiltonian N t δ).IsHermitian := by
  change (tightBindingChainHamiltonian N t δ)ᴴ = tightBindingChainHamiltonian N t δ
  simp only [tightBindingChainHamiltonian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, fermionCreate_conjTranspose,
    fermionAnnihilate_conjTranspose, Matrix.conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, add_comm]

lemma commute_u1ParticleSymmetry_tightBindingChainHamiltonian (N : ℕ) [NeZero N] (t δ : ℝ) :
    Commute (u1ParticleSymmetry (Fin N)) (tightBindingChainHamiltonian N t δ) := by
  rw [tightBindingChainHamiltonian]
  refine Commute.add_right ((Commute.sum_right Finset.univ _ _ fun j _ ↦
    Commute.add_right (commute_u1ParticleSymmetry_hop _ _)
      (commute_u1ParticleSymmetry_hop _ _)).smul_right _) ((Commute.one_right _).smul_right _)

private def chainGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj j k := j ≠ k ∧ (k.1 = (j.1 + 1) % N ∨ j.1 = (k.1 + 1) % N)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableChainGraphAdj (N : ℕ) : DecidableRel (chainGraph N).Adj :=
  fun j k ↦ inferInstanceAs
    (Decidable (j ≠ k ∧ (k.1 = (j.1 + 1) % N ∨ j.1 = (k.1 + 1) % N)))

private lemma chainGraph_connected (N : ℕ) [NeZero N] : (chainGraph N).Connected where
  preconnected := by
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let z : Fin N := ⟨0, hN⟩
    have hreach0 : ∀ (m : ℕ) (hm : m < N), (chainGraph N).Reachable z ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        exact SimpleGraph.Reachable.refl z
      | succ d ih =>
        intro hd
        have hd' : d < N := Nat.lt_of_succ_lt hd
        refine (ih hd').trans (SimpleGraph.Adj.reachable ?_)
        refine ⟨?_, Or.inl ?_⟩
        · intro heq
          have := congr_arg Fin.val heq
          dsimp only at this
          omega
        · dsimp only
          rw [Nat.mod_eq_of_lt hd]
    intro j k
    exact (hreach0 j.1 j.2).symm.trans (hreach0 k.1 k.2)
  nonempty := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩

private def chainNext (N : ℕ) [NeZero N] (j : Fin N) : Fin N :=
  ⟨(j.1 + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

private def chainPrev (N : ℕ) [NeZero N] (k : Fin N) : Fin N :=
  ⟨(k.1 + (N - 1)) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

private lemma chainNext_chainPrev (N : ℕ) [NeZero N] (k : Fin N) :
    chainNext N (chainPrev N k) = k := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  simp only [chainNext, chainPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show k.1 + (N - 1) + 1 = k.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

private lemma chainPrev_chainNext (N : ℕ) [NeZero N] (j : Fin N) :
    chainPrev N (chainNext N j) = j := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext
  simp only [chainNext, chainPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show j.1 + 1 + (N - 1) = j.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma tightBindingChainHamiltonian_eq_general_of_two (t δ : ℝ) :
    tightBindingChainHamiltonian 2 t δ =
      generalTightBindingHamiltonian
        (fun j k : Fin 2 ↦ if j ≠ k then (2 * (t : ℂ)) else 0) δ := by
  simp only [tightBindingChainHamiltonian, generalTightBindingHamiltonian, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one]
  have h01 : (⟨(0 + 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext rfl
  have h10 : (⟨(1 + 1) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
  rw [h01, h10]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ne_eq,
    zero_ne_one, not_false_eq_true, ↓reduceIte, one_ne_zero, not_true_eq_false, zero_mul,
    add_zero, zero_add]
  ring

private lemma tightBindingChainHamiltonian_eq_general_of_three_le {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (t δ : ℝ) :
    tightBindingChainHamiltonian N t δ =
      generalTightBindingHamiltonian
        (fun j k : Fin N ↦ if (chainGraph N).Adj j k then (t : ℂ) else 0) δ := by
  simp only [tightBindingChainHamiltonian, generalTightBindingHamiltonian]
  congr 1
  have hrow : ∀ j : Fin N,
      (∑ k : Fin N, (if (chainGraph N).Adj j k then (t : ℂ) else 0) •
        (fermionCreate j * fermionAnnihilate k)) =
      (t : ℂ) • (fermionCreate j * fermionAnnihilate (chainNext N j)) +
        (t : ℂ) • (fermionCreate j * fermionAnnihilate (chainPrev N j)) := by
    intro j
    have hj : j.1 < N := j.2
    have hne_np : chainNext N j ≠ chainPrev N j := by
      intro heq
      have h1 : (chainNext N (chainNext N j)).1 = (chainNext N (chainPrev N j)).1 :=
        congr_arg (fun x ↦ (chainNext N x).1) heq
      rw [chainNext_chainPrev] at h1
      simp only [chainNext] at h1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      have hmod2 : (j.1 + 1 + 1) % N = if j.1 + 2 < N then j.1 + 2 else j.1 + 2 - N := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at h1
      split_ifs at h1 <;> omega
    have hadj_next : (chainGraph N).Adj j (chainNext N j) := by
      refine ⟨?_, Or.inl rfl⟩
      intro heq
      have hval := congr_arg Fin.val heq
      simp only [chainNext] at hval
      have hmod1 : (j.1 + 1) % N = if j.1 + 1 < N then j.1 + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heqN : j.1 + 1 = N := by omega
          rw [heqN, Nat.mod_self]
      rw [hmod1] at hval
      split_ifs at hval <;> omega
    have hadj_prev : (chainGraph N).Adj j (chainPrev N j) := by
      refine SimpleGraph.Adj.symm ⟨?_, Or.inl (congr_arg Fin.val (chainNext_chainPrev N j)).symm⟩
      intro heq
      have h1 := congr_arg (chainNext N) heq
      rw [chainNext_chainPrev] at h1
      exact hadj_next.1 h1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (chainNext N j))]
    have hprev_mem : chainPrev N j ∈ Finset.univ.erase (chainNext N j) :=
      Finset.mem_erase.mpr ⟨hne_np.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hprev_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase (chainNext N j)).erase (chainPrev N j),
        (if (chainGraph N).Adj j k then (t : ℂ) else 0) •
          (fermionCreate j * fermionAnnihilate k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkp : k ≠ chainPrev N j := Finset.ne_of_mem_erase hk
      have hkn : k ≠ chainNext N j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      have hnot_adj : ¬ (chainGraph N).Adj j k := by
        rintro ⟨_, h1 | h2⟩
        · exact hkn (Fin.ext h1)
        · have h2' : chainNext N k = j := Fin.ext h2.symm
          rw [← h2', chainPrev_chainNext] at hkp
          exact hkp rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_adj, zero_smul]
    rw [hrest, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd hadj_next h,
      ite_eq_left_iff.mpr fun h ↦ absurd hadj_prev h]
  have hsum_eq :
      (∑ j : Fin N, ∑ k : Fin N,
        (if (chainGraph N).Adj j k then (t : ℂ) else 0) •
          (fermionCreate j * fermionAnnihilate k)) =
      ∑ j : Fin N,
        ((t : ℂ) • (fermionCreate j * fermionAnnihilate (chainNext N j)) +
          (t : ℂ) • (fermionCreate j * fermionAnnihilate (chainPrev N j))) :=
    Finset.sum_congr rfl fun j _ ↦ hrow j
  rw [hsum_eq, Finset.sum_add_distrib, smul_add, Finset.smul_sum, Finset.smul_sum,
    Finset.sum_add_distrib]
  congr 1
  have hreindex : ∑ j : Fin N, (t : ℂ) • (fermionCreate j * fermionAnnihilate (chainPrev N j)) =
      ∑ j : Fin N, (t : ℂ) • (fermionCreate (chainNext N j) * fermionAnnihilate j) := by
    refine Fintype.sum_bijective (chainPrev N)
      ⟨fun a b h ↦ by simpa [chainNext_chainPrev] using congr_arg (chainNext N) h,
       fun k ↦ ⟨chainNext N k, chainPrev_chainNext N k⟩⟩ _ _ fun j ↦ ?_
    rw [chainNext_chainPrev]
  exact hreindex.symm

/-- **Subsection 4.4 (`sec:tb`)**: For any lattice size `N ≥ 1` (`[NeZero N]`), nonzero hopping
$t \neq 0$, and positive bulk dephasing rate $\gamma > 0$, the periodic 1D tight-binding
Hamiltonian and bulk dephasing operators generate the full $U(1)$ commutant. -/
theorem tightBindingChain_adjoin_eq_commutant (N : ℕ) [NeZero N] {t : ℝ} (ht : t ≠ 0)
    (δ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Algebra.adjoin ℂ
        (insert (tightBindingChainHamiltonian N t δ)
          (Set.range (dephasingFermionLindblad (fun _ : Fin N ↦ γ)))) :
      Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) =
      {X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ | Commute (u1ParticleSymmetry (Fin N)) X} := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hN1 : N = 1
  · subst hN1
    set H := tightBindingChainHamiltonian 1 t δ
    set A := Algebra.adjoin ℂ
      (insert H (Set.range (dephasingFermionLindblad (fun _ : Fin 1 ↦ γ))))
    have hn0 : fermionNumber (0 : Fin 1) ∈ A := by
      have hL0 : dephasingFermionLindblad (fun _ : Fin 1 ↦ γ) 0 ∈ A :=
        Algebra.subset_adjoin (Set.mem_insert_of_mem H ⟨0, rfl⟩)
      have hsqrt_ne : (Real.sqrt γ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hγ).ne'
      have hsmul := A.smul_mem hL0 (Real.sqrt γ : ℂ)⁻¹
      rwa [dephasingFermionLindblad, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at hsmul
    have hH_eq : H = generalTightBindingHamiltonian (fun _ _ : Fin 1 ↦ (2 * t : ℂ)) δ := by
      simp only [H, tightBindingChainHamiltonian, generalTightBindingHamiltonian,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have h0 : (⟨((0 : Fin 1).1 + 1) % 1, by omega⟩ : Fin 1) = 0 := Subsingleton.elim _ _
      rw [h0]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    ext X
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · have hle : A ≤ commutantSubalgebra (Fin 1) := by
        refine Algebra.adjoin_le ?_
        intro Y hY
        obtain ⟨_, hSH, hSL⟩ :=
          generalTightBinding_isStrongSymmetry (fun _ _ : Fin 1 ↦ (2 * t : ℂ)) δ (fun _ ↦ γ)
        rcases Set.mem_insert_iff.mp hY with rfl | ⟨j, rfl⟩
        · rwa [hH_eq]
        · exact hSL j
      exact hle hX
    · have hX_hop : X ∈ Algebra.adjoin ℂ
          ({M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ |
            ∃ j k : Fin 1, M = fermionCreate j * fermionAnnihilate k}) := by
        rw [← SetLike.mem_coe, adjoin_hopping_eq_commutant (Fin 1)]
        exact hX
      have hle : Algebra.adjoin ℂ
          ({M : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ |
            ∃ j k : Fin 1, M = fermionCreate j * fermionAnnihilate k}) ≤ A := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨j, k, rfl⟩
        fin_cases j
        fin_cases k
        exact hn0
      exact hle hX_hop
  · by_cases hN2 : N = 2
    · subst hN2
      rw [tightBindingChainHamiltonian_eq_general_of_two]
      refine generalTightBinding_adjoin_eq_commutant (chainGraph_connected 2) ?_ ?_ δ (fun _ ↦ hγ)
      · intro j k
        by_cases hjk : j ≠ k
        · have hkj : k ≠ j := hjk.symm
          simp [hjk, hkj]
        · have hkj : ¬ k ≠ j := fun h ↦ hjk h.symm
          simp [hjk, hkj]
      · intro j k hadj
        simp [hadj.1, ht]
    · have hN3 : 3 ≤ N := by omega
      rw [tightBindingChainHamiltonian_eq_general_of_three_le hN3]
      refine generalTightBinding_adjoin_eq_commutant (chainGraph_connected N) ?_ ?_ δ (fun _ ↦ hγ)
      · intro j k
        by_cases hadj : (chainGraph N).Adj j k
        · have hadj' : (chainGraph N).Adj k j := SimpleGraph.Adj.symm hadj
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
            ite_eq_left_iff.mpr fun h ↦ absurd hadj' h]
          simp
        · have hadj' : ¬ (chainGraph N).Adj k j := fun h ↦ hadj (SimpleGraph.Adj.symm h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj,
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj', star_zero]
      · intro j k hadj
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
        exact Complex.ofReal_ne_zero.mpr ht

end PeriodicTightBindingChain

end Papers.arxiv_2309_00335
