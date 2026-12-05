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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2309_00335.Basic
public import Papers.arxiv_2309_00335.MainTheorem
public import Papers.arxiv_2309_00335.PauliAlgebra
import Mathlib.Tactic.FinCases

/-!
# Steady-State Uniqueness for Spin-1/2 Quantum Master Equations

This module formalizes the spin-1/2 applications of the algebraic steady-state uniqueness
criterion of Yoshida (`arXiv:2309.00335v1`):

1. **Two-level system with gain and loss** (Subsection 4.1): generation of
   $\mathcal{B}(\mathbb{C}^2)$ from gain and loss Lindblad jump operators
   $L_g = \sqrt{\gamma_g}\ket{\uparrow}\bra{\downarrow}$ and
   $L_l = \sqrt{\gamma_l}\ket{\downarrow}\bra{\uparrow}$ for $\gamma_g, \gamma_l > 0$, yielding
   uniqueness and strict positive definiteness of the non-equilibrium steady state (NESS) for any
   Hermitian Hamiltonian.
2. **Transverse-field Ising chain with boundary dephasing** (Subsection 4.2, `sec:TFIM`):
   the commutator recurrence generating $\{\sigma_j^y, \sigma_j^z\}_{j=1}^N$ from $H$ and
   $L_1 = \sqrt{\gamma}\sigma_1^z$ when $h_x \neq 0$ and $\gamma > 0$, proving that the NESS is
   unique and equals $\mathbb{I}_{2^N}/2^N$.
3. **XYZ model and 1D quantum compass model with bulk dephasing** (Subsection 4.3, `sec:XYZ`, and
   Remark 8): the global $\mathbb{Z}_2$ spin-flip parity symmetry $S = \prod_{j \in V} \sigma_j^z$,
   the two symmetry-sector NESSs $\rho^{\pm} = (\mathbb{I}_{2^{|V|}} \pm S)/2^{|V|}$,
   characterization of the commutant $\{X \mid [S, X] = 0\}$ by parity-even two-site Pauli
   operators, commutant generation on general connected graphs (`eq:xyz_general`) with
   $|J^x_{j,k}| \neq |J^y_{j,k}|$ along edges, and specializations to the periodic 1D XYZ chain
   (`eq:XYZ`) and the 1D quantum compass model.

## Main declarations

* `Papers.arxiv_2309_00335.gainLindblad`, `lossLindblad`, `twoLevelGainLoss_adjoin_eq_top`,
  `twoLevelGainLoss_unique_isNESS_and_posDef`: Subsection 4.1 two-level gain-loss system.
* `Papers.arxiv_2309_00335.tfimHamiltonian`, `tfimLindblad`, `tfim_adjoin_eq_top`,
  `tfim_unique_isNESS`: Subsection 4.2 transverse-field Ising model with boundary dephasing.
* `Papers.arxiv_2309_00335.paritySymmetry`, `parityPlusNESS`, `parityMinusNESS`,
  `isNESS_parityPlus_and_parityMinus`, `adjoin_parity_even_generators_eq_commutant`: $\mathbb{Z}_2$
  parity operator, sector steady states, and commutant characterization.
* `Papers.arxiv_2309_00335.generalXYZHamiltonian`, `bulkDephasingLindblad`,
  `generalXYZ_adjoin_eq_commutant`: Remark 8 connected-graph XYZ model commutant generation.
* `Papers.arxiv_2309_00335.xyzChainHamiltonian`, `xyzChain_adjoin_eq_commutant`,
  `quantumCompassHamiltonian`, `quantumCompass_adjoin_eq_commutant`: periodic 1D XYZ chain and
  1D quantum compass specializations.

## Source correspondence

* Section 4.1: two-level system with gain and loss.
* Section 4.2 (`sec:TFIM`): open transverse-field Ising chain with boundary dephasing.
* Section 4.3 (`sec:XYZ`) and Remark 8 (`eq:xyz_general`): periodic 1D XYZ chain, general
  connected-graph XYZ model, and 1D quantum compass model with bulk dephasing.
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section
open scoped ComplexOrder Matrix
namespace Papers.arxiv_2309_00335
private lemma smul_mem_cancel {M : Type*} [Ring M] [Algebra ℂ M]
    (S : Subalgebra ℂ M) {c : ℂ} (hc : c ≠ 0) {x : M} (h : c • x ∈ S) : x ∈ S := by
  have h1 : (c⁻¹ * c) • x ∈ S := by rw [← smul_smul]; exact S.smul_mem h c⁻¹
  rwa [inv_mul_cancel₀ hc, one_smul] at h1
private lemma comm_left_mul {R : Type*} [Ring R] {a b c : R} (hac : Commute a c) :
    a * (b * c) - (b * c) * a = (a * b - b * a) * c := by
  calc a * (b * c) - (b * c) * a = (a * b) * c - b * (c * a) := by simp only [mul_assoc]
    _ = (a * b) * c - b * (a * c) := by rw [hac.eq]
    _ = (a * b - b * a) * c := by simp only [sub_mul, mul_assoc]
private lemma comm_right_mul {R : Type*} [Ring R] {a b c : R} (hab : Commute a b) :
    a * (b * c) - (b * c) * a = b * (a * c - c * a) := by
  calc a * (b * c) - (b * c) * a = (a * b) * c - b * (c * a) := by simp only [mul_assoc]
    _ = (b * a) * c - b * (c * a) := by rw [hab.eq]
    _ = b * (a * c - c * a) := by rw [mul_sub, mul_assoc]
private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]; exact ⟨hr, rfl⟩
private lemma isHermitian_mul_of_commute {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : Commute A B) :
    (A * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq, hcomm.eq]
private lemma isHermitian_finset_sum {ι n : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.isHermitian_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
section TwoLevelGainLoss
/-- Gain Lindblad jump operator $L_g = \sqrt{\gamma_g}\ket{\uparrow}\bra{\downarrow}$ on `Fin 2`. -/
noncomputable def gainLindblad (γg : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt γg : ℂ) • pauliPlus
/-- Loss Lindblad jump operator $L_l = \sqrt{\gamma_l}\ket{\downarrow}\bra{\uparrow}$ on `Fin 2`. -/
noncomputable def lossLindblad (γl : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt γl : ℂ) • pauliMinus

/-- For $\gamma_g, \gamma_l > 0$ and any Hamiltonian $H$ on $\mathbb{C}^2$, the effective
Hamiltonian together with $\{L_g, L_l\}$ generates the full algebra $\mathcal{B}(\mathbb{C}^2)$
via $L_g, L_l, L_g L_l, L_l L_g$. -/
theorem twoLevelGainLoss_adjoin_eq_top (H : Matrix (Fin 2) (Fin 2) ℂ)
    {γg γl : ℝ} (hγg : 0 < γg) (hγl : 0 < γl) :
    Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) •
        ((gainLindblad γg)ᴴ * gainLindblad γg + (lossLindblad γl)ᴴ * lossLindblad γl))
        ({gainLindblad γg, lossLindblad γl} : Set (Matrix (Fin 2) (Fin 2) ℂ))) = ⊤ := by
  rw [eq_top_iff]
  set S := Algebra.adjoin ℂ
    (insert (H - (Complex.I / 2) •
      ((gainLindblad γg)ᴴ * gainLindblad γg + (lossLindblad γl)ᴴ * lossLindblad γl))
      ({gainLindblad γg, lossLindblad γl} : Set (Matrix (Fin 2) (Fin 2) ℂ)))
  have hPlus : pauliPlus ∈ S :=
    smul_mem_cancel S (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hγg))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl rfl)))
  have hMinus : pauliMinus ∈ S :=
    smul_mem_cancel S (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hγl))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr rfl)))
  have h00 : Matrix.single (0 : Fin 2) 0 (1 : ℂ) ∈ S := by
    change pauliNumber ∈ S; rw [← pauliPlus_mul_pauliMinus]; exact S.mul_mem hPlus hMinus
  have h11 : Matrix.single (1 : Fin 2) 1 (1 : ℂ) ∈ S := by
    rw [← pauliMinus_mul_pauliPlus]; exact S.mul_mem hMinus hPlus
  have hSingle : ∀ a b : Fin 2, Matrix.single a b (1 : ℂ) ∈ S := by
    intro a b; fin_cases a <;> fin_cases b <;> assumption
  intro M _
  have hdecomp : M = ∑ a : Fin 2, ∑ b : Fin 2, M a b • Matrix.single a b (1 : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  rw [hdecomp]
  exact S.sum_mem fun a _ ↦ S.sum_mem fun b _ ↦ S.smul_mem (hSingle a b) (M a b)

/-- Subsection 4.1: For any Hermitian Hamiltonian $H$ on $\mathbb{C}^2$ and gain/loss rates
$\gamma_g, \gamma_l > 0$, every NESS is strictly positive definite and the NESS is unique. -/
theorem twoLevelGainLoss_unique_isNESS_and_posDef
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    {γg γl : ℝ} (hγg : 0 < γg) (hγl : 0 < γl) :
    let L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![gainLindblad γg, lossLindblad γl]
    (∀ {ρ}, IsNESS H L ρ → ρ.PosDef) ∧
      (∀ {ρ₁ ρ₂}, IsNESS H L ρ₁ → IsNESS H L ρ₂ → ρ₁ = ρ₂) := by
  dsimp only
  set L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![gainLindblad γg, lossLindblad γl]
  have hsum : ∑ m : Fin 2, (L m)ᴴ * L m =
      (gainLindblad γg)ᴴ * gainLindblad γg + (lossLindblad γl)ᴴ * lossLindblad γl := by
    simp [L, Fin.sum_univ_two]
  have hrange : Set.range L = {gainLindblad γg, lossLindblad γl} := by
    ext M; simp only [Set.mem_range, L, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ h.elim (fun h' ↦ ⟨0, h'.symm⟩) (fun h' ↦ ⟨1, h'.symm⟩)⟩
  refine unique_isNESS_and_posDef hH ?_
  rw [hsum, hrange]; exact twoLevelGainLoss_adjoin_eq_top H hγg hγl

end TwoLevelGainLoss

section PauliCommutators

private lemma pauliX_apply (a b : Fin 2) : pauliX a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma pauliZ_apply (a b : Fin 2) :
    pauliZ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sigmaX_mul_sigmaY (j : V) : sigmaX j * sigmaY j = Complex.I • sigmaZ j := by
  change siteOp j pauliX * siteOp j pauliY = Complex.I • siteOp j pauliZ
  rw [← siteOp_mul, pauliX_mul_pauliY, siteOp_smul]

lemma sigmaY_mul_sigmaX (j : V) : sigmaY j * sigmaX j = (-Complex.I) • sigmaZ j := by
  change siteOp j pauliY * siteOp j pauliX = (-Complex.I) • siteOp j pauliZ
  rw [← siteOp_mul, pauliY_mul_pauliX, siteOp_smul]

lemma sigmaY_mul_sigmaZ (j : V) : sigmaY j * sigmaZ j = Complex.I • sigmaX j := by
  change siteOp j pauliY * siteOp j pauliZ = Complex.I • siteOp j pauliX
  rw [← siteOp_mul, pauliY_mul_pauliZ, siteOp_smul]

lemma sigmaZ_mul_sigmaY (j : V) : sigmaZ j * sigmaY j = (-Complex.I) • sigmaX j := by
  change siteOp j pauliZ * siteOp j pauliY = (-Complex.I) • siteOp j pauliX
  rw [← siteOp_mul, pauliZ_mul_pauliY, siteOp_smul]

lemma sigmaZ_mul_sigmaX (j : V) : sigmaZ j * sigmaX j = Complex.I • sigmaY j := by
  change siteOp j pauliZ * siteOp j pauliX = Complex.I • siteOp j pauliY
  rw [← siteOp_mul, pauliZ_mul_pauliX, siteOp_smul]

lemma sigmaX_mul_sigmaZ (j : V) : sigmaX j * sigmaZ j = (-Complex.I) • sigmaY j := by
  change siteOp j pauliX * siteOp j pauliZ = (-Complex.I) • siteOp j pauliY
  rw [← siteOp_mul, pauliX_mul_pauliZ, siteOp_smul]

lemma comm_sigmaX_sigmaY (j : V) :
    sigmaX j * sigmaY j - sigmaY j * sigmaX j = (2 * Complex.I) • sigmaZ j := by
  rw [sigmaX_mul_sigmaY, sigmaY_mul_sigmaX, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]

lemma comm_sigmaY_sigmaZ (j : V) :
    sigmaY j * sigmaZ j - sigmaZ j * sigmaY j = (2 * Complex.I) • sigmaX j := by
  rw [sigmaY_mul_sigmaZ, sigmaZ_mul_sigmaY, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]

lemma comm_sigmaZ_sigmaX (j : V) :
    sigmaZ j * sigmaX j - sigmaX j * sigmaZ j = (2 * Complex.I) • sigmaY j := by
  rw [sigmaZ_mul_sigmaX, sigmaX_mul_sigmaZ, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]

lemma comm_sigmaX_sigmaZ (j : V) :
    sigmaX j * sigmaZ j - sigmaZ j * sigmaX j = (-2 * Complex.I) • sigmaY j := by
  rw [← neg_sub, comm_sigmaZ_sigmaX, ← neg_smul]; ring_nf

lemma comm_sigmaZ_sigmaY (j : V) :
    sigmaZ j * sigmaY j - sigmaY j * sigmaZ j = (-2 * Complex.I) • sigmaX j := by
  rw [← neg_sub, comm_sigmaY_sigmaZ, ← neg_smul]; ring_nf

lemma commute_sigmaX (j k : V) : Commute (sigmaX j) (sigmaX k) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · exact commute_siteOp_of_ne hjk _ _

lemma commute_sigmaX_sigmaY_of_ne {j k : V} (hjk : j ≠ k) : Commute (sigmaX j) (sigmaY k) :=
  commute_siteOp_of_ne hjk _ _

lemma commute_sigmaX_sigmaZ_of_ne {j k : V} (hjk : j ≠ k) : Commute (sigmaX j) (sigmaZ k) :=
  commute_siteOp_of_ne hjk _ _

lemma commute_sigmaY_sigmaZ_of_ne {j k : V} (hjk : j ≠ k) : Commute (sigmaY j) (sigmaZ k) :=
  commute_siteOp_of_ne hjk _ _

end PauliCommutators

section TFIM

/-- Open-boundary transverse-field Ising Hamiltonian on $N$ sites:
$$H = \sum_{j=0}^{N-2} \sigma_j^z \sigma_{j+1}^z + h_x \sum_{j=0}^{N-1} \sigma_j^x.$$ -/
noncomputable def tfimHamiltonian (N : ℕ) (hx : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ j : Fin (N - 1), sigmaZ ⟨j.1, by omega⟩ * sigmaZ ⟨j.1 + 1, by omega⟩ +
    (hx : ℂ) • ∑ j : Fin N, sigmaX j

/-- Boundary dephasing Lindblad operator $L_0 = \sqrt{\gamma}\sigma_0^z$ at the first site. -/
noncomputable def tfimLindblad (N : ℕ) [NeZero N] (γ : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (Real.sqrt γ : ℂ) • sigmaZ (0 : Fin N)

lemma tfimHamiltonian_isHermitian (N : ℕ) (hx : ℝ) :
    (tfimHamiltonian N hx).IsHermitian := by
  refine IsSelfAdjoint.add ?_ (IsSelfAdjoint.smul (Complex.conj_ofReal hx) ?_)
  · exact isHermitian_finset_sum Finset.univ fun j _ ↦
      isHermitian_mul_of_commute (sigmaZ_isHermitian _) (sigmaZ_isHermitian _) (commute_sigmaZ _ _)
  · exact isHermitian_finset_sum Finset.univ fun j _ ↦ sigmaX_isHermitian j

lemma tfimLindblad_isHermitian (N : ℕ) [NeZero N] (γ : ℝ) :
    (tfimLindblad N γ).IsHermitian :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) (sigmaZ_isHermitian _)

/-- Commutator $[\sigma_j^z, H_{\mathrm{TFIM}}] = 2 i h_x \sigma_j^y$ for any site $j$. -/
theorem comm_sigmaZ_tfimHamiltonian (N : ℕ) (hx : ℝ) (j : Fin N) :
    sigmaZ j * tfimHamiltonian N hx - tfimHamiltonian N hx * sigmaZ j =
      (2 * Complex.I * (hx : ℂ)) • sigmaY j := by
  have hzz : Commute (sigmaZ j)
      (∑ i : Fin (N - 1), sigmaZ ⟨i.1, by omega⟩ * sigmaZ ⟨i.1 + 1, by omega⟩) :=
    Commute.sum_right Finset.univ _ (sigmaZ j) fun i _ ↦
      (commute_sigmaZ _ _).mul_right (commute_sigmaZ _ _)
  have hxsum : sigmaZ j * ∑ i : Fin N, sigmaX i - (∑ i : Fin N, sigmaX i) * sigmaZ j =
      (2 * Complex.I) • sigmaY j := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · exact comm_sigmaZ_sigmaX j
    · intro i _ hij; exact sub_eq_zero.mpr (commute_sigmaX_sigmaZ_of_ne hij).symm.eq
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [tfimHamiltonian, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, hzz.eq, sub_self,
    zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hxsum, smul_smul, mul_comm (hx : ℂ)]

private lemma comm_sigmaY_mul_sigmaZ_tfimHamiltonian (N : ℕ) (hx : ℝ) (j : Fin N) :
    (sigmaY j * sigmaZ j) * tfimHamiltonian N hx - tfimHamiltonian N hx * (sigmaY j * sigmaZ j) =
      (2 : ℂ) • ∑ i : Fin (N - 1),
        ((if i.1 = j.1 then sigmaY j * sigmaZ ⟨i.1 + 1, by omega⟩ else 0) +
         (if i.1 + 1 = j.1 then sigmaY j * sigmaZ ⟨i.1, by omega⟩ else 0)) := by
  rw [sigmaY_mul_sigmaZ, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have hxx : Commute (sigmaX j) (∑ i : Fin N, sigmaX i) :=
    Commute.sum_right Finset.univ _ (sigmaX j) fun i _ ↦ commute_sigmaX j i
  have hzz : sigmaX j *
      (∑ i : Fin (N - 1), sigmaZ ⟨i.1, by omega⟩ * sigmaZ ⟨i.1 + 1, by omega⟩) -
      (∑ i : Fin (N - 1), sigmaZ ⟨i.1, by omega⟩ * sigmaZ ⟨i.1 + 1, by omega⟩) * sigmaX j =
      (-2 * Complex.I) • ∑ i : Fin (N - 1),
        ((if i.1 = j.1 then sigmaY j * sigmaZ ⟨i.1 + 1, by omega⟩ else 0) +
         (if i.1 + 1 = j.1 then sigmaY j * sigmaZ ⟨i.1, by omega⟩ else 0)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set a : Fin N := ⟨i.1, by omega⟩; set b : Fin N := ⟨i.1 + 1, by omega⟩
    by_cases hja : i.1 = j.1
    · have hjb : i.1 + 1 ≠ j.1 := by omega
      have hjb' : j ≠ b := fun h ↦ hjb (congr_arg Fin.val h).symm
      rw [comm_left_mul (commute_sigmaX_sigmaZ_of_ne hjb'), ← (Fin.ext hja.symm : j = a),
        comm_sigmaX_sigmaZ j, Matrix.smul_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hja h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjb), add_zero]
    · by_cases hjb : i.1 + 1 = j.1
      · have hja' : j ≠ a := fun h ↦ hja (congr_arg Fin.val h).symm
        rw [comm_right_mul (commute_sigmaX_sigmaZ_of_ne hja'), ← (Fin.ext hjb.symm : j = b),
          comm_sigmaX_sigmaZ j, Matrix.mul_smul, (commute_sigmaY_sigmaZ_of_ne hja').eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hja),
          ite_eq_left_iff.mpr (fun h ↦ absurd hjb h), zero_add]
      · have hja' : j ≠ a := fun h ↦ hja (congr_arg Fin.val h).symm
        have hjb' : j ≠ b := fun h ↦ hjb (congr_arg Fin.val h).symm
        rw [((commute_sigmaX_sigmaZ_of_ne hja').mul_right (commute_sigmaX_sigmaZ_of_ne hjb')).eq,
          sub_self, ite_eq_right_iff.mpr (fun h ↦ absurd h hja),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjb), add_zero, smul_zero]
  rw [tfimHamiltonian, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, Matrix.mul_smul,
    Matrix.smul_mul, ← smul_sub, hxx.eq, sub_self, smul_zero, add_zero, hzz, smul_smul,
    show Complex.I * (-2 * Complex.I) = 2 by
      calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = 2 := by rw [Complex.I_mul_I]; ring]

/-- Boundary step of the TFIM commutator recurrence:
$\frac{1}{2}\sigma_0^y[\sigma_0^y\sigma_0^z, H_{\mathrm{TFIM}}] = \sigma_1^z$. -/
theorem tfim_step_zero {N : ℕ} (hN : 2 ≤ N) (hx : ℝ) :
    ((1 : ℂ) / 2) •
      (sigmaY ⟨0, by omega⟩ *
        ((sigmaY ⟨0, by omega⟩ * sigmaZ ⟨0, by omega⟩) * tfimHamiltonian N hx -
          tfimHamiltonian N hx * (sigmaY ⟨0, by omega⟩ * sigmaZ ⟨0, by omega⟩))) =
      sigmaZ ⟨1, hN⟩ := by
  rw [comm_sigmaY_mul_sigmaZ_tfimHamiltonian N hx ⟨0, by omega⟩, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [← Matrix.mul_assoc, sigmaY_mul_self, smul_smul]
  · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inductive step of the TFIM commutator recurrence ($1 \le j \le N - 2$):
$\frac{1}{2}\sigma_j^y[\sigma_j^y\sigma_j^z, H_{\mathrm{TFIM}}] - \sigma_{j-1}^z =
\sigma_{j+1}^z$. -/
theorem tfim_step_succ {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j + 1 < N) (hx : ℝ) :
    ((1 : ℂ) / 2) •
      (sigmaY ⟨j, by omega⟩ *
        ((sigmaY ⟨j, by omega⟩ * sigmaZ ⟨j, by omega⟩) * tfimHamiltonian N hx -
          tfimHamiltonian N hx * (sigmaY ⟨j, by omega⟩ * sigmaZ ⟨j, by omega⟩))) -
      sigmaZ ⟨j - 1, by omega⟩ =
      sigmaZ ⟨j + 1, hjN⟩ := by
  rw [comm_sigmaY_mul_sigmaZ_tfimHamiltonian N hx ⟨j, by omega⟩]
  have hs1 : ∑ i : Fin (N - 1),
      (if i.1 = j then sigmaY ⟨j, by omega⟩ * sigmaZ (⟨i.1 + 1, by omega⟩ : Fin N) else 0) =
      sigmaY ⟨j, by omega⟩ * sigmaZ ⟨j + 1, hjN⟩ := by
    rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (N - 1))]
    · simp
    · intro i _ hi; have hne : i.1 ≠ j := fun h ↦ hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs2 : ∑ i : Fin (N - 1),
      (if i.1 + 1 = j then sigmaY ⟨j, by omega⟩ * sigmaZ (⟨i.1, by omega⟩ : Fin N) else 0) =
      sigmaY ⟨j, by omega⟩ * sigmaZ ⟨j - 1, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (N - 1))]
    · have hjm : j - 1 + 1 = j := by omega
      simp [hjm]
    · intro i _ hi; have hne : i.1 + 1 ≠ j := fun h ↦ hi (Fin.ext (by dsimp; omega)); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_add_distrib, hs1, hs2, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, sigmaY_mul_self, Matrix.one_mul, Matrix.one_mul, smul_smul]
  norm_num

/-- Subsection 4.2: For $h_x \neq 0$ and $\gamma > 0$, the TFIM Hamiltonian and boundary dephasing
operator $L_0 = \sqrt{\gamma}\sigma_0^z$ generate the full matrix algebra on `Fin N → Fin 2`. -/
theorem tfim_adjoin_eq_top (N : ℕ) [NeZero N] {hx γ : ℝ} (hhx : hx ≠ 0) (hγ : 0 < γ) :
    Algebra.adjoin ℂ
      (insert (tfimHamiltonian N hx) (Set.range fun _ : Unit ↦ tfimLindblad N γ)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_sigmaY_sigmaZ_eq_top]
  refine Algebra.adjoin_le ?_
  set S := Algebra.adjoin ℂ
    (insert (tfimHamiltonian N hx) (Set.range fun _ : Unit ↦ tfimLindblad N γ))
  have hH : tfimHamiltonian N hx ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hL : tfimLindblad N γ ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨(), rfl⟩)
  have hcomm_mem : ∀ {A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ},
      A ∈ S → B ∈ S → A * B - B * A ∈ S := fun hA hB ↦
    S.sub_mem (S.mul_mem hA hB) (S.mul_mem hB hA)
  have hY_of_Z : ∀ j : Fin N, sigmaZ j ∈ S → sigmaY j ∈ S := fun j hZj ↦
    smul_mem_cancel S (by simp [Complex.I_ne_zero, hhx])
      ((comm_sigmaZ_tfimHamiltonian N hx j) ▸ hcomm_mem hZj hH)
  have hZ0 : sigmaZ (0 : Fin N) ∈ S :=
    smul_mem_cancel S (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hγ)) hL
  have hZ_all : ∀ k : ℕ, (hk : k < N) → sigmaZ ⟨k, hk⟩ ∈ S := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | m
      · exact hZ0
      · have hY0 : sigmaY ⟨0, by omega⟩ ∈ S := hY_of_Z ⟨0, by omega⟩ hZ0
        rw [← tfim_step_zero (by omega : 2 ≤ N) hx]
        exact S.smul_mem (S.mul_mem hY0 (hcomm_mem (S.mul_mem hY0 hZ0) hH)) ((1 : ℂ) / 2)
      · have hm : sigmaZ ⟨m, by omega⟩ ∈ S := ih m (by omega) (by omega)
        have hm1 : sigmaZ ⟨m + 1, by omega⟩ ∈ S := ih (m + 1) (by omega) (by omega)
        have hYm1 : sigmaY ⟨m + 1, by omega⟩ ∈ S := hY_of_Z ⟨m + 1, by omega⟩ hm1
        rw [← tfim_step_succ (by omega : 1 ≤ m + 1) hk hx]
        exact S.sub_mem
          (S.smul_mem (S.mul_mem hYm1 (hcomm_mem (S.mul_mem hYm1 hm1) hH)) ((1 : ℂ) / 2)) hm
  rintro X (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact hY_of_Z j (hZ_all j.1 j.2)
  · exact hZ_all j.1 j.2

/-- Subsection 4.2 (`sec:TFIM`): For $h_x \neq 0$ and $\gamma > 0$, the completely mixed state
$\mathbb{I}_{2^N}/2^N$ is the unique NESS of the open-boundary TFIM with boundary dephasing. -/
theorem tfim_unique_isNESS (N : ℕ) [NeZero N] {hx γ : ℝ} (hhx : hx ≠ 0) (hγ : 0 < γ) :
    let L : Unit → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun _ ↦ tfimLindblad N γ
    IsNESS (tfimHamiltonian N hx) L (((2 ^ N : ℂ))⁻¹ • 1) ∧
      ∀ {ρ}, IsNESS (tfimHamiltonian N hx) L ρ → ρ = ((2 ^ N : ℂ))⁻¹ • 1 := by
  dsimp only; have hcard : (Fintype.card (Fin N → Fin 2) : ℂ) = (2 ^ N : ℂ) := by simp
  simpa only [hcard] using unique_isNESS_eq_one_div_card_of_isHermitian
    (tfimHamiltonian_isHermitian N hx) (fun _ : Unit ↦ tfimLindblad_isHermitian N γ)
    (tfim_adjoin_eq_top N hhx hγ)

end TFIM

section ParitySymmetry

/-- Global $\mathbb{Z}_2$ spin-flip parity operator $S = \prod_{j \in V} \sigma_j^z$. -/
noncomputable def paritySymmetry (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Finset.univ.noncommProd sigmaZ (pairwise_commute_sigmaZ _)

lemma paritySymmetry_isHermitian (V : Type*) [Fintype V] [DecidableEq V] :
    (paritySymmetry V).IsHermitian :=
  isHermitian_noncommProd_sigmaZ _

@[simp]
lemma paritySymmetry_conjTranspose (V : Type*) [Fintype V] [DecidableEq V] :
    (paritySymmetry V)ᴴ = paritySymmetry V :=
  (paritySymmetry_isHermitian V).eq

@[simp]
lemma paritySymmetry_mul_self (V : Type*) [Fintype V] [DecidableEq V] :
    paritySymmetry V * paritySymmetry V = 1 := by
  rw [paritySymmetry, ← Finset.noncommProd_mul_distrib _ _ _ _ (pairwise_commute_sigmaZ _)]
  exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun k _ ↦ sigmaZ_mul_self k).trans (one_pow _)

lemma paritySymmetry_mem_unitary (V : Type*) [Fintype V] [DecidableEq V] :
    paritySymmetry V ∈ unitary (Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  rw [Unitary.mem_iff]; simp [Matrix.star_eq_conjTranspose]

private lemma paritySymmetry_mul_anti {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix (V → Fin 2) (V → Fin 2) ℂ} (j : V)
    (hanti : sigmaZ j * A = -(A * sigmaZ j))
    (hcomm : ∀ l ≠ j, Commute (sigmaZ l) A) :
    paritySymmetry V * A = -(A * paritySymmetry V) := by
  rw [paritySymmetry, ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j)]
  set P := (Finset.univ.erase j).noncommProd sigmaZ (pairwise_commute_sigmaZ _)
  have hP : Commute P A :=
    (Finset.noncommProd_commute _ _ _ _ fun l hl ↦ (hcomm l (Finset.ne_of_mem_erase hl)).symm).symm
  calc (sigmaZ j * P) * A = sigmaZ j * (P * A) := Matrix.mul_assoc _ _ _
    _ = (sigmaZ j * A) * P := by rw [hP.eq, ← Matrix.mul_assoc]
    _ = (-(A * sigmaZ j)) * P := by rw [hanti]
    _ = -(A * (sigmaZ j * P)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]

lemma paritySymmetry_mul_sigmaX {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    paritySymmetry V * sigmaX j = -(sigmaX j * paritySymmetry V) :=
  paritySymmetry_mul_anti j
    (by rw [sigmaZ_mul_sigmaX, sigmaX_mul_sigmaZ, ← neg_smul, neg_neg])
    (fun _ hlj ↦ (commute_sigmaX_sigmaZ_of_ne hlj.symm).symm)

lemma paritySymmetry_mul_sigmaY {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    paritySymmetry V * sigmaY j = -(sigmaY j * paritySymmetry V) :=
  paritySymmetry_mul_anti j
    (by rw [sigmaZ_mul_sigmaY, sigmaY_mul_sigmaZ, neg_smul])
    (fun _ hlj ↦ (commute_sigmaY_sigmaZ_of_ne hlj.symm).symm)

lemma paritySymmetry_mul_sigmaZ {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    paritySymmetry V * sigmaZ j = sigmaZ j * paritySymmetry V :=
  (Finset.noncommProd_commute _ _ _ (sigmaZ j) fun l _ ↦ commute_sigmaZ j l).symm.eq

private lemma commute_paritySymmetry_mul_of_anti {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hA : paritySymmetry V * A = -(A * paritySymmetry V))
    (hB : paritySymmetry V * B = -(B * paritySymmetry V)) :
    Commute (paritySymmetry V) (A * B) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc, hA, Matrix.neg_mul, Matrix.mul_assoc, hB,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

lemma trace_paritySymmetry_eq_zero (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (paritySymmetry V).trace = 0 := by
  obtain ⟨j₀⟩ := ‹Nonempty V›
  have hconj : paritySymmetry V = -(sigmaX j₀ * paritySymmetry V * sigmaX j₀) := by
    have h1 : sigmaX j₀ * paritySymmetry V = -(paritySymmetry V * sigmaX j₀) := by
      rw [paritySymmetry_mul_sigmaX j₀, neg_neg]
    rw [h1, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, sigmaX_mul_self, Matrix.mul_one]
  have htr : (paritySymmetry V).trace = -(paritySymmetry V).trace := by
    calc (paritySymmetry V).trace
        = -((sigmaX j₀ * paritySymmetry V * sigmaX j₀).trace) := by
          conv_lhs => rw [hconj]; rw [Matrix.trace_neg]
      _ = -((sigmaX j₀ * (sigmaX j₀ * paritySymmetry V)).trace) := by
          rw [Matrix.trace_mul_comm (sigmaX j₀ * paritySymmetry V) (sigmaX j₀)]
      _ = -(paritySymmetry V).trace := by rw [← Matrix.mul_assoc, sigmaX_mul_self, Matrix.one_mul]
  exact CharZero.eq_neg_self_iff.mp htr

/-- Even-parity sector steady state $\rho^+ = (\mathbb{I}_{2^{|V|}} + S)/2^{|V|}$. -/
noncomputable def parityPlusNESS (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ((2 ^ Fintype.card V : ℂ))⁻¹ • (1 + paritySymmetry V)

lemma parityPlusNESS_def (V : Type*) [Fintype V] [DecidableEq V] :
    parityPlusNESS V = ((2 ^ Fintype.card V : ℂ))⁻¹ • (1 + paritySymmetry V) :=
  rfl

/-- Odd-parity sector steady state $\rho^- = (\mathbb{I}_{2^{|V|}} - S)/2^{|V|}$. -/
noncomputable def parityMinusNESS (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ((2 ^ Fintype.card V : ℂ))⁻¹ • (1 - paritySymmetry V)

lemma parityMinusNESS_def (V : Type*) [Fintype V] [DecidableEq V] :
    parityMinusNESS V = ((2 ^ Fintype.card V : ℂ))⁻¹ • (1 - paritySymmetry V) :=
  rfl

private lemma isDensityMatrix_paritySector (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    IsDensityMatrix (((2 ^ Fintype.card V : ℂ))⁻¹ • (1 + s • paritySymmetry V)) := by
  have hs_star : star s = s := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq : (1 + s • paritySymmetry V) * (1 + s • paritySymmetry V)ᴴ =
      (2 : ℂ) • (1 + s • paritySymmetry V) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      paritySymmetry_conjTranspose, hs_star, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hs_sq, one_mul, one_smul,
      paritySymmetry_mul_self, two_smul ℂ (1 + s • paritySymmetry V)]
    abel
  have hpsd : (1 + s • paritySymmetry V).PosSemidef := by
    have hmul := Matrix.posSemidef_self_mul_conjTranspose (1 + s • paritySymmetry V)
    rw [hsq] at hmul
    have hsmul := hmul.smul (ofReal_nonneg_complex (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [smul_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hsmul
    norm_num at hsmul; exact hsmul
  have hcast : ((2 ^ Fintype.card V : ℂ))⁻¹ = (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hne : (2 ^ Fintype.card V : ℂ) ≠ 0 := by positivity
  refine ⟨hcast ▸ hpsd.smul (ofReal_nonneg_complex (by positivity)), ?_⟩
  simp [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_paritySymmetry_eq_zero, hne]

theorem isDensityMatrix_parityPlusNESS (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    IsDensityMatrix (parityPlusNESS V) := by
  simpa [parityPlusNESS] using isDensityMatrix_paritySector V 1 (Or.inl rfl)

theorem isDensityMatrix_parityMinusNESS (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    IsDensityMatrix (parityMinusNESS V) := by
  simpa [parityMinusNESS, sub_eq_add_neg] using isDensityMatrix_paritySector V (-1) (Or.inr rfl)

lemma lindbladian_paritySymmetry_eq_zero {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hH : Commute (paritySymmetry V) H)
    {L : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hLherm : ∀ m : ι, (L m).IsHermitian)
    (hLcomm : ∀ m : ι, Commute (paritySymmetry V) (L m)) :
    lindbladian H L (paritySymmetry V) = 0 := by
  rw [lindbladian_apply, hH.eq, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [(hLherm m).eq, ← (hLcomm m).eq, Matrix.mul_assoc (paritySymmetry V),
    ((hLcomm m).mul_right (hLcomm m)).symm.eq, ← two_smul ℂ, smul_smul]; norm_num

/-- Both $\rho^+$ and $\rho^-$ are non-equilibrium steady states whenever $H$ commutes with
$S = \prod_{j \in V}\sigma_j^z$ and all jump operators $L_m$ are Hermitian and commute with $S$. -/
theorem isNESS_parityPlus_and_parityMinus {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] {H : Matrix (V → Fin 2) (V → Fin 2) ℂ} (hH : Commute (paritySymmetry V) H)
    {L : ι → Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (hLherm : ∀ m : ι, (L m).IsHermitian)
    (hLcomm : ∀ m : ι, Commute (paritySymmetry V) (L m)) :
    IsNESS H L (parityPlusNESS V) ∧ IsNESS H L (parityMinusNESS V) := by
  have h1 := lindbladian_one_eq_zero_of_isHermitian H hLherm
  have hS := lindbladian_paritySymmetry_eq_zero hH hLherm hLcomm
  refine ⟨⟨isDensityMatrix_parityPlusNESS V, ?_⟩, ⟨isDensityMatrix_parityMinusNESS V, ?_⟩⟩
  · simp [parityPlusNESS, map_smul, map_add, h1, hS]
  · simp [parityMinusNESS, map_smul, map_sub, h1, hS]

private noncomputable def paritySign {V : Type*} [Fintype V] (s : V → Fin 2) : ℂ :=
  ∏ j : V, if s j = 0 then 1 else -1

private lemma paritySign_sq {V : Type*} [Fintype V] (s : V → Fin 2) :
    paritySign s * paritySign s = 1 := by
  rw [paritySign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_; split_ifs <;> norm_num

private lemma paritySign_ne_zero {V : Type*} [Fintype V] (s : V → Fin 2) : paritySign s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (paritySign_sq s)

private lemma paritySymmetry_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V] :
    paritySymmetry V = Matrix.diagonal paritySign := by
  have hsub : ∀ F : Finset V,
      F.noncommProd sigmaZ (pairwise_commute_sigmaZ _) =
        Matrix.diagonal fun s : V → Fin 2 ↦ ∏ j ∈ F, if s j = 0 then 1 else -1 := by
    intro F; induction F using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]; ext s t; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | @insert a F ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
      ext s t; rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp only [Matrix.diagonal_apply]
        by_cases hst : s = t
        · subst hst; change siteOp a pauliZ s s * _ = _
          rw [siteOp_apply, Finset.prod_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp [pauliZ_apply]
        · simp only [hst, ↓reduceIte]; change siteOp a pauliZ s t * _ = 0; rw [siteOp_apply]
          by_cases hall : ∀ k, k ≠ a → s k = t k
          · have hne : s a ≠ t a := fun h ↦
              hst (funext fun k ↦ if hka : k = a then hka ▸ h else hall k hka)
            simp [pauliZ_apply, hne]
          · simp [hall]
      · intro u _ hut; simp [hut]
      · intro h; exact absurd (Finset.mem_univ t) h
  exact hsub Finset.univ

private lemma paritySign_update {V : Type*} [Fintype V] [DecidableEq V]
    {s : V → Fin 2} {j : V} {x : Fin 2} (hx : x ≠ s j) :
    paritySign (Function.update s j x) = -paritySign s := by
  rw [paritySign, paritySign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∏ k ∈ Finset.univ.erase j, (if Function.update s j x k = 0 then (1 : ℂ) else -1) =
      ∏ k ∈ Finset.univ.erase j, (if s k = 0 then 1 else -1) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  rw [hrest, Function.update_self]; generalize hsj : s j = y at hx ⊢
  fin_cases x <;> fin_cases y <;> simp_all

private lemma pauliX_eq_ite_of_ne {x y z : Fin 2} (hyz : y ≠ z) :
    pauliX x z = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [pauliX_apply]

private lemma sigmaX_mul_sigmaX_mul_single {V : Type*} [Fintype V] [DecidableEq V]
    {j k : V} (hjk : j ≠ k) {s t : V → Fin 2} (hsj : s j ≠ t j) (hsk : s k ≠ t k) :
    let s' : V → Fin 2 := Function.update (Function.update s j (t j)) k (t k)
    (sigmaX j * sigmaX k) * Matrix.single s' t (1 : ℂ) = Matrix.single s t (1 : ℂ) := by
  dsimp only; set s' : V → Fin 2 := Function.update (Function.update s j (t j)) k (t k)
  have hs'j : s' j = t j := by simp [s', hjk]
  have hs'k : s' k = t k := by simp [s']
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single s']
  · change (siteOp j pauliX * siteOp k pauliX) a s' * Matrix.single s' t (1 : ℂ) s' b =
      Matrix.single s t (1 : ℂ) a b
    rw [siteOp_mul_siteOp_of_ne_apply hjk, Matrix.single_apply, Matrix.single_apply,
      hs'j, hs'k, pauliX_eq_ite_of_ne hsj, pauliX_eq_ite_of_ne hsk]
    by_cases hb : t = b
    · subst hb; simp only [and_true, ↓reduceIte, mul_one]
      by_cases has : s = a
      · subst has; simp only [↓reduceIte, mul_one]; split_ifs with h
        · rfl
        · exact absurd (fun l hlj hlk ↦ by simp [s', Function.update_of_ne, hlj, hlk]) h
      · simp only [has, ↓reduceIte]
        by_cases hall : ∀ l, l ≠ j → l ≠ k → a l = s' l
        · by_cases haj : a j = s j
          · by_cases hak : a k = s k
            · exact absurd (funext fun l ↦
                if hlj : l = j then hlj ▸ haj.symm
                else if hlk : l = k then hlk ▸ hak.symm
                else by simpa [s', hlj, hlk] using (hall l hlj hlk).symm) has
            · simp [haj, hak]
          · simp [haj]
        · simp [hall]
    · simp [hb]
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ s') h

private def commutantSubalgebra (V : Type*) [Fintype V] [DecidableEq V] :
    Subalgebra ℂ (Matrix (V → Fin 2) (V → Fin 2) ℂ) where
  carrier := {X | Commute (paritySymmetry V) X}
  mul_mem' ha hb := ha.mul_right hb
  one_mem' := Commute.one_right _
  add_mem' ha hb := ha.add_right hb
  zero_mem' := Commute.zero_right _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (Commute.one_right _).smul_right r

/-- Characterization of the commutant of $S = \prod_{j \in V}\sigma_j^z$: the subalgebra generated
by $\{\sigma_j^z\}_{j \in V}$ and $\{\sigma_j^\mu \sigma_k^\nu \mid j,k \in V,\,
\mu,\nu \in \{x,y\}\}$ equals $\{X \mid [S, X] = 0\}$. -/
theorem adjoin_parity_even_generators_eq_commutant (V : Type*) [Fintype V] [DecidableEq V] :
    (Algebra.adjoin ℂ (Set.range (sigmaZ (V := V)) ∪
        {M : Matrix (V → Fin 2) (V → Fin 2) ℂ | ∃ j k : V, M = sigmaX j * sigmaX k ∨
          M = sigmaX j * sigmaY k ∨ M = sigmaY j * sigmaX k ∨ M = sigmaY j * sigmaY k}) :
      Set (Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
      {X : Matrix (V → Fin 2) (V → Fin 2) ℂ | Commute (paritySymmetry V) X} := by
  set T := Algebra.adjoin ℂ (Set.range (sigmaZ (V := V)) ∪
    {M : Matrix (V → Fin 2) (V → Fin 2) ℂ | ∃ j k : V, M = sigmaX j * sigmaX k ∨
      M = sigmaX j * sigmaY k ∨ M = sigmaY j * sigmaX k ∨ M = sigmaY j * sigmaY k})
  have hsub : (T : Set (Matrix (V → Fin 2) (V → Fin 2) ℂ)) ⊆
      (commutantSubalgebra V : Set _) := by
    refine SetLike.coe_subset_coe.mpr (Algebra.adjoin_le ?_)
    rintro X (⟨j, rfl⟩ | ⟨j, k, rfl | rfl | rfl | rfl⟩)
    · exact paritySymmetry_mul_sigmaZ j
    · exact commute_paritySymmetry_mul_of_anti
        (paritySymmetry_mul_sigmaX j) (paritySymmetry_mul_sigmaX k)
    · exact commute_paritySymmetry_mul_of_anti
        (paritySymmetry_mul_sigmaX j) (paritySymmetry_mul_sigmaY k)
    · exact commute_paritySymmetry_mul_of_anti
        (paritySymmetry_mul_sigmaY j) (paritySymmetry_mul_sigmaX k)
    · exact commute_paritySymmetry_mul_of_anti
        (paritySymmetry_mul_sigmaY j) (paritySymmetry_mul_sigmaY k)
  refine Set.Subset.antisymm hsub fun X hX ↦ ?_
  have hdiag : ∀ j : V, ∀ a : Fin 2, siteOp j (Matrix.single a a (1 : ℂ)) ∈ T := by
    intro j a; have hZ : sigmaZ j ∈ T := Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · change siteOp j pauliNumber ∈ T
      rw [pauliNumber_eq, siteOp_smul, siteOp_add, siteOp_one]
      exact T.smul_mem (T.add_mem T.one_mem hZ) ((1 : ℂ) / 2)
    · have h1 : Matrix.single (1 : Fin 2) 1 (1 : ℂ) = ((1 : ℂ) / 2) • (1 - pauliZ) := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ_apply]; ring
      rw [h1, siteOp_smul, siteOp_sub, siteOp_one]
      exact T.smul_mem (T.sub_mem T.one_mem hZ) ((1 : ℂ) / 2)
  have hsingle_diag : ∀ s : V → Fin 2, Matrix.single s s (1 : ℂ) ∈ T := fun s ↦ by
    rw [single_eq_noncommProd_siteOp]
    exact T.toSubmonoid.noncommProd_mem Finset.univ _ _ fun j _ ↦ hdiag j (s j)
  have hsingle_even : ∀ (d : ℕ) (s t : V → Fin 2),
      (Finset.univ.filter fun j ↦ s j ≠ t j).card = d →
      paritySign s = paritySign t → Matrix.single s t (1 : ℂ) ∈ T := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro s t hd hpar; set D := Finset.univ.filter fun j ↦ s j ≠ t j
      rcases eq_or_ne D ∅ with hD0 | hDne
      · have hst : s = t := funext fun j ↦ by
          by_contra hne; have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hD0] at hj; exact Finset.notMem_empty j hj
        subst hst; exact hsingle_diag s
      · obtain ⟨j, hjD⟩ := Finset.nonempty_iff_ne_empty.mpr hDne
        have hsj : s j ≠ t j := (Finset.mem_filter.mp hjD).2
        have hErase_ne : (D.erase j).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hempty
          have ht_eq : t = Function.update s j (t j) := funext fun l ↦ by
            by_cases hlj : l = j
            · subst hlj; simp
            · rw [Function.update_of_ne hlj]; by_contra hne
              have hl' : l ∈ D.erase j := Finset.mem_erase.mpr
                ⟨hlj, Finset.mem_filter.mpr ⟨Finset.mem_univ l, fun h ↦ hne h.symm⟩⟩
              rw [hempty] at hl'; exact Finset.notMem_empty l hl'
          rw [ht_eq, paritySign_update hsj.symm] at hpar
          exact paritySign_ne_zero s (CharZero.eq_neg_self_iff.mp hpar)
        obtain ⟨k, hkErase⟩ := hErase_ne
        have hkj : k ≠ j := (Finset.mem_erase.mp hkErase).1
        have hsk : s k ≠ t k := (Finset.mem_filter.mp (Finset.mem_erase.mp hkErase).2).2
        set s' : V → Fin 2 := Function.update (Function.update s j (t j)) k (t k)
        have hD' : (Finset.univ.filter fun l ↦ s' l ≠ t l) = (D.erase j).erase k := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D, s']
          by_cases hlk : l = k
          · subst hlk; simp [hkj]
          · by_cases hlj : l = j
            · subst hlj; simp [hlk]
            · simp [hlk, hlj]
        have hd' : (Finset.univ.filter fun l ↦ s' l ≠ t l).card < d := by
          rw [hD', Finset.card_erase_of_mem hkErase, Finset.card_erase_of_mem hjD]
          have h2 : ({j, k} : Finset V) ⊆ D := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hjD
            · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_erase.mp hkErase).2
          have := Finset.card_le_card h2; rw [Finset.card_pair hkj.symm] at this; omega
        have hpar' : paritySign s' = paritySign t := by
          have h1 := paritySign_update hsj.symm
          have h2 : paritySign s' = -paritySign (Function.update s j (t j)) := by
            simpa [s', hkj] using paritySign_update (s := Function.update s j (t j))
              (j := k) (x := t k) (by simp [hkj, hsk.symm])
          rw [h2, h1, neg_neg, hpar]
        rw [← sigmaX_mul_sigmaX_mul_single hkj.symm hsj hsk]
        exact T.mul_mem (Algebra.subset_adjoin (Or.inr ⟨j, k, Or.inl rfl⟩))
          (ih _ hd' s' t rfl hpar')
  have hdecomp : X = ∑ s : V → Fin 2, ∑ t : V → Fin 2, X s t • Matrix.single s t (1 : ℂ) := by
    ext s' t'; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single s']
    · rw [Finset.sum_eq_single t']
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ t') h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ s') h
  rw [hdecomp]; refine T.sum_mem fun s _ ↦ T.sum_mem fun t _ ↦ ?_
  by_cases hpar : paritySign s = paritySign t
  · exact T.smul_mem (hsingle_even _ s t rfl hpar) (X s t)
  · have hzero : X s t = 0 := by
      have hentry := congr_fun (congr_fun hX.eq s) t
      rw [paritySymmetry_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      exact (mul_eq_zero.mp (by rw [sub_mul, hentry, mul_comm (X s t), sub_self] :
        (paritySign s - paritySign t) * X s t = 0)).resolve_left (sub_ne_zero.mpr hpar)
    simp [hzero]

end ParitySymmetry

section GeneralXYZ

/-- General spin-1/2 XYZ Hamiltonian on a finite vertex set `V` (Remark 8, Eq. 15):
$$H = \sum_{j,k \in V} (J^x_{j,k}\sigma_j^x\sigma_k^x + J^y_{j,k}\sigma_j^y\sigma_k^y +
J^z_{j,k}\sigma_j^z\sigma_k^z) + \sum_{j \in V} h^z_j \sigma_j^z.$$ -/
noncomputable def generalXYZHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (Jx Jy Jz : V → V → ℝ) (hz : V → ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ j : V, ∑ k : V, ((Jx j k : ℂ) • (sigmaX j * sigmaX k) +
    (Jy j k : ℂ) • (sigmaY j * sigmaY k) + (Jz j k : ℂ) • (sigmaZ j * sigmaZ k)) +
  ∑ j : V, (hz j : ℂ) • sigmaZ j

/-- Bulk site-wise dephasing Lindblad operator $L_j = \sqrt{\gamma_j}\sigma_j^z$. -/
noncomputable def bulkDephasingLindblad {V : Type*} [Fintype V] [DecidableEq V]
    (γ : V → ℝ) (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (Real.sqrt (γ j) : ℂ) • sigmaZ j

lemma bulkDephasingLindblad_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (γ : V → ℝ) (j : V) : (bulkDephasingLindblad γ j).IsHermitian :=
  IsSelfAdjoint.smul (Complex.conj_ofReal _) (sigmaZ_isHermitian j)

lemma commute_paritySymmetry_bulkDephasingLindblad {V : Type*} [Fintype V] [DecidableEq V]
    (γ : V → ℝ) (j : V) : Commute (paritySymmetry V) (bulkDephasingLindblad γ j) :=
  Commute.smul_right (paritySymmetry_mul_sigmaZ j) _

private lemma isHermitian_symm_bilin {V : Type*} [Fintype V] [DecidableEq V]
    {J : V → V → ℝ} (hJ : ∀ j k, J j k = J k j)
    {A : V → Matrix (V → Fin 2) (V → Fin 2) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    (∑ j : V, ∑ k : V, (J j k : ℂ) • (A j * A k)).IsHermitian := by
  have hanti_herm : ∀ j k : V, (A j * A k + A k * A j).IsHermitian := fun j k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (hA j).eq, (hA k).eq, add_comm]
  have hhalf : ∑ j : V, ∑ k : V, (J j k : ℂ) • (A j * A k) =
      ((1 : ℂ) / 2) • ∑ j : V, ∑ k : V, (J j k : ℂ) • (A j * A k + A k * A j) := by
    rw [Finset.smul_sum]
    conv_rhs => arg 2; ext j; rw [Finset.smul_sum]; arg 2; ext k; simp only [smul_add, smul_smul]
    simp only [Finset.sum_add_distrib]
    have hswap : ∑ j : V, ∑ k : V, (((1 : ℂ) / 2) * (J j k : ℂ)) • (A k * A j) =
        ∑ j : V, ∑ k : V, (((1 : ℂ) / 2) * (J j k : ℂ)) • (A j * A k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hJ k j]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← add_smul]; congr 1; ring
  rw [hhalf]
  refine IsSelfAdjoint.smul (by simp)
    (isHermitian_finset_sum Finset.univ fun j _ ↦ isHermitian_finset_sum Finset.univ fun k _ ↦
      IsSelfAdjoint.smul (Complex.conj_ofReal _) (hanti_herm j k))

lemma generalXYZHamiltonian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {Jx Jy Jz : V → V → ℝ} (hJx : ∀ j k, Jx j k = Jx k j)
    (hJy : ∀ j k, Jy j k = Jy k j) (hJz : ∀ j k, Jz j k = Jz k j) (hz : V → ℝ) :
    (generalXYZHamiltonian Jx Jy Jz hz).IsHermitian := by
  rw [generalXYZHamiltonian]
  refine IsSelfAdjoint.add ?_ (isHermitian_finset_sum Finset.univ fun j _ ↦
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (sigmaZ_isHermitian j))
  simp only [Finset.sum_add_distrib]
  exact IsSelfAdjoint.add
    (IsSelfAdjoint.add (isHermitian_symm_bilin hJx sigmaX_isHermitian)
      (isHermitian_symm_bilin hJy sigmaY_isHermitian))
    (isHermitian_symm_bilin hJz sigmaZ_isHermitian)

lemma commute_paritySymmetry_generalXYZHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (Jx Jy Jz : V → V → ℝ) (hz : V → ℝ) :
    Commute (paritySymmetry V) (generalXYZHamiltonian Jx Jy Jz hz) := by
  rw [generalXYZHamiltonian]
  refine Commute.add_right (Commute.sum_right Finset.univ _ (paritySymmetry V) fun j _ ↦
    Commute.sum_right Finset.univ _ (paritySymmetry V) fun k _ ↦ Commute.add_right
      (Commute.add_right
        ((commute_paritySymmetry_mul_of_anti
          (paritySymmetry_mul_sigmaX j) (paritySymmetry_mul_sigmaX k)).smul_right _)
        ((commute_paritySymmetry_mul_of_anti
          (paritySymmetry_mul_sigmaY j) (paritySymmetry_mul_sigmaY k)).smul_right _))
      ((Commute.mul_right
        (paritySymmetry_mul_sigmaZ j) (paritySymmetry_mul_sigmaZ k)).smul_right _))
    (Commute.sum_right Finset.univ _ (paritySymmetry V) fun j _ ↦
      Commute.smul_right (paritySymmetry_mul_sigmaZ j) _)

private lemma comm_sigmaZ_symm_bilin {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    (hJ_symm : ∀ j k, J j k = J k j) (hJ_diag : ∀ j, J j j = 0)
    {A B : V → Matrix (V → Fin 2) (V → Fin 2) ℂ} {c : ℂ}
    (hcomm_self : ∀ j : V, sigmaZ j * A j - A j * sigmaZ j = c • B j)
    (hcomm_ne : ∀ {j k : V}, j ≠ k → Commute (sigmaZ j) (A k))
    (hcomm_AB : ∀ {j k : V}, j ≠ k → Commute (A j) (B k)) (j : V) :
    sigmaZ j * (∑ l : V, ∑ m : V, (J l m : ℂ) • (A l * A m)) -
      (∑ l : V, ∑ m : V, (J l m : ℂ) • (A l * A m)) * sigmaZ j =
      (2 * c) • ∑ m : V, (J j m : ℂ) • (B j * A m) := by
  have hterm : ∀ l m : V,
      sigmaZ j * ((J l m : ℂ) • (A l * A m)) - ((J l m : ℂ) • (A l * A m)) * sigmaZ j =
      c • ((if l = j then (J j m : ℂ) • (B j * A m) else 0) +
           (if m = j then (J j l : ℂ) • (B j * A l) else 0)) := by
    intro l m; rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    by_cases hlj : l = j
    · subst hlj; by_cases hmj : m = l
      · subst m; simp [hJ_diag l]
      · rw [comm_left_mul (hcomm_ne (Ne.symm hmj)), hcomm_self l, Matrix.smul_mul, smul_comm,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmj), add_zero]
    · by_cases hmj : m = j
      · subst hmj; rw [comm_right_mul (hcomm_ne (Ne.symm hlj)), hcomm_self m, Matrix.mul_smul,
          (hcomm_AB hlj).eq, smul_comm, hJ_symm l m,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlj),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      · rw [((hcomm_ne (Ne.symm hlj)).mul_right (hcomm_ne (Ne.symm hmj))).eq, sub_self, smul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hlj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmj), add_zero, smul_zero]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hterm, ← Finset.smul_sum,
    Finset.sum_add_distrib]
  have hs1 : ∑ l : V, ∑ m : V, (if l = j then (J j m : ℂ) • (B j * A m) else 0) =
      ∑ m : V, (J j m : ℂ) • (B j * A m) := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  have hs2 : ∑ l : V, ∑ m : V, (if m = j then (J j l : ℂ) • (B j * A l) else 0) =
      ∑ m : V, (J j m : ℂ) • (B j * A m) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_eq_single j] <;> simp +contextual
  rw [hs1, hs2, ← two_smul ℂ, smul_smul]; congr 1; ring

private lemma comm_sigmaZ_generalXYZHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {Jx Jy Jz : V → V → ℝ} (hJx_symm : ∀ j k, Jx j k = Jx k j)
    (hJy_symm : ∀ j k, Jy j k = Jy k j) (hJx_diag : ∀ j, Jx j j = 0)
    (hJy_diag : ∀ j, Jy j j = 0) (hz : V → ℝ) (j : V) :
    sigmaZ j * generalXYZHamiltonian Jx Jy Jz hz - generalXYZHamiltonian Jx Jy Jz hz * sigmaZ j =
      (4 * Complex.I) • ∑ m : V,
        ((Jx j m : ℂ) • (sigmaY j * sigmaX m) - (Jy j m : ℂ) • (sigmaX j * sigmaY m)) := by
  have hZ_comm : Commute (sigmaZ j) (∑ l : V, (hz l : ℂ) • sigmaZ l) :=
    Commute.sum_right Finset.univ _ (sigmaZ j) fun l _ ↦ (commute_sigmaZ j l).smul_right _
  have hZZ_comm : Commute (sigmaZ j)
      (∑ l : V, ∑ m : V, (Jz l m : ℂ) • (sigmaZ l * sigmaZ m)) :=
    Commute.sum_right Finset.univ _ (sigmaZ j) fun l _ ↦
      Commute.sum_right Finset.univ _ (sigmaZ j) fun m _ ↦
        ((commute_sigmaZ j l).mul_right (commute_sigmaZ j m)).smul_right _
  have hXX := comm_sigmaZ_symm_bilin hJx_symm hJx_diag comm_sigmaZ_sigmaX
    (fun h ↦ (commute_sigmaX_sigmaZ_of_ne h.symm).symm) commute_sigmaX_sigmaY_of_ne j
  have hYY := comm_sigmaZ_symm_bilin hJy_symm hJy_diag comm_sigmaZ_sigmaY
    (fun h ↦ (commute_sigmaY_sigmaZ_of_ne h.symm).symm)
    (fun h ↦ (commute_sigmaX_sigmaY_of_ne h.symm).symm) j
  rw [generalXYZHamiltonian]; simp only [Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
  have hdrop : ∀ {A A' B B' C D : Matrix (V → Fin 2) (V → Fin 2) ℂ},
      C = D → (A + B + C) - (A' + B' + D) = (A - A') + (B - B') := by
    intro _ _ _ _ _ _ h; subst h; abel
  rw [hdrop hZ_comm.eq, add_sub_add_comm, hXX, hYY, hZZ_comm.eq, sub_self, add_zero,
    show (2 : ℂ) * (2 * Complex.I) = 4 * Complex.I by ring,
    show (2 : ℂ) * (-2 * Complex.I) = -(4 * Complex.I) by ring,
    neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]

private lemma comm_sigmaZ_right_twoSite {V : Type*} [Fintype V] [DecidableEq V]
    {j k : V} (hjk : j ≠ k) (x y : ℂ) :
    sigmaZ k * (x • (sigmaY j * sigmaX k) - y • (sigmaX j * sigmaY k)) -
      (x • (sigmaY j * sigmaX k) - y • (sigmaX j * sigmaY k)) * sigmaZ k =
    (2 * Complex.I) • (x • (sigmaY j * sigmaY k) + y • (sigmaX j * sigmaX k)) := by
  have h1 : sigmaZ k * (sigmaY j * sigmaX k) - (sigmaY j * sigmaX k) * sigmaZ k =
      (2 * Complex.I) • (sigmaY j * sigmaY k) := by
    rw [comm_right_mul (commute_sigmaY_sigmaZ_of_ne hjk).symm, comm_sigmaZ_sigmaX k,
      Matrix.mul_smul]
  have h2 : sigmaZ k * (sigmaX j * sigmaY k) - (sigmaX j * sigmaY k) * sigmaZ k =
      (-2 * Complex.I) • (sigmaX j * sigmaX k) := by
    rw [comm_right_mul (commute_sigmaX_sigmaZ_of_ne hjk).symm, comm_sigmaZ_sigmaY k,
      Matrix.mul_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, sub_sub_sub_comm, ← smul_sub, ← smul_sub, h1, h2, smul_add,
    smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, smul_smul, smul_smul]
  refine congr_arg₂ (· + ·) ?_ ?_ <;> (congr 1; ring)

private lemma comm_sigmaZ_left_diagSite {V : Type*} [Fintype V] [DecidableEq V]
    {j k : V} (hjk : j ≠ k) (x y : ℂ) :
    sigmaZ j * (x • (sigmaY j * sigmaY k) + y • (sigmaX j * sigmaX k)) -
      (x • (sigmaY j * sigmaY k) + y • (sigmaX j * sigmaX k)) * sigmaZ j =
    (-2 * Complex.I) • (x • (sigmaX j * sigmaY k) - y • (sigmaY j * sigmaX k)) := by
  have h1 : sigmaZ j * (sigmaY j * sigmaY k) - (sigmaY j * sigmaY k) * sigmaZ j =
      (-2 * Complex.I) • (sigmaX j * sigmaY k) := by
    rw [comm_left_mul (commute_sigmaY_sigmaZ_of_ne hjk.symm).symm, comm_sigmaZ_sigmaY j,
      Matrix.smul_mul]
  have h2 : sigmaZ j * (sigmaX j * sigmaX k) - (sigmaX j * sigmaX k) * sigmaZ j =
      (2 * Complex.I) • (sigmaY j * sigmaX k) := by
    rw [comm_left_mul (commute_sigmaX_sigmaZ_of_ne hjk.symm).symm, comm_sigmaZ_sigmaX j,
      Matrix.smul_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, add_sub_add_comm, ← smul_sub, ← smul_sub, h1, h2, smul_sub,
    smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, smul_smul, smul_smul]
  refine congr_arg₂ (· + ·) ?_ ?_ <;> (congr 1; ring)

/-- Remark 8 (`eq:xyz_general`): On any connected finite graph $G = (V, E)$, if $J^x, J^y, J^z$
are symmetric with zero diagonal, $|J^x_{j,k}| \neq |J^y_{j,k}|$ for every edge $\{j,k\} \in E$,
and $\gamma_j > 0$ at every site $j \in V$, then $\{H, L_j\}_{j \in V}$ generates the full
parity-even commutant $\{X \mid [S, X] = 0\}$. -/
theorem generalXYZ_adjoin_eq_commutant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {Jx Jy Jz : V → V → ℝ}
    (hJx_symm : ∀ j k, Jx j k = Jx k j) (hJy_symm : ∀ j k, Jy j k = Jy k j)
    (hJx_diag : ∀ j, Jx j j = 0) (hJy_diag : ∀ j, Jy j j = 0)
    (hJ_adj : ∀ {j k}, G.Adj j k → |Jx j k| ≠ |Jy j k|)
    (hz : V → ℝ) {γ : V → ℝ} (hγ : ∀ j, 0 < γ j) :
    (Algebra.adjoin ℂ (insert (generalXYZHamiltonian Jx Jy Jz hz)
        (Set.range (bulkDephasingLindblad γ))) :
      Set (Matrix (V → Fin 2) (V → Fin 2) ℂ)) =
      {X : Matrix (V → Fin 2) (V → Fin 2) ℂ | Commute (paritySymmetry V) X} := by
  set R := Algebra.adjoin ℂ
    (insert (generalXYZHamiltonian Jx Jy Jz hz) (Set.range (bulkDephasingLindblad γ)))
  have hH : generalXYZHamiltonian Jx Jy Jz hz ∈ R := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hcomm_mem : ∀ {A B : Matrix (V → Fin 2) (V → Fin 2) ℂ}, A ∈ R → B ∈ R → A * B - B * A ∈ R :=
    fun hA hB ↦ R.sub_mem (R.mul_mem hA hB) (R.mul_mem hB hA)
  have hZ : ∀ j : V, sigmaZ j ∈ R := fun j ↦
    smul_mem_cancel R (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hγ j)))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range.mpr ⟨j, rfl⟩)))
  have hedge : ∀ {j k : V}, G.Adj j k → sigmaX j * sigmaX k ∈ R ∧ sigmaX j * sigmaY k ∈ R ∧
      sigmaY j * sigmaX k ∈ R ∧ sigmaY j * sigmaY k ∈ R := by
    intro j k hadj; have hjk : j ≠ k := G.ne_of_adj hadj
    set x : ℂ := (Jx j k : ℂ); set y : ℂ := (Jy j k : ℂ)
    have hdet : x ^ 2 - y ^ 2 ≠ 0 := by
      intro h0; have hre := congr_arg Complex.re h0
      simp only [x, y, sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      rcases mul_eq_zero.mp (by linarith : (Jx j k - Jy j k) * (Jx j k + Jy j k) = 0) with h | h
      · exact hJ_adj hadj (by rw [sub_eq_zero.mp h])
      · exact hJ_adj hadj (by rw [eq_neg_of_add_eq_zero_left h, abs_neg])
    set A1 := sigmaZ j * generalXYZHamiltonian Jx Jy Jz hz -
      generalXYZHamiltonian Jx Jy Jz hz * sigmaZ j
    set A2 := sigmaZ k * A1 - A1 * sigmaZ k
    have hA2_mem : A2 ∈ R := hcomm_mem (hZ k) (hcomm_mem (hZ j) hH)
    have hA2_eq : A2 = (-8 : ℂ) • (x • (sigmaY j * sigmaY k) + y • (sigmaX j * sigmaX k)) := by
      have hA1_eq :=
        comm_sigmaZ_generalXYZHamiltonian (Jz := Jz) hJx_symm hJy_symm hJx_diag hJy_diag hz j
      change sigmaZ k * A1 - A1 * sigmaZ k = _; dsimp only [A1]
      rw [hA1_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [comm_sigmaZ_right_twoSite hjk x y, smul_smul]; congr 1
        calc (4 * Complex.I) * (2 * Complex.I) = 8 * (Complex.I * Complex.I) := by ring
          _ = -8 := by rw [Complex.I_mul_I]; ring
      · intro m _ hmk
        have hcx : Commute (sigmaZ k) (sigmaY j * sigmaX m) :=
          (commute_sigmaY_sigmaZ_of_ne hjk).symm.mul_right (commute_sigmaX_sigmaZ_of_ne hmk).symm
        have hcy : Commute (sigmaZ k) (sigmaX j * sigmaY m) :=
          (commute_sigmaX_sigmaZ_of_ne hjk).symm.mul_right (commute_sigmaY_sigmaZ_of_ne hmk).symm
        rw [((hcx.smul_right _).sub_right (hcy.smul_right _)).eq, sub_self]
      · intro h; exact absurd (Finset.mem_univ k) h
    set A3 := sigmaZ j * A2 - A2 * sigmaZ j
    have hA3_mem : A3 ∈ R := hcomm_mem (hZ j) hA2_mem
    have hA3_eq : A3 =
        (16 * Complex.I) • (x • (sigmaX j * sigmaY k) - y • (sigmaY j * sigmaX k)) := by
      change sigmaZ j * A2 - A2 * sigmaZ j = _
      rw [hA2_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        comm_sigmaZ_left_diagSite hjk x y, smul_smul]; congr 1; ring
    set A4 := sigmaZ k * A3 - A3 * sigmaZ k
    have hA4_mem : A4 ∈ R := hcomm_mem (hZ k) hA3_mem
    have hA4_eq : A4 = (32 : ℂ) • (x • (sigmaX j * sigmaX k) + y • (sigmaY j * sigmaY k)) := by
      change sigmaZ k * A3 - A3 * sigmaZ k = _
      have hflip : x • (sigmaX j * sigmaY k) - y • (sigmaY j * sigmaX k) =
          -(y • (sigmaY j * sigmaX k) - x • (sigmaX j * sigmaY k)) := by abel
      have hcomm4 : sigmaZ k * -(y • (sigmaY j * sigmaX k) - x • (sigmaX j * sigmaY k)) -
          -(y • (sigmaY j * sigmaX k) - x • (sigmaX j * sigmaY k)) * sigmaZ k =
          -(sigmaZ k * (y • (sigmaY j * sigmaX k) - x • (sigmaX j * sigmaY k)) -
            (y • (sigmaY j * sigmaX k) - x • (sigmaX j * sigmaY k)) * sigmaZ k) := by
        rw [Matrix.mul_neg, Matrix.neg_mul]; abel
      have hc4 : -((16 * Complex.I) * (2 * Complex.I)) = (32 : ℂ) := by
        calc -((16 * Complex.I) * (2 * Complex.I)) = -32 * (Complex.I * Complex.I) := by ring
          _ = 32 := by rw [Complex.I_mul_I]; ring
      rw [hA3_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hflip, hcomm4,
        comm_sigmaZ_right_twoSite hjk y x, smul_neg, smul_smul,
        add_comm (y • (sigmaY j * sigmaY k)), ← neg_smul, hc4]
    set A5 := sigmaZ j * A4 - A4 * sigmaZ j
    have hA5_mem : A5 ∈ R := hcomm_mem (hZ j) hA4_mem
    have hA5_eq : A5 =
        (64 * Complex.I) • (x • (sigmaY j * sigmaX k) - y • (sigmaX j * sigmaY k)) := by
      change sigmaZ j * A4 - A4 * sigmaZ j = _
      have hflip : y • (sigmaX j * sigmaY k) - x • (sigmaY j * sigmaX k) =
          -(x • (sigmaY j * sigmaX k) - y • (sigmaX j * sigmaY k)) := by abel
      rw [hA4_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        add_comm (x • (sigmaX j * sigmaX k)), comm_sigmaZ_left_diagSite hjk y x, smul_smul,
        hflip, smul_neg, ← neg_smul, show -((32 : ℂ) * (-2 * Complex.I)) = 64 * Complex.I by ring]
    have hB2 : y • (sigmaX j * sigmaX k) + x • (sigmaY j * sigmaY k) ∈ R := by
      have h := smul_mem_cancel R (by norm_num : (-8 : ℂ) ≠ 0) (hA2_eq ▸ hA2_mem)
      rwa [add_comm] at h
    have hB4 : x • (sigmaX j * sigmaX k) + y • (sigmaY j * sigmaY k) ∈ R :=
      smul_mem_cancel R (by norm_num : (32 : ℂ) ≠ 0) (hA4_eq ▸ hA4_mem)
    have hsolve : ∀ (a b : ℂ), a ^ 2 - b ^ 2 ≠ 0 → ∀ {P Q : Matrix (V → Fin 2) (V → Fin 2) ℂ},
        a • P + b • Q ∈ R → b • P + a • Q ∈ R → P ∈ R := fun a b hab P Q h1 h2 ↦ by
      have hlin : a • (a • P + b • Q) - b • (b • P + a • Q) = (a ^ 2 - b ^ 2) • P := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, sub_smul,
          show (a * b) • Q = (b * a) • Q by rw [mul_comm]]; simp only [sq]; abel
      have hmem := R.sub_mem (R.smul_mem h1 a) (R.smul_mem h2 b)
      rw [hlin] at hmem; exact smul_mem_cancel R hab hmem
    have hdet' : x ^ 2 - (-y) ^ 2 ≠ 0 := by simpa [neg_sq] using hdet
    have hB3 : x • (sigmaX j * sigmaY k) + (-y) • (sigmaY j * sigmaX k) ∈ R := by
      have h := smul_mem_cancel R (by simp [Complex.I_ne_zero]) (hA3_eq ▸ hA3_mem)
      simpa [sub_eq_add_neg, neg_smul] using h
    have hB5 : (-y) • (sigmaX j * sigmaY k) + x • (sigmaY j * sigmaX k) ∈ R := by
      have h := smul_mem_cancel R (by simp [Complex.I_ne_zero]) (hA5_eq ▸ hA5_mem)
      simpa [sub_eq_add_neg, neg_smul, add_comm] using h
    refine ⟨hsolve x y hdet hB4 hB2, hsolve x (-y) hdet' hB3 hB5,
      hsolve x (-y) hdet' (Q := sigmaX j * sigmaY k) (by simpa [add_comm] using hB5)
        (by simpa [add_comm] using hB3),
      hsolve x y hdet (Q := sigmaX j * sigmaX k) (by simpa [add_comm] using hB2)
        (by simpa [add_comm] using hB4)⟩
  have hwalk : ∀ {j k : V}, G.Walk j k → sigmaX j * sigmaX k ∈ R ∧ sigmaX j * sigmaY k ∈ R ∧
      sigmaY j * sigmaX k ∈ R ∧ sigmaY j * sigmaY k ∈ R := by
    intro j k p; induction p with
    | nil => exact ⟨by rw [sigmaX_mul_self]; exact R.one_mem,
        by rw [sigmaX_mul_sigmaY]; exact R.smul_mem (hZ _) Complex.I,
        by rw [sigmaY_mul_sigmaX]; exact R.smul_mem (hZ _) (-Complex.I),
        by rw [sigmaY_mul_self]; exact R.one_mem⟩
    | @cons u m w hadj q ih =>
      obtain ⟨hXX_u, _, hYX_u, _⟩ := hedge hadj; obtain ⟨hXX_q, hXY_q, _, _⟩ := ih
      have hbridge : ∀ (A B : Matrix (V → Fin 2) (V → Fin 2) ℂ),
          A * sigmaX m ∈ R → sigmaX m * B ∈ R → A * B ∈ R := fun A B hA hB ↦ by
        rw [show A * B = (A * sigmaX m) * (sigmaX m * B) by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc A, sigmaX_mul_self, Matrix.mul_one]]
        exact R.mul_mem hA hB
      exact ⟨hbridge _ _ hXX_u hXX_q, hbridge _ _ hXX_u hXY_q,
        hbridge _ _ hYX_u hXX_q, hbridge _ _ hYX_u hXY_q⟩
  have hall : ∀ j k : V, sigmaX j * sigmaX k ∈ R ∧ sigmaX j * sigmaY k ∈ R ∧
      sigmaY j * sigmaX k ∈ R ∧ sigmaY j * sigmaY k ∈ R := fun j k ↦ by
    obtain ⟨p⟩ := hG.preconnected j k; exact hwalk p
  refine Set.Subset.antisymm ?_ ?_
  · have hle : R ≤ commutantSubalgebra V :=
      Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
    · exact hle
    · exact commute_paritySymmetry_generalXYZHamiltonian Jx Jy Jz hz
    · rintro _ ⟨j, rfl⟩; exact commute_paritySymmetry_bulkDephasingLindblad γ j
  · rw [← adjoin_parity_even_generators_eq_commutant]
    refine SetLike.coe_subset_coe.mpr
      (Algebra.adjoin_le (R := ℂ) (Set.union_subset_iff.mpr ⟨?_, ?_⟩))
    · rintro _ ⟨j, rfl⟩; exact hZ j
    · rintro _ ⟨j, k, rfl | rfl | rfl | rfl⟩
      · exact (hall j k).1
      · exact (hall j k).2.1
      · exact (hall j k).2.2.1
      · exact (hall j k).2.2.2

end GeneralXYZ

section ChainAndCompass

/-- Periodic 1D spin-1/2 XYZ chain Hamiltonian (`sec:XYZ`, Eq. 8) on `Fin N`:
$$H = \sum_{j=0}^{N-1} (J_x \sigma_j^x \sigma_{j+1}^x + J_y \sigma_j^y \sigma_{j+1}^y +
J_z \sigma_j^z \sigma_{j+1}^z) + h_z \sum_{j=0}^{N-1} \sigma_j^z.$$ -/
noncomputable def xyzChainHamiltonian (N : ℕ) [NeZero N] (Jx Jy Jz hz : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ j : Fin N, ((Jx : ℂ) • (sigmaX j * sigmaX (j + 1)) +
    (Jy : ℂ) • (sigmaY j * sigmaY (j + 1)) + (Jz : ℂ) • (sigmaZ j * sigmaZ (j + 1))) +
  (hz : ℂ) • ∑ j : Fin N, sigmaZ j

private def cycleGraph (N : ℕ) : SimpleGraph (Fin N) where
  Adj j k := j ≠ k ∧ ((j.1 + 1) % N = k.1 ∨ (k.1 + 1) % N = j.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance cycleGraph_decidableAdj (N : ℕ) :
    DecidableRel (cycleGraph N).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma cycleGraph_connected (N : ℕ) [NeZero N] : (cycleGraph N).Connected := by
  refine ⟨fun j k ↦ ?_⟩
  suffices h0 : ∀ m : ℕ, (hm : m < N) → (cycleGraph N).Reachable 0 ⟨m, hm⟩ from
    (h0 j.1 j.2).symm.trans (h0 k.1 k.2)
  intro m; induction m with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro hm; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨?_, Or.inl ?_⟩)
    · intro heq; have hv := congr_arg Fin.val heq; simp at hv
    · dsimp; exact Nat.mod_eq_of_lt hm

private noncomputable def xyzChainCoupling (N : ℕ) (J : ℝ) (j k : Fin N) : ℝ :=
  if (cycleGraph N).Adj j k then (if N = 2 then J else J / 2) else 0

private lemma xyzChainCoupling_symm (N : ℕ) (J : ℝ) (j k : Fin N) :
    xyzChainCoupling N J j k = xyzChainCoupling N J k j := by
  simp only [xyzChainCoupling]; by_cases hadj : (cycleGraph N).Adj j k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hadj.symm h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hadj)]

private lemma xyzChainCoupling_diag (N : ℕ) (J : ℝ) (j : Fin N) :
    xyzChainCoupling N J j j = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ h'.1 rfl

private lemma fin_add_one_val_of_two_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : Fin N) :
    (j + 1).1 = (j.1 + 1) % N := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]

private lemma fin_add_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (j : Fin N) :
    j + 1 ≠ j := by
  intro heq; have h1 : (1 : Fin N) = 0 := by simpa using congr_arg (fun x : Fin N ↦ x - j) heq
  have hv := congr_arg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N), Fin.val_zero] at hv; omega

private lemma fin_add_one_ne_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (j : Fin N) :
    j + 1 ≠ j - 1 := by
  intro heq; have h2 : (1 : Fin N) + 1 = 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      congr_arg (fun x : Fin N ↦ x - j + 1) heq
  have hv := congr_arg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : 2 < N), Fin.val_zero] at hv; omega

private lemma xyzChain_bilin_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : ℝ)
    (σ : Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hcomm : ∀ j k : Fin N, j ≠ k → σ j * σ k = σ k * σ j) :
    ∑ j : Fin N, ∑ k : Fin N, (xyzChainCoupling N J j k : ℂ) • (σ j * σ k) =
      ∑ j : Fin N, (J : ℂ) • (σ j * σ (j + 1)) := by
  by_cases hN2 : N = 2
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    subst hN2; simp [Fin.sum_univ_two, xyzChainCoupling, cycleGraph, hcomm 0 1 h01]
  · have hinner : ∀ j : Fin N, ∑ k : Fin N, (xyzChainCoupling N J j k : ℂ) • (σ j * σ k) =
        ((J : ℂ) / 2) • (σ j * σ (j + 1)) + ((J : ℂ) / 2) • (σ j * σ (j - 1)) := by
      intro j
      have hpair : ∀ k : Fin N, (cycleGraph N).Adj j k ↔ k = j + 1 ∨ k = j - 1 := by
        intro k; simp only [cycleGraph]; refine ⟨?_, ?_⟩
        · rintro ⟨_, hk | hj⟩
          · exact Or.inl (Fin.ext (by rw [fin_add_one_val_of_two_le hN]; exact hk.symm))
          · right; rw [eq_sub_iff_add_eq]
            exact Fin.ext (by rw [fin_add_one_val_of_two_le hN]; exact hj)
        · rintro (rfl | rfl)
          · exact ⟨(fin_add_one_ne_self hN j).symm, Or.inl (fin_add_one_val_of_two_le hN j).symm⟩
          · refine ⟨fun h ↦ fin_add_one_ne_self hN (j - 1) (by rw [sub_add_cancel]; exact h),
              Or.inr ?_⟩
            have hv := congr_arg Fin.val (sub_add_cancel j 1)
            rw [fin_add_one_val_of_two_le hN] at hv; exact hv
      have hsub : ∑ k : Fin N, (xyzChainCoupling N J j k : ℂ) • (σ j * σ k) =
          ∑ k ∈ ({j + 1, j - 1} : Finset (Fin N)),
            (xyzChainCoupling N J j k : ℂ) • (σ j * σ k) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : ¬ (cycleGraph N).Adj j k := by
          rw [hpair]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; tauto
        rw [xyzChainCoupling, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          Complex.ofReal_zero, zero_smul]
      rw [hsub, Finset.sum_pair (fin_add_one_ne_sub_one (by omega) j)]
      have hadj1 : (cycleGraph N).Adj j (j + 1) := (hpair (j + 1)).mpr (Or.inl rfl)
      have hadj2 : (cycleGraph N).Adj j (j - 1) := (hpair (j - 1)).mpr (Or.inr rfl)
      rw [xyzChainCoupling, xyzChainCoupling, ite_eq_left_iff.mpr (fun h ↦ absurd hadj1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj2 h), ite_eq_right_iff.mpr (fun h ↦ absurd h hN2),
        Complex.ofReal_div, Complex.ofReal_ofNat]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hshift : ∑ j : Fin N, ((J : ℂ) / 2) • (σ j * σ (j - 1)) =
        ∑ j : Fin N, ((J : ℂ) / 2) • (σ j * σ (j + 1)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin N))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [hcomm (j + 1) j (fin_add_one_ne_self hN j)]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_smul]; congr 1; ring

private lemma xyzChainHamiltonian_eq_generalXYZHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (Jx Jy Jz hz : ℝ) :
    xyzChainHamiltonian N Jx Jy Jz hz = generalXYZHamiltonian
      (xyzChainCoupling N Jx) (xyzChainCoupling N Jy) (xyzChainCoupling N Jz) (fun _ ↦ hz) := by
  rw [xyzChainHamiltonian, generalXYZHamiltonian]
  simp only [Finset.sum_add_distrib, Finset.smul_sum]; congr 1; congr 1
  · congr 1
    · exact (xyzChain_bilin_eq hN Jx sigmaX fun j k hjk ↦ (commute_sigmaX j k).eq).symm
    · exact (xyzChain_bilin_eq hN Jy sigmaY fun j k hjk ↦
        (commute_siteOp_of_ne hjk pauliY pauliY).eq).symm
  · exact (xyzChain_bilin_eq hN Jz sigmaZ fun j k _ ↦ (commute_sigmaZ j k).eq).symm

lemma xyzChainHamiltonian_isHermitian (N : ℕ) [NeZero N] (Jx Jy Jz hz : ℝ) :
    (xyzChainHamiltonian N Jx Jy Jz hz).IsHermitian := by
  by_cases hN : 2 ≤ N
  · rw [xyzChainHamiltonian_eq_generalXYZHamiltonian hN]
    exact generalXYZHamiltonian_isHermitian
      (xyzChainCoupling_symm N Jx) (xyzChainCoupling_symm N Jy) (xyzChainCoupling_symm N Jz) _
  · have hN1 : N = 1 := by have := NeZero.pos N; omega
    subst hN1; have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
    simp only [xyzChainHamiltonian, Fin.sum_univ_one, h01, sigmaX_mul_self,
      sigmaY_mul_self, sigmaZ_mul_self]
    refine IsSelfAdjoint.add ?_ (IsSelfAdjoint.smul (Complex.conj_ofReal hz) (sigmaZ_isHermitian 0))
    exact IsSelfAdjoint.add
      (IsSelfAdjoint.add (IsSelfAdjoint.smul (Complex.conj_ofReal Jx) Matrix.isHermitian_one)
        (IsSelfAdjoint.smul (Complex.conj_ofReal Jy) Matrix.isHermitian_one))
      (IsSelfAdjoint.smul (Complex.conj_ofReal Jz) Matrix.isHermitian_one)

lemma commute_paritySymmetry_xyzChainHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (Jx Jy Jz hz : ℝ) :
    Commute (paritySymmetry (Fin N)) (xyzChainHamiltonian N Jx Jy Jz hz) := by
  rw [xyzChainHamiltonian_eq_generalXYZHamiltonian hN]
  exact commute_paritySymmetry_generalXYZHamiltonian _ _ _ _

/-- Subsection 4.3 (`sec:XYZ`): For $N \ge 2$, $|J_x| \neq |J_y|$, and $\gamma > 0$, the periodic
1D XYZ chain with bulk dephasing generates the full $\mathbb{Z}_2$ parity-even commutant. -/
theorem xyzChain_adjoin_eq_commutant {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Jx Jy : ℝ} (hJ : |Jx| ≠ |Jy|) (Jz hz : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Algebra.adjoin ℂ (insert (xyzChainHamiltonian N Jx Jy Jz hz)
        (Set.range (bulkDephasingLindblad (fun _ : Fin N ↦ γ)))) :
      Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) =
      {X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ | Commute (paritySymmetry (Fin N)) X} := by
  rw [xyzChainHamiltonian_eq_generalXYZHamiltonian hN]
  refine generalXYZ_adjoin_eq_commutant (cycleGraph_connected N)
    (xyzChainCoupling_symm N Jx) (xyzChainCoupling_symm N Jy)
    (xyzChainCoupling_diag N Jx) (xyzChainCoupling_diag N Jy)
    (fun hadj ↦ ?_) (fun _ ↦ hz) (fun _ ↦ hγ)
  rw [xyzChainCoupling, xyzChainCoupling,
    ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
  split_ifs with hN2
  · exact hJ
  · rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; intro heq; apply hJ; linarith

/-- Degenerate single-site case $N = 1$ of the periodic 1D XYZ chain with dephasing. -/
theorem xyzChain_adjoin_eq_commutant_one (Jx Jy Jz hz : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Algebra.adjoin ℂ (insert (xyzChainHamiltonian 1 Jx Jy Jz hz)
        (Set.range (bulkDephasingLindblad (fun _ : Fin 1 ↦ γ)))) :
      Set (Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ)) =
      {X : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ | Commute (paritySymmetry (Fin 1)) X} := by
  set R := Algebra.adjoin ℂ (insert (xyzChainHamiltonian 1 Jx Jy Jz hz)
    (Set.range (bulkDephasingLindblad (fun _ : Fin 1 ↦ γ))))
  have hZ0 : sigmaZ (0 : Fin 1) ∈ R :=
    smul_mem_cancel R (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hγ))
      (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range.mpr ⟨0, rfl⟩)))
  have h01 : (0 : Fin 1) + 1 = 0 := Subsingleton.elim _ _
  refine Set.Subset.antisymm ?_ ?_
  · have hle : R ≤ commutantSubalgebra (Fin 1) :=
      Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
    · exact hle
    · simp only [xyzChainHamiltonian, Fin.sum_univ_one, h01,
        sigmaX_mul_self, sigmaY_mul_self, sigmaZ_mul_self]
      refine (commutantSubalgebra (Fin 1)).add_mem ?_
        ((commutantSubalgebra (Fin 1)).smul_mem (paritySymmetry_mul_sigmaZ 0) _)
      exact (commutantSubalgebra (Fin 1)).add_mem
        ((commutantSubalgebra (Fin 1)).add_mem
          ((commutantSubalgebra (Fin 1)).smul_mem (Commute.one_right _) _)
          ((commutantSubalgebra (Fin 1)).smul_mem (Commute.one_right _) _))
        ((commutantSubalgebra (Fin 1)).smul_mem (Commute.one_right _) _)
    · rintro _ ⟨j, rfl⟩; exact commute_paritySymmetry_bulkDephasingLindblad _ j
  · rw [← adjoin_parity_even_generators_eq_commutant]
    refine SetLike.coe_subset_coe.mpr
      (Algebra.adjoin_le (R := ℂ) (Set.union_subset_iff.mpr ⟨?_, ?_⟩))
    · rintro _ ⟨j, rfl⟩; fin_cases j; exact hZ0
    · rintro _ ⟨j, k, rfl | rfl | rfl | rfl⟩
      · fin_cases j; fin_cases k; rw [sigmaX_mul_self]; exact R.one_mem
      · fin_cases j; fin_cases k; rw [sigmaX_mul_sigmaY]; exact R.smul_mem hZ0 Complex.I
      · fin_cases j; fin_cases k; rw [sigmaY_mul_sigmaX]; exact R.smul_mem hZ0 (-Complex.I)
      · fin_cases j; fin_cases k; rw [sigmaY_mul_self]; exact R.one_mem

/-- One-dimensional quantum compass model Hamiltonian (Remark 8, Eq. 16) on $N = 2m$ sites:
$$H = -\sum_{j=0}^{m-1} J_x \sigma_{2j}^x \sigma_{2j+1}^x -
\sum_{j=0}^{m-2} J_y \sigma_{2j+1}^y \sigma_{2j+2}^y.$$ -/
noncomputable def quantumCompassHamiltonian (m : ℕ) (Jx Jy : ℝ) :
    Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ :=
  -((Jx : ℂ) • ∑ j : Fin m, sigmaX ⟨2 * j.1, by omega⟩ * sigmaX ⟨2 * j.1 + 1, by omega⟩ +
    (Jy : ℂ) • ∑ j : Fin (m - 1), sigmaY ⟨2 * j.1 + 1, by omega⟩ * sigmaY ⟨2 * j.1 + 2, by omega⟩)

private def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
private lemma connected_pathGraph_add_one {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ from
    (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
  intro k; induction k with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ k ih => intro hk; exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
private noncomputable def compassJx (m : ℕ) (Jx : ℝ) (a b : Fin (2 * m)) : ℝ :=
  if (a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 0 ∧ a.1 = b.1 + 1) then -Jx / 2 else 0
private noncomputable def compassJy (m : ℕ) (Jy : ℝ) (a b : Fin (2 * m)) : ℝ :=
  if (a.1 % 2 = 1 ∧ b.1 = a.1 + 1) ∨ (b.1 % 2 = 1 ∧ a.1 = b.1 + 1) then -Jy / 2 else 0
private lemma compassJx_symm (m : ℕ) (Jx : ℝ) (a b : Fin (2 * m)) :
    compassJx m Jx a b = compassJx m Jx b a := by simp only [compassJx, or_comm]
private lemma compassJy_symm (m : ℕ) (Jy : ℝ) (a b : Fin (2 * m)) :
    compassJy m Jy a b = compassJy m Jy b a := by simp only [compassJy, or_comm]
private lemma compassJx_diag (m : ℕ) (Jx : ℝ) (a : Fin (2 * m)) :
    compassJx m Jx a a = 0 := by simp [compassJx]
private lemma compassJy_diag (m : ℕ) (Jy : ℝ) (a : Fin (2 * m)) :
    compassJy m Jy a a = 0 := by simp [compassJy]

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ a : Fin (2 * m), f a = ∑ j : Fin m, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun a ↦ if a.1 % 2 = 0 then Sum.inl ⟨a.1 / 2, by omega⟩
        else Sum.inr ⟨a.1 / 2, by omega⟩
      left_inv := fun x ↦ by
        rcases x with j | j
        · dsimp only [Sum.elim_inl]
          rw [ite_eq_left_iff.mpr
            (fun (h : ¬ (2 * j.1) % 2 = 0) ↦ absurd (Nat.mul_mod_right 2 j.1) h)]
          congr 1; ext; dsimp; omega
        · dsimp only [Sum.elim_inr]
          have hmod : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
          rw [ite_eq_right_iff.mpr (fun (h : (2 * j.1 + 1) % 2 = 0) ↦ absurd h hmod)]
          congr 1; ext; dsimp; omega
      right_inv := fun a ↦ by dsimp only; split_ifs with h <;> ext <;> dsimp <;> omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; exact Finset.sum_add_distrib.symm

private lemma compass_row_single {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℝ) (A : V → Matrix (V → Fin 2) (V → Fin 2) ℂ) (a b₀ : V) (v : ℝ)
    (h0 : f a b₀ = v) (hne : ∀ b : V, b ≠ b₀ → f a b = 0) :
    ∑ b : V, (f a b : ℂ) • (A a * A b) = (v : ℂ) • (A a * A b₀) := by
  rw [Finset.sum_eq_single b₀]
  · rw [h0]
  · intro b _ hb; rw [hne b hb, Complex.ofReal_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ b₀) h

private lemma quantumCompassHamiltonian_eq_generalXYZHamiltonian (m : ℕ) (Jx Jy : ℝ) :
    quantumCompassHamiltonian m Jx Jy =
      generalXYZHamiltonian (compassJx m Jx) (compassJy m Jy) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
  have hJx_val : ∀ a b : Fin (2 * m), ((a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨
      (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)) → compassJx m Jx a b = -Jx / 2 :=
    fun _ _ hc ↦ ite_eq_left_iff.mpr fun h ↦ absurd hc h
  have hJx_zero : ∀ a b : Fin (2 * m), ¬ ((a.1 % 2 = 0 ∧ b.1 = a.1 + 1) ∨
      (b.1 % 2 = 0 ∧ a.1 = b.1 + 1)) → compassJx m Jx a b = 0 :=
    fun _ _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hc
  have hJy_val : ∀ a b : Fin (2 * m), ((a.1 % 2 = 1 ∧ b.1 = a.1 + 1) ∨
      (b.1 % 2 = 1 ∧ a.1 = b.1 + 1)) → compassJy m Jy a b = -Jy / 2 :=
    fun _ _ hc ↦ ite_eq_left_iff.mpr fun h ↦ absurd hc h
  have hJy_zero : ∀ a b : Fin (2 * m), ¬ ((a.1 % 2 = 1 ∧ b.1 = a.1 + 1) ∨
      (b.1 % 2 = 1 ∧ a.1 = b.1 + 1)) → compassJy m Jy a b = 0 :=
    fun _ _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hc
  have hXsum : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
      (compassJx m Jx a b : ℂ) • (sigmaX a * sigmaX b) = -((Jx : ℂ) • ∑ j : Fin m,
        sigmaX ⟨2 * j.1, by omega⟩ * sigmaX ⟨2 * j.1 + 1, by omega⟩) := by
    rw [sum_fin_two_mul m, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heven := compass_row_single (compassJx m Jx) sigmaX
      ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ (-Jx / 2)
      (hJx_val _ _ (Or.inl ⟨Nat.mul_mod_right 2 j.1, rfl⟩))
      (fun b hb ↦ hJx_zero _ _ (by have := Fin.val_ne_of_ne hb; dsimp at *; omega))
    have hodd := compass_row_single (compassJx m Jx) sigmaX
      ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1, by omega⟩ (-Jx / 2)
      (hJx_val _ _ (Or.inr ⟨Nat.mul_mod_right 2 j.1, rfl⟩))
      (fun b hb ↦ hJx_zero _ _ (by have := Fin.val_ne_of_ne hb; dsimp at *; omega))
    rw [heven, hodd, (commute_sigmaX _ _).eq, ← add_smul, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_ofNat, ← neg_smul]; congr 1; ring
  have hYsum : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
      (compassJy m Jy a b : ℂ) • (sigmaY a * sigmaY b) = -((Jy : ℂ) • ∑ j : Fin (m - 1),
        sigmaY ⟨2 * j.1 + 1, by omega⟩ * sigmaY ⟨2 * j.1 + 2, by omega⟩) := by
    rw [sum_fin_two_mul m]
    have hrow0 : ∀ j : Fin m, ∑ b : Fin (2 * m), (compassJy m Jy ⟨2 * j.1, by omega⟩ b : ℂ) •
          (sigmaY ⟨2 * j.1, by omega⟩ * sigmaY b) =
        if hj : 1 ≤ j.1 then ((-Jy / 2 : ℝ) : ℂ) •
          (sigmaY ⟨2 * (j.1 - 1) + 1, by omega⟩ * sigmaY ⟨2 * (j.1 - 1) + 2, by omega⟩)
        else 0 := by
      intro j; split_ifs with hj
      · rw [compass_row_single (compassJy m Jy) sigmaY
          ⟨2 * j.1, by omega⟩ ⟨2 * j.1 - 1, by omega⟩ (-Jy / 2)
          (hJy_val _ _ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩))
          (fun b hb ↦ hJy_zero _ _ (by have := Fin.val_ne_of_ne hb; dsimp at *; omega)),
          show (⟨2 * j.1 - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1) + 1, by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨2 * j.1, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1) + 2, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        congr 1; exact (commute_siteOp_of_ne
          (fun h : (⟨2 * (j.1 - 1) + 2, by omega⟩ : Fin (2 * m)) = ⟨2 * (j.1 - 1) + 1, by omega⟩ ↦
            by have := congr_arg Fin.val h; dsimp at this; omega) pauliY pauliY).eq
      · exact Finset.sum_eq_zero fun b _ ↦ by
          rw [hJy_zero _ _ (by dsimp; omega), Complex.ofReal_zero, zero_smul]
    have hrow1 : ∀ j : Fin m, ∑ b : Fin (2 * m), (compassJy m Jy ⟨2 * j.1 + 1, by omega⟩ b : ℂ) •
          (sigmaY ⟨2 * j.1 + 1, by omega⟩ * sigmaY b) =
        if hj : j.1 < m - 1 then ((-Jy / 2 : ℝ) : ℂ) •
          (sigmaY ⟨2 * j.1 + 1, by omega⟩ * sigmaY ⟨2 * j.1 + 2, by omega⟩) else 0 := by
      intro j; split_ifs with hj
      · exact compass_row_single (compassJy m Jy) sigmaY
          ⟨2 * j.1 + 1, by omega⟩ ⟨2 * j.1 + 2, by omega⟩ (-Jy / 2)
          (hJy_val _ _ (Or.inl ⟨by dsimp; omega, rfl⟩))
          (fun b hb ↦ hJy_zero _ _ (by have := Fin.val_ne_of_ne hb; dsimp at *; omega))
      · exact Finset.sum_eq_zero fun b _ ↦ by
          have hb := b.2; rw [hJy_zero _ _ (by dsimp; omega), Complex.ofReal_zero, zero_smul]
    simp_rw [hrow0, hrow1, Finset.sum_add_distrib]
    have hs0 : ∑ j : Fin m, (if hj : 1 ≤ j.1 then ((-Jy / 2 : ℝ) : ℂ) •
        (sigmaY (⟨2 * (j.1 - 1) + 1, by omega⟩ : Fin (2 * m)) *
          sigmaY (⟨2 * (j.1 - 1) + 2, by omega⟩ : Fin (2 * m))) else 0) =
        ∑ k : Fin (m - 1), ((-Jy / 2 : ℝ) : ℂ) • (sigmaY (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)) *
          sigmaY (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * m))) := by
      cases m with | zero => simp | succ n => rw [Fin.sum_univ_succ]; simp
    have hs1 : ∑ j : Fin m, (if hj : j.1 < m - 1 then ((-Jy / 2 : ℝ) : ℂ) •
        (sigmaY (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) *
          sigmaY (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * m))) else 0) =
        ∑ k : Fin (m - 1), ((-Jy / 2 : ℝ) : ℂ) • (sigmaY (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)) *
          sigmaY (⟨2 * k.1 + 2, by omega⟩ : Fin (2 * m))) := by
      cases m with | zero => simp | succ n => rw [Fin.sum_univ_castSucc]; simp
    rw [hs0, hs1, ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, ← neg_smul]
    congr 1; ring
  rw [quantumCompassHamiltonian, generalXYZHamiltonian]
  simp only [Finset.sum_add_distrib, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    add_zero]; rw [hXsum, hYsum]; abel

lemma quantumCompassHamiltonian_isHermitian (m : ℕ) (Jx Jy : ℝ) :
    (quantumCompassHamiltonian m Jx Jy).IsHermitian := by
  rw [quantumCompassHamiltonian_eq_generalXYZHamiltonian]
  exact generalXYZHamiltonian_isHermitian
    (compassJx_symm m Jx) (compassJy_symm m Jy) (fun _ _ ↦ rfl) _

lemma commute_paritySymmetry_quantumCompassHamiltonian (m : ℕ) (Jx Jy : ℝ) :
    Commute (paritySymmetry (Fin (2 * m))) (quantumCompassHamiltonian m Jx Jy) := by
  rw [quantumCompassHamiltonian_eq_generalXYZHamiltonian]
  exact commute_paritySymmetry_generalXYZHamiltonian _ _ _ _

/-- Remark 8 (Eq. 16): For $m \ge 1$, $J_x \neq 0$, $J_y \neq 0$, and $\gamma > 0$, the 1D
quantum compass model on $2m$ sites with bulk dephasing generates the full $\mathbb{Z}_2$
parity-even commutant. -/
theorem quantumCompass_adjoin_eq_commutant {m : ℕ} (hm : 1 ≤ m)
    {Jx Jy : ℝ} (hJx : Jx ≠ 0) (hJy : Jy ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    (Algebra.adjoin ℂ (insert (quantumCompassHamiltonian m Jx Jy)
        (Set.range (bulkDephasingLindblad (fun _ : Fin (2 * m) ↦ γ)))) :
      Set (Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ)) =
      {X : Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ |
        Commute (paritySymmetry (Fin (2 * m))) X} := by
  rw [quantumCompassHamiltonian_eq_generalXYZHamiltonian]
  refine generalXYZ_adjoin_eq_commutant (connected_pathGraph_add_one (by omega : 1 ≤ 2 * m))
    (compassJx_symm m Jx) (compassJy_symm m Jy) (compassJx_diag m Jx) (compassJy_diag m Jy)
    (fun {a b} hadj ↦ ?_) (fun _ ↦ 0) (fun _ ↦ hγ)
  have hstep : ∀ u v : Fin (2 * m), u.1 + 1 = v.1 →
      |compassJx m Jx u v| ≠ |compassJy m Jy u v| := by
    intro u v huv; by_cases heven : u.1 % 2 = 0
    · have h1 : (u.1 % 2 = 0 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 0 ∧ u.1 = v.1 + 1) :=
        Or.inl ⟨heven, huv.symm⟩
      have h2 : ¬ ((u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1)) := by omega
      simp [compassJx, compassJy, h1, h2, hJx]
    · have h1 : ¬ ((u.1 % 2 = 0 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 0 ∧ u.1 = v.1 + 1)) := by omega
      have h2 : (u.1 % 2 = 1 ∧ v.1 = u.1 + 1) ∨ (v.1 % 2 = 1 ∧ u.1 = v.1 + 1) :=
        Or.inl ⟨by omega, huv.symm⟩
      simp only [compassJx, compassJy, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), abs_zero, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      intro heq; exact hJy (abs_eq_zero.mp (by linarith [abs_nonneg Jy]))
  rcases hadj with hab | hba
  · exact hstep a b hab
  · rw [compassJx_symm, compassJy_symm]; exact hstep b a hba
end ChainAndCompass
end Papers.arxiv_2309_00335
