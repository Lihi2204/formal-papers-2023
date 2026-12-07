module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2309_07956.FermionicFock
import Mathlib.Tactic.Ring

/-!
# Many-Body Fermionic Hamiltonians and Perturbative Hamming-Radius Propagation

Formalization of general 4-fermion interaction operators, the 1D periodic spinful Hubbard and
4-fermion complex Sachdev-Ye-Kitaev (SYK) Hamiltonians (Appendix C, Eqs. (32)–(34)), and the
Hamming-radius propagation bounds for finite-order Dyson perturbation series around a Slater basis
state $\ket{S_0}$ (main text Eqs. (13)–(14) and perturbative CI discussion) from *Classifying
fermionic states via many-body correlation measures* (`arXiv:2309.07956v3`). All results are
proved under standard Lean axioms.

## Main declarations

* `fourFermionInteraction`: general quartic interaction
  $V = \sum_{a,b,c,d} W_{abcd}\,\psi^\dagger_a \psi^\dagger_b \psi_c \psi_d$, with particle-number
  conservation `fourFermionInteraction_comp_totalNumberOp` and $n$-particle sector invariance
  `fourFermionInteraction_mem_nParticleSubspace`.
* `hubbardUpMode`, `hubbardDownMode`, `hubbardNextSite`, `hubbardHopping`, `hubbardInteraction`,
  `hubbardHamiltonian`: the 1D periodic spinful Hubbard chain, its Hermiticity
  `fockInner_hubbardHamiltonian_left`, number conservation
  `hubbardHamiltonian_comp_totalNumberOp`, sector preservation
  `hubbardHamiltonian_mem_nParticleSubspace`, and 2-fermion / 4-fermion decomposition
  `hubbardInteraction_eq_fourFermionInteraction`.
* `sykHamiltonian`, `sykCoupling`: the 4-fermion complex SYK Hamiltonian, its Hermiticity
  `fockInner_sykHamiltonian_left`, number conservation `sykHamiltonian_comp_totalNumberOp`,
  sector preservation `sykHamiltonian_mem_nParticleSubspace`, and identification
  `sykHamiltonian_eq_fourFermionInteraction`.
* `HasHammingRadius`, `hammingRadiusSubspace`: states supported on configurations within Hamming
  distance $d$ of a reference Slater configuration $S_0$, single-operator propagation bounds
  (`hasHammingRadius_create`, `hasHammingRadius_annih`, `hasHammingRadius_create_comp_annih`,
  `hasHammingRadius_modeNumberOp`, `hasHammingRadius_quarticTerm`), and $r$-th order Dyson
  perturbation bounds (`hasHammingRadius_iterate_fourFermionInteraction`,
  `isNParticleState_dysonTruncation`, `hasHammingRadius_dysonTruncation`,
  `card_symmDiff_lt_of_dysonTruncation`).
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. General 4-fermion interactions and $n$-particle sector preservation -/

section FourFermionInteraction

/-- A state `v : FockSpace l` belongs to the $n$-particle sector if and only if it is an
eigenstate of `totalNumberOp l` with eigenvalue `n`. -/
theorem isNParticleState_iff_totalNumberOp {l n : ℕ} {v : FockSpace l} :
    IsNParticleState n v ↔ totalNumberOp l v = (n : ℂ) • v := by
  refine ⟨totalNumberOp_apply_of_isNParticleState,
    fun h ↦ (isNParticleState_iff n v).mpr fun S hS ↦ ?_⟩
  have hS' := congr_fun h S
  simp only [totalNumberOp_apply, Pi.smul_apply, smul_eq_mul] at hS'
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hS hS')

/-- Any linear operator on `FockSpace l` that commutes with `totalNumberOp l` preserves the
$n$-particle subspace `nParticleSubspace l n`. -/
theorem mem_nParticleSubspace_of_comp_totalNumberOp {l n : ℕ}
    {T : FockSpace l →ₗ[ℂ] FockSpace l}
    (hT : T ∘ₗ totalNumberOp l = totalNumberOp l ∘ₗ T)
    {v : FockSpace l} (hv : v ∈ nParticleSubspace l n) :
    T v ∈ nParticleSubspace l n := by
  rw [mem_nParticleSubspace_iff, isNParticleState_iff_totalNumberOp] at hv ⊢
  calc totalNumberOp l (T v)
      = (totalNumberOp l ∘ₗ T) v := rfl
    _ = (T ∘ₗ totalNumberOp l) v := by rw [← hT]
    _ = T ((n : ℂ) • v) := by rw [LinearMap.comp_apply, hv]
    _ = (n : ℂ) • T v := map_smul T (n : ℂ) v

/-- General 4-fermion interaction operator on `l` modes with coupling tensor `W`:
$$V = \sum_{a, b, c, d} W_{abcd}\,\psi^\dagger_a \psi^\dagger_b \psi_c \psi_d.$$ -/
def fourFermionInteraction (l : ℕ) (W : Fin l → Fin l → Fin l → Fin l → ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
    W a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d)

/-- Definitional formula for `fourFermionInteraction`. -/
theorem fourFermionInteraction_def (l : ℕ) (W : Fin l → Fin l → Fin l → Fin l → ℂ) :
    fourFermionInteraction l W =
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        W a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) := by
  rfl

/-- Evaluation of `fourFermionInteraction` on a Fock state `v`. -/
@[simp] theorem fourFermionInteraction_apply (l : ℕ) (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (v : FockSpace l) :
    fourFermionInteraction l W v =
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        W a b c d • create a (create b (annih c (annih d v))) := by
  simp [fourFermionInteraction_def, LinearMap.sum_apply]

/-- Every 4-fermion interaction operator conserves total particle number: $[V, N] = 0$. -/
theorem fourFermionInteraction_comp_totalNumberOp (l : ℕ)
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) :
    fourFermionInteraction l W ∘ₗ totalNumberOp l =
      totalNumberOp l ∘ₗ fourFermionInteraction l W := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, fourFermionInteraction_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have h := LinearMap.congr_fun (quarticTerm_comp_totalNumberOp a b c d) v
  simp only [LinearMap.comp_apply] at h
  rw [h]

/-- Every 4-fermion interaction operator preserves the $n$-particle subspace. -/
theorem fourFermionInteraction_mem_nParticleSubspace (l : ℕ) {n : ℕ}
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) :
    fourFermionInteraction l W v ∈ nParticleSubspace l n :=
  mem_nParticleSubspace_of_comp_totalNumberOp (fourFermionInteraction_comp_totalNumberOp l W) hv

/-- Iterates `(fourFermionInteraction l W ^ r)` preserve the $n$-particle subspace. -/
theorem pow_fourFermionInteraction_mem_nParticleSubspace (l : ℕ) {n : ℕ}
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) (r : ℕ) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) :
    (fourFermionInteraction l W ^ r) v ∈ nParticleSubspace l n := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply]
    exact fourFermionInteraction_mem_nParticleSubspace l W ih

end FourFermionInteraction

/-! ### 2. Spinful 1D periodic Hubbard and complex SYK Hamiltonians -/

section HubbardAndSYK

/-- Spin-up mode index $2x \in \mathrm{Fin}(2L)$ at spatial site $x \in \mathrm{Fin}(L)$ in the
1D spinful Hubbard chain. -/
def hubbardUpMode {L : ℕ} (x : Fin L) : Fin (2 * L) :=
  ⟨2 * x.1, by omega⟩

/-- Definitional formula for `hubbardUpMode`. -/
theorem hubbardUpMode_def {L : ℕ} (x : Fin L) :
    hubbardUpMode x = ⟨2 * x.1, by omega⟩ := by
  rfl

/-- Underlying natural-number index of `hubbardUpMode`. -/
@[simp] theorem val_hubbardUpMode {L : ℕ} (x : Fin L) :
    (hubbardUpMode x).val = 2 * x.val := by
  rfl

/-- Spin-down mode index $2x + 1 \in \mathrm{Fin}(2L)$ at spatial site $x \in \mathrm{Fin}(L)$ in
the 1D spinful Hubbard chain. -/
def hubbardDownMode {L : ℕ} (x : Fin L) : Fin (2 * L) :=
  ⟨2 * x.1 + 1, by omega⟩

/-- Definitional formula for `hubbardDownMode`. -/
theorem hubbardDownMode_def {L : ℕ} (x : Fin L) :
    hubbardDownMode x = ⟨2 * x.1 + 1, by omega⟩ := by
  rfl

/-- Underlying natural-number index of `hubbardDownMode`. -/
@[simp] theorem val_hubbardDownMode {L : ℕ} (x : Fin L) :
    (hubbardDownMode x).val = 2 * x.val + 1 := by
  rfl

/-- Spin-up and spin-down mode indices are always distinct. -/
theorem hubbardUpMode_ne_hubbardDownMode {L : ℕ} (x y : Fin L) :
    hubbardUpMode x ≠ hubbardDownMode y := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [val_hubbardUpMode, val_hubbardDownMode] at hval
  omega

/-- Periodic next-neighbor site $x + 1 \pmod L$ on a 1D chain of length `L`. -/
def hubbardNextSite {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.1 + 1) % L, Nat.mod_lt _ x.pos⟩

/-- Definitional formula for `hubbardNextSite`. -/
theorem hubbardNextSite_def {L : ℕ} (x : Fin L) :
    hubbardNextSite x = ⟨(x.1 + 1) % L, Nat.mod_lt _ x.pos⟩ := by
  rfl

/-- Underlying natural-number index of `hubbardNextSite`. -/
@[simp] theorem val_hubbardNextSite {L : ℕ} (x : Fin L) :
    (hubbardNextSite x).val = (x.val + 1) % L := by
  rfl

/-- The 1D periodic spinful Hubbard Hamiltonian on `L` spatial sites (`2 * L` fermionic modes):
$$H = \sum_{x=1}^{L} \sum_{\sigma \in \{\uparrow, \downarrow\}}
  (-t \psi^\dagger_{x, \sigma} \psi_{x+1, \sigma} - t \psi^\dagger_{x+1, \sigma} \psi_{x, \sigma})
  + \sum_{x=1}^{L} U n_{x, \uparrow} n_{x, \downarrow}.$$ -/
def hubbardHamiltonian (L : ℕ) (t U : ℝ) : FockSpace (2 * L) →ₗ[ℂ] FockSpace (2 * L) :=
  ∑ x : Fin L,
    ((- (t : ℂ)) • (create (hubbardUpMode x) ∘ₗ annih (hubbardUpMode (hubbardNextSite x)) +
        create (hubbardUpMode (hubbardNextSite x)) ∘ₗ annih (hubbardUpMode x)) +
     (- (t : ℂ)) • (create (hubbardDownMode x) ∘ₗ annih (hubbardDownMode (hubbardNextSite x)) +
        create (hubbardDownMode (hubbardNextSite x)) ∘ₗ annih (hubbardDownMode x)) +
     (U : ℂ) • (modeNumberOp (hubbardUpMode x) ∘ₗ modeNumberOp (hubbardDownMode x)))

/-- Definitional formula for `hubbardHamiltonian`. -/
theorem hubbardHamiltonian_def (L : ℕ) (t U : ℝ) :
    hubbardHamiltonian L t U =
      ∑ x : Fin L,
        ((- (t : ℂ)) • (create (hubbardUpMode x) ∘ₗ annih (hubbardUpMode (hubbardNextSite x)) +
            create (hubbardUpMode (hubbardNextSite x)) ∘ₗ annih (hubbardUpMode x)) +
         (- (t : ℂ)) •
            (create (hubbardDownMode x) ∘ₗ annih (hubbardDownMode (hubbardNextSite x)) +
            create (hubbardDownMode (hubbardNextSite x)) ∘ₗ annih (hubbardDownMode x)) +
         (U : ℂ) • (modeNumberOp (hubbardUpMode x) ∘ₗ modeNumberOp (hubbardDownMode x))) := by
  rfl

/-- Evaluation of `hubbardHamiltonian` on a Fock state `v`. -/
@[simp] theorem hubbardHamiltonian_apply (L : ℕ) (t U : ℝ) (v : FockSpace (2 * L)) :
    hubbardHamiltonian L t U v =
      ∑ x : Fin L,
        ((- (t : ℂ)) • (create (hubbardUpMode x) (annih (hubbardUpMode (hubbardNextSite x)) v) +
            create (hubbardUpMode (hubbardNextSite x)) (annih (hubbardUpMode x) v)) +
         (- (t : ℂ)) •
            (create (hubbardDownMode x) (annih (hubbardDownMode (hubbardNextSite x)) v) +
            create (hubbardDownMode (hubbardNextSite x)) (annih (hubbardDownMode x) v)) +
         (U : ℂ) • modeNumberOp (hubbardUpMode x) (modeNumberOp (hubbardDownMode x) v)) := by
  simp [hubbardHamiltonian_def, LinearMap.sum_apply]

/-- Quadratic free-fermion hopping part $H_0$ of the 1D periodic spinful Hubbard Hamiltonian. -/
def hubbardHopping (L : ℕ) (t : ℝ) : FockSpace (2 * L) →ₗ[ℂ] FockSpace (2 * L) :=
  ∑ x : Fin L,
    ((- (t : ℂ)) • (create (hubbardUpMode x) ∘ₗ annih (hubbardUpMode (hubbardNextSite x)) +
        create (hubbardUpMode (hubbardNextSite x)) ∘ₗ annih (hubbardUpMode x)) +
     (- (t : ℂ)) • (create (hubbardDownMode x) ∘ₗ annih (hubbardDownMode (hubbardNextSite x)) +
        create (hubbardDownMode (hubbardNextSite x)) ∘ₗ annih (hubbardDownMode x)))

/-- Definitional formula for `hubbardHopping`. -/
theorem hubbardHopping_def (L : ℕ) (t : ℝ) :
    hubbardHopping L t =
      ∑ x : Fin L,
        ((- (t : ℂ)) • (create (hubbardUpMode x) ∘ₗ annih (hubbardUpMode (hubbardNextSite x)) +
            create (hubbardUpMode (hubbardNextSite x)) ∘ₗ annih (hubbardUpMode x)) +
         (- (t : ℂ)) •
            (create (hubbardDownMode x) ∘ₗ annih (hubbardDownMode (hubbardNextSite x)) +
            create (hubbardDownMode (hubbardNextSite x)) ∘ₗ annih (hubbardDownMode x))) := by
  rfl

/-- Evaluation of `hubbardHopping` on a Fock state `v`. -/
@[simp] theorem hubbardHopping_apply (L : ℕ) (t : ℝ) (v : FockSpace (2 * L)) :
    hubbardHopping L t v =
      ∑ x : Fin L,
        ((- (t : ℂ)) • (create (hubbardUpMode x) (annih (hubbardUpMode (hubbardNextSite x)) v) +
            create (hubbardUpMode (hubbardNextSite x)) (annih (hubbardUpMode x) v)) +
         (- (t : ℂ)) •
            (create (hubbardDownMode x) (annih (hubbardDownMode (hubbardNextSite x)) v) +
            create (hubbardDownMode (hubbardNextSite x)) (annih (hubbardDownMode x) v))) := by
  simp [hubbardHopping_def, LinearMap.sum_apply]

/-- On-site density-density interaction part $V = U \sum_{x=1}^L n_{x,\uparrow} n_{x,\downarrow}$
of the 1D periodic spinful Hubbard Hamiltonian. -/
def hubbardInteraction (L : ℕ) (U : ℝ) : FockSpace (2 * L) →ₗ[ℂ] FockSpace (2 * L) :=
  ∑ x : Fin L, (U : ℂ) • (modeNumberOp (hubbardUpMode x) ∘ₗ modeNumberOp (hubbardDownMode x))

/-- Definitional formula for `hubbardInteraction`. -/
theorem hubbardInteraction_def (L : ℕ) (U : ℝ) :
    hubbardInteraction L U =
      ∑ x : Fin L,
        (U : ℂ) • (modeNumberOp (hubbardUpMode x) ∘ₗ modeNumberOp (hubbardDownMode x)) := by
  rfl

/-- Evaluation of `hubbardInteraction` on a Fock state `v`. -/
@[simp] theorem hubbardInteraction_apply (L : ℕ) (U : ℝ) (v : FockSpace (2 * L)) :
    hubbardInteraction L U v =
      ∑ x : Fin L,
        (U : ℂ) • modeNumberOp (hubbardUpMode x) (modeNumberOp (hubbardDownMode x) v) := by
  simp [hubbardInteraction_def, LinearMap.sum_apply]

/-- Decomposition of the Hubbard Hamiltonian into its quadratic hopping term and on-site
interaction term: $H = H_0 + V$. -/
theorem hubbardHamiltonian_eq_hopping_add_interaction (L : ℕ) (t U : ℝ) :
    hubbardHamiltonian L t U = hubbardHopping L t + hubbardInteraction L U := by
  rw [hubbardHamiltonian_def, hubbardHopping_def, hubbardInteraction_def, Finset.sum_add_distrib]

/-- For distinct modes $u \neq d$, the density-density product $n_u n_d$ equals the normal-ordered
quartic operator $\psi^\dagger_u \psi^\dagger_d \psi_d \psi_u$. -/
theorem modeNumberOp_comp_modeNumberOp_eq_quartic {l : ℕ} {u d : Fin l} (hne : u ≠ d) :
    modeNumberOp u ∘ₗ modeNumberOp d = create u ∘ₗ create d ∘ₗ annih d ∘ₗ annih u := by
  refine fockLinearMap_ext fun v S ↦ ?_
  have hmid : create d (annih d (annih u v)) = modeNumberOp d (annih u v) := by
    rw [modeNumberOp_def, LinearMap.comp_apply]
  simp only [LinearMap.comp_apply, hmid, modeNumberOp_apply, create_apply, annih_apply]
  by_cases hu : u ∈ S
  · have hd_iff : d ∈ S.erase u ↔ d ∈ S := Finset.mem_erase.trans (and_iff_right hne.symm)
    by_cases hd : d ∈ S
    · simp [hu, hd, hd_iff.mpr hd, Finset.notMem_erase u S, Finset.insert_erase hu, ← mul_assoc]
    · simp [hu, hd, mt hd_iff.mp hd]
  · simp [hu]

/-- Coupling tensor realizing the Hubbard on-site interaction as a `fourFermionInteraction`. -/
def hubbardInteractionCoupling (L : ℕ) (U : ℝ) (a b c d : Fin (2 * L)) : ℂ :=
  ∑ x : Fin L,
    if a = hubbardUpMode x ∧ b = hubbardDownMode x ∧
        c = hubbardDownMode x ∧ d = hubbardUpMode x then (U : ℂ) else 0

/-- Definitional formula for `hubbardInteractionCoupling`. -/
theorem hubbardInteractionCoupling_def (L : ℕ) (U : ℝ) :
    hubbardInteractionCoupling L U = fun a b c d ↦
      ∑ x : Fin L,
        if a = hubbardUpMode x ∧ b = hubbardDownMode x ∧
            c = hubbardDownMode x ∧ d = hubbardUpMode x then (U : ℂ) else 0 := by
  rfl

/-- Evaluation of `hubbardInteractionCoupling` on mode indices `a, b, c, d`. -/
@[simp] theorem hubbardInteractionCoupling_apply (L : ℕ) (U : ℝ) (a b c d : Fin (2 * L)) :
    hubbardInteractionCoupling L U a b c d =
      ∑ x : Fin L,
        if a = hubbardUpMode x ∧ b = hubbardDownMode x ∧
            c = hubbardDownMode x ∧ d = hubbardUpMode x then (U : ℂ) else 0 := by
  rfl

/-- The Hubbard on-site interaction `hubbardInteraction L U` is an instance of
`fourFermionInteraction`. -/
theorem hubbardInteraction_eq_fourFermionInteraction (L : ℕ) (U : ℝ) :
    hubbardInteraction L U =
      fourFermionInteraction (2 * L) (hubbardInteractionCoupling L U) := by
  symm
  calc fourFermionInteraction (2 * L) (hubbardInteractionCoupling L U)
      = ∑ a : Fin (2 * L), ∑ b : Fin (2 * L), ∑ c : Fin (2 * L), ∑ d : Fin (2 * L),
          ∑ x : Fin L, (if a = hubbardUpMode x ∧ b = hubbardDownMode x ∧
            c = hubbardDownMode x ∧ d = hubbardUpMode x then (U : ℂ) else 0) •
            (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) := by
          rw [fourFermionInteraction_def]
          simp only [hubbardInteractionCoupling_apply, Finset.sum_smul]
    _ = ∑ x : Fin L, ∑ a : Fin (2 * L), ∑ b : Fin (2 * L), ∑ c : Fin (2 * L),
          ∑ d : Fin (2 * L), (if a = hubbardUpMode x ∧ b = hubbardDownMode x ∧
            c = hubbardDownMode x ∧ d = hubbardUpMode x then (U : ℂ) else 0) •
            (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) := by
          conv_lhs =>
            arg 2; ext a; arg 2; ext b; arg 2; ext c
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a; arg 2; ext b
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = hubbardInteraction L U := by
          rw [hubbardInteraction_def]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single (hubbardUpMode x)]
          · rw [Finset.sum_eq_single (hubbardDownMode x)]
            · rw [Finset.sum_eq_single (hubbardDownMode x)]
              · rw [Finset.sum_eq_single (hubbardUpMode x)]
                · simp [modeNumberOp_comp_modeNumberOp_eq_quartic
                    (hubbardUpMode_ne_hubbardDownMode x x)]
                · intro d _ hd; simp [hd]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · intro c _ hc; simp [hc]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · intro b _ hb; simp [hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro a _ ha; simp [ha]
          · intro h; exact False.elim (h (Finset.mem_univ _))

/-- The 1D periodic spinful Hubbard Hamiltonian is Hermitian with respect to `fockInner`. -/
theorem fockInner_hubbardHamiltonian_left (L : ℕ) (t U : ℝ) (u v : FockSpace (2 * L)) :
    fockInner (hubbardHamiltonian L t U u) v = fockInner u (hubbardHamiltonian L t U v) := by
  simp only [hubbardHamiltonian_apply, fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [fockInner_add_left, fockInner_add_right, fockInner_smul_left, fockInner_smul_right,
    star_neg, Complex.star_def, Complex.conj_ofReal, fockInner_create_left, fockInner_annih_left,
    fockInner_modeNumberOp_left]
  have hcomm : ∀ w : FockSpace (2 * L),
      modeNumberOp (hubbardDownMode x) (modeNumberOp (hubbardUpMode x) w) =
        modeNumberOp (hubbardUpMode x) (modeNumberOp (hubbardDownMode x) w) := by
    intro w; ext S; simp only [modeNumberOp_apply]
    by_cases h1 : hubbardDownMode x ∈ S <;> by_cases h2 : hubbardUpMode x ∈ S <;> simp [h1, h2]
  rw [hcomm]
  ring

/-- The 1D periodic spinful Hubbard Hamiltonian conserves total particle number:
$[H_{\mathrm{Hubbard}}, N] = 0$. -/
theorem hubbardHamiltonian_comp_totalNumberOp (L : ℕ) (t U : ℝ) :
    hubbardHamiltonian L t U ∘ₗ totalNumberOp (2 * L) =
      totalNumberOp (2 * L) ∘ₗ hubbardHamiltonian L t U := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, hubbardHamiltonian_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 := LinearMap.congr_fun
    (create_comp_annih_comp_totalNumberOp (hubbardUpMode x) (hubbardUpMode (hubbardNextSite x))) v
  have h2 := LinearMap.congr_fun
    (create_comp_annih_comp_totalNumberOp (hubbardUpMode (hubbardNextSite x)) (hubbardUpMode x)) v
  have h3 := LinearMap.congr_fun
    (create_comp_annih_comp_totalNumberOp
      (hubbardDownMode x) (hubbardDownMode (hubbardNextSite x))) v
  have h4 := LinearMap.congr_fun
    (create_comp_annih_comp_totalNumberOp
      (hubbardDownMode (hubbardNextSite x)) (hubbardDownMode x)) v
  have h5 := LinearMap.congr_fun
    (modeNumberOp_comp_totalNumberOp (hubbardDownMode x)) v
  have h6 := LinearMap.congr_fun
    (modeNumberOp_comp_totalNumberOp (hubbardUpMode x))
    (modeNumberOp (hubbardDownMode x) v)
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5 h6
  simp only [map_add, map_smul, h1, h2, h3, h4, h5, h6]

/-- The 1D periodic spinful Hubbard Hamiltonian preserves the $n$-particle subspace. -/
theorem hubbardHamiltonian_mem_nParticleSubspace (L : ℕ) {n : ℕ} (t U : ℝ)
    {v : FockSpace (2 * L)} (hv : v ∈ nParticleSubspace (2 * L) n) :
    hubbardHamiltonian L t U v ∈ nParticleSubspace (2 * L) n :=
  mem_nParticleSubspace_of_comp_totalNumberOp (hubbardHamiltonian_comp_totalNumberOp L t U) hv

/-- The 4-fermion complex Sachdev-Ye-Kitaev (SYK) Hamiltonian on `l` modes:
$$H = \sum_{a > b > c > d} \left(J_{abcd} \psi^\dagger_a \psi^\dagger_b \psi_c \psi_d +
  J_{abcd}^* \psi^\dagger_d \psi^\dagger_c \psi_b \psi_a\right).$$ -/
def sykHamiltonian (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
    if d < c ∧ c < b ∧ b < a then
      J a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) +
        star (J a b c d) • (create d ∘ₗ create c ∘ₗ annih b ∘ₗ annih a)
    else 0

/-- Definitional formula for `sykHamiltonian`. -/
theorem sykHamiltonian_def (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ) :
    sykHamiltonian l J =
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        if d < c ∧ c < b ∧ b < a then
          J a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) +
            star (J a b c d) • (create d ∘ₗ create c ∘ₗ annih b ∘ₗ annih a)
        else 0 := by
  rfl

/-- Evaluation of `sykHamiltonian` on a Fock state `v`. -/
@[simp] theorem sykHamiltonian_apply (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ)
    (v : FockSpace l) :
    sykHamiltonian l J v =
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        if d < c ∧ c < b ∧ b < a then
          J a b c d • create a (create b (annih c (annih d v))) +
            star (J a b c d) • create d (create c (annih b (annih a v)))
        else 0 := by
  simp only [sykHamiltonian_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp

/-- Hermitized coupling tensor realizing `sykHamiltonian l J` as a `fourFermionInteraction`. -/
def sykCoupling (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ) (a b c d : Fin l) : ℂ :=
  (if d < c ∧ c < b ∧ b < a then J a b c d else 0) +
    (if a < b ∧ b < c ∧ c < d then star (J d c b a) else 0)

/-- Definitional formula for `sykCoupling`. -/
theorem sykCoupling_def (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ) :
    sykCoupling l J = fun a b c d ↦
      (if d < c ∧ c < b ∧ b < a then J a b c d else 0) +
        (if a < b ∧ b < c ∧ c < d then star (J d c b a) else 0) := by
  rfl

/-- Evaluation of `sykCoupling` on mode indices `a, b, c, d`. -/
@[simp] theorem sykCoupling_apply (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ)
    (a b c d : Fin l) :
    sykCoupling l J a b c d =
      (if d < c ∧ c < b ∧ b < a then J a b c d else 0) +
        (if a < b ∧ b < c ∧ c < d then star (J d c b a) else 0) := by
  rfl

/-- The complex SYK Hamiltonian is an instance of `fourFermionInteraction`. -/
theorem sykHamiltonian_eq_fourFermionInteraction (l : ℕ)
    (J : Fin l → Fin l → Fin l → Fin l → ℂ) :
    sykHamiltonian l J = fourFermionInteraction l (sykCoupling l J) := by
  rw [sykHamiltonian_def, fourFermionInteraction_def]
  simp only [sykCoupling_apply, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  have hsplit :
      (∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        if d < c ∧ c < b ∧ b < a then
          J a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) +
            star (J a b c d) • (create d ∘ₗ create c ∘ₗ annih b ∘ₗ annih a)
        else 0) =
      (∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        if d < c ∧ c < b ∧ b < a then
          J a b c d • (create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) else 0) +
      (∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ d : Fin l,
        if d < c ∧ c < b ∧ b < a then
          star (J a b c d) • (create d ∘ₗ create c ∘ₗ annih b ∘ₗ annih a) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit]
  congr 1
  conv_lhs =>
    arg 2; ext a; arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a; arg 2; ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext d
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext d; arg 2; ext c
    rw [Finset.sum_comm]

/-- The complex SYK Hamiltonian is Hermitian with respect to `fockInner`. -/
theorem fockInner_sykHamiltonian_left (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ)
    (u v : FockSpace l) :
    fockInner (sykHamiltonian l J u) v = fockInner u (sykHamiltonian l J v) := by
  simp only [sykHamiltonian_apply, fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with h
  · simp only [fockInner_add_left, fockInner_add_right, fockInner_smul_left, fockInner_smul_right,
      star_star, fockInner_create_left, fockInner_annih_left]
    ring
  · simp

/-- The complex SYK Hamiltonian conserves total particle number: $[H_{\mathrm{SYK}}, N] = 0$. -/
theorem sykHamiltonian_comp_totalNumberOp (l : ℕ) (J : Fin l → Fin l → Fin l → Fin l → ℂ) :
    sykHamiltonian l J ∘ₗ totalNumberOp l = totalNumberOp l ∘ₗ sykHamiltonian l J := by
  rw [sykHamiltonian_eq_fourFermionInteraction]
  exact fourFermionInteraction_comp_totalNumberOp l (sykCoupling l J)

/-- The complex SYK Hamiltonian preserves the $n$-particle subspace. -/
theorem sykHamiltonian_mem_nParticleSubspace (l : ℕ) {n : ℕ}
    (J : Fin l → Fin l → Fin l → Fin l → ℂ) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) :
    sykHamiltonian l J v ∈ nParticleSubspace l n :=
  mem_nParticleSubspace_of_comp_totalNumberOp (sykHamiltonian_comp_totalNumberOp l J) hv

end HubbardAndSYK

/-! ### 3. Hamming-radius propagation and finite-order perturbation theory -/

section HammingRadius

/-- A state `v : FockSpace l` has Hamming radius at most `d` around a reference configuration `S₀`
if every basis configuration `S` in the support of `v` satisfies `|S ∆ S₀| ≤ d`. -/
def HasHammingRadius {l : ℕ} (S₀ : Finset (Fin l)) (d : ℕ) (v : FockSpace l) : Prop :=
  ∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card ≤ d

/-- Definitional formula for `HasHammingRadius`. -/
theorem hasHammingRadius_def {l : ℕ} (S₀ : Finset (Fin l)) (d : ℕ) (v : FockSpace l) :
    HasHammingRadius S₀ d v = (∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card ≤ d) := by
  rfl

/-- Unfolding characterization of `HasHammingRadius`. -/
@[simp, grind =] theorem hasHammingRadius_iff {l : ℕ} (S₀ : Finset (Fin l)) (d : ℕ)
    (v : FockSpace l) :
    HasHammingRadius S₀ d v ↔ ∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card ≤ d := by
  rfl

/-- The zero state has every Hamming radius `d` around any `S₀`. -/
theorem hasHammingRadius_zero_right {l : ℕ} (S₀ : Finset (Fin l)) (d : ℕ) :
    HasHammingRadius S₀ d (0 : FockSpace l) :=
  fun _ h ↦ False.elim (h rfl)

/-- A Slater occupation basis state `fockBasis S₀` has Hamming radius `0` around `S₀`. -/
theorem hasHammingRadius_zero_fockBasis {l : ℕ} (S₀ : Finset (Fin l)) :
    HasHammingRadius S₀ 0 (fockBasis S₀) := fun S hS ↦ by
  simp only [fockBasis_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not] at hS
  subst hS
  simp

/-- Monotonicity of `HasHammingRadius` in the radius bound `d`. -/
theorem hasHammingRadius_mono {l : ℕ} {S₀ : Finset (Fin l)} {d₁ d₂ : ℕ} {v : FockSpace l}
    (hd : d₁ ≤ d₂) (hv : HasHammingRadius S₀ d₁ v) :
    HasHammingRadius S₀ d₂ v :=
  fun S hS ↦ (hv S hS).trans hd

/-- Closure of `HasHammingRadius` under addition. -/
theorem hasHammingRadius_add {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} {u v : FockSpace l}
    (hu : HasHammingRadius S₀ d u) (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ d (u + v) := fun S hS ↦ by
  by_cases huS : u S = 0
  · refine hv S ?_; simpa [huS] using hS
  · exact hu S huS

/-- Closure of `HasHammingRadius` under scalar multiplication. -/
theorem hasHammingRadius_smul {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} (c : ℂ) {v : FockSpace l}
    (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ d (c • v) :=
  fun S hS ↦ hv S (right_ne_zero_of_mul hS)

/-- Closure of `HasHammingRadius` under negation. -/
theorem hasHammingRadius_neg {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} {v : FockSpace l}
    (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ d (-v) := by
  simpa using hasHammingRadius_smul (-1 : ℂ) hv

/-- Closure of `HasHammingRadius` under finite sums. -/
theorem hasHammingRadius_sum {l : ℕ} {α : Type*} (S₀ : Finset (Fin l)) (d : ℕ) (s : Finset α)
    (f : α → FockSpace l) (hf : ∀ a ∈ s, HasHammingRadius S₀ d (f a)) :
    HasHammingRadius S₀ d (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasHammingRadius_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The linear subspace of states in `FockSpace l` having Hamming radius at most `d` around `S₀`.
-/
def hammingRadiusSubspace (l : ℕ) (S₀ : Finset (Fin l)) (d : ℕ) : Submodule ℂ (FockSpace l) where
  carrier := {v | HasHammingRadius S₀ d v}
  add_mem' := hasHammingRadius_add
  zero_mem' := hasHammingRadius_zero_right S₀ d
  smul_mem' c _ hv := hasHammingRadius_smul c hv

/-- Membership in `hammingRadiusSubspace` is equivalent to `HasHammingRadius`. -/
@[simp] theorem mem_hammingRadiusSubspace_iff {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ}
    {v : FockSpace l} :
    v ∈ hammingRadiusSubspace l S₀ d ↔ HasHammingRadius S₀ d v := by
  rfl

/-- Triangle inequality for the Hamming distance `|A ∆ C| ≤ |A ∆ B| + |B ∆ C|` on finite sets. -/
theorem card_symmDiff_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (symmDiff A C).card ≤ (symmDiff A B).card + (symmDiff B C).card :=
  (Finset.card_le_card (symmDiff_triangle A B C)).trans (Finset.card_union_le _ _)

/-- Any two configurations in the support of a state with `HasHammingRadius S₀ d v` have pairwise
Hamming distance at most `2 * d`. -/
theorem card_symmDiff_le_two_mul_of_hasHammingRadius {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ}
    {v : FockSpace l} (hv : HasHammingRadius S₀ d v) {S₁ S₂ : Finset (Fin l)}
    (hS₁ : v S₁ ≠ 0) (hS₂ : v S₂ ≠ 0) :
    (symmDiff S₁ S₂).card ≤ 2 * d := by
  have htri := card_symmDiff_triangle S₁ S₀ S₂
  rw [symmDiff_comm S₀ S₂] at htri
  have h1 := hv S₁ hS₁
  have h2 := hv S₂ hS₂
  omega

/-- For equal-cardinality configurations `|S₁| = |S₂|`, the Hamming distance equals twice the
set-difference cardinality: `|S₁ ∆ S₂| = 2 * |S₁ \ S₂|`. -/
theorem card_symmDiff_eq_two_mul_card_sdiff {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (hcard : S₁.card = S₂.card) :
    (symmDiff S₁ S₂).card = 2 * (S₁ \ S₂).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
  have h2 := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at h2
  omega

private lemma card_symmDiff_le_erase_add_one {l : ℕ} {S S₀ : Finset (Fin l)} {j : Fin l}
    (hj : j ∈ S) :
    (symmDiff S S₀).card ≤ (symmDiff (S.erase j) S₀).card + 1 := by
  have hsub : symmDiff S (S.erase j) = {j} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨hxS, hnot⟩ | ⟨⟨_, hxS⟩, hnot⟩)
      · by_contra hne; exact hnot ⟨hne, hxS⟩
      · exact False.elim (hnot hxS)
    · rintro rfl; exact Or.inl ⟨hj, fun ⟨hne, _⟩ ↦ hne rfl⟩
  have htri := card_symmDiff_triangle S (S.erase j) S₀
  rw [hsub, Finset.card_singleton] at htri
  omega

private lemma card_symmDiff_le_insert_add_one {l : ℕ} {S S₀ : Finset (Fin l)} {j : Fin l}
    (hj : j ∉ S) :
    (symmDiff S S₀).card ≤ (symmDiff (insert j S) S₀).card + 1 := by
  have hsub : symmDiff S (insert j S) = {j} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hxS, hnot⟩ | ⟨rfl | hxS, hnot⟩)
      · exact False.elim (hnot (Or.inr hxS))
      · rfl
      · exact False.elim (hnot hxS)
    · rintro rfl; exact Or.inr ⟨Or.inl rfl, hj⟩
  have htri := card_symmDiff_triangle S (insert j S) S₀
  rw [hsub, Finset.card_singleton] at htri
  omega

/-- Single-mode creation `create j` increases Hamming radius by at most `1`. -/
theorem hasHammingRadius_create {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} (j : Fin l)
    {v : FockSpace l} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ (d + 1) (create j v) := fun S hS ↦ by
  simp only [create_apply] at hS
  split_ifs at hS with hj
  · exact (card_symmDiff_le_erase_add_one hj).trans
      (Nat.add_le_add_right (hv (S.erase j) (right_ne_zero_of_mul hS)) 1)
  · exact False.elim (hS rfl)

/-- Single-mode annihilation `annih j` increases Hamming radius by at most `1`. -/
theorem hasHammingRadius_annih {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} (j : Fin l)
    {v : FockSpace l} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ (d + 1) (annih j v) := fun S hS ↦ by
  simp only [annih_apply] at hS
  by_cases hj : j ∈ S
  · simp [hj] at hS
  · simp only [hj, not_false_eq_true, ite_true] at hS
    exact (card_symmDiff_le_insert_add_one hj).trans
      (Nat.add_le_add_right (hv (insert j S) (right_ne_zero_of_mul hS)) 1)

/-- A quadratic hopping operator `create p ∘ₗ annih q` increases Hamming radius by at most `2`. -/
theorem hasHammingRadius_create_comp_annih {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} (p q : Fin l)
    {v : FockSpace l} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ (d + 2) ((create p ∘ₗ annih q) v) :=
  hasHammingRadius_create p (hasHammingRadius_annih q hv)

/-- Each diagonal occupation number operator `modeNumberOp j` preserves Hamming radius `d`. -/
theorem hasHammingRadius_modeNumberOp {l : ℕ} {S₀ : Finset (Fin l)} {d : ℕ} (j : Fin l)
    {v : FockSpace l} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ d (modeNumberOp j v) := fun S hS ↦ by
  simp only [modeNumberOp_apply] at hS
  split_ifs at hS with hj
  · exact hv S hS
  · exact False.elim (hS rfl)

/-- Any quartic operator `create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d` increases Hamming radius by
at most `4`. -/
theorem hasHammingRadius_quarticTerm {l : ℕ} {S₀ : Finset (Fin l)} {m : ℕ} (a b c d : Fin l)
    {v : FockSpace l} (hv : HasHammingRadius S₀ m v) :
    HasHammingRadius S₀ (m + 4) ((create a ∘ₗ create b ∘ₗ annih c ∘ₗ annih d) v) :=
  hasHammingRadius_create a (hasHammingRadius_create b
    (hasHammingRadius_annih c (hasHammingRadius_annih d hv)))

/-- Applying a general 4-fermion interaction `fourFermionInteraction l W` increases Hamming radius
by at most `4`. -/
theorem hasHammingRadius_fourFermionInteraction {l : ℕ} {S₀ : Finset (Fin l)} {m : ℕ}
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) {v : FockSpace l}
    (hv : HasHammingRadius S₀ m v) :
    HasHammingRadius S₀ (m + 4) (fourFermionInteraction l W v) := by
  rw [fourFermionInteraction_apply]
  exact hasHammingRadius_sum S₀ (m + 4) Finset.univ _ fun a _ ↦
    hasHammingRadius_sum S₀ (m + 4) Finset.univ _ fun b _ ↦
      hasHammingRadius_sum S₀ (m + 4) Finset.univ _ fun c _ ↦
        hasHammingRadius_sum S₀ (m + 4) Finset.univ _ fun d _ ↦
          hasHammingRadius_smul (W a b c d) (hasHammingRadius_quarticTerm a b c d hv)

/-- Applying the complex SYK Hamiltonian increases Hamming radius by at most `4`. -/
theorem hasHammingRadius_sykHamiltonian {l : ℕ} {S₀ : Finset (Fin l)} {m : ℕ}
    (J : Fin l → Fin l → Fin l → Fin l → ℂ) {v : FockSpace l}
    (hv : HasHammingRadius S₀ m v) :
    HasHammingRadius S₀ (m + 4) (sykHamiltonian l J v) := by
  rw [sykHamiltonian_eq_fourFermionInteraction]
  exact hasHammingRadius_fourFermionInteraction (sykCoupling l J) hv

/-- The diagonal Hubbard on-site interaction preserves Hamming radius `d`. -/
theorem hasHammingRadius_hubbardInteraction {L : ℕ} {S₀ : Finset (Fin (2 * L))} {d : ℕ} (U : ℝ)
    {v : FockSpace (2 * L)} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ d (hubbardInteraction L U v) := by
  rw [hubbardInteraction_apply]
  exact hasHammingRadius_sum S₀ d Finset.univ _ fun x _ ↦
    hasHammingRadius_smul (U : ℂ) (hasHammingRadius_modeNumberOp (hubbardUpMode x)
      (hasHammingRadius_modeNumberOp (hubbardDownMode x) hv))

/-- Applying the 1D periodic spinful Hubbard Hamiltonian increases Hamming radius by at most
`2`. -/
theorem hasHammingRadius_hubbardHamiltonian {L : ℕ} {S₀ : Finset (Fin (2 * L))} {d : ℕ} (t U : ℝ)
    {v : FockSpace (2 * L)} (hv : HasHammingRadius S₀ d v) :
    HasHammingRadius S₀ (d + 2) (hubbardHamiltonian L t U v) := by
  rw [hubbardHamiltonian_eq_hopping_add_interaction, LinearMap.add_apply]
  refine hasHammingRadius_add ?_
    (hasHammingRadius_mono (Nat.le_add_right d 2) (hasHammingRadius_hubbardInteraction U hv))
  rw [hubbardHopping_apply]
  exact hasHammingRadius_sum S₀ (d + 2) Finset.univ _ fun x _ ↦
    hasHammingRadius_add
      (hasHammingRadius_smul (- (t : ℂ)) (hasHammingRadius_add
        (hasHammingRadius_create_comp_annih (hubbardUpMode x)
          (hubbardUpMode (hubbardNextSite x)) hv)
        (hasHammingRadius_create_comp_annih (hubbardUpMode (hubbardNextSite x))
          (hubbardUpMode x) hv)))
      (hasHammingRadius_smul (- (t : ℂ)) (hasHammingRadius_add
        (hasHammingRadius_create_comp_annih (hubbardDownMode x)
          (hubbardDownMode (hubbardNextSite x)) hv)
        (hasHammingRadius_create_comp_annih (hubbardDownMode (hubbardNextSite x))
          (hubbardDownMode x) hv)))

/-- Applying `r` powers of `fourFermionInteraction l W` increases Hamming radius by at most
`4 * r`. -/
theorem hasHammingRadius_pow_fourFermionInteraction {l : ℕ} {S₀ : Finset (Fin l)} {m : ℕ}
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) (r : ℕ) {v : FockSpace l}
    (hv : HasHammingRadius S₀ m v) :
    HasHammingRadius S₀ (m + 4 * r) ((fourFermionInteraction l W ^ r) v) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply,
      show m + 4 * (r + 1) = (m + 4 * r) + 4 by omega]
    exact hasHammingRadius_fourFermionInteraction W ih

/-- Iterated action `(fourFermionInteraction l W ^ r) (fockBasis S₀)` on a Slater basis state
`fockBasis S₀` has Hamming radius at most `4 * r` around `S₀`. -/
theorem hasHammingRadius_iterate_fourFermionInteraction {l : ℕ}
    (W : Fin l → Fin l → Fin l → Fin l → ℂ) (S₀ : Finset (Fin l)) (r : ℕ) :
    HasHammingRadius S₀ (4 * r) ((fourFermionInteraction l W ^ r) (fockBasis S₀)) := by
  simpa using hasHammingRadius_pow_fourFermionInteraction W r (hasHammingRadius_zero_fockBasis S₀)

/-- Every $r$-th order Dyson perturbation truncation around a Slater basis state `fockBasis S₀`
remains in the `S₀.card`-particle sector. -/
theorem isNParticleState_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) :
    IsNParticleState S₀.card
      (∑ r' ∈ Finset.range (r + 1),
        c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) := by
  rw [← mem_nParticleSubspace_iff]
  refine Submodule.sum_mem (nParticleSubspace l S₀.card) fun r' _ ↦ ?_
  refine Submodule.smul_mem (nParticleSubspace l S₀.card) (c r') ?_
  exact pow_fourFermionInteraction_mem_nParticleSubspace l W r'
    (mem_nParticleSubspace_iff.mpr (isNParticleState_fockBasis S₀))

/-- Every $r$-th order Dyson perturbation truncation around `fockBasis S₀` has Hamming radius at
most `4 * r` around `S₀`. -/
theorem hasHammingRadius_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) :
    HasHammingRadius S₀ (4 * r)
      (∑ r' ∈ Finset.range (r + 1),
        c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) := by
  refine hasHammingRadius_sum S₀ (4 * r) (Finset.range (r + 1)) _ fun r' hr' ↦ ?_
  have hr'le : 4 * r' ≤ 4 * r := by
    have hlt := Finset.mem_range.mp hr'
    omega
  exact hasHammingRadius_smul (c r')
    (hasHammingRadius_mono hr'le (hasHammingRadius_iterate_fourFermionInteraction W S₀ r'))

/-- Every basis configuration `S` contributing to an $r$-th order Dyson perturbation truncation
around `fockBasis S₀` satisfies `|S ∆ S₀| < 4 * r + 1`. -/
theorem card_symmDiff_lt_of_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) {S : Finset (Fin l)}
    (hS : (∑ r' ∈ Finset.range (r + 1),
      c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) S ≠ 0) :
    (symmDiff S S₀).card < 4 * r + 1 :=
  Nat.lt_succ_of_le (hasHammingRadius_dysonTruncation W S₀ r c S hS)

/-- Any two basis configurations `S₁, S₂` contributing to an $r$-th order Dyson perturbation
truncation around `fockBasis S₀` satisfy the Slater-diameter bound `|S₁ \ S₂| < 4 * r + 1`
(equivalently `1/2 |S₁ ∆ S₂| < 4 * r + 1`). -/
theorem card_sdiff_lt_of_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) {S₁ S₂ : Finset (Fin l)}
    (hS₁ : (∑ r' ∈ Finset.range (r + 1),
      c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) S₁ ≠ 0)
    (hS₂ : (∑ r' ∈ Finset.range (r + 1),
      c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) S₂ ≠ 0) :
    (S₁ \ S₂).card < 4 * r + 1 := by
  have hn := (isNParticleState_iff _ _).mp (isNParticleState_dysonTruncation W S₀ r c)
  have hcard : S₁.card = S₂.card := (hn S₁ hS₁).trans (hn S₂ hS₂).symm
  have hd := card_symmDiff_le_two_mul_of_hasHammingRadius
    (hasHammingRadius_dysonTruncation W S₀ r c) hS₁ hS₂
  rw [card_symmDiff_eq_two_mul_card_sdiff hcard] at hd
  omega

end HammingRadius

end Papers.arxiv_2309_07956
