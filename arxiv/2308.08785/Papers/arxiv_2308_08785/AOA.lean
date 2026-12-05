module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08785.ConditionCircuit
public import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Alternating Operator Ansatz (AOA), Preparation, Grover Mixer & Metrics

Formalization of Sections 2, 3.2, 3.5.2, and 4.1 of Xie, Lee, Cai, Saito, Asai, and Lau
(`arXiv:2308.08785`, `main.tex:237-273, 406-431, 749-766, 796-824`), together with the
end-to-end 6-register CVRP AOA circuit equivalence tying `phaseSepUE` (`ConditionCircuit`) to
the encoded AOA state:

1. Unitary time evolution `hamiltonianEvolution` ($e^{-itH}$) for any Hermitian matrix $H$,
   the Pauli-$Z$ binary substitution $(I - Z_i)/2$ (`main.tex:248, 518`), and the closed
   subalgebra of feasibility-preserving operators `PreservesFeasible` (`main.tex:253`).
2. Equal-amplitude feasible state preparation $|F\rangle = |F|^{-1/2} \sum_{x \in F}|x\rangle$
   (`main.tex:259`), explicit Hadamard-layer `Cslib.Quantum.Circuit` preparation of $|F_y\rangle$
   (`main.tex:423`), product preparation $U_S = U_x \otimes H^{\otimes (N-1)}$ (`main.tex:430`),
   and unconditional existence of a permutation-superposition preparation unitary $U_x$.
3. Grover Mixer $U_M^{(GM)}(\beta) = e^{-i\beta |F\rangle\langle F|}$ (`main.tex:749-766`),
   its reflection identity $I - (1 - e^{-i\beta})|F\rangle\langle F| =
   U_S (I - (1 - e^{-i\beta})|z_0\rangle\langle z_0|) U_S^\dagger$ (`main.tex:756-757`),
   feasibility preservation (`main.tex:764`), and equal-cost equal-amplitude/probability
   symmetry across all depths $p$ (`main.tex:702, 765`).
4. Depth-$p$ AOA state (`main.tex:243`), expected energy $E_p(\boldsymbol\gamma, \boldsymbol\beta)$
   (`eqn:expect`, `main.tex:271`), optimality gap $\alpha$ (`eqn:opt_gap`, `main.tex:804`),
   optimality ratio $r_{\mathrm{opt}}$ (`main.tex:815`), feasibility ratio $r_{\mathrm{feas}}$
   (`main.tex:823`), and exact 6-register CVRP circuit execution with zeroed ancillas.

## Main definitions

- `hamiltonianEvolution`: unitary evolution $e^{-itH}$ in `Matrix.unitaryGroup ι ℂ`.
- `PreservesFeasible`: feasibility-subspace preservation condition $\langle x'|M|x\rangle = 0$
  whenever $(x \notin F) \neq (x' \notin F)$ (`main.tex:253`).
- `pauliZOn`, `bitIndicatorOp`: single-qubit Pauli-$Z$ and $(I - Z_i)/2$ binary substitution
  operators (`main.tex:248, 518`).
- `uniformFeasibleState`, `hadamardCircuit`, `prepCVRPUnitary`: initial state preparation
  $|F\rangle$, $H^{\otimes m}$, and $U_S = U_x \otimes H^{\otimes (N-1)}$ (`main.tex:259, 411-430`).
- `feasibleProjector`, `groverMixer`: projector $|F\rangle\langle F|$ and Grover Mixer
  $U_M^{(GM)}(\beta)$ (`main.tex:752-757`).
- `phaseSepDiag`, `aoaState`, `expectedEnergy`, `feasibilityRatio`, `minFeasibleCost`,
  `optimalSet`, `optimalityRatio`, `optimalityGap`: depth-$p$ AOA state and metrics.
- `liftToUE`, `embedZeroAncilla`: 6-register lifting and ancilla-zero embedding.

## Main results

- `PreservesFeasible.exp_smul`: $H$ preserves $F \implies e^{-itH}$ preserves $F$.
- `bitIndicatorOp_mulVec_ket`: $\frac{I - Z_i}{2}|b\rangle = b_i |b\rangle$.
- `hadamardCircuit_run_zero`: $H^{\otimes m}|0\rangle^{\otimes m} = |F_y\rangle$ (`main.tex:423`).
- `prepCVRPUnitary_eval_zero`: $(U_x \otimes H^{\otimes (N-1)})|0,0\rangle = |F\rangle$
  (`main.tex:430`).
- `groverMixer_eq_reflection`, `groverMixer_eq_conj_zero_phase`: exact Grover reflection
  identities (`main.tex:756-757`).
- `aoaState_feasibilityRatio_eq_one`: $r_{\mathrm{feas}} = 1$ for every feasibility-preserving AOA.
- `groverAOA_equal_cost_equal_amplitude`, `groverAOA_equal_cost_equal_prob`: equal-cost
  feasible encodings share identical amplitudes and probabilities (`main.tex:702, 765`).
- `optimalityGap_nonneg`, `optimalityGap_eq_zero_iff_optimalityRatio_eq_one`: ground-state
  convergence bounds.
- `cvrpUE_aoaState_eq_embed`: the 6-register CVRP AOA circuit using `phaseSepUE` computes the
  exact depth-$p$ AOA state with all ancillas uncomputed to `0` and $r_{\mathrm{feas}} = 1$.
-/

public section

namespace Papers.arxiv_2308_08785

open Cslib.Quantum
open scoped Matrix

/-! ### Hermitian Time Evolution & Feasibility-Preserving Subalgebra (`main.tex:249-254`) -/

/-- Unitary time evolution $e^{-itH}$ of a Hermitian matrix $H$ (`main.tex:247, 249`). -/
noncomputable def hamiltonianEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨NormedSpace.exp ((-Complex.I * (t : ℂ)) • H), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = 1
    rw [← Matrix.exp_conjTranspose]
    have hconj : ((-Complex.I * (t : ℂ)) • H)ᴴ = -((-Complex.I * (t : ℂ)) • H) := by
      rw [Matrix.conjTranspose_smul, hH.eq]
      ext r c
      simp [Complex.conj_ofReal]
    have hcomm : Commute (-((-Complex.I * (t : ℂ)) • H)) ((-Complex.I * (t : ℂ)) • H) := by
      simp [Commute, SemiconjBy]
    rw [hconj, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]⟩

theorem hamiltonianEvolution_coe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (hamiltonianEvolution H hH t : Matrix ι ι ℂ) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by rfl

/-- Feasibility-subspace preservation condition (`main.tex:253`):
$\langle x' | M | x \rangle = 0$ whenever $x \notin F \oplus x' \notin F$. -/
def PreservesFeasible {ι : Type*} (F : Finset ι) (M : Matrix ι ι ℂ) : Prop :=
  ∀ x' x : ι, (x ∉ F) ≠ (x' ∉ F) → M x' x = 0

theorem PreservesFeasible.of_forall {ι : Type*} {F : Finset ι} {M : Matrix ι ι ℂ}
    (h : ∀ x' x : ι, (x ∉ F) ≠ (x' ∉ F) → M x' x = 0) : PreservesFeasible F M := h

theorem PreservesFeasible.apply {ι : Type*} {F : Finset ι} {M : Matrix ι ι ℂ}
    (h : PreservesFeasible F M) {x' x : ι} (hne : (x ∉ F) ≠ (x' ∉ F)) : M x' x = 0 :=
  h x' x hne

/-- A quantum state `ψ` is supported in the feasible subset `F` if all infeasible amplitudes
vanish. -/
def SupportedIn {ι : Type*} (F : Finset ι) (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ x : ι, x ∉ F → ψ.ofLp x = 0

theorem PreservesFeasible.zero {ι : Type*} (F : Finset ι) :
    PreservesFeasible F (0 : Matrix ι ι ℂ) :=
  fun _ _ _ ↦ rfl

theorem PreservesFeasible.one {ι : Type*} [DecidableEq ι] (F : Finset ι) :
    PreservesFeasible F (1 : Matrix ι ι ℂ) := by
  intro x' x hne
  have hx : x' ≠ x := fun h ↦ hne (by subst h; rfl)
  simp [hx]

theorem PreservesFeasible.smul {ι : Type*} {F : Finset ι} {M : Matrix ι ι ℂ}
    (c : ℂ) (hM : PreservesFeasible F M) : PreservesFeasible F (c • M) := by
  intro x' x hne
  simp [hM x' x hne]

theorem PreservesFeasible.add {ι : Type*} {F : Finset ι} {A B : Matrix ι ι ℂ}
    (hA : PreservesFeasible F A) (hB : PreservesFeasible F B) :
    PreservesFeasible F (A + B) := by
  intro x' x hne
  simp [hA x' x hne, hB x' x hne]

theorem PreservesFeasible.sum {ι α : Type*} {F : Finset ι} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, PreservesFeasible F (f a)) :
    PreservesFeasible F (∑ a ∈ s, f a) := by
  intro x' x hne
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ hf a ha x' x hne

theorem PreservesFeasible.mul {ι : Type*} [Fintype ι] {F : Finset ι} {A B : Matrix ι ι ℂ}
    (hA : PreservesFeasible F A) (hB : PreservesFeasible F B) :
    PreservesFeasible F (A * B) := by
  intro x' x hne
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z ∈ F
  · by_cases hx : x ∈ F
    · have hx' : x' ∉ F := by
        intro h
        exact hne (propext ⟨fun hn ↦ (hn hx).elim, fun hn ↦ (hn h).elim⟩)
      have h1 : (z ∉ F) ≠ (x' ∉ F) := fun h ↦ by simp [hz, hx'] at h
      rw [hA x' z h1, zero_mul]
    · have h2 : (x ∉ F) ≠ (z ∉ F) := fun h ↦ by simp [hx, hz] at h
      rw [hB z x h2, mul_zero]
  · by_cases hx : x ∈ F
    · have h2 : (x ∉ F) ≠ (z ∉ F) := fun h ↦ by simp [hx, hz] at h
      rw [hB z x h2, mul_zero]
    · have hx' : x' ∈ F := by
        by_contra h
        exact hne (propext ⟨fun _ ↦ h, fun _ ↦ hx⟩)
      have h1 : (z ∉ F) ≠ (x' ∉ F) := fun h ↦ by simp [hz, hx'] at h
      rw [hA x' z h1, zero_mul]

private def preservesFeasibleSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset ι) : Subalgebra ℚ (Matrix ι ι ℂ) where
  carrier := { M | PreservesFeasible F M }
  mul_mem' hA hB := hA.mul hB
  one_mem' := PreservesFeasible.one F
  add_mem' hA hB := hA.add hB
  zero_mem' := PreservesFeasible.zero F
  algebraMap_mem' q := by
    intro x' x hne
    have hx : x' ≠ x := fun h ↦ hne (by subst h; rfl)
    simp [Algebra.algebraMap_eq_smul_one, hx]

private lemma isClosed_preservesFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset ι) : IsClosed (preservesFeasibleSubalgebra F : Set (Matrix ι ι ℂ)) := by
  have hEq : (preservesFeasibleSubalgebra F : Set (Matrix ι ι ℂ)) =
      ⋂ (x' : ι) (x : ι) (_ : (x ∉ F) ≠ (x' ∉ F)), { M : Matrix ι ι ℂ | M x' x = 0 } := by
    ext M
    simp [preservesFeasibleSubalgebra, PreservesFeasible]
  rw [hEq]
  refine isClosed_iInter fun x' ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous (fun M : Matrix ι ι ℂ ↦ M x' x) :=
    (continuous_apply x).comp (continuous_apply x')
  exact isClosed_singleton.preimage hcont

/-- Any feasibility-preserving matrix `M` has feasibility-preserving matrix exponential
`NormedSpace.exp M` (`main.tex:250-254`). -/
theorem PreservesFeasible.exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} {M : Matrix ι ι ℂ} (hM : PreservesFeasible F M) :
    PreservesFeasible F (NormedSpace.exp M) :=
  NormedSpace.exp_mem (s := preservesFeasibleSubalgebra F) (isClosed_preservesFeasible F) hM

/-- Unitary evolution $e^{-itH}$ of a feasibility-preserving Hermitian mixer $H$ preserves the
feasible subspace `F` (`main.tex:250-254`). -/
theorem PreservesFeasible.hamiltonianEvolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hF : PreservesFeasible F H)
    (t : ℝ) :
    PreservesFeasible F (hamiltonianEvolution H hH t : Matrix ι ι ℂ) :=
  (hF.smul (-Complex.I * (t : ℂ))).exp

/-- Applying a feasibility-preserving unitary keeps any state supported in `F` inside `F`. -/
theorem PreservesFeasible.unitaryEquiv_supportedIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} {U : Matrix.unitaryGroup ι ℂ}
    (hU : PreservesFeasible F (U : Matrix ι ι ℂ)) {ψ : EuclideanSpace ℂ ι}
    (hψ : SupportedIn F ψ) :
    SupportedIn F (unitaryEquiv U ψ) := by
  intro x' hx'
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ F
  · have hne : (x ∉ F) ≠ (x' ∉ F) := fun h ↦ by simp [hx, hx'] at h
    rw [hU x' x hne, zero_mul]
  · rw [hψ x hx, mul_zero]

/-- Any diagonal matrix trivially preserves every feasible subset `F`. -/
theorem PreservesFeasible.diagonal {ι : Type*} [DecidableEq ι] (F : Finset ι) (d : ι → ℂ) :
    PreservesFeasible F (Matrix.diagonal d) := by
  intro x' x hne
  have hx : x' ≠ x := fun h ↦ hne (by subst h; rfl)
  simp [hx]

/-! ### Pauli-$Z$ Binary Substitution (`main.tex:248, 518`) -/

/-- Single-qubit Pauli-$Z$ operator acting on coordinate `i : α` of a bitstring register
`α → Bool`, defined directly via `Cslib.Quantum.pauliZ` (`main.tex:248, 518`). -/
noncomputable def pauliZOn {α : Type*} [Fintype α] (i : α) :
    Matrix (α → Bool) (α → Bool) ℂ :=
  Matrix.diagonal fun b ↦ Cslib.Quantum.pauliZ (b i) (b i)

/-- Binary-variable operator $(I - Z_i)/2$ substituting a binary variable $b_i \in \{0, 1\}$
in a cost Hamiltonian (`main.tex:248, 518`). -/
noncomputable def bitIndicatorOp {α : Type*} [Fintype α] (i : α) :
    Matrix (α → Bool) (α → Bool) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (α → Bool) (α → Bool) ℂ) - pauliZOn i)

theorem pauliZOn_apply {α : Type*} [Fintype α] (i : α) (b c : α → Bool) :
    pauliZOn i b c = if b = c then (if b i then -1 else 1) else 0 := by
  unfold pauliZOn
  rw [Matrix.diagonal_apply, Cslib.Quantum.pauliZ_apply]
  by_cases h : b = c <;> simp [h]

theorem bitIndicatorOp_eq_diagonal {α : Type*} [Fintype α] (i : α) :
    bitIndicatorOp i = Matrix.diagonal fun b : α → Bool ↦ if b i then (1 : ℂ) else 0 := by
  ext b c
  unfold bitIndicatorOp
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliZOn_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : b = c
  · subst h
    cases b i <;> norm_num
  · simp [h]

/-- On every computational basis state `ket b`, $(I - Z_i)/2 |b\rangle = b_i |b\rangle$
(`main.tex:248, 518`). -/
theorem bitIndicatorOp_mulVec_ket {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (b : α → Bool) :
    bitIndicatorOp i *ᵥ (ket b).ofLp = (if b i then (1 : ℂ) else 0) • (ket b).ofLp := by
  funext c
  rw [bitIndicatorOp_eq_diagonal, Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : c = b
  · subst h; simp
  · simp [h]

/-! ### Uniform Feasible State Preparation (`main.tex:259, 406-431`) -/

/-- Equal-amplitude superposition over a finite feasible set `F`:
$|F\rangle := \frac{1}{\sqrt{|F|}} \sum_{x \in F} |x\rangle$ (`main.tex:259`). -/
noncomputable def uniformFeasibleState {ι : Type*} [DecidableEq ι]
    (F : Finset ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if x ∈ F then (((Real.sqrt F.card)⁻¹ : ℝ) : ℂ) else 0

theorem uniformFeasibleState_apply {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (x : ι) :
    (uniformFeasibleState F).ofLp x =
      if x ∈ F then (((Real.sqrt F.card)⁻¹ : ℝ) : ℂ) else 0 := by rfl

theorem uniformFeasibleState_supportedIn {ι : Type*} [DecidableEq ι]
    (F : Finset ι) : SupportedIn F (uniformFeasibleState F) := by
  intro x hx
  simp [uniformFeasibleState_apply, hx]

theorem uniformFeasibleState_eq_sum_ket {ι : Type*} [DecidableEq ι]
    (F : Finset ι) :
    uniformFeasibleState F =
      (((Real.sqrt F.card)⁻¹ : ℝ) : ℂ) • ∑ x ∈ F, ket x := by
  ext y
  rw [uniformFeasibleState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : ∑ x ∈ F, (ket x).ofLp y = if y ∈ F then 1 else 0 := by
    have hcongr : ∑ x ∈ F, (ket x).ofLp y = ∑ x ∈ F, if y = x then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ket_apply x y
    rw [hcongr]
    simp
  rw [hsum]
  by_cases hy : y ∈ F <;> simp [hy]

theorem uniformFeasibleState_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) :
    ‖uniformFeasibleState F‖ = 1 := by
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hsq : ‖uniformFeasibleState F‖ ^ 2 = 1 := by
    rw [← measureProb_univ]
    unfold measureProb
    have hcongr : ∑ x ∈ (Finset.univ : Finset ι), ‖(uniformFeasibleState F).ofLp x‖ ^ 2 =
        ∑ x ∈ F, ((Real.sqrt F.card)⁻¹) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [uniformFeasibleState_apply, hx, ↓reduceIte]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · intro x _ hx
        simp only [uniformFeasibleState_apply, hx, ↓reduceIte, norm_zero, sq, zero_mul]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (le_of_lt hcard_pos),
      mul_inv_cancel₀ (ne_of_gt hcard_pos)]
  nlinarith [norm_nonneg (uniformFeasibleState F)]

/-- Parallel Hadamard layer $H^{\otimes m}$ formalized as a `Cslib.Quantum.Circuit m`
(`main.tex:423`). -/
noncomputable def hadamardCircuit (m : ℕ) : Cslib.Quantum.Circuit m :=
  (List.finRange m).map fun i ↦
    ⟨1, Cslib.Quantum.Gate.hadamard, ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩⟩

private lemma hadamardCircuit_eval_list {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) :
    ∀ y : Fin m → Bool,
      (Circuit.eval (l.map fun i ↦
          (⟨1, Cslib.Quantum.Gate.hadamard,
            ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩⟩ : PlacedGate m))
        (ket (fun _ ↦ false))).ofLp y =
      if ∀ j : Fin m, j ∉ l → y j = false then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length
      else 0 := by
  let mkGate (i : Fin m) : PlacedGate m :=
    ⟨1, Cslib.Quantum.Gate.hadamard, ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩⟩
  change ∀ y : Fin m → Bool, (Circuit.eval (l.map mkGate) (ket (fun _ ↦ false))).ofLp y = _
  induction l using List.reverseRecOn with
  | nil =>
    intro y
    simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, List.length_nil,
      pow_zero]
    have hiff : (y = fun _ ↦ false) ↔ ∀ j : Fin m, y j = false := by
      constructor
      · intro h j; rw [h]
      · intro h; funext j; exact h j
    by_cases h : ∀ j : Fin m, y j = false
    · simp [hiff.mpr h]
    · have hne : y ≠ fun _ ↦ false := fun heq ↦ h (hiff.mp heq)
      simp [h, hne]
  | append_singleton init i ih =>
    rw [List.nodup_append] at hl
    obtain ⟨hinit_nodup, _, hdisj⟩ := hl
    have hi_not_mem : i ∉ init := fun h ↦ hdisj i h i (List.mem_singleton_self i) rfl
    have hprev := ih hinit_nodup
    intro y
    rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil]
    set ψ := Circuit.eval (init.map mkGate) (ket (fun _ ↦ false))
    change (unitaryEquiv (mkGate i).matrix ψ).ofLp y = _
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    let x₀ : Fin m → Bool := Function.update y i false
    have hsum : ∑ x : Fin m → Bool, ((mkGate i).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        ((mkGate i).matrix : Matrix _ _ ℂ) y x₀ * ψ.ofLp x₀ := by
      refine Finset.sum_eq_single x₀ ?_ ?_
      · intro x _ hx
        by_cases hxi : x i = false
        · have hdiff : ∃ j : Fin m, j ≠ i ∧ y j ≠ x j := by
            by_contra hall
            push Not at hall
            apply hx
            funext j
            by_cases hj : j = i
            · subst hj; simp [x₀, hxi]
            · simp [x₀, hj, (hall j hj).symm]
          obtain ⟨j, hji, hyx⟩ := hdiff
          have hmat0 : ((mkGate i).matrix : Matrix _ _ ℂ) y x = 0 := by
            rw [PlacedGate.matrix_apply]
            split_ifs with hall
            · exact (hyx (hall j (by rintro ⟨_, hEq⟩; exact hji hEq.symm))).elim
            · rfl
          rw [hmat0, zero_mul]
        · have hψ0 : ψ.ofLp x = 0 := by
            rw [hprev x]
            have hnot : ¬(∀ j : Fin m, j ∉ init → x j = false) := fun hall ↦
              hxi (hall i hi_not_mem)
            simp [hnot]
          rw [hψ0, mul_zero]
      · intro hx0
        exact (hx0 (Finset.mem_univ x₀)).elim
    rw [hsum]
    have hmat_x₀ : ((mkGate i).matrix : Matrix _ _ ℂ) y x₀ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [PlacedGate.matrix_apply]
      have hagree : ∀ j : Fin m, (¬∃ a : Fin 1, (mkGate i).wires a = j) → y j = x₀ j := by
        intro j hj
        have hji : j ≠ i := fun h ↦ hj ⟨0, h.symm⟩
        simp [x₀, hji]
      split_ifs with hall
      · change (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (y ∘ (mkGate i).wires) (x₀ ∘ (mkGate i).wires) = _
        rw [Cslib.Quantum.Gate.hadamard_apply]
        have hx0i : x₀ ((mkGate i).wires 0) = false := by
          change Function.update y i false i = false
          simp
        simp [Function.comp_apply, hx0i]
      · exact (hall hagree).elim
    rw [hmat_x₀, hprev x₀, List.length_append, List.length_singleton, pow_succ']
    have hcond_iff : (∀ j : Fin m, j ∉ init → x₀ j = false) ↔
        (∀ j : Fin m, j ∉ init ++ [i] → y j = false) := by
      constructor
      · intro h j hj
        have h1 : j ∉ init := fun hm ↦ hj (List.mem_append_left _ hm)
        have h2 : j ≠ i := fun heq ↦ hj (List.mem_append_right _ (by simp [heq]))
        have := h j h1
        simpa [x₀, h2] using this
      · intro h j hj
        by_cases hji : j = i
        · subst hji; simp [x₀]
        · have hnot : j ∉ init ++ [i] := by simp [hj, hji]
          simpa [x₀, hji] using h j hnot
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hcond_iff.mp h1)).elim
    · exact (h1 (hcond_iff.mpr h2)).elim
    · rw [mul_zero]

/-- Preparation of $|F_y\rangle = H^{\otimes m} |0\rangle^{\otimes m}$ via `hadamardCircuit`
(`main.tex:423`). -/
theorem hadamardCircuit_run_zero (m : ℕ) :
    (hadamardCircuit m).run (fun _ ↦ false) =
      uniformFeasibleState (Finset.univ : Finset (Fin m → Bool)) := by
  unfold hadamardCircuit Circuit.run
  ext y
  rw [hadamardCircuit_eval_list (List.finRange m) (List.nodup_finRange m) y]
  have hall : ∀ j : Fin m, j ∉ List.finRange m → y j = false := fun j hj ↦
    (hj (List.mem_finRange j)).elim
  split_ifs
  simp only [List.length_finRange, uniformFeasibleState_apply,
    Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have hsqrt : (Real.sqrt 2) ^ m = Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
    clear y hall
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← Real.sqrt_mul (by positivity)]
      push_cast
      rw [pow_succ]
  rw [← Complex.ofReal_pow, inv_pow, hsqrt]

/-- Tensor-product unitary $U_1 \otimes U_2$ on a product basis `α × β`. -/
def tensorUnitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U₁ : Matrix.unitaryGroup α ℂ) (U₂ : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup (α × β) ℂ :=
  ⟨Matrix.kroneckerMap (· * ·) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.kroneckerMap (· * ·) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ))ᴴ *
        Matrix.kroneckerMap (· * ·) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ) = 1
    have hconj : (Matrix.kroneckerMap (· * ·) (U₁ : Matrix α α ℂ) (U₂ : Matrix β β ℂ))ᴴ =
        Matrix.kroneckerMap (· * ·) (U₁ : Matrix α α ℂ)ᴴ (U₂ : Matrix β β ℂ)ᴴ := by
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hconj, ← Matrix.mul_kronecker_mul]
    have h1 : (U₁ : Matrix α α ℂ)ᴴ * (U₁ : Matrix α α ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp U₁.2)
    have h2 : (U₂ : Matrix β β ℂ)ᴴ * (U₂ : Matrix β β ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff'.mp U₂.2)
    rw [h1, h2]
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1' : r₁ = c₁ <;> by_cases h2' : r₂ = c₂ <;> simp [h1', h2']⟩

theorem tensorUnitary_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U₁ : Matrix.unitaryGroup α ℂ) (U₂ : Matrix.unitaryGroup β ℂ)
    (r₁ c₁ : α) (r₂ c₂ : β) :
    (tensorUnitary U₁ U₂ : Matrix (α × β) (α × β) ℂ) (r₁, r₂) (c₁, c₂) =
      (U₁ : Matrix α α ℂ) r₁ c₁ * (U₂ : Matrix β β ℂ) r₂ c₂ := by rfl

theorem tensorUnitary_eval_prod {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (U₁ : Matrix.unitaryGroup α ℂ) (U₂ : Matrix.unitaryGroup β ℂ)
    (ψ₁ : EuclideanSpace ℂ α) (ψ₂ : EuclideanSpace ℂ β) (a : α) (b : β) :
    (unitaryEquiv (tensorUnitary U₁ U₂)
      (WithLp.toLp 2 fun p : α × β ↦ ψ₁.ofLp p.1 * ψ₂.ofLp p.2)).ofLp (a, b) =
      (unitaryEquiv U₁ ψ₁).ofLp a * (unitaryEquiv U₂ ψ₂).ofLp b := by
  rw [unitaryEquiv_apply, unitaryEquiv_apply, unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, tensorUnitary, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  ring

/-- Combined CVRP preparation unitary $U_S := U_x \otimes H^{\otimes (N-1)}$ (`main.tex:430`). -/
noncomputable def prepCVRPUnitary (N : ℕ)
    (Ux : Matrix.unitaryGroup (PermBits N) ℂ) : Matrix.unitaryGroup (Encoding N) ℂ :=
  tensorUnitary Ux (hadamardCircuit (N - 1)).matrix

/-- Correctness of $U_S = U_x \otimes H^{\otimes (N-1)}$ (`main.tex:411, 423, 430`):
given any permutation-superposition unitary $U_x$ preparing $|F_x\rangle$ from $|0\rangle$,
$U_S |0, 0\rangle = |F\rangle$. -/
theorem prepCVRPUnitary_eval_zero (N : ℕ)
    (Ux : Matrix.unitaryGroup (PermBits N) ℂ)
    (hUx : unitaryEquiv Ux (ket (fun _ _ ↦ false)) = uniformFeasibleState (feasibleX N)) :
    unitaryEquiv (prepCVRPUnitary N Ux) (ket (fun _ _ ↦ false, fun _ ↦ false)) =
      uniformFeasibleState (feasibleSet N) := by
  have hket_prod : ket ((fun _ _ ↦ false : PermBits N), (fun _ ↦ false : DecisionBits N)) =
      WithLp.toLp 2 fun p : Encoding N ↦
        (ket (fun _ _ ↦ false : PermBits N)).ofLp p.1 *
          (ket (fun _ ↦ false : DecisionBits N)).ofLp p.2 := by
    ext ⟨x, y⟩
    simp only [ket_apply, Prod.mk.injEq]
    by_cases hx : x = fun _ _ ↦ false <;> by_cases hy : y = fun _ ↦ false <;> simp [hx, hy]
  ext ⟨x, y⟩
  rw [prepCVRPUnitary, hket_prod, tensorUnitary_eval_prod, hUx]
  have hHy : unitaryEquiv (hadamardCircuit (N - 1)).matrix (ket (fun _ ↦ false)) =
      uniformFeasibleState (Finset.univ : Finset (DecisionBits N)) := by
    exact hadamardCircuit_run_zero (N - 1)
  rw [hHy, uniformFeasibleState_apply, uniformFeasibleState_apply, uniformFeasibleState_apply]
  have hcard : ((feasibleSet N).card : ℝ) =
      ((feasibleX N).card : ℝ) * ((Finset.univ : Finset (DecisionBits N)).card : ℝ) := by
    rw [card_feasibleSet, card_feasibleX, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  by_cases hx : x ∈ feasibleX N
  · have hmem : (x, y) ∈ feasibleSet N := mem_feasibleSet_iff.mpr (mem_feasibleX_iff.mp hx)
    simp only [hx, hmem, Finset.mem_univ, ↓reduceIte]
    rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
    push_cast
    rfl
  · have hmem : (x, y) ∉ feasibleSet N :=
      fun h ↦ hx (mem_feasibleX_iff.mpr (mem_feasibleSet_iff.mp h))
    simp [hx, hmem]

/-- Explicit existence of a unitary $U_x$ in `Matrix.unitaryGroup (PermBits N) ℂ`
preparing $|F_x\rangle$ from $|0\rangle^{\otimes N^2}$ for every $N \ge 1$ (`main.tex:411`),
constructed via the orthogonal swap-reflection on $\mathrm{span}\{|0\rangle, |F_x\rangle\}$. -/
theorem exists_permPrepUnitary {N : ℕ} (hN : 0 < N) :
    ∃ Ux : Matrix.unitaryGroup (PermBits N) ℂ,
      unitaryEquiv Ux (ket (fun _ _ ↦ false)) = uniformFeasibleState (feasibleX N) := by
  let u : EuclideanSpace ℂ (PermBits N) := ket (fun _ _ ↦ false)
  let v : EuclideanSpace ℂ (PermBits N) := uniformFeasibleState (feasibleX N)
  have hzero_not_mem : (fun _ _ ↦ false : PermBits N) ∉ feasibleX N := by
    intro hmem
    have hpm : IsPermMatrix (fun _ _ ↦ false : PermBits N) := mem_feasibleX_iff.mp hmem
    have hrow := hpm.1 ⟨0, hN⟩
    simp at hrow
  have hv_zero : v.ofLp (fun _ _ ↦ false) = 0 := by
    exact uniformFeasibleState_supportedIn (feasibleX N) _ hzero_not_mem
  have hv_real : ∀ x, star (v.ofLp x) = v.ofLp x := by
    intro x
    change star ((uniformFeasibleState (feasibleX N)).ofLp x) = _
    rw [uniformFeasibleState_apply]
    by_cases h : x ∈ feasibleX N <;> simp [h]
  have hu_real : ∀ x, star (u.ofLp x) = u.ofLp x := by
    intro x
    simp only [u, ket_apply]
    by_cases h : x = fun _ _ ↦ false <;> simp [h]
  have hv_sum_sq : ∑ x : PermBits N, v.ofLp x * v.ofLp x = 1 := by
    have hnorm : ‖v‖ = 1 := uniformFeasibleState_norm (by
      rw [← Finset.card_pos, card_feasibleX]; exact Nat.factorial_pos N)
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    have hmp : measureProb v Finset.univ = 1 := by rw [measureProb_univ, hsq]
    have hterm : ∀ x : PermBits N, v.ofLp x * v.ofLp x = ((‖v.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      conv_lhs => arg 2; rw [← hv_real x]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum]
    change ((measureProb v Finset.univ : ℝ) : ℂ) = 1
    rw [hmp]
    simp
  have hu_sum_sq : ∑ x : PermBits N, u.ofLp x * u.ofLp x = 1 := by
    simp [u, ket_apply]
  have huv_sum : ∑ x : PermBits N, u.ofLp x * v.ofLp x = 0 := by
    have hcongr : ∑ x : PermBits N, u.ofLp x * v.ofLp x =
        ∑ x : PermBits N, if x = (fun _ _ ↦ false) then v.ofLp x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [u, ket_apply]
      by_cases h : x = fun _ _ ↦ false <;> simp [h]
    rw [hcongr]
    simp [hv_zero]
  have hvu_sum : ∑ x : PermBits N, v.ofLp x * u.ofLp x = 0 := by
    have hcomm : ∀ x : PermBits N, v.ofLp x * u.ofLp x = u.ofLp x * v.ofLp x :=
      fun x ↦ mul_comm _ _
    simp_rw [hcomm]
    exact huv_sum
  let outer (a b : PermBits N → ℂ) : Matrix (PermBits N) (PermBits N) ℂ :=
    Matrix.of fun r c ↦ a r * b c
  have houter_mul : ∀ a b c d : PermBits N → ℂ,
      outer a b * outer c d = (∑ z : PermBits N, b z * c z) • outer a d := by
    intro a b c d
    ext r col
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [outer, Matrix.of_apply]
    ring
  let U : Matrix (PermBits N) (PermBits N) ℂ :=
    1 - outer u.ofLp u.ofLp - outer v.ofLp v.ofLp +
      outer u.ofLp v.ofLp + outer v.ofLp u.ofLp
  have hU_herm : Uᴴ = U := by
    ext r c
    have houter_h : ∀ a b : PermBits N → ℂ,
        (∀ x, star (a x) = a x) → (∀ x, star (b x) = b x) → (outer a b)ᴴ = outer b a := by
      intro a b ha hb
      ext x y
      simp [outer, Matrix.conjTranspose_apply, ha, hb, mul_comm]
    have hEq : Uᴴ = U := by
      dsimp only [U]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        houter_h u.ofLp u.ofLp hu_real hu_real,
        houter_h v.ofLp v.ofLp hv_real hv_real,
        houter_h u.ofLp v.ofLp hu_real hv_real,
        houter_h v.ofLp u.ofLp hv_real hu_real]
      abel
    exact congrFun (congrFun hEq r) c
  have hU_mul : U * U = 1 := by
    dsimp only [U]
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, houter_mul,
      hu_sum_sq, hv_sum_sq, huv_sum, hvu_sum, one_smul, zero_smul]
    abel
  refine ⟨⟨U, by rw [Matrix.mem_unitaryGroup_iff']; change Uᴴ * U = 1; rw [hU_herm, hU_mul]⟩, ?_⟩
  ext r
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  change ∑ c : PermBits N, U r c * u.ofLp c = v.ofLp r
  have hterm : ∀ c : PermBits N, U r c * u.ofLp c =
      (if r = c then u.ofLp c else 0) -
      u.ofLp r * (u.ofLp c * u.ofLp c) - v.ofLp r * (v.ofLp c * u.ofLp c) +
      u.ofLp r * (v.ofLp c * u.ofLp c) + v.ofLp r * (u.ofLp c * u.ofLp c) := by
    intro c
    simp only [U, outer, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hrc : r = c <;> simp [hrc] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [hu_sum_sq, hvu_sum]

/-! ### Grover Mixer (`main.tex:749-766`) -/

/-- Rank-1 projector $|F\rangle\langle F|$ onto the uniform feasible superposition
(`main.tex:752`). -/
noncomputable def feasibleProjector {ι : Type*} [DecidableEq ι]
    (F : Finset ι) : Matrix ι ι ℂ :=
  fun r c ↦ (uniformFeasibleState F).ofLp r * star ((uniformFeasibleState F).ofLp c)

theorem feasibleProjector_apply {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (r c : ι) :
    feasibleProjector F r c =
      if r ∈ F ∧ c ∈ F then (((F.card : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  unfold feasibleProjector
  rw [uniformFeasibleState_apply, uniformFeasibleState_apply]
  by_cases hr : r ∈ F <;> by_cases hc : c ∈ F
  · simp only [hr, hc, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · simp [hr, hc]
  · simp [hr, hc]
  · simp [hr, hc]

theorem feasibleProjector_isHermitian {ι : Type*} [DecidableEq ι]
    (F : Finset ι) : (feasibleProjector F).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, feasibleProjector_apply]
  by_cases hr : r ∈ F <;> by_cases hc : c ∈ F <;> simp [hr, hc]

theorem feasibleProjector_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) :
    feasibleProjector F * feasibleProjector F = feasibleProjector F := by
  have hcard : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hF.card_pos)
  ext r c
  rw [Matrix.mul_apply, feasibleProjector_apply]
  by_cases hrc : r ∈ F ∧ c ∈ F
  · simp only [hrc, and_self, ↓reduceIte]
    have hcongr : ∑ z : ι, feasibleProjector F r z * feasibleProjector F z c =
        ∑ z ∈ F, (((F.card : ℝ)⁻¹ : ℝ) : ℂ) * (((F.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        simp [feasibleProjector_apply, hrc.1, hrc.2, hz]
      · intro z _ hz
        simp [feasibleProjector_apply, hz]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    push_cast
    field_simp [hcard]
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp only [feasibleProjector_apply]
    by_cases hr : r ∈ F
    · have hc : c ∉ F := fun h ↦ hrc ⟨hr, h⟩
      simp [hc]
    · simp [hr]

theorem feasibleProjector_preserves_feasible {ι : Type*} [DecidableEq ι]
    (F : Finset ι) : PreservesFeasible F (feasibleProjector F) := by
  intro x' x hne
  rw [feasibleProjector_apply]
  have hnot : ¬(x' ∈ F ∧ x ∈ F) := fun ⟨h1, h2⟩ ↦ hne (propext ⟨fun h ↦ (h h2).elim,
    fun h ↦ (h h1).elim⟩)
  simp [hnot]

/-- Matrix exponential of `c • P` for any idempotent matrix `P * P = P`:
`exp (c • P) = I - (1 - exp c) • P`. -/
private lemma exp_smul_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 - (1 - Complex.exp c) • P := by
  have hpow : ∀ k : ℕ, (c • P) ^ (k + 1) = (c ^ (k + 1)) • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul, ← pow_succ]
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (c • P) ^ n)
      (1 - (1 - Complex.exp c) • P) := by
    change HasSum (fun n : ℕ ↦ fun r col ↦ ((n.factorial : ℂ)⁻¹ • (c • P) ^ n) r col)
      (fun r col ↦ (1 - (1 - Complex.exp c) • P) r col)
    rw [Pi.hasSum]
    intro r
    rw [Pi.hasSum]
    intro col
    have hexp : HasSum (fun n : ℕ ↦ c ^ n / (n.factorial : ℂ)) (Complex.exp c) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp c
    have hexp_succ : HasSum (fun k : ℕ ↦ c ^ (k + 1) / ((k + 1).factorial : ℂ))
        (Complex.exp c - 1) := by
      have hshift := (hasSum_nat_add_iff' 1).mpr hexp
      simpa [pow_zero, Nat.factorial_zero] using hshift
    have hterm_succ : HasSum (fun k : ℕ ↦
        (((k + 1).factorial : ℂ)⁻¹ • (c • P) ^ (k + 1)) r col)
        ((Complex.exp c - 1) * P r col) := by
      have hmul := hexp_succ.mul_right (P r col)
      refine hmul.congr_fun fun k ↦ ?_
      rw [hpow k]
      simp [div_eq_inv_mul, mul_comm, mul_assoc]
    rw [← hasSum_nat_add_iff' 1]
    have hgoal : (1 - (1 - Complex.exp c) • P) r col -
        ∑ i ∈ Finset.range 1, (((i.factorial : ℂ)⁻¹ • (c • P) ^ i) r col) =
        (Complex.exp c - 1) * P r col := by
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hgoal]
    exact hterm_succ
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  exact hsum.tsum_eq

/-- Grover Mixer $U_M^{(GM)}(\beta) := e^{-i\beta |F\rangle\langle F|}$ (`main.tex:756`). -/
noncomputable def groverMixer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset ι) (β : ℝ) : Matrix.unitaryGroup ι ℂ :=
  hamiltonianEvolution (feasibleProjector F) (feasibleProjector_isHermitian F) β

/-- Explicit reflection identity for the Grover Mixer (`main.tex:756-757`):
$U_M^{(GM)}(\beta) = I - (1 - e^{-i\beta}) |F\rangle\langle F|$. -/
theorem groverMixer_eq_reflection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) (β : ℝ) :
    (groverMixer F β : Matrix ι ι ℂ) =
      1 - (1 - Complex.exp (-Complex.I * (β : ℂ))) • feasibleProjector F := by
  rw [groverMixer, hamiltonianEvolution_coe]
  exact exp_smul_idempotent (feasibleProjector F) (feasibleProjector_mul_self hF) _

/-- Circuit decomposition of the Grover Mixer via a state-preparation unitary $U_S$
(`main.tex:757`): if $U_S |z_0\rangle = |F\rangle$, then
$U_M^{(GM)}(\beta) = U_S (I - (1 - e^{-i\beta}) |z_0\rangle\langle z_0|) U_S^\dagger$. -/
theorem groverMixer_eq_conj_zero_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) (β : ℝ) (z₀ : ι)
    (US : Matrix.unitaryGroup ι ℂ)
    (hUS : unitaryEquiv US (ket z₀) = uniformFeasibleState F) :
    let P₀ : Matrix ι ι ℂ := fun r c ↦ if r = z₀ ∧ c = z₀ then 1 else 0
    (groverMixer F β : Matrix ι ι ℂ) =
      (US : Matrix ι ι ℂ) * (1 - (1 - Complex.exp (-Complex.I * (β : ℂ))) • P₀) *
        (US : Matrix ι ι ℂ)ᴴ := by
  intro P₀
  rw [groverMixer_eq_reflection hF β]
  have hU_col : ∀ r, (US : Matrix ι ι ℂ) r z₀ = (uniformFeasibleState F).ofLp r := by
    intro r
    have h := congrArg (fun ψ : EuclideanSpace ℂ ι ↦ ψ.ofLp r) hUS
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct] at h
    have hsum : ∑ c : ι, (US : Matrix ι ι ℂ) r c * (ket z₀).ofLp c = (US : Matrix ι ι ℂ) r z₀ := by
      have hcongr : ∑ c : ι, (US : Matrix ι ι ℂ) r c * (ket z₀).ofLp c =
          ∑ c : ι, if c = z₀ then (US : Matrix ι ι ℂ) r c else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ket_apply]; by_cases hc : c = z₀ <;> simp [hc]
      rw [hcongr]; simp
    rw [hsum] at h
    exact h
  have hPconj : (US : Matrix ι ι ℂ) * P₀ * (US : Matrix ι ι ℂ)ᴴ = feasibleProjector F := by
    ext r c
    rw [Matrix.mul_apply, feasibleProjector]
    have hrow : ∀ z : ι, ((US : Matrix ι ι ℂ) * P₀) r z =
        if z = z₀ then (US : Matrix ι ι ℂ) r z₀ else 0 := by
      intro z
      rw [Matrix.mul_apply]
      by_cases hz : z = z₀
      · subst hz
        simp only [P₀, and_true, ↓reduceIte]
        have hcongr : ∑ k : ι, (US : Matrix ι ι ℂ) r k * (if k = z then 1 else 0) =
            ∑ k : ι, if k = z then (US : Matrix ι ι ℂ) r k else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = z <;> simp [hk]
        rw [hcongr]; simp
      · simp only [hz, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [P₀, hz]
    simp_rw [hrow]
    have hcongr : ∑ z : ι, (if z = z₀ then (US : Matrix ι ι ℂ) r z₀ else 0) *
          (US : Matrix ι ι ℂ)ᴴ z c =
        ∑ z : ι, if z = z₀ then (US : Matrix ι ι ℂ) r z₀ * (US : Matrix ι ι ℂ)ᴴ z₀ c else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ by
        by_cases hz : z = z₀
        · subst hz; simp
        · simp [hz]
    rw [hcongr]
    simp [Matrix.conjTranspose_apply, hU_col r, hU_col c]
  have hUUh : (US : Matrix ι ι ℂ) * (US : Matrix ι ι ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp US.2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUh, Matrix.mul_smul, Matrix.smul_mul,
    hPconj]

/-- The Grover Mixer preserves the feasible subspace `F` (`main.tex:764`). -/
theorem groverMixer_preserves_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset ι) (β : ℝ) :
    PreservesFeasible F (groverMixer F β : Matrix ι ι ℂ) :=
  PreservesFeasible.hamiltonianEvolution (feasibleProjector_isHermitian F)
    (feasibleProjector_preserves_feasible F) β

/-! ### Depth-$p$ AOA State, Expected Energy & Evaluation Metrics (`main.tex:243, 271, 804-823`) -/

/-- Diagonal phase separation unitary $U_P(\gamma) = e^{-i\gamma H_C}$ for a real cost function
$C : \iota \to \mathbb{R}$ (`main.tex:246-247`). -/
noncomputable def phaseSepDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ℝ) (γ : ℝ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (C x : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    change ((Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (C x : ℂ)))ᴴ *
      Matrix.diagonal fun x ↦ Complex.exp (-Complex.I * (γ : ℂ) * (C x : ℂ))) r c =
      (1 : Matrix ι ι ℂ) r c
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : r = c
    · subst h
      simp only [↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (-Complex.I * (γ : ℂ) * (C r : ℂ)) +
          -Complex.I * (γ : ℂ) * (C r : ℂ) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    · simp [h]⟩

theorem phaseSepDiag_eval_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ℝ) (γ : ℝ) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (unitaryEquiv (phaseSepDiag C γ) ψ).ofLp x =
      Complex.exp (-Complex.I * (γ : ℂ) * (C x : ℂ)) * ψ.ofLp x := by
  rw [unitaryEquiv_apply, phaseSepDiag, Matrix.mulVec_diagonal]

theorem phaseSepDiag_preserves_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset ι) (C : ι → ℝ) (γ : ℝ) :
    PreservesFeasible F (phaseSepDiag C γ : Matrix ι ι ℂ) :=
  PreservesFeasible.diagonal F _

/-- Depth-$p$ AOA state (`main.tex:243`):
$|\psi_p(\boldsymbol\gamma, \boldsymbol\beta)\rangle =
\prod_{j=1}^p U_M(\beta_j) U_P(\gamma_j) |\psi_0\rangle$. -/
noncomputable def aoaState {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (p : ℕ) → (ℝ → Matrix.unitaryGroup ι ℂ) → (ℝ → Matrix.unitaryGroup ι ℂ) →
    EuclideanSpace ℂ ι → (Fin p → ℝ) → (Fin p → ℝ) → EuclideanSpace ℂ ι
  | 0, _, _, ψ₀, _, _ => ψ₀
  | p + 1, U_P, U_M, ψ₀, γ, β =>
      unitaryEquiv (U_M (β (Fin.last p)))
        (unitaryEquiv (U_P (γ (Fin.last p)))
          (aoaState p U_P U_M ψ₀ (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)))

theorem aoaState_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) (U_P U_M : ℝ → Matrix.unitaryGroup ι ℂ) (ψ₀ : EuclideanSpace ℂ ι)
    (γ β : Fin p → ℝ) :
    ‖aoaState p U_P U_M ψ₀ γ β‖ = ‖ψ₀‖ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [aoaState, LinearIsometryEquiv.norm_map]
    exact ih _ _

theorem aoaState_supportedIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (p : ℕ) (U_P U_M : ℝ → Matrix.unitaryGroup ι ℂ)
    (hP : ∀ γ, PreservesFeasible F (U_P γ : Matrix ι ι ℂ))
    (hM : ∀ β, PreservesFeasible F (U_M β : Matrix ι ι ℂ))
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : SupportedIn F ψ₀)
    (γ β : Fin p → ℝ) :
    SupportedIn F (aoaState p U_P U_M ψ₀ γ β) := by
  induction p with
  | zero => exact hψ₀
  | succ p ih =>
    exact (hM _).unitaryEquiv_supportedIn
      ((hP _).unitaryEquiv_supportedIn (ih _ _))

/-- Expected energy $E(\psi) = \langle \psi | H_C | \psi \rangle = \sum_x C(x) |\psi_x|^2$
(`eqn:expect`, `main.tex:271`). -/
noncomputable def expectedEnergy {ι : Type*} [Fintype ι]
    (C : ι → ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ∑ x : ι, C x * measureProb ψ {x}

/-- Exact equivalence between `expectedEnergy` and the Hermitian quadratic form
$\langle \psi | \mathrm{diag}(C) | \psi \rangle$ (`eqn:expect`, `main.tex:271`). -/
theorem expectedEnergy_eq_inner_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ℝ) (ψ : EuclideanSpace ℂ ι) :
    (expectedEnergy C ψ : ℂ) =
      inner ℂ ψ (WithLp.toLp 2 (Matrix.diagonal (fun x ↦ (C x : ℂ)) *ᵥ ψ.ofLp)) := by
  rw [expectedEnergy, PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ((C x * measureProb ψ {x} : ℝ) : ℂ) =
    inner ℂ (ψ.ofLp x) ((Matrix.diagonal (fun x ↦ (C x : ℂ)) *ᵥ ψ.ofLp) x)
  rw [Matrix.mulVec_diagonal]
  simp only [measureProb, Finset.sum_singleton, Complex.ofReal_mul, RCLike.inner_apply,
    ← Complex.star_def]
  have hnorm : ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) = ψ.ofLp x * star (ψ.ofLp x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  rw [hnorm]
  ring

/-- Feasibility ratio $r_{\mathrm{feas}}(\psi) := \sum_{f \in F} |\langle f | \psi \rangle|^2$
(`main.tex:823`). -/
noncomputable def feasibilityRatio {ι : Type*}
    (F : Finset ι) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  measureProb ψ F

theorem feasibilityRatio_eq_one_of_supportedIn {ι : Type*} [Fintype ι]
    {F : Finset ι} {ψ : EuclideanSpace ℂ ι} (hnorm : ‖ψ‖ = 1) (hsupp : SupportedIn F ψ) :
    feasibilityRatio F ψ = 1 := by
  classical
  rw [feasibilityRatio]
  have hcompl : measureProb ψ Fᶜ = 0 := by
    unfold measureProb
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_compl] at hx
    rw [hsupp x hx, norm_zero, sq, zero_mul]
  have hsub := measureProb_compl ψ F
  rw [hcompl, hnorm] at hsub
  linarith

/-- Feasibility-preservation theorem for any depth-$p$ AOA with feasibility-preserving
$U_P$, $U_M$ and normalized feasible initial state $|\psi_0\rangle$ (`main.tex:250-254, 890`):
$r_{\mathrm{feas}} = 1$ for every depth $p$ and all $(\boldsymbol\gamma, \boldsymbol\beta)$. -/
theorem aoaState_feasibilityRatio_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (p : ℕ) (U_P U_M : ℝ → Matrix.unitaryGroup ι ℂ)
    (hP : ∀ γ, PreservesFeasible F (U_P γ : Matrix ι ι ℂ))
    (hM : ∀ β, PreservesFeasible F (U_M β : Matrix ι ι ℂ))
    {ψ₀ : EuclideanSpace ℂ ι} (hnorm : ‖ψ₀‖ = 1) (hsupp : SupportedIn F ψ₀)
    (γ β : Fin p → ℝ) :
    feasibilityRatio F (aoaState p U_P U_M ψ₀ γ β) = 1 :=
  feasibilityRatio_eq_one_of_supportedIn
    (by rw [aoaState_norm, hnorm])
    (aoaState_supportedIn p U_P U_M hP hM hsupp γ β)

/-- Minimum cost $C(f^*)$ over a nonempty feasible set `F` (`main.tex:806`). -/
noncomputable def minFeasibleCost {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (C : ι → ℝ) : ℝ :=
  F.inf' hF C

theorem minFeasibleCost_le {ι : Type*} {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ)
    {x : ι} (hx : x ∈ F) : minFeasibleCost F hF C ≤ C x :=
  Finset.inf'_le C hx

/-- Set of optimal feasible encodings attaining `minFeasibleCost F hF C` (`main.tex:806, 815`). -/
noncomputable def optimalSet {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (C : ι → ℝ) : Finset ι :=
  F.filter fun x ↦ C x = minFeasibleCost F hF C

theorem optimalSet_subset {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (C : ι → ℝ) : optimalSet F hF C ⊆ F :=
  Finset.filter_subset _ F

theorem optimalSet_nonempty {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (C : ι → ℝ) : (optimalSet F hF C).Nonempty := by
  obtain ⟨x, hxF, hxMin⟩ := Finset.exists_mem_eq_inf' hF C
  exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxMin.symm⟩⟩

/-- Optimality ratio $r_{\mathrm{opt}}(\psi) := \sum_{f^*} |\langle f^* | \psi \rangle|^2$
(`main.tex:815`). -/
noncomputable def optimalityRatio {ι : Type*}
    (F : Finset ι) (hF : F.Nonempty) (C : ι → ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  measureProb ψ (optimalSet F hF C)

/-- Optimality gap $\alpha(\psi) := \frac{E(\psi)}{C(f^*)} - 1$ (`eqn:opt_gap`, `main.tex:804`). -/
noncomputable def optimalityGap {ι : Type*} [Fintype ι]
    (F : Finset ι) (hF : F.Nonempty) (C : ι → ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  expectedEnergy C ψ / minFeasibleCost F hF C - 1

theorem expectedEnergy_ge_minFeasibleCost {ι : Type*} [Fintype ι]
    {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ) {ψ : EuclideanSpace ℂ ι}
    (hnorm : ‖ψ‖ = 1) (hsupp : SupportedIn F ψ) :
    minFeasibleCost F hF C ≤ expectedEnergy C ψ := by
  classical
  unfold expectedEnergy
  have hsum_F : ∑ x : ι, C x * measureProb ψ {x} = ∑ x ∈ F, C x * measureProb ψ {x} := by
    rw [← Finset.sum_subset (Finset.subset_univ F)]
    intro x _ hx
    simp [measureProb, hsupp x hx]
  rw [hsum_F]
  have hle : ∑ x ∈ F, minFeasibleCost F hF C * measureProb ψ {x} ≤
      ∑ x ∈ F, C x * measureProb ψ {x} := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (minFeasibleCost_le hF C hx) (measureProb_nonneg ψ {x})
  have hconst : ∑ x ∈ F, minFeasibleCost F hF C * measureProb ψ {x} =
      minFeasibleCost F hF C := by
    rw [← Finset.mul_sum]
    have hmp : ∑ x ∈ F, measureProb ψ {x} = feasibilityRatio F ψ := by
      simp [feasibilityRatio, measureProb]
    rw [hmp, feasibilityRatio_eq_one_of_supportedIn hnorm hsupp, mul_one]
  linarith

theorem optimalityGap_nonneg {ι : Type*} [Fintype ι]
    {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ) (hpos : 0 < minFeasibleCost F hF C)
    {ψ : EuclideanSpace ℂ ι} (hnorm : ‖ψ‖ = 1) (hsupp : SupportedIn F ψ) :
    0 ≤ optimalityGap F hF C ψ := by
  unfold optimalityGap
  have hge := expectedEnergy_ge_minFeasibleCost hF C hnorm hsupp
  rw [sub_nonneg, one_le_div hpos]
  exact hge

/-- Ground-state convergence characterization (`main.tex:800-817`): for any normalized state
supported in `F` with positive minimum cost $C(f^*) > 0$, the optimality gap vanishes if and
only if the optimality ratio equals $1$. -/
theorem optimalityGap_eq_zero_iff_optimalityRatio_eq_one {ι : Type*} [Fintype ι]
    {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ) (hpos : 0 < minFeasibleCost F hF C)
    {ψ : EuclideanSpace ℂ ι} (hnorm : ‖ψ‖ = 1) (hsupp : SupportedIn F ψ) :
    optimalityGap F hF C ψ = 0 ↔ optimalityRatio F hF C ψ = 1 := by
  classical
  have hfeas1 : measureProb ψ F = 1 := feasibilityRatio_eq_one_of_supportedIn hnorm hsupp
  have hdiff : expectedEnergy C ψ - minFeasibleCost F hF C =
      ∑ x ∈ F, (C x - minFeasibleCost F hF C) * measureProb ψ {x} := by
    unfold expectedEnergy
    have hsum_F : ∑ x : ι, C x * measureProb ψ {x} = ∑ x ∈ F, C x * measureProb ψ {x} := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      intro x _ hx
      simp [measureProb, hsupp x hx]
    rw [hsum_F]
    have hmin_eq : minFeasibleCost F hF C =
        ∑ x ∈ F, minFeasibleCost F hF C * measureProb ψ {x} := by
      rw [← Finset.mul_sum]
      have hmp : ∑ x ∈ F, measureProb ψ {x} = measureProb ψ F := by simp [measureProb]
      rw [hmp, hfeas1, mul_one]
    conv_lhs => rw [hmin_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  constructor
  · intro hgap
    unfold optimalityGap at hgap
    have heq : expectedEnergy C ψ = minFeasibleCost F hF C := by
      have hdiv : expectedEnergy C ψ / minFeasibleCost F hF C = 1 := by linarith
      exact (div_eq_one_iff_eq (ne_of_gt hpos)).mp hdiv
    have hsum0 : ∑ x ∈ F, (C x - minFeasibleCost F hF C) * measureProb ψ {x} = 0 := by
      linarith
    have hterm_nonneg : ∀ x ∈ F, 0 ≤ (C x - minFeasibleCost F hF C) * measureProb ψ {x} := by
      intro x hx
      exact mul_nonneg (sub_nonneg.mpr (minFeasibleCost_le hF C hx)) (measureProb_nonneg ψ {x})
    have hterm_zero : ∀ x ∈ F, (C x - minFeasibleCost F hF C) * measureProb ψ {x} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
    have hopt_supp : SupportedIn (optimalSet F hF C) ψ := by
      intro x hx
      by_cases hxF : x ∈ F
      · have hne : C x ≠ minFeasibleCost F hF C := by
          intro heqC
          exact hx (Finset.mem_filter.mpr ⟨hxF, heqC⟩)
        have hdiff_ne : C x - minFeasibleCost F hF C ≠ 0 := sub_ne_zero.mpr hne
        have hprob0 : measureProb ψ {x} = 0 :=
          (mul_eq_zero.mp (hterm_zero x hxF)).resolve_left hdiff_ne
        exact ofLp_eq_zero_of_measureProb_eq_zero hprob0 (Finset.mem_singleton_self x)
      · exact hsupp x hxF
    exact feasibilityRatio_eq_one_of_supportedIn hnorm hopt_supp
  · intro hopt
    have hopt_supp : SupportedIn (optimalSet F hF C) ψ :=
      fun x hx ↦ ofLp_eq_zero_of_measureProb_eq_one hnorm hopt hx
    have hsum0 : ∑ x ∈ F, (C x - minFeasibleCost F hF C) * measureProb ψ {x} = 0 := by
      refine Finset.sum_eq_zero fun x hxF ↦ ?_
      by_cases hxOpt : x ∈ optimalSet F hF C
      · have hC : C x = minFeasibleCost F hF C := (Finset.mem_filter.mp hxOpt).2
        simp [hC]
      · simp [measureProb, hopt_supp x hxOpt]
    unfold optimalityGap
    have heq : expectedEnergy C ψ = minFeasibleCost F hF C := by linarith
    rw [heq, div_self (ne_of_gt hpos), sub_self]

/-! ### Grover-Mixer Equal-Cost Equal-Amplitude & Probability Theorem (`main.tex:702, 765`) -/

/-- Equal-cost equal-amplitude property of Grover-Mixer AOA (`main.tex:702, 765`):
at every depth $p$ and for all parameters $(\boldsymbol\gamma, \boldsymbol\beta)$, any two
feasible encodings $z_1, z_2 \in F$ with the same objective value $C(z_1) = C(z_2)$ have
identical amplitudes in the prepared state. -/
theorem groverAOA_equal_cost_equal_amplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ) (p : ℕ) (γ β : Fin p → ℝ) :
    let ψ := aoaState p (phaseSepDiag C) (groverMixer F) (uniformFeasibleState F) γ β
    SupportedIn F ψ ∧
      ∀ z₁ ∈ F, ∀ z₂ ∈ F, C z₁ = C z₂ → ψ.ofLp z₁ = ψ.ofLp z₂ := by
  induction p with
  | zero =>
    refine ⟨uniformFeasibleState_supportedIn F, fun z₁ hz₁ z₂ hz₂ _ ↦ ?_⟩
    simp [aoaState, uniformFeasibleState_apply, hz₁, hz₂]
  | succ p ih =>
    obtain ⟨hsupp_prev, hsym_prev⟩ := ih (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)
    set ψ_prev := aoaState p (phaseSepDiag C) (groverMixer F) (uniformFeasibleState F)
      (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)
    set φ := unitaryEquiv (phaseSepDiag C (γ (Fin.last p))) ψ_prev
    have hφ_supp : SupportedIn F φ :=
      (phaseSepDiag_preserves_feasible F C _).unitaryEquiv_supportedIn hsupp_prev
    have hφ_sym : ∀ z₁ ∈ F, ∀ z₂ ∈ F, C z₁ = C z₂ → φ.ofLp z₁ = φ.ofLp z₂ := by
      intro z₁ hz₁ z₂ hz₂ hC
      rw [phaseSepDiag_eval_apply, phaseSepDiag_eval_apply, hC, hsym_prev z₁ hz₁ z₂ hz₂ hC]
    refine ⟨(groverMixer_preserves_feasible F _).unitaryEquiv_supportedIn hφ_supp, ?_⟩
    intro z₁ hz₁ z₂ hz₂ hC
    change (unitaryEquiv (groverMixer F (β (Fin.last p))) φ).ofLp z₁ =
      (unitaryEquiv (groverMixer F (β (Fin.last p))) φ).ofLp z₂
    generalize hw : φ = w at hφ_sym ⊢
    rw [unitaryEquiv_apply, groverMixer_eq_reflection hF,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [hφ_sym z₁ hz₁ z₂ hz₂ hC]
    congr 2
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [feasibleProjector_apply, hz₁, hz₂]

/-- Equal-cost equal-probability corollary (`main.tex:702, 765`):
in Grover-Mixer AOA at any depth $p$, feasible encodings sharing the same objective value have
the exact same measurement probability. -/
theorem groverAOA_equal_cost_equal_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (hF : F.Nonempty) (C : ι → ℝ) (p : ℕ) (γ β : Fin p → ℝ)
    {z₁ z₂ : ι} (hz₁ : z₁ ∈ F) (hz₂ : z₂ ∈ F) (hC : C z₁ = C z₂) :
    let ψ := aoaState p (phaseSepDiag C) (groverMixer F) (uniformFeasibleState F) γ β
    measureProb ψ {z₁} = measureProb ψ {z₂} := by
  dsimp only
  have hamp := (groverAOA_equal_cost_equal_amplitude hF C p γ β).2 z₁ hz₁ z₂ hz₂ hC
  simp [measureProb, hamp]

/-! ### End-to-End 6-Register CVRP AOA Circuit Integration (`main.tex:525, 769-778`) -/

/-- Lift a unitary acting on the `(x, y)` encoding space to the full 6-register `UEState N K`
space by acting as the identity on all ancilla registers `(a, d, c, r)` (`main.tex:708, 761`). -/
def liftToUE {N K : ℕ} (U : Matrix.unitaryGroup (Encoding N) ℂ) :
    Matrix.unitaryGroup (UEState N K) ℂ :=
  let M : Matrix (UEState N K) (UEState N K) ℂ :=
    Matrix.of fun s₁ s₂ ↦
      if s₁.a = s₂.a ∧ s₁.d = s₂.d ∧ s₁.c = s₂.c ∧ s₁.r = s₂.r then
        (U : Matrix (Encoding N) (Encoding N) ℂ) (s₁.x, s₁.y) (s₂.x, s₂.y)
      else 0
  ⟨M, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext s₁ s₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ u : UEState N K,
        star (if u.a = s₁.a ∧ u.d = s₁.d ∧ u.c = s₁.c ∧ u.r = s₁.r then
            (U : Matrix _ _ ℂ) (u.x, u.y) (s₁.x, s₁.y) else 0) *
        (if u.a = s₂.a ∧ u.d = s₂.d ∧ u.c = s₂.c ∧ u.r = s₂.r then
            (U : Matrix _ _ ℂ) (u.x, u.y) (s₂.x, s₂.y) else 0) =
      if s₁ = s₂ then 1 else 0
    by_cases hanc : s₁.a = s₂.a ∧ s₁.d = s₂.d ∧ s₁.c = s₂.c ∧ s₁.r = s₂.r
    · have hsum : ∑ u : UEState N K,
          star (if u.a = s₁.a ∧ u.d = s₁.d ∧ u.c = s₁.c ∧ u.r = s₁.r then
              (U : Matrix _ _ ℂ) (u.x, u.y) (s₁.x, s₁.y) else 0) *
          (if u.a = s₂.a ∧ u.d = s₂.d ∧ u.c = s₂.c ∧ u.r = s₂.r then
              (U : Matrix _ _ ℂ) (u.x, u.y) (s₂.x, s₂.y) else 0) =
          ∑ xy : Encoding N,
            (U : Matrix _ _ ℂ)ᴴ (s₁.x, s₁.y) xy * (U : Matrix _ _ ℂ) xy (s₂.x, s₂.y) := by
        let f : Encoding N → UEState N K := fun xy ↦ ⟨xy.1, xy.2, s₁.a, s₁.d, s₁.c, s₁.r⟩
        have hf_inj : Function.Injective f := by
          intro p q hpq
          exact Prod.ext (congrArg UEState.x hpq) (congrArg UEState.y hpq)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          refine Finset.sum_congr rfl fun xy _ ↦ ?_
          simp [f, hanc, Matrix.conjTranspose_apply]
        · intro u _ hu
          have hne_anc : ¬(u.a = s₁.a ∧ u.d = s₁.d ∧ u.c = s₁.c ∧ u.r = s₁.r) := by
            intro h
            apply hu
            refine Finset.mem_image.mpr ⟨(u.x, u.y), Finset.mem_univ _, ?_⟩
            ext <;> simp [f, h.1, h.2.1, h.2.2.1, h.2.2.2]
          simp [hne_anc]
      rw [hsum]
      have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) (s₁.x, s₁.y)) (s₂.x, s₂.y)
      change ∑ xy : Encoding N,
          (U : Matrix _ _ ℂ)ᴴ (s₁.x, s₁.y) xy * (U : Matrix _ _ ℂ) xy (s₂.x, s₂.y) =
        if (s₁.x, s₁.y) = (s₂.x, s₂.y) then 1 else 0 at hU
      rw [hU]
      have hiff : (s₁.x, s₁.y) = (s₂.x, s₂.y) ↔ s₁ = s₂ := by
        constructor
        · intro h
          rcases Prod.mk.inj h with ⟨hx, hy⟩
          ext <;> simp [hx, hy, hanc.1, hanc.2.1, hanc.2.2.1, hanc.2.2.2]
        · intro h; subst h; rfl
      by_cases h : s₁ = s₂
      · simp [h]
      · have h' : (s₁.x, s₁.y) ≠ (s₂.x, s₂.y) := fun hc ↦ h (hiff.mp hc)
        simp [h, h']
    · have hne : s₁ ≠ s₂ := fun h ↦ by subst h; exact hanc ⟨rfl, rfl, rfl, rfl⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases h1 : u.a = s₁.a ∧ u.d = s₁.d ∧ u.c = s₁.c ∧ u.r = s₁.r
      · have h2 : ¬(u.a = s₂.a ∧ u.d = s₂.d ∧ u.c = s₂.c ∧ u.r = s₂.r) := fun h2 ↦
          hanc ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
            h1.2.2.1.symm.trans h2.2.2.1, h1.2.2.2.symm.trans h2.2.2.2⟩
        simp [h2]
      · simp [h1]⟩

/-- Embed an `(x, y)` encoding quantum state into the 6-register `UEState N K` Hilbert space
with all four ancilla registers `(a, d, c, r)` set to `0` (`main.tex:636-638`). -/
noncomputable def embedZeroAncilla {N K : ℕ} (ψ : EuclideanSpace ℂ (Encoding N)) :
    EuclideanSpace ℂ (UEState N K) :=
  ∑ xy : Encoding N, ψ.ofLp xy • ket (ueZeroAncilla (K := K) xy.1 xy.2)

theorem embedZeroAncilla_apply {N K : ℕ} (ψ : EuclideanSpace ℂ (Encoding N))
    (s : UEState N K) :
    (embedZeroAncilla (K := K) ψ).ofLp s =
      if s = ueZeroAncilla s.x s.y then ψ.ofLp (s.x, s.y) else 0 := by
  unfold embedZeroAncilla
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs with h0
  · conv_lhs => arg 2; ext xy; rw [h0]
    have hcongr : ∑ xy : Encoding N, (ψ.ofLp xy • ket (ueZeroAncilla (K := K) xy.1 xy.2)).ofLp
          (ueZeroAncilla s.x s.y) =
        ∑ xy : Encoding N, if xy = (s.x, s.y) then ψ.ofLp xy else 0 := by
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hiff : ueZeroAncilla (K := K) s.x s.y = ueZeroAncilla xy.1 xy.2 ↔ xy = (s.x, s.y) := by
        constructor
        · intro h
          have hx : s.x = xy.1 := by simpa using congrArg UEState.x h
          have hy : s.y = xy.2 := by simpa using congrArg UEState.y h
          exact Prod.ext hx.symm hy.symm
        · intro h; rw [h]
      by_cases hxy : xy = (s.x, s.y)
      · simp [hxy, hiff.mpr hxy]
      · have hne : ueZeroAncilla (K := K) s.x s.y ≠ ueZeroAncilla xy.1 xy.2 :=
          fun h ↦ hxy (hiff.mp h)
        simp [hxy, hne]
    rw [hcongr]; simp
  · refine Finset.sum_eq_zero fun xy _ ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    have hne : s ≠ ueZeroAncilla xy.1 xy.2 := by
      intro h
      apply h0
      have hx : s.x = xy.1 := by simpa using congrArg UEState.x h
      have hy : s.y = xy.2 := by simpa using congrArg UEState.y h
      rw [hx, hy]; exact h
    simp [hne]

theorem liftToUE_embedZeroAncilla {N K : ℕ} (U : Matrix.unitaryGroup (Encoding N) ℂ)
    (ψ : EuclideanSpace ℂ (Encoding N)) :
    unitaryEquiv (liftToUE (K := K) U) (embedZeroAncilla ψ) =
      embedZeroAncilla (unitaryEquiv U ψ) := by
  ext s
  rw [unitaryEquiv_apply, embedZeroAncilla_apply, Matrix.mulVec, dotProduct]
  split_ifs with h0
  · rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    let f : Encoding N → UEState N K := fun xy ↦ ueZeroAncilla xy.1 xy.2
    have hf_inj : Function.Injective f := fun p q h ↦ by
      have hx : p.1 = q.1 := by simpa [f] using congrArg UEState.x h
      have hy : p.2 = q.2 := by simpa [f] using congrArg UEState.y h
      exact Prod.ext hx hy
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [embedZeroAncilla_apply]
      have hfx : (f xy).x = xy.1 := ueZeroAncilla_x xy.1 xy.2
      have hfy : (f xy).y = xy.2 := ueZeroAncilla_y xy.1 xy.2
      have hf0 : f xy = ueZeroAncilla (f xy).x (f xy).y := by rw [hfx, hfy]
      split_ifs
      have hanc : s.a = (f xy).a ∧ s.d = (f xy).d ∧ s.c = (f xy).c ∧ s.r = (f xy).r := by
        rw [h0]
        exact ⟨by simp [f], by simp [f], by simp [f], by simp [f]⟩
      change (if s.a = (f xy).a ∧ s.d = (f xy).d ∧ s.c = (f xy).c ∧ s.r = (f xy).r then
            (U : Matrix _ _ ℂ) (s.x, s.y) ((f xy).x, (f xy).y) else 0) * ψ.ofLp ((f xy).x, (f xy).y)
          = _
      split_ifs
      rw [hfx, hfy]
    · intro u _ hu
      rw [embedZeroAncilla_apply]
      have hne : u ≠ ueZeroAncilla u.x u.y := fun h ↦
        hu (Finset.mem_image.mpr ⟨(u.x, u.y), Finset.mem_univ _, h.symm⟩)
      split_ifs with hu0
      · exact (hne hu0).elim
      · rw [mul_zero]
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [embedZeroAncilla_apply]
    split_ifs with hu
    · have hne_anc : ¬(s.a = u.a ∧ s.d = u.d ∧ s.c = u.c ∧ s.r = u.r) := by
        intro h
        apply h0
        rw [hu] at h
        ext <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
      change (if s.a = u.a ∧ s.d = u.d ∧ s.c = u.c ∧ s.r = u.r then _ else 0) * _ = 0
      split_ifs
      rw [zero_mul]
    · rw [mul_zero]

theorem phaseSepUE_embedZeroAncilla_of_supportedIn {N : ℕ} (hN : 0 < N)
    (inst : CVRPInstance N) (γ : ℝ) {ψ : EuclideanSpace ℂ (Encoding N)}
    (hsupp : SupportedIn (feasibleSet N) ψ) :
    unitaryEquiv (phaseSepUE hN inst γ) (embedZeroAncilla ψ) =
      embedZeroAncilla (unitaryEquiv (phaseSepDiag (encodingCost hN inst) γ) ψ) := by
  unfold embedZeroAncilla
  rw [map_sum]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [map_smul, phaseSepDiag_eval_apply]
  by_cases hmem : xy ∈ feasibleSet N
  · have hx : IsPermMatrix xy.1 := mem_feasibleSet_iff.mp hmem
    rw [phaseSepUE_eval_ket_feasible hN inst hx xy.2 γ, smul_smul, mul_comm]
  · rw [hsupp xy hmem, mul_zero, zero_smul, zero_smul]

/-- End-to-end 6-register CVRP AOA theorem (`main.tex:525, 769-778`):
for any depth $p$ and any feasibility-preserving mixer family `U_M` on `Encoding N`
(such as the Grover Mixer or Partialized Mixer), executing the full 6-register circuit
with `phaseSepUE` ($U_E^\dagger e^{-i\gamma H_{\mathcal{C}}} U_E$) and lifted `U_M`
starting from $|F\rangle|0_a 0_d 0_c 0_r\rangle$ yields the exact ideal depth-$p$ AOA state
tensored with zeroed ancillas $|0_a 0_d 0_c 0_r\rangle$. -/
theorem cvrpUE_aoaState_eq_embed {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (p : ℕ) (U_M : ℝ → Matrix.unitaryGroup (Encoding N) ℂ)
    (hM : ∀ β, PreservesFeasible (feasibleSet N) (U_M β : Matrix (Encoding N) (Encoding N) ℂ))
    (γ β : Fin p → ℝ) :
    aoaState p (phaseSepUE hN inst) (fun b ↦ liftToUE (U_M b))
      (embedZeroAncilla (uniformFeasibleState (feasibleSet N))) γ β =
    embedZeroAncilla
      (aoaState p (phaseSepDiag (encodingCost hN inst)) U_M
        (uniformFeasibleState (feasibleSet N)) γ β) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [aoaState]
    rw [ih (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)]
    have hsupp : SupportedIn (feasibleSet N)
        (aoaState p (phaseSepDiag (encodingCost hN inst)) U_M
          (uniformFeasibleState (feasibleSet N))
          (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)) :=
      aoaState_supportedIn p _ _ (fun _ ↦ phaseSepDiag_preserves_feasible _ _ _) hM
        (uniformFeasibleState_supportedIn _) _ _
    rw [phaseSepUE_embedZeroAncilla_of_supportedIn hN inst _ hsupp, liftToUE_embedZeroAncilla]

/-- End-to-end CVRP Grover-Mixer AOA corollary (`main.tex:702, 764-765, 890`):
the full 6-register CVRP solver with Grover Mixer preserves feasibility with
$r_{\mathrm{feas}} = 1$, uncomputes all ancillas back to `0`, and assigns identical
measurement probabilities to all feasible encodings having equal CVRP tour cost. -/
theorem cvrpUE_groverAOA_end_to_end {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (p : ℕ) (γ β : Fin p → ℝ) :
    let ideal := aoaState p (phaseSepDiag (encodingCost hN inst))
      (groverMixer (feasibleSet N)) (uniformFeasibleState (feasibleSet N)) γ β
    let full := aoaState p (phaseSepUE hN inst)
      (fun b ↦ liftToUE (groverMixer (feasibleSet N) b))
      (embedZeroAncilla (uniformFeasibleState (feasibleSet N))) γ β
    full = embedZeroAncilla ideal ∧
    feasibilityRatio (feasibleSet N) ideal = 1 ∧
    (∀ z₁ ∈ feasibleSet N, ∀ z₂ ∈ feasibleSet N,
      encodingCost hN inst z₁ = encodingCost hN inst z₂ →
      measureProb ideal {z₁} = measureProb ideal {z₂}) := by
  refine ⟨cvrpUE_aoaState_eq_embed hN inst p _ (fun _ ↦ groverMixer_preserves_feasible _ _) γ β,
    aoaState_feasibilityRatio_eq_one p _ _
      (fun _ ↦ phaseSepDiag_preserves_feasible _ _ _)
      (fun _ ↦ groverMixer_preserves_feasible _ _)
      (uniformFeasibleState_norm (feasibleSet_nonempty N))
      (uniformFeasibleState_supportedIn _) γ β,
    fun z₁ hz₁ z₂ hz₂ hC ↦
      groverAOA_equal_cost_equal_prob (feasibleSet_nonempty N)
        (encodingCost hN inst) p γ β hz₁ hz₂ hC⟩

end Papers.arxiv_2308_08785

end
