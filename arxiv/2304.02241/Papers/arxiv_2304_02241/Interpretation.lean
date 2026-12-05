module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Ting Lin, "A Note on Quantum Phase
   Estimation", arXiv:2304.02241, https://arxiv.org/abs/2304.02241. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02241.Reductions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Purified-View Interpretation of QPE, Tightness, and Non-Vacuity Witnesses

This module formalizes Section 4 of Yao-Ting Lin, *A Note on Quantum Phase Estimation*
(`arXiv:2304.02241`, `main.tex:1085-1133`), constructs the explicit `q`-query Cleve–Ekert–
Macchiavello–Mosca quantum phase estimation algorithm for `PD_N` (`0 ≤ q < N`), proves exact
tightness of Theorem 3.2, and supplies concrete non-degenerate intended-domain witnesses:

* **Explicit QPE / `PD_N` algorithm (`main.tex:1115-1132`)**: `qpeAlg τ N q hq` implements the
  4-step protocol (initial state `|0⟩|u⟩|0⟩_O|0̂⟩_C`, uniform superposition over `{0, …, q}` on `O`
  via `prefixQFT`, `q`-query controlled-add incrementing register `C` in the Fourier basis by `x`,
  and inverse QFT on `O`).
* **Purified final state & EPR factorization (`main.tex:1108-1130`)**:
  `qpeAlg_purifiedFinalState` and `qpeAlg_full_purifiedFinalState_eq_maxEntangled` (using Fact 4.1
  `maxEntangled_eq_sum_fourier`) show that at `q = N - 1` the `(O, C)` registers are prepared in
  the exact maximally entangled state `Cslib.Quantum.maxEntangled (ZMod N)`.
* **Exact tightness of Theorem 3.2**: `qpeAlg_pdSuccessProb` proves
  `pdSuccessProb N u hu (qpeAlg τ N q hq) (qpeInitState N u) = (q + 1) / N` for every `0 ≤ q < N`,
  yielding success probability `1` at `q = N - 1` (`qpeAlg_full_solvesPD_one`).
* **Intended-domain non-vacuity witnesses**: `witness_pd_two_qubits_nondegenerate`,
  `witness_repaired_reduction_nondegenerate`, and `witness_estimatesPhase_nondegenerate`.

## Main definitions

* `Papers.arxiv_2304_02241.qftInv`: inverse quantum Fourier transform `QFT†`.
* `Papers.arxiv_2304_02241.prefixQFT`: block-QFT unitary preparing uniform superposition on
  `{0, …, q} ⊆ ZMod N`.
* `Papers.arxiv_2304_02241.qpeInitState`: initial state `|0⟩_ctrl |u⟩_tgt |0⟩_O`.
* `Papers.arxiv_2304_02241.qpeAlg`: explicit `q`-query QPE algorithm for `PD_N` (`q < N`).

## Main results

* `Papers.arxiv_2304_02241.qpeAlg_purifiedFinalState`: exact purified final state.
* `Papers.arxiv_2304_02241.qpeAlg_full_purifiedFinalState_eq_maxEntangled`: EPR factorization at
  `q = N - 1` via Fact 4.1 (`fact:EPR`).
* `Papers.arxiv_2304_02241.qpeAlg_pdSuccessProb`: exact tightness `(q + 1) / N`.
* `Papers.arxiv_2304_02241.qpeAlg_full_solvesPD_one`: probability-`1` solution at `q = N - 1`.
-/

public section

namespace Papers.arxiv_2304_02241

open Matrix Finset Cslib.Quantum

section Unitaries

/-- Permutation unitary matrix `|x⟩ ↦ |e x⟩` for any permutation `e : Equiv.Perm α`. -/
private noncomputable def permMatrix {α : Type*} [DecidableEq α] (e : Equiv.Perm α) :
    Matrix α α ℂ :=
  Matrix.of fun p q => if e q = p then 1 else 0

private theorem permMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) : permMatrix e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext p₁ p₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permMatrix, Matrix.star_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm p₁)]
  · by_cases h : p₁ = p₂ <;> simp [h]
  · intro q _ hq
    have hne : e q ≠ p₁ := fun heq => hq (by rw [← heq, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- Unitary operator implementing a basis permutation `e : Equiv.Perm α`. -/
private noncomputable def permUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) : Matrix.unitaryGroup α ℂ :=
  ⟨permMatrix e, permMatrix_mem_unitaryGroup e⟩

private theorem applyUnitary_permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (ψ : EuclideanSpace ℂ α) (p : α) :
    (applyUnitary (permUnitary e) ψ).ofLp p = ψ.ofLp (e.symm p) := by
  rw [applyUnitary_apply, mulVec, dotProduct]
  simp only [permUnitary, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm p)]
  · simp
  · intro q _ hq
    have hne : e q ≠ p := fun heq => hq (by rw [← heq, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- Involutive permutation on `(Bool × τ) × ZMod N` flipping the control qubit iff `j < x.val`. -/
private def togglePerm (τ : Type*) (N : ℕ) (j : ℕ) :
    Equiv.Perm ((Bool × τ) × ZMod N) where
  toFun p := ((if j < p.2.val then !p.1.1 else p.1.1, p.1.2), p.2)
  invFun p := ((if j < p.2.val then !p.1.1 else p.1.1, p.1.2), p.2)
  left_inv p := by
    rcases p with ⟨⟨b, t⟩, x⟩
    by_cases h : j < x.val <;> simp [h]
  right_inv p := by
    rcases p with ⟨⟨b, t⟩, x⟩
    by_cases h : j < x.val <;> simp [h]

/-- Unitary toggling the query control qubit conditioned on `j < x.val` on register `O`. -/
private noncomputable def ctrlToggle (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) [NeZero N]
    (j : ℕ) : Matrix.unitaryGroup ((Bool × τ) × ZMod N) ℂ :=
  permUnitary (togglePerm τ N j)

private theorem applyUnitary_ctrlToggle_prodState {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] (j : ℕ) (b : Bool) (u : EuclideanSpace ℂ τ) (x : ZMod N) :
    applyUnitary (ctrlToggle τ N j) (prodState (prodState (ket b) u) (ket x)) =
      prodState (prodState (ket (if j < x.val then !b else b)) u) (ket x) := by
  ext ⟨⟨b', t'⟩, x'⟩
  rw [ctrlToggle, applyUnitary_permUnitary_apply]
  simp only [togglePerm, Equiv.coe_fn_symm_mk, prodState_apply, ket_apply]
  by_cases hx : x' = x
  · subst hx
    by_cases hj : j < x'.val <;> cases b <;> cases b' <;> simp [hj]
  · simp [hx]

/-- The inverse quantum Fourier transform `QFT†` over `ZMod N`. -/
noncomputable def qftInv (N : ℕ) [NeZero N] : Matrix.unitaryGroup (ZMod N) ℂ :=
  (qft N)⁻¹

/-- `QFT† |y⟩ = |-ŷ⟩` as a unitary action on `EuclideanSpace ℂ (ZMod N)`. -/
theorem applyUnitary_qftInv_ket (N : ℕ) [NeZero N] (y : ZMod N) :
    applyUnitary (qftInv N) (ket y) = fourierKetConj N y := by
  ext y'
  rw [applyUnitary_apply, qftInv]
  have hcoe : (((qft N)⁻¹ : Matrix.unitaryGroup (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ) =
      (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ := by
    calc (((qft N)⁻¹ : Matrix.unitaryGroup (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ)
        = (((qft N)⁻¹ : Matrix.unitaryGroup (ZMod N) ℂ) : Matrix (ZMod N) (ZMod N) ℂ) *
            ((qft N : Matrix (ZMod N) (ZMod N) ℂ) * (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ) := by
          rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp (qft N).2, mul_one]
      _ = ((((qft N)⁻¹ * qft N : Matrix.unitaryGroup (ZMod N) ℂ) :
            Matrix (ZMod N) (ZMod N) ℂ)) * (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ := by
          rw [← Matrix.mul_assoc, Submonoid.coe_mul]
      _ = (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ := by
          rw [inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rw [hcoe, qft_conjTranspose_mulVec_ket]

/-- Block-QFT matrix acting as `QFT_{q+1}` on `{x : ZMod N | x.val < q + 1}` and as the identity on
its complement `{x : ZMod N | q + 1 ≤ x.val}`. -/
private noncomputable def prefixQFTMatrix (N : ℕ) (q : ℕ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun x y =>
    if x.val < q + 1 ∧ y.val < q + 1 then
      (qft (q + 1) : Matrix (ZMod (q + 1)) (ZMod (q + 1)) ℂ)
        (x.val : ZMod (q + 1)) (y.val : ZMod (q + 1))
    else if x = y ∧ q + 1 ≤ x.val then 1
    else 0

private theorem prefixQFTMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] (q : ℕ) (hq : q < N) :
    prefixQFTMatrix N q ∈ Matrix.unitaryGroup (ZMod N) ℂ := by
  have hqN : q + 1 ≤ N := hq
  rw [Matrix.mem_unitaryGroup_iff]
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [prefixQFTMatrix, Matrix.star_apply, Matrix.of_apply]
  by_cases hx : x.val < q + 1
  · by_cases hz : z.val < q + 1
    · have hsum_filt :
          ∑ y : ZMod N,
              (if x.val < q + 1 ∧ y.val < q + 1 then
                (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) (y.val : ZMod (q + 1))
              else if x = y ∧ q + 1 ≤ x.val then 1 else 0) *
              star (if z.val < q + 1 ∧ y.val < q + 1 then
                (qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1)) (y.val : ZMod (q + 1))
              else if z = y ∧ q + 1 ≤ z.val then 1 else 0) =
            ∑ i : Fin (q + 1),
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) (i.val : ZMod (q + 1)) *
                star ((qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1))
                  (i.val : ZMod (q + 1))) := by
        have hsub : ∀ y : ZMod N,
            (if x.val < q + 1 ∧ y.val < q + 1 then
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) (y.val : ZMod (q + 1))
            else if x = y ∧ q + 1 ≤ x.val then 1 else 0) *
            star (if z.val < q + 1 ∧ y.val < q + 1 then
              (qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1)) (y.val : ZMod (q + 1))
            else if z = y ∧ q + 1 ≤ z.val then 1 else 0) =
            if y.val < q + 1 then
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) (y.val : ZMod (q + 1)) *
                star ((qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1)) (y.val : ZMod (q + 1)))
            else 0 := fun y => by
          by_cases hy : y.val < q + 1 <;> simp [hx, hz, hy, not_le_of_gt hx, not_le_of_gt hz]
        rw [Finset.sum_congr rfl fun y _ => hsub y, ← Finset.sum_filter]
        refine Finset.sum_bij (fun y hy => (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin (q + 1)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro y₁ _ y₂ _ heq
          exact ZMod.val_injective N (congrArg Fin.val heq)
        · intro i _
          refine ⟨(i.val : ZMod N), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqN)]
            exact i.isLt
          · ext
            exact ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqN)
      rw [hsum_filt]
      have hqft_u := Matrix.mem_unitaryGroup_iff.mp (qft (q + 1)).2
      have h1 := congrFun (congrFun hqft_u (x.val : ZMod (q + 1))) (z.val : ZMod (q + 1))
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have hfin_eq :
          ∑ i : Fin (q + 1),
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) (i.val : ZMod (q + 1)) *
                star ((qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1))
                  (i.val : ZMod (q + 1))) =
            ∑ w : ZMod (q + 1),
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) w *
                star ((qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1)) w) := by
        refine Finset.sum_bij (fun i _ => (i.val : ZMod (q + 1)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro i₁ _ i₂ _ h
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hv
          exact Fin.ext hv
        · intro w _
          exact ⟨⟨w.val, ZMod.val_lt w⟩, Finset.mem_univ _, ZMod.natCast_zmod_val w⟩
      rw [hfin_eq]
      have h1' :
          ∑ w : ZMod (q + 1),
              (qft (q + 1) : Matrix _ _ ℂ) (x.val : ZMod (q + 1)) w *
                star ((qft (q + 1) : Matrix _ _ ℂ) (z.val : ZMod (q + 1)) w) =
            if (x.val : ZMod (q + 1)) = (z.val : ZMod (q + 1)) then 1 else 0 := by
        simpa [Matrix.star_apply] using h1
      rw [h1']
      have hiff : ((x.val : ZMod (q + 1)) = (z.val : ZMod (q + 1))) ↔ x = z := by
        constructor
        · intro heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hz] at hv
          exact ZMod.val_injective N hv
        · intro heq
          rw [heq]
      exact if_congr hiff rfl rfl
    · have hne : x ≠ z := fun h => hz (h ▸ hx)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y.val < q + 1
      · have hzy : z ≠ y := fun h => hz (h ▸ hy)
        simp [hz, hy, hzy]
      · simp [hx, hy, not_le_of_gt hx]
  · have hge : q + 1 ≤ x.val := le_of_not_gt hx
    by_cases hz : z.val < q + 1
    · have hne : x ≠ z := fun h => hx (h ▸ hz)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y.val < q + 1
      · have hxy : x ≠ y := fun h => hx (h ▸ hy)
        simp [hx, hy, hxy]
      · simp [hz, hy, not_le_of_gt hz]
    · have hgez : q + 1 ≤ z.val := le_of_not_gt hz
      rw [Finset.sum_eq_single x]
      · by_cases hxz : x = z
        · subst hxz
          simp [hx, hge]
        · simp [hx, hz, hge, hgez, Ne.symm hxz, hxz]
      · intro y _ hy
        simp [hx, Ne.symm hy]
      · simp

/-- Unitary `prefixQFT N q hq` on `ZMod N` acting as `QFT_{q+1}` on `{0, …, q}` and as the
identity on `{q + 1, …, N - 1}`; maps `|0⟩` to `(q + 1)⁻¹/² ∑_{i=0}^q |i⟩`. -/
noncomputable def prefixQFT (N : ℕ) [NeZero N] (q : ℕ) (hq : q < N) :
    Matrix.unitaryGroup (ZMod N) ℂ :=
  ⟨prefixQFTMatrix N q, prefixQFTMatrix_mem_unitaryGroup N q hq⟩

/-- `prefixQFT N q hq` maps `|0⟩` to the uniform superposition `(q + 1)⁻¹/² ∑_{i=0}^q |i⟩`. -/
theorem applyUnitary_prefixQFT_ket_zero (N : ℕ) [NeZero N] (q : ℕ) (hq : q < N) :
    applyUnitary (prefixQFT N q hq) (ket (0 : ZMod N)) =
      (((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) • ∑ i : Fin (q + 1), ket (i.val : ZMod N) := by
  have hqN : q + 1 ≤ N := hq
  ext x
  rw [applyUnitary_apply, mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    prefixQFT, prefixQFTMatrix, Matrix.of_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  have h0val : (0 : ZMod N).val = 0 := ZMod.val_zero
  by_cases hx : x.val < q + 1
  · simp only [hx, h0val, Nat.zero_lt_succ, and_self, ↓reduceIte]
    rw [Cslib.Quantum.qft_apply]
    simp only [Nat.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one]
    have hsum : (∑ i : Fin (q + 1), (if x = (i.val : ZMod N) then (1 : ℂ) else 0)) = 1 := by
      rw [Finset.sum_eq_single (⟨x.val, hx⟩ : Fin (q + 1))]
      · simp
      · intro i _ hi
        have hne : x ≠ (i.val : ZMod N) := by
          intro heq
          apply hi
          ext
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqN)] at hv
          exact hv.symm
        simp [hne]
      · simp
    rw [hsum, mul_one]
    push_cast
    rfl
  · have hge : q + 1 ≤ x.val := le_of_not_gt hx
    have hne0 : x ≠ 0 := by
      intro h0
      subst h0
      rw [h0val] at hge
      omega
    simp only [hx, false_and, ↓reduceIte, hne0]
    symm
    have hsum : (∑ i : Fin (q + 1), (if x = (i.val : ZMod N) then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : x ≠ (i.val : ZMod N) := by
        intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hqN)] at hv
        omega
      simp [hne]
    rw [hsum, mul_zero]

end Unitaries

section QPEAlgorithm

/-- Initial state `|0⟩_ctrl ⊗ |u⟩_tgt ⊗ |0⟩_O` of the Section 4 QPE algorithm
(`main.tex:1116`). -/
noncomputable def qpeInitState {τ : Type*} (N : ℕ) (u : EuclideanSpace ℂ τ) :
    EuclideanSpace ℂ ((Bool × τ) × ZMod N) :=
  prodState (prodState (ket false) u) (ket (0 : ZMod N))

/-- `qpeInitState N u` is a unit vector whenever `‖u‖ = 1`. -/
theorem norm_qpeInitState {τ : Type*} [Fintype τ] (N : ℕ) [NeZero N] {u : EuclideanSpace ℂ τ}
    (hu : ‖u‖ = 1) :
    ‖qpeInitState N u‖ = 1 := by
  rw [qpeInitState, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_prodState,
    Cslib.Quantum.norm_ket, Cslib.Quantum.norm_ket, hu, one_mul, mul_one]

/-- The `q`-query Cleve–Ekert–Macchiavello–Mosca QPE algorithm for `PD_N` (`0 ≤ q < N`,
Section 4, `main.tex:1115-1132`):
1. Prepare `(q + 1)⁻¹/² ∑_{x=0}^q |x⟩_O` on the output register `O = ZMod N` (equal to the full
   uniform superposition over `[N]` when `q = N - 1`).
2. Implement the controlled-add `∑_{x=0}^q |x⟩⟨x|_O ⊗ (c-U)^x` in `q` queries using control
   toggles conditioned on `j < x.val` for `j = 0, …, q - 1`.
3. Apply `QFT†` on register `O` and measure `O` in the computational basis. -/
noncomputable def qpeAlg (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ) [NeZero N] (q : ℕ)
    (hq : q < N) : OracleQuantumAlgorithm τ (ZMod N) (ZMod N) q where
  unitaries := fun i =>
    if q = 0 then
      Cslib.Quantum.onSecond (ι := Bool × τ) (qftInv N)
    else if i.val = 0 then
      ctrlToggle τ N 0 * Cslib.Quantum.onSecond (ι := Bool × τ) (prefixQFT N q hq)
    else if i.val = q then
      Cslib.Quantum.onSecond (ι := Bool × τ) (qftInv N) * ctrlToggle τ N (q - 1)
    else
      ctrlToggle τ N i.val * ctrlToggle τ N (i.val - 1)
  readout := fun p => p.2

/-- Loop invariant for the controlled-add stage of `qpeAlg` when `q ≥ 1` and `k < q`:
after `k` queries, the purified state is
`(q + 1)⁻¹/² ∑_{i : Fin (q + 1)} |decide (k < i.val)⟩ |u⟩ |i⟩_O |min(i.val, k)̂⟩_C`. -/
private theorem qpeAlg_purifiedEvalAt_lt {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] {q : ℕ} (hq : q < N) (hqpos : 0 < q)
    (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (k : ℕ) (hk : k < q) :
    purifiedEvalAt N u hu (qpeAlg τ N q hq) (qpeInitState N u) k (le_of_lt hk) =
      (((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin (q + 1),
          prodState
            (prodState (prodState (ket (decide (k < i.val))) u) (ket (i.val : ZMod N)))
            (fourierKet N ((min i.val k : ℕ) : ZMod N)) := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hqpos
  induction k with
  | zero =>
    rw [purifiedEvalAt_eq_evalAt, evalAt_zero, purifiedInitState_eq_prodState,
      applyUnitary_onFirst_prodState]
    have hA0 : (qpeAlg τ N q hq).unitaries ⟨0, Nat.zero_lt_succ q⟩ =
        ctrlToggle τ N 0 * Cslib.Quantum.onSecond (ι := Bool × τ) (prefixQFT N q hq) := by
      simp [qpeAlg, hq0]
    rw [hA0, applyUnitary_mul, qpeInitState, applyUnitary_onSecond_prodState,
      applyUnitary_prefixQFT_ket_zero]
    have hprod_sum :
        prodState (prodState (ket false) u)
          ((((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) • ∑ i : Fin (q + 1), ket (i.val : ZMod N)) =
        (((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) •
          ∑ i : Fin (q + 1), prodState (prodState (ket false) u) (ket (i.val : ZMod N)) := by
      ext ⟨⟨b, t⟩, x⟩
      simp only [prodState_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hprod_sum, applyUnitary_smul, applyUnitary_sum, Cslib.Quantum.prodState_smul_left]
    congr 1
    have hsum_prod :
        prodState
          (∑ i : Fin (q + 1),
            applyUnitary (ctrlToggle τ N 0)
              (prodState (prodState (ket false) u) (ket (i.val : ZMod N))))
          (fourierKet N 0) =
        ∑ i : Fin (q + 1),
          prodState
            (applyUnitary (ctrlToggle τ N 0)
              (prodState (prodState (ket false) u) (ket (i.val : ZMod N))))
            (fourierKet N 0) := by
      ext ⟨a, y⟩
      simp [prodState_apply, WithLp.ofLp_sum, Finset.sum_mul]
    rw [hsum_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [applyUnitary_ctrlToggle_prodState]
    have hval : ((i.val : ZMod N)).val = i.val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hq)
    rw [hval]
    by_cases hi : 0 < i.val <;> simp [hi]
  | succ k ih =>
    have hkle : k < q := Nat.lt_of_succ_lt hk
    rw [purifiedEvalAt_eq_evalAt, evalAt_succ, ← purifiedEvalAt_eq_evalAt]
    rw [ih hkle, applyUnitary_smul, applyUnitary_sum, applyUnitary_smul, applyUnitary_sum]
    congr 1
    have hAk : (qpeAlg τ N q hq).unitaries ⟨k + 1, Nat.lt_succ_of_le (le_of_lt hk)⟩ =
        ctrlToggle τ N (k + 1) * ctrlToggle τ N k := by
      simp [qpeAlg, hq0, Nat.ne_of_lt hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : ((i.val : ZMod N)).val = i.val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hq)
    by_cases hki : k < i.val
    · have hmin1 : min i.val k = k := Nat.min_eq_right (le_of_lt hki)
      have hmin2 : min i.val (k + 1) = k + 1 := Nat.min_eq_right hki
      simp only [hki, decide_true, hmin1, hmin2]
      rw [coherentOracle_apply_one_eigen, applyUnitary_onFirst_prodState, hAk, applyUnitary_mul,
        applyUnitary_ctrlToggle_prodState, applyUnitary_ctrlToggle_prodState, hval]
      simp only [hki, ↓reduceIte, Bool.not_true, Nat.cast_add, Nat.cast_one]
      by_cases hk1 : k + 1 < i.val <;> simp [hk1]
    · have hle : i.val ≤ k := le_of_not_gt hki
      have hmin1 : min i.val k = i.val := Nat.min_eq_left hle
      have hmin2 : min i.val (k + 1) = i.val := Nat.min_eq_left (Nat.le_succ_of_le hle)
      have hnot1 : ¬ (k + 1 < i.val) := by omega
      simp only [hki, decide_false, hmin1, hmin2, hnot1]
      rw [coherentOracle_apply_zero, applyUnitary_onFirst_prodState, hAk, applyUnitary_mul,
        applyUnitary_ctrlToggle_prodState, applyUnitary_ctrlToggle_prodState, hval]
      simp [hki, hnot1]

/-- **Purified final state of the Section 4 QPE algorithm (`main.tex:1129`)**:
for any `0 ≤ q < N`, the purified final state of `qpeAlg τ N q hq` is
`(q + 1)⁻¹/² ∑_{i=0}^q |0⟩_ctrl |u⟩_tgt |-î⟩_O |î⟩_C`. -/
theorem qpeAlg_purifiedFinalState {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] (q : ℕ) (hq : q < N) (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    purifiedFinalState N u hu (qpeAlg τ N q hq) (qpeInitState N u) =
      (((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) •
        ∑ i : Fin (q + 1),
          prodState
            (prodState (prodState (ket false) u) (fourierKetConj N (i.val : ZMod N)))
            (fourierKet N (i.val : ZMod N)) := by
  cases q with
  | zero =>
    rw [purifiedFinalState_eq_evalAt, purifiedEvalAt_eq_evalAt, evalAt_zero,
      purifiedInitState_eq_prodState, applyUnitary_onFirst_prodState]
    have hA0 : (qpeAlg τ N 0 hq).unitaries ⟨0, Nat.zero_lt_succ 0⟩ =
        Cslib.Quantum.onSecond (ι := Bool × τ) (qftInv N) := by
      simp [qpeAlg]
    rw [hA0, qpeInitState, applyUnitary_onSecond_prodState, applyUnitary_qftInv_ket]
    simp
  | succ m =>
    have hqpos : 0 < m + 1 := Nat.zero_lt_succ m
    rw [purifiedFinalState_eq_evalAt, purifiedEvalAt_eq_evalAt, evalAt_succ,
      ← purifiedEvalAt_eq_evalAt]
    rw [qpeAlg_purifiedEvalAt_lt N hq hqpos u hu m (Nat.lt_succ_self m),
      applyUnitary_smul, applyUnitary_sum, applyUnitary_smul, applyUnitary_sum]
    congr 1
    have hAq : (qpeAlg τ N (m + 1) hq).unitaries ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
        Cslib.Quantum.onSecond (ι := Bool × τ) (qftInv N) * ctrlToggle τ N m := by
      simp [qpeAlg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : ((i.val : ZMod N)).val = i.val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hq)
    by_cases hmi : m < i.val
    · have hi_eq : i.val = m + 1 := by omega
      have hmin : min i.val m = m := Nat.min_eq_right (le_of_lt hmi)
      simp only [hmi, decide_true, hmin]
      rw [coherentOracle_apply_one_eigen, applyUnitary_onFirst_prodState, hAq, applyUnitary_mul,
        applyUnitary_ctrlToggle_prodState, hval]
      simp only [hmi, ↓reduceIte, Bool.not_true]
      rw [applyUnitary_onSecond_prodState, applyUnitary_qftInv_ket, hi_eq]
      push_cast
      rfl
    · have hle : i.val ≤ m := le_of_not_gt hmi
      have hmin : min i.val m = i.val := Nat.min_eq_left hle
      simp only [hmi, decide_false, hmin]
      rw [coherentOracle_apply_zero, applyUnitary_onFirst_prodState, hAq, applyUnitary_mul,
        applyUnitary_ctrlToggle_prodState, hval]
      simp only [hmi, ↓reduceIte]
      rw [applyUnitary_onSecond_prodState, applyUnitary_qftInv_ket]

/-- **Section 4 EPR factorization (`main.tex:1108-1130`, via Fact 4.1 `fact:EPR`)**:
at `q = N - 1`, the purified final state of `qpeAlg` factors as
`|0⟩_ctrl |u⟩_tgt ⊗ |Ψ⟩_{OC}`, where `|Ψ⟩_{OC} = Cslib.Quantum.maxEntangled (ZMod N)` is the
high-dimensional maximally entangled state `(√N)⁻¹ ∑_{y ∈ [N]} |y⟩_O |y⟩_C`. -/
theorem qpeAlg_full_purifiedFinalState_eq_maxEntangled {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) (b : Bool) (t : τ)
    (y z : ZMod N) :
    (purifiedFinalState N u hu
        (qpeAlg τ N (N - 1) (Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one))
        (qpeInitState N u)).ofLp (((b, t), y), z) =
      (prodState (ket false) u).ofLp (b, t) *
        (Cslib.Quantum.maxEntangled (ZMod N)).ofLp (y, z) := by
  have hq : N - 1 < N := Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel NeZero.one_le
  rw [qpeAlg_purifiedFinalState N (N - 1) hq u hu, maxEntangled_eq_sum_fourier]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, prodState_apply,
    smul_eq_mul]
  have hsum :
      ∑ i : Fin (N - 1 + 1),
          (ket false).ofLp b * u.ofLp t * (fourierKetConj N (i.val : ZMod N)).ofLp y *
            (fourierKet N (i.val : ZMod N)).ofLp z =
        (ket false).ofLp b * u.ofLp t *
          ∑ x : ZMod N, (fourierKetConj N x).ofLp y * (fourierKet N x).ofLp z := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => (i.val : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : i₁.val < N),
        ZMod.val_natCast_of_lt (by omega : i₂.val < N)] at hv
      exact Fin.ext hv
    · intro x _
      exact ⟨⟨x.val, by have := ZMod.val_lt x; omega⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩
    · intro i _
      ring
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN1
  rw [hcast]
  have hsum' :
      ∑ i : Fin (N - 1 + 1),
          (ket false).ofLp b * u.ofLp t * (fourierKetConj N (i.val : ZMod N)).ofLp y *
            (fourierKet N (i.val : ZMod N)).ofLp z =
        (ket false).ofLp b * u.ofLp t *
          ∑ x : ZMod N, (fourierKetConj N x).ofLp y * (fourierKet N x).ofLp z := hsum
  rw [hsum']
  ring

/-- **Exact tightness of Theorem 3.2 (`thm:main`)**: for every `N ≥ 1` and every `0 ≤ q < N`,
`qpeAlg τ N q hq` achieves success probability **exactly** `(q + 1) / N` in `PD_N`. -/
theorem qpeAlg_pdSuccessProb {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] (q : ℕ) (hq : q < N) (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    pdSuccessProb N u hu (qpeAlg τ N q hq) (qpeInitState N u) = ((q : ℝ) + 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  rw [pdSuccessProb_eq_purified, qpeAlg_purifiedFinalState N q hq u hu]
  set Ψ := (((Real.sqrt (q + 1))⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin (q + 1),
      prodState
        (prodState (prodState (ket false) u) (fourierKetConj N (i.val : ZMod N)))
        (fourierKet N (i.val : ZMod N))
  have hdiag : ∀ (b : Bool) (t : τ) (y : ZMod N),
      Ψ.ofLp (((b, t), y), y) =
        (if b = false then u.ofLp t else 0) * ((((Real.sqrt (q + 1)) : ℝ) : ℂ) / (N : ℂ)) := by
    intro b t y
    simp only [Ψ, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
      prodState_apply, ket_apply, smul_eq_mul]
    have hprod : ∀ i : Fin (q + 1),
        (fourierKetConj N (i.val : ZMod N)).ofLp y * (fourierKet N (i.val : ZMod N)).ofLp y =
          (N : ℂ)⁻¹ := fun i => by
      rw [fourierKetConj_apply_stdAddChar, fourierKet_apply, mul_mul_mul_comm,
        Cslib.Quantum.sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one, mul_one]
    have hterm : ∀ i : Fin (q + 1),
        (if b = false then (1 : ℂ) else 0) * u.ofLp t *
            (fourierKetConj N (i.val : ZMod N)).ofLp y *
            (fourierKet N (i.val : ZMod N)).ofLp y =
          (if b = false then u.ofLp t else 0) * (N : ℂ)⁻¹ := fun i => by
      rw [mul_assoc ((if b = false then (1 : ℂ) else 0) * u.ofLp t), hprod i]
      by_cases hb : b = false <;> simp [hb]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_cancel :
        (((Real.sqrt ((q : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (((q : ℝ) + 1 : ℝ) : ℂ) =
          ((Real.sqrt ((q : ℝ) + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hsq : Real.sqrt ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) = (q : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      calc (Real.sqrt ((q : ℝ) + 1))⁻¹ * ((q : ℝ) + 1)
          = (Real.sqrt ((q : ℝ) + 1))⁻¹ *
              (Real.sqrt ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1)) := by rw [hsq]
        _ = ((Real.sqrt ((q : ℝ) + 1))⁻¹ * Real.sqrt ((q : ℝ) + 1)) *
              Real.sqrt ((q : ℝ) + 1) := by rw [mul_assoc]
        _ = Real.sqrt ((q : ℝ) + 1) := by
              rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hqpos), one_mul]
    have hqcast : ((q + 1 : ℕ) : ℂ) = (((q : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hqcast]
    calc (((Real.sqrt ((q : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          ((((q : ℝ) + 1 : ℝ) : ℂ) * ((if b = false then u.ofLp t else 0) * (N : ℂ)⁻¹))
        = (if b = false then u.ofLp t else 0) *
            (((((Real.sqrt ((q : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (((q : ℝ) + 1 : ℝ) : ℂ)) * (N : ℂ)⁻¹) := by
            ring
      _ = (if b = false then u.ofLp t else 0) * ((((Real.sqrt (q + 1)) : ℝ) : ℂ) / (N : ℂ)) := by
            rw [hsqrt_cancel, div_eq_mul_inv]
  have hy_norm : ∀ y : ZMod N,
      ‖jointProj (qpeAlg τ N q hq).readout y Ψ‖ ^ 2 = ((q : ℝ) + 1) / ((N : ℝ) ^ 2) := fun y => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ a : (Bool × τ) × ZMod N,
        ∑ z : ZMod N, ‖(jointProj (qpeAlg τ N q hq).readout y Ψ).ofLp (a, z)‖ ^ 2 =
          if a.2 = y then ‖Ψ.ofLp (a, y)‖ ^ 2 else 0 := fun a => by
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [jointProj_apply, hz]) (by simp)]
      simp only [jointProj_apply, and_true, qpeAlg]
      by_cases ha : a.2 = y <;> simp [ha]
    rw [Finset.sum_congr rfl fun a _ => hinner a, Fintype.sum_prod_type]
    have hdrop : ∀ p : Bool × τ,
        ∑ x : ZMod N, (if x = y then ‖Ψ.ofLp ((p, x), y)‖ ^ 2 else 0) = ‖Ψ.ofLp ((p, y), y)‖ ^ 2 :=
      fun p => by
        rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
        simp
    rw [Finset.sum_congr rfl fun p _ => hdrop p, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∑ t : τ, ‖Ψ.ofLp (((true, t), y), y)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [hdiag true t y]
      simp
    have hfalse : ∑ t : τ, ‖Ψ.ofLp (((false, t), y), y)‖ ^ 2 = ((q : ℝ) + 1) / ((N : ℝ) ^ 2) := by
      have hterm : ∀ t : τ,
          ‖Ψ.ofLp (((false, t), y), y)‖ ^ 2 =
            ‖u.ofLp t‖ ^ 2 * (((q : ℝ) + 1) / ((N : ℝ) ^ 2)) :=
        fun t => by
          rw [hdiag false t y]
          simp only [↓reduceIte, norm_mul, mul_pow, norm_div, Complex.norm_real,
            Complex.norm_natCast, Real.norm_eq_abs, sq_abs, div_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
      rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq,
        hu, one_pow, one_mul]
    rw [htrue, hfalse, zero_add]
  rw [Finset.sum_congr rfl fun y _ => hy_norm y, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  field_simp [ne_of_gt hNpos]

/-- **Section 4 probability-`1` solver (`main.tex:1107-1132`)**: with `q = N - 1` queries,
`qpeAlg` solves `PD_N` with probability `1`. -/
theorem qpeAlg_full_solvesPD_one {τ : Type*} [Fintype τ] [DecidableEq τ]
    (N : ℕ) [NeZero N] (u : EuclideanSpace ℂ τ) (hu : ‖u‖ = 1) :
    SolvesPD N u hu (qpeAlg τ N (N - 1) (Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one))
      (qpeInitState N u) 1 := by
  have hq : N - 1 < N := Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one
  rw [solvesPD_iff, qpeAlg_pdSuccessProb N (N - 1) hq u hu]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel NeZero.one_le
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hN1, div_self hNne]

end QPEAlgorithm

section NonVacuityWitnesses

/-- Non-degenerate intended-domain witness for `PD_N` and Theorem 3.2 tightness on a 2-qubit space
(`τ = Fin 2 → Bool`, `N = 4`, `q = 2`) with an entangled Bell eigenstate `(|00⟩ + |11⟩) / √2`:
`qpeAlg` achieves exact success probability `3 / 4` (strictly between `0` and `1`). -/
theorem witness_pd_two_qubits_nondegenerate :
    ∃ (u : EuclideanSpace ℂ (Fin 2 → Bool)) (hu : ‖u‖ = 1)
      (alg : OracleQuantumAlgorithm (Fin 2 → Bool) (ZMod 4) (ZMod 4) 2)
      (φ₀ : EuclideanSpace ℂ ((Bool × (Fin 2 → Bool)) × ZMod 4)),
      ‖φ₀‖ = 1 ∧ pdSuccessProb 4 u hu alg φ₀ = 3 / 4 ∧ SolvesPD 4 u hu alg φ₀ (3 / 4) := by
  let e00 : Fin 2 → Bool := fun _ => false
  let e11 : Fin 2 → Bool := fun _ => true
  let u : EuclideanSpace ℂ (Fin 2 → Bool) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket e00 + ket e11)
  have hne : e00 ≠ e11 := fun h => Bool.false_ne_true (congrFun h 0)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ x : Fin 2 → Bool,
          ‖u.ofLp x‖ ^ 2 = if x = e00 ∨ x = e11 then (1 / 2 : ℝ) else 0 := fun x => by
        simp only [u, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
          smul_eq_mul]
        by_cases h0 : x = e00
        · subst h0
          simp [hne, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        · by_cases h1 : x = e11
          · subst h1
            simp [Ne.symm hne, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          · simp [h0, h1]
      rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x : Fin 2 → Bool => x = e00 ∨ x = e11) =
          {e00, e11} := by
        ext x
        simp
      rw [hfilt, Finset.sum_pair hne]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  refine ⟨u, hu, qpeAlg (Fin 2 → Bool) 4 2 (by omega), qpeInitState 4 u,
    norm_qpeInitState 4 hu, ?_, ?_⟩
  · rw [qpeAlg_pdSuccessProb 4 2 (by omega) u hu]
    norm_num
  · rw [solvesPD_iff, qpeAlg_pdSuccessProb 4 2 (by omega) u hu]
    norm_num

/-- Non-degenerate intended-domain witness for repaired Lemma 2.7 (`solvesPD_of_avgEstimatesPhase`)
on `τ = Fin 1 → Bool`, `N = 3`, `ε = 1 / 8 < 1 / 6`, `q = 2`, `p = 1`: scaling the `qpeAlg` output
to `y.val / 3` achieves `(1 / 8, 1)`-average phase estimation under `uniformPhaseDist 3 u hu` and
rounds back via `roundPhase 3` to `1`-solve `PD_3`. -/
theorem witness_repaired_reduction_nondegenerate :
    ∃ (u : EuclideanSpace ℂ (Fin 1 → Bool)) (hu : ‖u‖ = 1)
      (alg : OracleQuantumAlgorithm (Fin 1 → Bool) (ZMod 3) ℝ 2)
      (φ₀ : EuclideanSpace ℂ ((Bool × (Fin 1 → Bool)) × ZMod 3))
      (hφ₀ : ‖φ₀‖ = 1),
      (1 / 8 : ℝ) < 1 / (2 * (3 : ℝ)) ∧
      AvgEstimatesPhase (uniformPhaseDist 3 u hu) u alg φ₀ hφ₀ (1 / 8) 1 ∧
      SolvesPD 3 u hu (alg.mapReadout (roundPhase 3)) φ₀ 1 := by
  let u : EuclideanSpace ℂ (Fin 1 → Bool) := ket (fun _ => false)
  have hu : ‖u‖ = 1 := Cslib.Quantum.norm_ket _
  let base := qpeAlg (Fin 1 → Bool) 3 2 (by omega)
  let alg : OracleQuantumAlgorithm (Fin 1 → Bool) (ZMod 3) ℝ 2 :=
    base.mapReadout (fun y : ZMod 3 => (y.val : ℝ) / 3)
  let φ₀ := qpeInitState 3 u
  have hφ₀ : ‖φ₀‖ = 1 := norm_qpeInitState 3 hu
  have hε : (1 / 8 : ℝ) < 1 / (2 * (3 : ℝ)) := by norm_num
  have havg : AvgEstimatesPhase (uniformPhaseDist 3 u hu) u alg φ₀ hφ₀ (1 / 8) 1 := by
    rw [avgEstimatesPhase_iff, avgEstProb_uniformPhaseDist]
    have hge : pdSuccessProb 3 u hu base φ₀ ≤
        ((3 : ℕ) : ℝ)⁻¹ *
          ∑ y : ZMod 3,
            alg.probEvent (phaseUnitary 3 u hu y) φ₀
              (fun est => |est - (y.val : ℝ) / ((3 : ℕ) : ℝ)| ≤ 1 / 8) := by
      rw [pdSuccessProb_eq_avg]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
      rw [show alg = base.mapReadout (fun z : ZMod 3 => (z.val : ℝ) / 3) from rfl,
        base.mapReadout_probEvent]
      refine base.probEvent_mono _ _ fun z hz => ?_
      subst hz
      norm_num
    have h1 : pdSuccessProb 3 u hu base φ₀ = 1 := by
      have h := qpeAlg_pdSuccessProb (τ := Fin 1 → Bool) 3 2 (by omega) u hu
      norm_num at h
      exact h
    linarith
  refine ⟨u, hu, alg, φ₀, hφ₀, hε, havg,
    solvesPD_of_avgEstimatesPhase 3 u hu alg φ₀ hφ₀ hε havg⟩

/-- Non-degenerate intended-domain witness for `EstimatesPhase` on a 2-qubit space
(`τ = Fin 2 → Bool`, `q = 0`, `ε = 1 / 2`, `p = 1`): outputting `1 / 2` deterministically
approximates every phase `θ ∈ [0, 1)` within `1 / 2` with probability `1`. -/
theorem witness_estimatesPhase_nondegenerate :
    ∃ (alg : OracleQuantumAlgorithm (Fin 2 → Bool) Unit ℝ 0)
      (init : (u : EuclideanSpace ℂ (Fin 2 → Bool)) → ‖u‖ = 1 →
        EuclideanSpace ℂ ((Bool × (Fin 2 → Bool)) × Unit)),
      (∀ u hu, ‖init u hu‖ = 1) ∧ EstimatesPhase alg init (1 / 2) 1 := by
  let alg : OracleQuantumAlgorithm (Fin 2 → Bool) Unit ℝ 0 :=
    { unitaries := fun _ => 1
      readout := fun _ => (1 / 2 : ℝ) }
  let init : (u : EuclideanSpace ℂ (Fin 2 → Bool)) → ‖u‖ = 1 →
      EuclideanSpace ℂ ((Bool × (Fin 2 → Bool)) × Unit) :=
    fun u _ => prodState (prodState (ket false) u) (ket ())
  refine ⟨alg, init, ?_, ?_⟩
  · intro u hu
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket,
      Cslib.Quantum.norm_ket, hu, one_mul, mul_one]
  · rw [estimatesPhase_iff]
    intro U u θ h
    have hdist : |(1 / 2 : ℝ) - θ| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [h.phase_mem.1, h.phase_mem.2]
    have hprob : alg.probEvent U (init u h.norm_eq_one) (fun est => |est - θ| ≤ 1 / 2) = 1 := by
      refine alg.probEvent_eq_one_of_forall U (init u h.norm_eq_one) ?_ fun _ => hdist
      rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket,
        Cslib.Quantum.norm_ket, h.norm_eq_one, one_mul, mul_one]
    linarith

end NonVacuityWitnesses

end Papers.arxiv_2304_02241
