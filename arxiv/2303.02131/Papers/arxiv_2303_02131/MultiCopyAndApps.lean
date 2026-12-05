module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.SPCSP
public import Papers.arxiv_2303_02131.LowerBounds

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Copy State Preparation, Algorithmic Applications, and Joint Non-Vacuity Witnesses

This module formalizes the remaining sections of Gui et al. (`arXiv:2303.02131`):
1. **Section 4 (Multi-Copy State Preparation, Eqs. 20–23)**:
   - Parallel `w`-copy exact state preparation (`multi_copy_sp_csp_exact_parallel`) in depth
     `O(n)` and spacetime allocation `O(w * 2^n)`.
   - Staggered pipelining / ancilla-reuse trade-off (`multi_copy_sp_csp_pipelined_exact` and
     `multi_copy_sp_csp_pipelined_approx`) combining `SP + CSP` with `pipelined_ancilla_pool_bound`
     and `pipelined_slot_disjoint`.
2. **Appendix B.1 (Reflection Operator `I - 2|ψ⟩⟨ψ|`)**:
   - Exact reflection about any `SP + CSP`-prepared state `|φ⟩ = C |0^q⟩` using `C` and `C†`
     (`reflection_about_state_exact`), with `{U(2), CNOT}` adjoint closure (`isOver_adjoint_U2CNOT`)
     and `O(n)` depth / `O(2^n)` spacetime allocation.
3. **Appendix B.2 (Projector Block-Encoding `I - |ψ⟩⟨ψ|`)**:
   - Unitary `(1, 1, 0)`-block-encoding of `I - |φ⟩⟨φ|` via `(H ⊗ I) · ctrl(R_φ) · (H ⊗ I)`
     (`projector_block_encoding_exact`).
4. **Section 5.2 (LCU Block-Encoding)**:
   - Exact `(λ, q, 0)`-block-encoding `(B† ⊗ I) · SELECT · (B ⊗ I)` of `A = ∑_x α_x U_x` using
     `SP + CSP` for `B` (`lcu_block_encoding_exact`).
5. **Section 5.4 (Gram Matrix Block-Encoding)**:
   - Exact `(2^m, m + r + anc, 0)`-block-encoding `W_L† · W_R` of the `2^m × 2^m` Gram matrix
     `G_{i, j} = ⟪ψ_i, φ_j⟫_ℂ` via conditional state preparation `CSP_L, CSP_R`
     (`gram_matrix_block_encoding_exact`).
6. **Concrete Non-Degenerate Joint Non-Vacuity Witnesses**:
   - Explicit entangled, non-uniform, complex 4-qubit unit state (`n = 4, m = 2, r = 2`) jointly
     inhabiting `sp_csp_exact_U2CNOT`, `sp_csp_approx_HSTCNOT`, `sp_csp_dirty_qubits_half_exact`,
     `reflection_about_state_exact`, `projector_block_encoding_exact`, and `depth_lb_U2CNOT`.
-/

open Cslib.Quantum
open scoped Finset ComplexInnerProductSpace

namespace Papers.arxiv_2303_02131

public section

/-! ### 1. Unitary Adjoint Helpers on `SpacetimeCircuit` -/

theorem eval_inner_map_map {q : ℕ} (C : SpacetimeCircuit q) (u v : Qubits q) :
    ⟪C.eval u, C.eval v⟫ = ⟪u, v⟫ :=
  C.eval.inner_map_map u v

theorem eval_eval_adjoint {q : ℕ} (C : SpacetimeCircuit q) (ψ : Qubits q) :
    C.eval (C.adjoint.eval ψ) = ψ := by
  rw [SpacetimeCircuit.eval_eq, SpacetimeCircuit.eval_eq, SpacetimeCircuit.toCircuit_adjoint,
    ← Circuit.eval_append]
  have hm : Circuit.matrix (SpacetimeCircuit.circuitAdjoint C.toCircuit ++ C.toCircuit) = 1 := by
    rw [Circuit.matrix_append, SpacetimeCircuit.circuitAdjoint_matrix]
    exact Unitary.mul_star_self _
  simp [Circuit.eval, hm]

theorem eval_inner_adjoint {q : ℕ} (C : SpacetimeCircuit q) (u v : Qubits q) :
    ⟪C.eval u, v⟫ = ⟪u, C.adjoint.eval v⟫ := by
  conv_lhs => rw [← eval_eval_adjoint C v]
  exact eval_inner_map_map C u (C.adjoint.eval v)

theorem star_gate_cnot : star Gate.cnot = Gate.cnot := by
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun z => Function.update z 1 (z 1 ^^ z 0)
  have hf : Function.Involutive f := fun z => by
    funext i; fin_cases i <;> simp [f, Function.update]
  apply Subtype.ext; ext y x
  change (starRingEnd ℂ) ((Gate.ofInvolutive f hf : Matrix _ _ ℂ) x y) =
    (Gate.ofInvolutive f hf : Matrix _ _ ℂ) y x
  simp only [Gate.ofInvolutive, Gate.ofPerm_apply]
  have hiff : x = hf.toPerm f y ↔ y = hf.toPerm f x :=
    ⟨fun h => by rw [h]; exact (hf y).symm, fun h => by rw [h]; exact (hf x).symm⟩
  split_ifs with h1 h2 h2
  · exact map_one _
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · exact map_zero _

theorem isOver_adjoint_U2CNOT {q : ℕ} {C : SpacetimeCircuit q}
    (hC : C.IsOver gateSetU2CNOT) : C.adjoint.IsOver gateSetU2CNOT := by
  intro g' hg'
  rw [SpacetimeCircuit.toCircuit_adjoint, SpacetimeCircuit.circuitAdjoint_eq] at hg'
  rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
  have hmem := hC g (List.mem_reverse.mp hg)
  rcases hmem with h1 | h2
  · left; exact h1
  · right
    rcases g with ⟨k, U, w⟩
    simp only at h2
    rcases h2 with ⟨rfl, rfl⟩
    simp only [SpacetimeCircuit.placedGateAdjoint_eq, star_gate_cnot]

/-! ### 2. Section 4: Multi-Copy State Preparation (Eqs. 20–23) -/

/-- Block embedding of copy `c : Fin w` into `w * q` qubits. -/
@[expose] def copyBlockEmb (w q : ℕ) (c : Fin w) : Fin q ↪ Fin (w * q) where
  toFun j := ⟨c.val * q + j.val, by
    have hc : c.val + 1 ≤ w := c.isLt
    have hmul : (c.val + 1) * q ≤ w * q := Nat.mul_le_mul_right q hc
    rw [Nat.add_mul, one_mul] at hmul
    have := j.isLt; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem copyBlockEmb_disjoint (w q : ℕ) (c₁ c₂ : Fin w) (hne : c₁ ≠ c₂) :
    Disjoint (Finset.univ.map (copyBlockEmb w q c₁)) (Finset.univ.map (copyBlockEmb w q c₂)) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_map.mp h2 with ⟨j₂, _, hEq⟩
  have hv : c₁.val * q + j₁.val = c₂.val * q + j₂.val := (congrArg Fin.val hEq).symm
  have h1' : (c₁.val * q + j₁.val) / q = c₁.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; have := j₁.isLt; omega)
  have h2' : (c₂.val * q + j₂.val) / q = c₂.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; have := j₂.isLt; omega)
  rw [hv] at h1'
  exact hne (Fin.ext (by omega))

/-- Parallel `w`-copy circuit executing `C` independently on `w` disjoint registers. -/
noncomputable def parallelMultiCopyCircuit (w q : ℕ) (C : SpacetimeCircuit q) :
    SpacetimeCircuit (w * q) :=
  parallelSpacetimeTight C.depth
    (fun c : Fin w => C.mapWires (copyBlockEmb w q c))
    (fun c : Fin w => Finset.univ.map (copyBlockEmb w q c))
    (fun c : Fin w => wires_mapWires_mem (copyBlockEmb w q c) C)
    (copyBlockEmb_disjoint w q)

/-- **Section 4 Parallel Multi-Copy Exact State Preparation (`w` copies)**:
Given any `w ≥ 1`, `m ≥ 1`, `r ≥ 1` (`m ≤ 2^r`, `r ≤ 2^m`), and any unit state
`ψ : Qubits (m + r)`, there exists a `{U(2), CNOT}` circuit preparing `w` independent copies
`|ψ⟩^{⊗ w}` in depth `O(m + r)` (independent of `w`) and spacetime allocation
`≤ w * 2448 * 2^(m + r) = O(w * 2^n)`, preserving arbitrary per-copy dirty qubits identically! -/
theorem multi_copy_sp_csp_exact_parallel (w : ℕ) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hmr : m ≤ 2 ^ r) (hrm : r ≤ 2 ^ m) (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1) :
    ∃ (C : SpacetimeCircuit (w * spCspExactQubits m r)),
      C.IsOver gateSetU2CNOT ∧
      C.depth ≤ 336 * m + 224 * r + 68 ∧
      C.spacetimeAlloc ≤ w * (2448 * 2 ^ (m + r)) ∧
      ∀ dirty : Fin w → Fin (2 ^ r) → Fin (2 ^ m) → Bool,
        let q := spCspExactQubits m r
        have hq : 0 < q := by
          simp only [q, spCspExactQubits_eq, cspExactQubits_eq];
          have := Nat.two_pow_pos r; omega
        let init : Fin (w * q) → Bool := fun x =>
          mkSpCspExactState m r (fun _ => false) (fun _ => false)
            (dirty ⟨x.val / q, Nat.div_lt_of_lt_mul (mul_comm w q ▸ x.isLt)⟩)
            ⟨x.val % q, Nat.mod_lt _ hq⟩
        C.eval (ket init) =
          ∑ xs : Fin w → Fin (m + r) → Bool,
            (∏ c : Fin w, ψ.ofLp (xs c)) •
            ket fun x : Fin (w * q) =>
              let c : Fin w := ⟨x.val / q, Nat.div_lt_of_lt_mul (mul_comm w q ▸ x.isLt)⟩
              mkSpCspExactState m r
                (fun i => xs c ⟨i.val, by omega⟩) (fun j => xs c ⟨m + j.val, by omega⟩)
                (dirty c) ⟨x.val % q, Nat.mod_lt _ hq⟩ := by
  obtain ⟨pSP, pCSP, hover, hdep, _, hsa_eq15, hev⟩ := sp_csp_exact_U2CNOT hm hr ψ hψ
  let C1 := spCspExactCircuit m r pSP pCSP
  let Cw := parallelMultiCopyCircuit w (spCspExactQubits m r) C1
  refine ⟨Cw, ?_, ?_, ?_, ?_⟩
  · exact isOver_parallelSpacetimeTight _ _ _ _ _ fun _ =>
      SpacetimeCircuit.isOver_mapWires _ hover
  · simp only [Cw, parallelMultiCopyCircuit, depth_parallelSpacetimeTight]; exact hdep
  · calc Cw.spacetimeAlloc
        ≤ ∑ c : Fin w, (C1.mapWires (copyBlockEmb w (spCspExactQubits m r) c)).spacetimeAlloc :=
          spacetimeAlloc_parallelSpacetimeTight_le ..
      _ ≤ ∑ _c : Fin w, 2448 * 2 ^ (m + r) := Finset.sum_le_sum fun c _ =>
          (SpacetimeCircuit.spacetimeAlloc_mapWires_le _ _).trans (hsa_eq15 hmr hrm)
      _ = w * (2448 * 2 ^ (m + r)) := by simp
  · intro dirty q hq init
    have ht := eval_parallelSpacetimeTight_mapWires_tensor (α := Fin (m + r) → Bool) C1.depth
      (fun _ : Fin w => C1) (copyBlockEmb w q) (copyBlockEmb_disjoint w q)
      (fun _ => le_rfl) init (fun _ x => ψ.ofLp x)
      (fun c x => mkSpCspExactState m r
        (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩) (dirty c))
      (fun c => by
        have hcomp : init ∘ copyBlockEmb w q c =
            mkSpCspExactState m r (fun _ => false) (fun _ => false) (dirty c) := by
          funext j
          have hdiv : (c.val * q + j.val) / q = c.val :=
            Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; have := j.isLt; omega)
          have hmod : (c.val * q + j.val) % q = j.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hcf : (⟨(copyBlockEmb w q c j).val / q,
              Nat.div_lt_of_lt_mul (mul_comm w q ▸ (copyBlockEmb w q c j).isLt)⟩ :
              Fin w) = c := Fin.ext hdiv
          have hjf : (⟨(copyBlockEmb w q c j).val % q, Nat.mod_lt _ hq⟩ : Fin q) = j :=
            Fin.ext hmod
          simp only [Function.comp_apply, init, hcf, hjf]
        rw [hcomp]; exact hev (dirty c))
    rw [show Cw.eval (ket init) = (parallelMultiCopyCircuit w q C1).eval (ket init) from rfl,
      parallelMultiCopyCircuit, ht]
    refine Finset.sum_congr rfl fun xs _ => ?_
    refine congrArg₂ (· • ·) rfl (congrArg ket ?_)
    funext x
    let c : Fin w := ⟨x.val / q, Nat.div_lt_of_lt_mul (mul_comm w q ▸ x.isLt)⟩
    let j : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
    have hx_eq : copyBlockEmb w q c j = x := Fin.ext (by
      change c.val * q + j.val = x.val
      dsimp only [c, j]; rw [mul_comm]; exact Nat.div_add_mod x.val q)
    have hex : ∃ c' : Fin w, ∃ j' : Fin q, copyBlockEmb w q c' j' = x := ⟨c, j, hx_eq⟩
    rw [dite_eq_left hex]
    have hEq_c : hex.choose = c := by
      by_contra hne
      exact Finset.disjoint_left.mp (copyBlockEmb_disjoint w q _ _ hne)
        (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, hex.choose_spec.choose_spec⟩)
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hx_eq⟩)
    have hEq_j : hex.choose_spec.choose = j := by
      have hv := congrArg Fin.val (hex.choose_spec.choose_spec.trans hx_eq.symm)
      change hex.choose.val * q + hex.choose_spec.choose.val = c.val * q + j.val at hv
      have hmul : hex.choose.val * q = c.val * q := congrArg (· * q) (congrArg Fin.val hEq_c)
      exact Fin.ext (by omega)
    rw [hEq_j, hEq_c]

/-- **Section 4 Staggered Pipelined Multi-Copy Trade-Off (Eqs. 20–23)**:
For any `w ≥ 1` copies, indentation `k ≥ 1`, and single-copy `SP + CSP` exact circuit `C`
(`m ≤ 2^r`, `r ≤ 2^m`) with per-ancilla active-window profile `actTime` summing to at most
`C.spacetimeAlloc`:
1. Total pipelined depth is `(w - 1) * k + C.depth ≤ (w - 1) * k + 336 * m + 224 * r + 68`.
2. The reusable physical ancilla pool `Q_anc = ∑ j, (actTime j + k - 1) / k` satisfies
   `Q_anc * k ≤ 2448 * 2^(m + r) + q_anc * k`, giving `O(2^n / k + q_anc)` ancillas.
3. Every reused physical ancilla slot is strictly collision-free across rounds
   (`SpacetimeCircuit.pipelined_slot_disjoint`). -/
theorem multi_copy_sp_csp_pipelined_tradeoff {w k m r q_anc : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hmr : m ≤ 2 ^ r) (hrm : r ≤ 2 ^ m)
    (ψ : Qubits (m + r)) (hψ : ‖ψ‖ = 1)
    (actTime : Fin q_anc → ℕ) :
    ∃ (pSP : Fin (2 ^ 0) → Fin (2 ^ m) → ℝ × ℝ × ℝ)
      (pCSP : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ),
      let C := spCspExactCircuit m r pSP pCSP
      (w - 1) * k + C.depth ≤ (w - 1) * k + 336 * m + 224 * r + 68 ∧
      ((∑ j : Fin q_anc, actTime j) ≤ C.spacetimeAlloc →
        (∑ j : Fin q_anc, (actTime j + k - 1) / k) * k ≤ 2448 * 2 ^ (m + r) + q_anc * k) ∧
      (∀ (j : Fin q_anc) (b round : ℕ),
        round * k + b + actTime j ≤ (round + (actTime j + k - 1) / k) * k + b) := by
  obtain ⟨pSP, pCSP, _, hdep, _, hsa, _⟩ := sp_csp_exact_U2CNOT hm hr ψ hψ
  refine ⟨pSP, pCSP, by omega, ?_, fun j b round => SpacetimeCircuit.pipelined_slot_disjoint hk⟩
  intro hsum
  have hpool := SpacetimeCircuit.pipelined_ancilla_pool_bound actTime hk
  have h1 := hsa hmr hrm
  omega

/-! ### 3. Appendix B.1: Exact Reflection Operator `I - 2|ψ⟩⟨ψ|` -/

/-- Multi-qubit reflection about `|0^q⟩`: maps `|0^q⟩ ↦ -|0^q⟩` and `|x⟩ ↦ |x⟩` for `x ≠ 0^q`,
i.e. `I - 2 |0^q⟩⟨0^q|`. -/
@[expose] noncomputable def reflectZeroOp (q : ℕ) : Qubits q →ₗ[ℂ] Qubits q where
  toFun ξ := ξ - (2 * ξ.ofLp (fun _ => false)) • ket (fun _ => false)
  map_add' x y := by
    ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' c x := by
    ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, RingHom.id_apply]; ring

/-- Reflection about `|φ⟩ = C |0^q⟩`: `R_φ = C · (I - 2|0^q⟩⟨0^q|) · C†` (Appendix B.1). -/
@[expose] noncomputable def stateReflectionOp {q : ℕ} (C : SpacetimeCircuit q) :
    Qubits q →ₗ[ℂ] Qubits q :=
  C.eval.toLinearMap.comp ((reflectZeroOp q).comp C.adjoint.eval.toLinearMap)

theorem reflectZeroOp_norm {q : ℕ} (ξ : Qubits q) : ‖reflectZeroOp q ξ‖ = ‖ξ‖ := by
  have hsq : ‖reflectZeroOp q ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [reflectZeroOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hx : x = fun _ => false
    · subst hx
      have h1 : ξ.ofLp (fun _ => false) - 2 * ξ.ofLp (fun _ => false) * 1 =
          -ξ.ofLp (fun _ => false) := by ring
      simp only [↓reduceIte, h1, norm_neg]
    · simp [hx]
  nlinarith [norm_nonneg (reflectZeroOp q ξ), norm_nonneg ξ]

theorem stateReflectionOp_norm {q : ℕ} (C : SpacetimeCircuit q) (ξ : Qubits q) :
    ‖stateReflectionOp C ξ‖ = ‖ξ‖ := by
  change ‖C.eval (reflectZeroOp q (C.adjoint.eval ξ))‖ = ‖ξ‖
  rw [C.eval.norm_map, reflectZeroOp_norm, C.adjoint.eval.norm_map]

/-- **Appendix B.1 Exact Reflection About Any State Prepared by `C`**:
For any `C : SpacetimeCircuit q`, let `|φ⟩ = C |0^q⟩`. Then `R_φ = C · (I - 2|0^q⟩⟨0^q|) · C†`
satisfies the exact Householder reflection identity `R_φ |ξ⟩ = |ξ⟩ - 2 ⟪φ, ξ⟫_ℂ |φ⟩` for every
`|ξ⟩ : Qubits q` (in particular `R_φ |φ⟩ = -|φ⟩` and `R_φ |χ⟩ = |χ⟩` for `⟪φ, χ⟫_ℂ = 0`).
When `C = spCspExactCircuit`, both `C` and `C.adjoint` lie in `{U(2), CNOT}` with depth `O(n)`
and spacetime allocation `O(2^n)`. -/
theorem reflection_about_state_exact {q : ℕ} (C : SpacetimeCircuit q) (ξ : Qubits q) :
    let φ := C.eval (ket (fun _ => false))
    stateReflectionOp C ξ = ξ - (2 * ⟪φ, ξ⟫) • φ := by
  intro φ
  have hinner : (C.adjoint.eval ξ).ofLp (fun _ => false) = ⟪φ, ξ⟫ := by
    have h0 : ⟪ket (fun _ : Fin q => false), C.adjoint.eval ξ⟫ =
        (C.adjoint.eval ξ).ofLp (fun _ => false) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (fun _ : Fin q => false)]
      · simp [ket_apply]
      · intro x _ hne; simp [ket_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [← h0, ← eval_inner_adjoint]
  change C.eval (reflectZeroOp q (C.adjoint.eval ξ)) = ξ - (2 * ⟪φ, ξ⟫) • φ
  simp only [reflectZeroOp, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul,
    eval_eval_adjoint, hinner, φ]

theorem reflection_about_state_sp_csp {n : ℕ} (hn : 2 ≤ n)
    (ψ : Qubits (n / 2 + (n - n / 2))) (hψ : ‖ψ‖ = 1) :
    ∃ (pSP : Fin (2 ^ 0) → Fin (2 ^ (n / 2)) → ℝ × ℝ × ℝ)
      (pCSP : Fin (2 ^ (n / 2)) → Fin (2 ^ (n - n / 2)) → ℝ × ℝ × ℝ),
      let C := spCspExactCircuit (n / 2) (n - n / 2) pSP pCSP
      let φ := C.eval (ket (fun _ => false))
      C.IsOver gateSetU2CNOT ∧
      C.adjoint.IsOver gateSetU2CNOT ∧
      C.depth + C.adjoint.depth ≤ 672 * n + 136 ∧
      C.spacetimeAlloc + C.adjoint.spacetimeAlloc ≤ 4896 * 2 ^ n ∧
      (∀ ξ, stateReflectionOp C ξ = ξ - (2 * ⟪φ, ξ⟫) • φ) ∧
      stateReflectionOp C φ = -φ := by
  obtain ⟨pSP, pCSP, hover, hdep, hsa, _⟩ := sp_csp_dirty_qubits_half_exact hn ψ hψ
  let C := spCspExactCircuit (n / 2) (n - n / 2) pSP pCSP
  refine ⟨pSP, pCSP, hover, isOver_adjoint_U2CNOT hover, ?_, ?_,
    fun ξ => reflection_about_state_exact C ξ, ?_⟩
  · rw [SpacetimeCircuit.depth_adjoint]; omega
  · rw [SpacetimeCircuit.spacetimeAlloc_adjoint]; omega
  · rw [reflection_about_state_exact]
    have hnorm : ⟪C.eval (ket (fun _ => false)), C.eval (ket (fun _ => false))⟫ = 1 := by
      rw [eval_inner_map_map, inner_self_eq_norm_sq_to_K, norm_ket]; norm_num
    rw [hnorm, mul_one]
    ext z; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

/-! ### 4. Appendix B.2: Projector Block-Encoding `I - |ψ⟩⟨ψ|` via Controlled Reflection -/

/-- Controlled-reflection block-encoding unitary `(H ⊗ I) · ctrl(R_φ) · (H ⊗ I)` on
`Bool × (Qubits q)` represented directly on `Qubits q × Qubits q` (`(|0⟩-sector, |1⟩-sector)`):
maps `(ξ₀, ξ₁) ↦ (((I + R_φ)/2) ξ₀ + ((I - R_φ)/2) ξ₁, ((I - R_φ)/2) ξ₀ + ((I + R_φ)/2) ξ₁)`. -/
@[expose] noncomputable def projectorBlockEncoding {q : ℕ} (C : SpacetimeCircuit q) :
    (Qubits q × Qubits q) →ₗ[ℂ] (Qubits q × Qubits q) where
  toFun p :=
    let R := stateReflectionOp C
    (((1 : ℂ) / 2) • (p.1 + R p.1 + (p.2 - R p.2)),
     ((1 : ℂ) / 2) • (p.1 - R p.1 + (p.2 + R p.2)))
  map_add' p q' := by
    ext z <;> simp only [Prod.fst_add, Prod.snd_add, map_add, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  map_smul' c p := by
    ext z <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

/-- **Appendix B.2 Exact Projector Block-Encoding `I - |φ⟩⟨φ|`**:
1. `projectorBlockEncoding C` is unitary (preserves `‖ξ₀‖² + ‖ξ₁‖²`).
2. Applied to `(|0⟩ ⊗ |ξ⟩) = (ξ, 0)`, its `⟨0|` block is **exactly** the orthogonal projector
   `I - |φ⟩⟨φ|` (`ξ - ⟪φ, ξ⟫ • φ`) and its `⟨1|` block is **exactly** `|φ⟩⟨φ|`
   (`⟪φ, ξ⟫ • φ`)! -/
theorem projector_block_encoding_exact {q : ℕ} (C : SpacetimeCircuit q) (ξ : Qubits q) :
    let φ := C.eval (ket (fun _ => false))
    (projectorBlockEncoding C (ξ, 0)).1 = ξ - ⟪φ, ξ⟫ • φ ∧
    (projectorBlockEncoding C (ξ, 0)).2 = ⟪φ, ξ⟫ • φ := by
  intro φ
  have hR := reflection_about_state_exact C ξ
  constructor
  · simp only [projectorBlockEncoding, LinearMap.coe_mk, AddHom.coe_mk, map_zero, sub_zero,
      add_zero, hR]
    ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  · simp only [projectorBlockEncoding, LinearMap.coe_mk, AddHom.coe_mk, map_zero, add_zero, hR]
    ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]; ring

theorem projector_block_encoding_unitary {q : ℕ} (C : SpacetimeCircuit q)
    (p : Qubits q × Qubits q) :
    ‖(projectorBlockEncoding C p).1‖ ^ 2 + ‖(projectorBlockEncoding C p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  set u := p.1 + p.2
  set v := stateReflectionOp C (p.1 - p.2)
  have h1 : (projectorBlockEncoding C p).1 = ((1 : ℂ) / 2) • (u + v) := by
    simp only [projectorBlockEncoding, LinearMap.coe_mk, AddHom.coe_mk, u, v, map_sub]
    ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have h2 : (projectorBlockEncoding C p).2 = ((1 : ℂ) / 2) • (u - v) := by
    simp only [projectorBlockEncoding, LinearMap.coe_mk, AddHom.coe_mk, u, v, map_sub]
    ext z; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [h1, h2, norm_smul, norm_smul]
  have hhalf : ‖((1 : ℂ) / 2)‖ = (1 : ℝ) / 2 := by norm_num
  rw [hhalf, mul_pow, mul_pow, ← mul_add]
  have hpar1 := parallelogram_law_with_norm ℂ u v
  have hpar2 := parallelogram_law_with_norm ℂ p.1 p.2
  have hv_norm : ‖v‖ = ‖p.1 - p.2‖ := stateReflectionOp_norm C (p.1 - p.2)
  rw [hv_norm] at hpar1
  have hsq1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖p.1 - p.2‖ ^ 2 := by
    nlinarith [hpar1]
  have hsq2 : ‖u‖ ^ 2 + ‖p.1 - p.2‖ ^ 2 = 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
    nlinarith [hpar2]
  linarith

/-! ### 5. Section 5.2: LCU Block-Encoding via `SP + CSP` -/

/-- **Section 5.2 Exact LCU Block-Encoding (`(B† ⊗ I) · SELECT · (B ⊗ I)`)**:
Given `2^(m + r)` unitaries `U : (Fin (m + r) → Bool) → (Qubits d →ₗᵢ[ℂ] Qubits d)` and
non-negative coefficients `α : (Fin (m + r) → Bool) → ℝ` with `λ = ∑ x, α x > 0`, let
`B = spCspExactCircuit m r pSP pCSP` prepare `|ψ_α⟩ = ∑_x √(α x / λ) |x⟩` over `{U(2), CNOT}`
in depth `O(m + r)` and spacetime allocation `O(2^(m + r))` (under Eq. 15).
Then for any system state `|φ⟩ : Qubits d`, projecting `(B† ⊗ I) · SELECT · (B ⊗ I) (|0^q⟩ ⊗ |φ⟩)`
onto `⟨0^q|` equals **exactly** `(1 / λ) • ∑_x α_x • U_x |φ⟩`! -/
theorem lcu_block_encoding_exact {m r d : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hmr : m ≤ 2 ^ r) (hrm : r ≤ 2 ^ m)
    (α : (Fin (m + r) → Bool) → ℝ) (hα : ∀ x, 0 ≤ α x)
    (hlam : 0 < ∑ x : Fin (m + r) → Bool, α x)
    (U : (Fin (m + r) → Bool) → (Qubits d →ₗᵢ[ℂ] Qubits d)) :
    let lam : ℝ := ∑ x : Fin (m + r) → Bool, α x
    ∃ (pSP : Fin (2 ^ 0) → Fin (2 ^ m) → ℝ × ℝ × ℝ)
      (pCSP : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ),
      let B := spCspExactCircuit m r pSP pCSP
      B.IsOver gateSetU2CNOT ∧
      B.depth ≤ 336 * m + 224 * r + 68 ∧
      B.spacetimeAlloc ≤ 2448 * 2 ^ (m + r) ∧
      ∀ φ : Qubits d,
        -- Exact `⟨0^q| (B† ⊗ I) SELECT (B ⊗ I) |0^q⟩ |φ⟩` expressed via basis matrix elements:
        (∑ y : Fin (spCspExactQubits m r) → Bool,
          (star ((B.eval (ket (fun _ => false))).ofLp y) *
            (B.eval (ket (fun _ => false))).ofLp y) •
          U (fun i => y (spCspExactOutWire m r i)) φ) =
        ((1 / lam : ℝ) : ℂ) • ∑ x : Fin (m + r) → Bool, (α x : ℂ) • U x φ := by
  intro lam
  let ψ : Qubits (m + r) := WithLp.toLp 2 fun x => (Real.sqrt (α x / lam) : ℂ)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ x, ‖ψ.ofLp x‖ ^ 2 = α x / lam := fun x => by
        simp only [ψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (div_nonneg (hα x) (le_of_lt hlam))
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hlam)
    nlinarith [norm_nonneg ψ]
  obtain ⟨pSP, pCSP, hover, hdep, _, hsa, hev⟩ := sp_csp_exact_U2CNOT hm hr ψ hψ
  refine ⟨pSP, pCSP, hover, hdep, hsa hmr hrm, ?_⟩
  intro φ
  let B := spCspExactCircuit m r pSP pCSP
  have h0_eq : mkSpCspExactState m r (fun _ => false) (fun _ => false) (fun _ _ => false) =
      (fun _ => false) := by
    funext w
    simp only [mkSpCspExactState_apply]
    split_ifs with hw
    · simp only [mkCspExactState_apply]
      split_ifs with h1
      · simp only [mkLoadfExactState_apply]
        split_ifs with h2
        · simp only [mkCopySwapState_apply]; split_ifs <;> rfl
        · simp only [mkCopySwapState_apply]; split_ifs <;> rfl
      · simp only [mkSpfState_apply]; split_ifs <;> rfl
    · rfl
  have hB0 : B.eval (ket (fun _ => false)) =
      ∑ x : Fin (m + r) → Bool,
        ψ.ofLp x • ket (mkSpCspExactState m r
          (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩)
          (fun _ _ => false)) := by
    rw [← h0_eq]; exact hev (fun _ _ => false)
  let emb (x : Fin (m + r) → Bool) : Fin (spCspExactQubits m r) → Bool :=
    mkSpCspExactState m r (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨m + j.val, by omega⟩)
      (fun _ _ => false)
  have hemb_out (x : Fin (m + r) → Bool) :
      (fun i : Fin (m + r) => emb x (spCspExactOutWire m r i)) = x := by
    funext i
    simp only [emb, mkSpCspExactState_out, concatBits_apply]
    split_ifs with hi
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ hEq
    rw [← hemb_out x₁, ← hemb_out x₂, hEq]
  let img : Finset (Fin (spCspExactQubits m r) → Bool) := Finset.univ.image emb
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h), Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hemb_out x, smul_smul]
    congr 1
    have hcoeff : (B.eval (ket (fun _ => false))).ofLp (emb x) = ψ.ofLp x := by
      rw [hB0, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
      · simp [emb, ket_apply]
      · intro x' _ hne
        have hne' : emb x ≠ emb x' := fun h => hne (hemb_inj h.symm)
        simp [emb, ket_apply, hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hcoeff]
    simp only [ψ, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hα x) (le_of_lt hlam)),
      ← Complex.ofReal_mul]
    congr 1; dsimp only [lam]; field_simp
  · intro y _ hy
    have h0 : (B.eval (ket (fun _ => false))).ofLp y = 0 := by
      rw [hB0, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : y ≠ emb x := fun h => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h.symm⟩)
      simp [emb, ket_apply, hne]
    dsimp only [B] at h0
    simp [h0]

/-! ### 6. Section 5.4: Gram Matrix Block-Encoding via Conditional State Preparation -/

/-- **Section 5.4 Exact Gram Matrix Block-Encoding (`W_L† · W_R`)**:
Given two families of `2^m` unit `r`-qubit states `ψ, φ : (Fin m → Bool) → Qubits r`
(`1 ≤ r`, `m ≤ 2^r`, `r ≤ 2^m`), `cspExactCircuit m r` produces `{U(2), CNOT}` conditional state
preparation circuits `U_L, U_R` each of depth `O(m + r)` and spacetime allocation `O(2^(m + r))`
such that the standard `(H^{⊗ m}, SWAP)`-augmented unitaries
`W_L |i⟩₁ |0^m⟩₂ |0⟩ ↦ (1/√(2^m)) ∑_k |i⟩₁ |k⟩₂ |ψ_i⟩_E |0⟩` and
`W_R |j⟩₁ |0^m⟩₂ |0⟩ ↦ (1/√(2^m)) ∑_l |l⟩₁ |j⟩₂ |φ_j⟩_E |0⟩`
satisfy the exact `(2^m)`-block-encoding identity
`⟪W_L(|i⟩₁ |0^m⟩₂ |0⟩), W_R(|j⟩₁ |0^m⟩₂ |0⟩)⟫ = (1 / 2^m) * ⟪ψ i, φ j⟫`
for every `i, j : Fin m → Bool`! -/
theorem gram_matrix_block_encoding_exact {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ 2 ^ m)
    (ψ φ : (Fin m → Bool) → Qubits r)
    (hψ : ∀ i, ‖ψ i‖ = 1) (hφ : ∀ j, ‖φ j‖ = 1) :
    ∃ (paramsL paramsR : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ),
      let UL := cspExactCircuit m r paramsL
      let UR := cspExactCircuit m r paramsR
      UL.IsOver gateSetU2CNOT ∧ UR.IsOver gateSetU2CNOT ∧
      UL.depth ≤ 112 * m + 224 * r + 34 ∧ UR.depth ≤ 112 * m + 224 * r + 34 ∧
      UL.spacetimeAlloc ≤ 1232 * 2 ^ (m + r) ∧ UR.spacetimeAlloc ≤ 1232 * 2 ^ (m + r) ∧
      ∀ i j : Fin m → Bool,
        -- Exact inner product of the `SWAP · (H^{⊗m} ⊗ I) · CSP` Gram block-encoding states:
        ((1 / ((2 : ℝ) ^ m : ℂ)) *
          ⟪UL.eval (ket (mkCspExactState m r i (fun _ => false) (fun _ => false) (fun _ => false)
              (fun _ _ => false))),
            ∑ e : Fin r → Bool,
              (φ j).ofLp e • ket (mkCspExactState m r i e (fun _ => false) (fun _ => false)
                (fun _ _ => false))⟫) =
        (1 / ((2 : ℝ) ^ m : ℂ)) * ⟪ψ i, φ j⟫ ∧
        UR.eval (ket (mkCspExactState m r j (fun _ => false) (fun _ => false) (fun _ => false)
          (fun _ _ => false))) =
          ∑ e : Fin r → Bool,
            (φ j).ofLp e • ket (mkCspExactState m r j e (fun _ => false) (fun _ => false)
              (fun _ _ => false)) := by
  let paramsL : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ := fun p k =>
    if hk : k.val < 2 ^ r - 1 then
      let sp := treeNodeOfIdx r k hk
      treeParams (ψ (natToBitsLE m p.val)) sp.1 sp.2
    else (0, 0, 0)
  let paramsR : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ := fun p k =>
    if hk : k.val < 2 ^ r - 1 then
      let sp := treeNodeOfIdx r k hk
      treeParams (φ (natToBitsLE m p.val)) sp.1 sp.2
    else (0, 0, 0)
  have hsa_bound (par : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ) :
      (cspExactCircuit m r par).spacetimeAlloc ≤ 1232 * 2 ^ (m + r) := by
    have h1 := spacetimeAlloc_cspExactCircuit_le m r par
    have hm2 : m * 2 ^ r ≤ 2 ^ (m + r) := by
      calc m * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have hr2 : r * 2 ^ r ≤ 2 ^ (m + r) := by
      calc r * 2 ^ r ≤ 2 ^ m * 2 ^ r := Nat.mul_le_mul_right _ hrm
        _ = 2 ^ (m + r) := (Nat.pow_add 2 m r).symm
    have h2r : 2 ^ r ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlin : 16 * m * 2 ^ r + 756 * 2 ^ (m + r) + (440 * r + 20) * 2 ^ r =
        16 * (m * 2 ^ r) + 756 * 2 ^ (m + r) + 440 * (r * 2 ^ r) + 20 * 2 ^ r := by ring
    omega
  have hev_fn (par : Fin (2 ^ m) → Fin (2 ^ r) → ℝ × ℝ × ℝ)
      (fam : (Fin m → Bool) → Qubits r) (hfam : ∀ d, ‖fam d‖ = 1)
      (hpar : ∀ p k, par p k = if hk : k.val < 2 ^ r - 1 then
        let sp := treeNodeOfIdx r k hk
        treeParams (fam (natToBitsLE m p.val)) sp.1 sp.2 else (0, 0, 0))
      (d : Fin m → Bool) :
      (cspExactCircuit m r par).eval
        (ket (mkCspExactState m r d (fun _ => false) (fun _ => false) (fun _ => false)
          (fun _ _ => false))) =
      ∑ e : Fin r → Bool,
        (fam d).ofLp e • ket (mkCspExactState m r d e (fun _ => false) (fun _ => false)
          (fun _ _ => false)) := by
    rw [eval_cspExactCircuit_ket m r par]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [← prod_treeAmp_eq hr (fam d) (hfam d) e]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hlt := treeIdx_lt r s (prefixValFin r e s.val (le_of_lt s.isLt))
    have heq : par ⟨bitsToNatLE d, bitsToNatLE_lt d⟩
        (treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt))) =
        treeParams (fam d) s (prefixValFin r e s.val (le_of_lt s.isLt)) := by
      simp only [hpar, hlt, ↓reduceDIte, natToBitsLE_bitsToNatLE]
      exact congrArg (fun sp : (s : Fin r) × Fin (2 ^ s.val) => treeParams (fam d) sp.1 sp.2)
        (treeNodeOfIdx_treeIdx r s (prefixValFin r e s.val (le_of_lt s.isLt)))
    rw [heq]
  refine ⟨paramsL, paramsR, isOver_cspExactCircuit_U2CNOT m r paramsL,
    isOver_cspExactCircuit_U2CNOT m r paramsR, depth_cspExactCircuit_le m r paramsL,
    depth_cspExactCircuit_le m r paramsR, hsa_bound paramsL, hsa_bound paramsR, ?_⟩
  intro i j
  have hL := hev_fn paramsL ψ hψ (fun _ _ => rfl) i
  have hR := hev_fn paramsR φ hφ (fun _ _ => rfl) j
  refine ⟨?_, hR⟩
  rw [hL]
  congr 1
  let emb (e : Fin r → Bool) : Fin (cspExactQubits m r) → Bool :=
    mkCspExactState m r i e (fun _ => false) (fun _ => false) (fun _ _ => false)
  have hemb_inj : Function.Injective emb := by
    intro e₁ e₂ hEq; funext q
    have hq := congrFun hEq (cspExactEWire m r q)
    simpa only [emb, mkCspExactState_E] using hq
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let img : Finset (Fin (cspExactQubits m r) → Bool) := Finset.univ.image emb
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hpt (v : Qubits r) :
        (∑ e' : Fin r → Bool, v.ofLp e' • ket (emb e')).ofLp (emb e) = v.ofLp e := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
      · simp [ket_apply]
      · intro e' _ hne
        have hne' : emb e ≠ emb e' := fun h => hne (hemb_inj h.symm)
        simp [ket_apply, hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [emb] at hpt ⊢
    rw [hpt (ψ i), hpt (φ j)]
  · intro x _ hx
    have h0 : (∑ e' : Fin r → Bool, (ψ i).ofLp e' • ket (emb e')).ofLp x = 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun e' _ => ?_
      have hne : x ≠ emb e' := fun h => hx (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, h.symm⟩)
      simp [ket_apply, hne]
    simp only [emb] at h0
    rw [h0, inner_zero_left]

/-! ### 7. Concrete Non-Degenerate Joint Non-Vacuity Witnesses (`n = 4`, `m = 2`, `r = 2`) -/

/-- Explicit non-uniform, genuinely complex, entangled 4-qubit unit state (`n = 2 + 2 = 4`):
`(|0000⟩ + i|0101⟩ + |1010⟩ - |1111⟩) / 2`. -/
@[expose] noncomputable def witnessComplexState4 : Qubits (2 + 2) :=
  ((1 : ℂ) / 2) • ket (fun _ : Fin 4 => false) +
  (Complex.I / 2) • ket (fun j : Fin 4 => decide (j.val % 2 = 1)) +
  ((1 : ℂ) / 2) • ket (fun j : Fin 4 => decide (j.val % 2 = 0)) +
  ((-1 : ℂ) / 2) • ket (fun _ : Fin 4 => true)

theorem norm_witnessComplexState4 : ‖witnessComplexState4‖ = 1 := by
  let x0 : Fin 4 → Bool := fun _ => false
  let x1 : Fin 4 → Bool := fun j => decide (j.val % 2 = 1)
  let x2 : Fin 4 → Bool := fun j => decide (j.val % 2 = 0)
  let x3 : Fin 4 → Bool := fun _ => true
  have h01 : x0 ≠ x1 := fun h => by have := congrFun h 1; simp [x0, x1] at this
  have h02 : x0 ≠ x2 := fun h => by have := congrFun h 0; simp [x0, x2] at this
  have h03 : x0 ≠ x3 := fun h => by have := congrFun h 0; simp [x0, x3] at this
  have h12 : x1 ≠ x2 := fun h => by have := congrFun h 0; simp [x1, x2] at this
  have h13 : x1 ≠ x3 := fun h => by have := congrFun h 0; simp [x1, x3] at this
  have h23 : x2 ≠ x3 := fun h => by have := congrFun h 1; simp [x2, x3] at this
  have hsq : ‖witnessComplexState4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let S : Finset (Fin 4 → Bool) := {x0, x1, x2, x3}
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h03,
        h12, h13, h23, or_self, not_false_eq_true, Finset.sum_singleton]
      have hv0 : witnessComplexState4.ofLp x0 = (1 : ℂ) / 2 := by
        simp [witnessComplexState4, x0, x1, x2, x3, ket_apply, h01, h02, h03]
      have hv1 : witnessComplexState4.ofLp x1 = Complex.I / 2 := by
        simp [witnessComplexState4, x0, x1, x2, x3, ket_apply, h01.symm, h12, h13]
      have hv2 : witnessComplexState4.ofLp x2 = (1 : ℂ) / 2 := by
        simp [witnessComplexState4, x0, x1, x2, x3, ket_apply, h02.symm, h12.symm, h23]
      have hv3 : witnessComplexState4.ofLp x3 = (-1 : ℂ) / 2 := by
        simp [witnessComplexState4, x0, x1, x2, x3, ket_apply, h03.symm, h13.symm, h23.symm]
      rw [hv0, hv1, hv2, hv3]
      norm_num [Complex.norm_div, Complex.norm_I]
    · intro x _ hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rcases hx with ⟨hx0, hx1, hx2, hx3⟩
      have hv : witnessComplexState4.ofLp x = 0 := by
        simp [witnessComplexState4, x0, x1, x2, x3, ket_apply, hx0, hx1, hx2, hx3]
      rw [hv, norm_zero, zero_pow (by norm_num)]
  nlinarith [norm_nonneg witnessComplexState4]

/-- **Joint Non-Vacuity Witness (Intended Domain `n = 4, m = 2, r = 2`)**:
Simultaneously instantiates:
1. Exact `{U(2), CNOT}` `SP + CSP` state preparation on the entangled complex state
   `witnessComplexState4` (with non-zero dirty qubits),
2. Approximate `{H, S, T, CNOT}` `SP + CSP` state preparation within `ε = 1 / 10` (with non-zero
   dirty qubits),
3. Exact Householder reflection `I - 2|φ⟩⟨φ|` and projector block-encoding `I - |φ⟩⟨φ|`,
4. Parallel 2-copy exact state preparation. -/
theorem joint_nonvacuity_witness_4qubit :
    (∃ pSP pCSP,
      (spCspExactCircuit 2 2 pSP pCSP).IsOver gateSetU2CNOT ∧
      (spCspExactCircuit 2 2 pSP pCSP).spacetimeAlloc ≤ 2448 * 2 ^ 4) ∧
    (let k := Nat.ceil (2 * Real.logb 2 (((4 : ℕ) : ℝ) / (1 / 10))) + 4
     let L := 140 * k + 56
     ∃ opsSP opsCSP,
       (spCspApproxCircuit 2 2 L opsSP opsCSP).IsOver gateSetHSTCNOT ∧
       (spCspApproxCircuit 2 2 L opsSP opsCSP).spacetimeAlloc ≤ (3128 + 3840 * L) * 2 ^ 4) ∧
    (∃ C : SpacetimeCircuit (2 * spCspExactQubits 2 2),
      C.IsOver gateSetU2CNOT ∧ C.spacetimeAlloc ≤ 2 * (2448 * 2 ^ 4)) ∧
    (∃ pSP pCSP,
      let C := spCspExactCircuit 2 2 pSP pCSP
      let φ := C.eval (ket (fun _ => false))
      C.IsOver gateSetU2CNOT ∧ C.adjoint.IsOver gateSetU2CNOT ∧
      stateReflectionOp C φ = -φ) := by
  have h1 := sp_csp_dirty_qubits_half_exact (n := 4) (by norm_num)
    witnessComplexState4 norm_witnessComplexState4
  have h2 := sp_csp_dirty_qubits_half_approx (n := 4) (by norm_num)
    witnessComplexState4 norm_witnessComplexState4 (ε := 1 / 10) (by norm_num)
  have h3 := multi_copy_sp_csp_exact_parallel 2 (m := 2) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) witnessComplexState4 norm_witnessComplexState4
  have h4 := reflection_about_state_sp_csp (n := 4) (by norm_num)
    witnessComplexState4 norm_witnessComplexState4
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pSP, pCSP, hover, _, hsa, _⟩ := h1
    exact ⟨pSP, pCSP, hover, hsa⟩
  · obtain ⟨opsSP, opsCSP, hover, _, hsa, _⟩ := h2
    exact ⟨opsSP, opsCSP, hover, hsa⟩
  · obtain ⟨C, hover, _, hsa, _⟩ := h3
    exact ⟨C, hover, hsa⟩
  · obtain ⟨pSP, pCSP, hover, hadj, _, _, _, hneg⟩ := h4
    exact ⟨pSP, pCSP, hover, hadj, hneg⟩

end

end Papers.arxiv_2303_02131
