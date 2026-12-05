module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.Oracles
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Bridge from Elementary-Gate Grover Circuits to `Cslib.Quantum`

This module connects concrete `{H, X, Z, CNOT, Toffoli}` Grover circuits (`groverCircuit`) built
from `parH`, `diffuserCircuit`, and our concrete phase oracles (`pPsiCircuit`, `pPhiCircuit`,
`pRhoCircuit`) to the exact amplitude and probability theorems of
`CslibFrontier.Computability.QueryComplexity.Quantum.{Grover, UnknownSearch}`:

- `groverCircuit`: `parH idx` followed by `k` applications of `phaseOracle ; diffuserCircuit`,
  with depth `≤ 1 + k * (phaseOracle.depth + 2 ⌈log₂ p⌉ + 9)`.
- `eval_groverCircuit_eq_embed`: exact entry-by-entry isometric agreement between
  `(groverCircuit ... k).eval |base⟩` on `Qubits m` and
  `Cslib.Quantum.run (Cslib.Quantum.grover (2^p)) (Cslib.Quantum.uniform (2^p)) f k`.
- `circuitSuccessProb_groverCircuit_eq_sin_sq`: exact `sin²((2k + 1) * searchAngle (2^p) (weight))`
  measurement probability on the concrete elementary-gate circuit.
- `circuitSuccessProb_randomGroverCircuit_ge_quarter`: BBHT randomized-iteration
  (`k ∈ {0, ..., ⌊√n⌋}`) success probability `≥ 1 / 4` whenever `∃ a, f a = true`, repairing
  Discrepancy #2 directly at the circuit level.
- Concrete instantiations for $P_\psi$ (`groverPsiCircuit`), $P_\varphi$ (`groverPhiCircuit`),
  and $P_\rho$ (`groverRhoCircuit`).
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum Cslib.BitString

public section

/-! ### Elementary-Gate Grover Circuit Construction -/

/-- One Grover iteration: phase oracle `phaseOracleCirc` followed by `diffuserCircuit`. -/
noncomputable def groverStep {m p : ℕ} (hp : 1 ≤ p) (idx : Fin p ↪ Fin m)
    (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) : LayeredCircuit m :=
  LayeredCircuit.seq phaseOracleCirc (diffuserCircuit hp idx diffAnc hdisj)

/-- Concrete `k`-iteration Grover circuit over `{H, X, Z, CNOT, Toffoli}`: prepares `|+^p⟩` on
`idx` via `parH idx`, then applies `k` iterations of `phaseOracleCirc ; diffuserCircuit`. -/
noncomputable def groverCircuit {m p : ℕ} (hp : 1 ≤ p) (idx : Fin p ↪ Fin m)
    (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) : ℕ → LayeredCircuit m
  | 0 => parH idx
  | k + 1 => LayeredCircuit.seq (groverCircuit hp idx diffAnc hdisj phaseOracleCirc k)
      (groverStep hp idx diffAnc hdisj phaseOracleCirc)

/-- Depth bound of `groverCircuit`: at most `1 + k * (oracle.depth + 2 ⌈log₂ p⌉ + 9)`. -/
theorem depth_groverCircuit_le {m p : ℕ} (hp : 1 ≤ p) (idx : Fin p ↪ Fin m)
    (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) (k : ℕ) :
    (groverCircuit hp idx diffAnc hdisj phaseOracleCirc k).depth ≤
      1 + k * (phaseOracleCirc.depth + 2 * Nat.clog 2 p + 9) := by
  induction k with
  | zero =>
    simp [groverCircuit, depth_parH_le]
  | succ k ih =>
    simp only [groverCircuit, groverStep, LayeredCircuit.depth_seq]
    have hd := depth_diffuserCircuit_le hp idx diffAnc hdisj
    have hmul : (k + 1) * (phaseOracleCirc.depth + 2 * Nat.clog 2 p + 9) =
        k * (phaseOracleCirc.depth + 2 * Nat.clog 2 p + 9) +
          (phaseOracleCirc.depth + 2 * Nat.clog 2 p + 9) := Nat.succ_mul k _
    omega

/-! ### Isometric Subspace Embedding and Exact Amplitude Bridge -/

/-- Basis state obtained from `base` by writing the `p`-bit binary encoding of `a : Fin (2^p)`
into the register `idx` while leaving all wires outside `idx` equal to `base`. -/
noncomputable def setIdx {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) : Fin m → Bool :=
  fun j ↦ if h : ∃ b : Fin p, idx b = j then encodeBits p a.val h.choose else base j

theorem setIdx_idx {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) (b : Fin p) :
    setIdx base idx a (idx b) = encodeBits p a.val b := by
  have hex : ∃ b' : Fin p, idx b' = idx b := ⟨b, rfl⟩
  have hch : hex.choose = b := idx.injective hex.choose_spec
  simp only [setIdx, hex, ↓reduceDIte, hch]

theorem setIdx_of_notMem {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) {j : Fin m} (hj : j ∉ Finset.univ.image idx) :
    setIdx base idx a j = base j := by
  have hnot : ¬∃ b : Fin p, idx b = j := by
    rintro ⟨b, rfl⟩; exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  simp [setIdx, hnot]

theorem decodeBits_setIdx {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) :
    decodeBits (setIdx base idx a ∘ idx) = a.val := by
  have hcomp : setIdx base idx a ∘ idx = encodeBits p a.val :=
    funext fun b ↦ setIdx_idx base idx a b
  rw [hcomp, decodeBits_encodeBits a.val a.isLt]

theorem setIdx_injective {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m) :
    Function.Injective (setIdx base idx) := fun a₁ a₂ h ↦ by
  apply Fin.ext
  have := congrArg (fun f : Fin m → Bool ↦ decodeBits (f ∘ idx)) h
  simpa [decodeBits_setIdx] using this

private theorem exists_setIdx_iff_agree {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (z : Fin m → Bool) :
    (∃ a : Fin (2 ^ p), setIdx base idx a = z) ↔
      ∀ j, (¬∃ b : Fin p, idx b = j) → z j = base j := by
  constructor
  · rintro ⟨a, rfl⟩ j hj
    simp [setIdx, hj]
  · intro hagree
    refine ⟨⟨decodeBits (z ∘ idx), decodeBits_lt _⟩, funext fun j ↦ ?_⟩
    by_cases hj : ∃ b : Fin p, idx b = j
    · rcases hj with ⟨b, rfl⟩
      rw [setIdx_idx]
      have henc := congrFun (encodeBits_decodeBits (z ∘ idx)) b
      simpa [Function.comp_apply] using henc
    · simp [setIdx, hj, hagree j hj]

/-- Embeds the control-`true` slice of a `Cslib.Quantum.State (2 ^ p) Unit` into `Qubits m` on
the `2^p`-dimensional subspace spanned by `{|setIdx base idx a⟩ | a : Fin (2^p)}`. -/
noncomputable def embedGroverState {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (ψ : State (2 ^ p) Unit) : Qubits m :=
  ∑ a : Fin (2 ^ p), ψ.ofLp (a, true, ()) • ket (setIdx base idx a)

private theorem embedGroverState_apply {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (ψ : State (2 ^ p) Unit) (z : Fin m → Bool) :
    (embedGroverState base idx ψ).ofLp z =
      if h : ∃ a : Fin (2 ^ p), setIdx base idx a = z then ψ.ofLp (h.choose, true, ()) else 0 := by
  classical
  have hsum : (embedGroverState base idx ψ).ofLp z =
      ∑ a : Fin (2 ^ p), ψ.ofLp (a, true, ()) * (ket (setIdx base idx a)).ofLp z := by
    simp [embedGroverState, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  simp only [ket_apply]
  by_cases h : ∃ a : Fin (2 ^ p), setIdx base idx a = z
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro a _ hne
      have hne' : z ≠ setIdx base idx a := fun heq ↦
        hne (setIdx_injective base idx (h.choose_spec.trans heq)).symm
      simp [hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : z ≠ setIdx base idx a := fun heq ↦ h ⟨a, heq.symm⟩
    simp [hne]

private theorem embedGroverState_apply_setIdx {m p : ℕ} (base : Fin m → Bool) (idx : Fin p ↪ Fin m)
    (ψ : State (2 ^ p) Unit) (a : Fin (2 ^ p)) :
    (embedGroverState base idx ψ).ofLp (setIdx base idx a) = ψ.ofLp (a, true, ()) := by
  rw [embedGroverState_apply]
  have hex : ∃ a' : Fin (2 ^ p), setIdx base idx a' = setIdx base idx a := ⟨a, rfl⟩
  have hch : hex.choose = a := setIdx_injective base idx hex.choose_spec
  simp only [hex, ↓reduceDIte, hch]

private theorem sqrt_two_pow (p : ℕ) : Real.sqrt ((2 ^ p : ℕ) : ℝ) = Real.sqrt 2 ^ p := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- **Exact circuit-to-`Cslib.Quantum.grover` amplitude theorem**: if `phaseOracleCirc` applies
phase `(-1)^{f a}` to every basis state `|setIdx base idx a⟩`, then `groverCircuit ... k` applied
to `|base⟩` produces the exact isometric embedding of `run (grover (2^p)) (uniform (2^p)) f k`. -/
theorem eval_groverCircuit_eq_embed {m p : ℕ} (hp : 1 ≤ p) (idx : Fin p ↪ Fin m)
    (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) (base : Fin m → Bool)
    (hbase_idx : ∀ b : Fin p, base (idx b) = false)
    (hbase_anc : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (f : Fin (2 ^ p) → Bool)
    (horacle : ∀ a : Fin (2 ^ p),
      phaseOracleCirc.eval (ket (setIdx base idx a)) =
        (if f a then (-1 : ℂ) else 1) • ket (setIdx base idx a))
    (k : ℕ) :
    (groverCircuit hp idx diffAnc hdisj phaseOracleCirc k).eval (ket base) =
      embedGroverState base idx (run (grover (2 ^ p)) (uniform (2 ^ p)) f k) := by
  induction k with
  | zero =>
    ext z
    rw [groverCircuit, eval_parH_ket_apply, embedGroverState_apply]
    have hrun0 : run (grover (2 ^ p)) (uniform (2 ^ p)) f 0 = uniform (2 ^ p) := rfl
    rw [hrun0]
    by_cases hagree : ∀ j, (¬∃ b : Fin p, idx b = j) → z j = base j
    · have hex : ∃ a : Fin (2 ^ p), setIdx base idx a = z :=
        (exists_setIdx_iff_agree base idx z).mpr hagree
      simp only [eq_true hagree, hex, ↓reduceIte, ↓reduceDIte, uniform, groverControl_mk,
        PiLp.toLp_apply]
      have hprod : (∏ b : Fin p, if z (idx b) && base (idx b) then (-1 : ℂ) else 1) = 1 := by
        simp [hbase_idx]
      rw [hprod, mul_one]
      have hsqrt : (Real.sqrt 2)⁻¹ ^ p = (Real.sqrt ((2 ^ p : ℕ) : ℝ))⁻¹ := by
        rw [sqrt_two_pow, inv_pow]
      rw [← Complex.ofReal_pow, hsqrt]
    · have hnot : ¬∃ a : Fin (2 ^ p), setIdx base idx a = z := by
        rwa [exists_setIdx_iff_agree]
      simp only [eq_false hagree, hnot, ↓reduceIte, ↓reduceDIte]
  | succ k ih =>
    have hstep_oracle : ∀ ψ : State (2 ^ p) Unit,
        phaseOracleCirc.eval (embedGroverState base idx ψ) =
          embedGroverState base idx (phaseOracle f ψ) := fun ψ ↦ by
      simp only [embedGroverState, map_sum, map_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [horacle a, phaseOracle_apply, smul_smul]
      simp only [Bool.true_and]
      ring_nf
    have hstep_diff : ∀ ψ : State (2 ^ p) Unit,
        (diffuserCircuit hp idx diffAnc hdisj).eval (embedGroverState base idx ψ) =
          embedGroverState base idx (diffusion (2 ^ p) ψ) := fun ψ ↦ by
      ext z
      rw [embedGroverState, map_sum, WithLp.ofLp_sum, Finset.sum_apply, embedGroverState_apply]
      by_cases hagree : ∀ j, (¬∃ b : Fin p, idx b = j) → z j = base j
      · have hex : ∃ b : Fin (2 ^ p), setIdx base idx b = z :=
          (exists_setIdx_iff_agree base idx z).mpr hagree
        set b := hex.choose
        have hbz : setIdx base idx b = z := hex.choose_spec
        simp only [hex, ↓reduceDIte, diffusion_apply (show 0 < 2 ^ p by positivity),
          groverControl_mk, ↓reduceIte]
        have hsum_q : (∑ q : Fin (2 ^ p) × Bool × Unit,
            if groverControl q then ψ.ofLp q else 0) =
            ∑ a : Fin (2 ^ p), ψ.ofLp (a, true, ()) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          simp
        rw [hsum_q]
        have hterm : ∀ a : Fin (2 ^ p),
            ((diffuserCircuit hp idx diffAnc hdisj).eval
              (ψ.ofLp (a, true, ()) • ket (setIdx base idx a))).ofLp z =
            ψ.ofLp (a, true, ()) * (2 * ((2 ^ p : ℕ) : ℂ)⁻¹) -
              if a = b then ψ.ofLp (a, true, ()) else 0 := fun a ↦ by
          have hclean_a : ∀ i : Fin (p - 1), setIdx base idx a (diffAnc i) = false := fun i ↦ by
            rw [setIdx_of_notMem _ _ _ (fun hm ↦ Finset.disjoint_left.mp hdisj hm
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hbase_anc i]
          have hagree_a : ∀ j, (¬∃ c : Fin p, idx c = j) → z j = setIdx base idx a j :=
            fun j hj ↦ by rw [hagree j hj, setIdx_of_notMem _ _ _ (by
              intro hm; rcases Finset.mem_image.mp hm with ⟨c, _, hc⟩; exact hj ⟨c, hc⟩)]
          rw [map_smul, PiLp.smul_apply, smul_eq_mul,
            eval_diffuserCircuit_ket_apply hp idx diffAnc hdisj (setIdx base idx a) z hclean_a]
          simp only [eq_true hagree_a, ↓reduceIte]
          have hza : z = setIdx base idx a ↔ a = b := by
            rw [← hbz]
            exact ⟨fun h ↦ (setIdx_injective base idx h).symm, fun h ↦ by rw [h]⟩
          rw [if_congr hza rfl rfl]
          by_cases hab : a = b
          · simp [hab]; ring
          · simp [hab]
        simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      · have hnot : ¬∃ b : Fin (2 ^ p), setIdx base idx b = z := by
          rwa [exists_setIdx_iff_agree]
        simp only [hnot, ↓reduceDIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hclean_a : ∀ i : Fin (p - 1), setIdx base idx a (diffAnc i) = false := fun i ↦ by
          rw [setIdx_of_notMem _ _ _ (fun hm ↦ Finset.disjoint_left.mp hdisj hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hbase_anc i]
        have hnot_a : ¬∀ j, (¬∃ c : Fin p, idx c = j) → z j = setIdx base idx a j := fun h ↦
          hagree fun j hj ↦ by
            rw [h j hj, setIdx_of_notMem _ _ _ (by
              intro hm; rcases Finset.mem_image.mp hm with ⟨c, _, hc⟩; exact hj ⟨c, hc⟩)]
        rw [map_smul, PiLp.smul_apply, smul_eq_mul,
          eval_diffuserCircuit_ket_apply hp idx diffAnc hdisj (setIdx base idx a) z hclean_a]
        simp only [eq_false hnot_a, ↓reduceIte, mul_zero]
    simp only [groverCircuit, groverStep, LayeredCircuit.eval_seq, ih, hstep_oracle, hstep_diff]
    rfl

/-! ### Exact Circuit Measurement Probabilities & BBHT Unknown-Multiplicity Guarantee -/

/-- Probability of observing index `a : Fin (2 ^ p)` upon measuring register `idx` of a
quantum state `φ : Qubits m` in the computational basis. -/
noncomputable def circuitRegProb {m p : ℕ} (φ : Qubits m) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) : ℝ :=
  ∑ z : Fin m → Bool with decodeBits (z ∘ idx) = a.val, ‖φ.ofLp z‖ ^ 2

/-- Probability of measuring a marked index (`f a = true`) in register `idx` of `φ`. -/
noncomputable def circuitSuccessProb {m p : ℕ} (φ : Qubits m) (idx : Fin p ↪ Fin m)
    (f : Fin (2 ^ p) → Bool) : ℝ :=
  ∑ a : Fin (2 ^ p) with f a = true, circuitRegProb φ idx a

theorem circuitRegProb_nonneg {m p : ℕ} (φ : Qubits m) (idx : Fin p ↪ Fin m)
    (a : Fin (2 ^ p)) : 0 ≤ circuitRegProb φ idx a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem circuitSuccessProb_eq_sum {m p : ℕ} (φ : Qubits m) (idx : Fin p ↪ Fin m)
    (f : Fin (2 ^ p) → Bool) :
    circuitSuccessProb φ idx f = ∑ a : Fin (2 ^ p) with f a = true, circuitRegProb φ idx a := by
  rw [circuitSuccessProb]

private theorem circuitRegProb_embedGroverState {m p : ℕ} (base : Fin m → Bool)
    (idx : Fin p ↪ Fin m) (ψ : State (2 ^ p) Unit)
    (hctrl : ∀ a : Fin (2 ^ p), ψ.ofLp (a, false, ()) = 0) (a : Fin (2 ^ p)) :
    circuitRegProb (embedGroverState base idx ψ) idx a = regProb ψ a := by
  rw [circuitRegProb, regProb_eq_sum]
  have hmem : setIdx base idx a ∈
      Finset.univ.filter (fun z : Fin m → Bool ↦ decodeBits (z ∘ idx) = a.val) := by
    simp [decodeBits_setIdx]
  rw [Finset.sum_eq_single (setIdx base idx a)]
  · rw [embedGroverState_apply_setIdx, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hctrl a]
  · intro z hz hne
    rw [Finset.mem_filter] at hz
    rw [embedGroverState_apply]
    by_cases hex : ∃ a' : Fin (2 ^ p), setIdx base idx a' = z
    · exfalso
      have ha' : hex.choose = a := by
        apply Fin.ext
        rw [← decodeBits_setIdx base idx hex.choose, hex.choose_spec, hz.2]
      exact hne (ha' ▸ hex.choose_spec).symm
    · simp [hex]
  · intro h; exact absurd hmem h

/-- **Exact Grover success probability on our concrete elementary-gate circuit**:
measuring register `idx` after `k` iterations of `groverCircuit` yields a marked item with
probability `sin²((2 * k + 1) * searchAngle (2^p) (weight f))`. -/
theorem circuitSuccessProb_groverCircuit_eq_sin_sq {m p : ℕ} (hp : 1 ≤ p) (idx : Fin p ↪ Fin m)
    (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) (base : Fin m → Bool)
    (hbase_idx : ∀ b : Fin p, base (idx b) = false)
    (hbase_anc : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (f : Fin (2 ^ p) → Bool)
    (horacle : ∀ a : Fin (2 ^ p),
      phaseOracleCirc.eval (ket (setIdx base idx a)) =
        (if f a then (-1 : ℂ) else 1) • ket (setIdx base idx a))
    (k : ℕ) :
    circuitSuccessProb ((groverCircuit hp idx diffAnc hdisj phaseOracleCirc k).eval (ket base))
      idx f = Real.sin ((2 * k + 1) * searchAngle (2 ^ p) (weight f)) ^ 2 := by
  rw [circuitSuccessProb,
    eval_groverCircuit_eq_embed hp idx diffAnc hdisj phaseOracleCirc base hbase_idx hbase_anc f
      horacle k]
  have hctrl : ∀ a : Fin (2 ^ p),
      (run (grover (2 ^ p)) (uniform (2 ^ p)) f k).ofLp (a, false, ()) = 0 := fun a ↦ by
    rw [run_grover_of_weight (by positivity)]
    simp
  simp only [circuitRegProb_embedGroverState base idx _ hctrl]
  exact sum_regProb_run_grover (by positivity) f k

/-- Zero false positives: if no item is marked (`∀ a, f a = false`), `circuitSuccessProb = 0`. -/
theorem circuitSuccessProb_eq_zero_of_all_false {m p : ℕ} (φ : Qubits m) (idx : Fin p ↪ Fin m)
    (f : Fin (2 ^ p) → Bool) (hnone : ∀ a, f a = false) :
    circuitSuccessProb φ idx f = 0 := by
  simp [circuitSuccessProb, hnone]

/-- **BBHT unknown-multiplicity circuit success guarantee (repairs Discrepancy #2)**:
averaging `groverCircuit` uniformly over iteration counts `k ∈ {0, 1, ..., ⌊√(2^p)⌋}` (at most
`⌊√(2^p)⌋` oracle calls) achieves success probability `≥ 1 / 4` whenever `∃ a, f a = true`,
uniformly over EVERY nonzero multiplicity `t ∈ {1, ..., 2^p}`. -/
theorem circuitSuccessProb_randomGroverCircuit_ge_quarter {m p : ℕ} (hp : 1 ≤ p)
    (idx : Fin p ↪ Fin m) (diffAnc : Fin (p - 1) ↪ Fin m)
    (hdisj : Disjoint (Finset.univ.image idx) (Finset.univ.image diffAnc))
    (phaseOracleCirc : LayeredCircuit m) (base : Fin m → Bool)
    (hbase_idx : ∀ b : Fin p, base (idx b) = false)
    (hbase_anc : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (f : Fin (2 ^ p) → Bool)
    (horacle : ∀ a : Fin (2 ^ p),
      phaseOracleCirc.eval (ket (setIdx base idx a)) =
        (if f a then (-1 : ℂ) else 1) • ket (setIdx base idx a))
    (hex : ∃ a : Fin (2 ^ p), f a = true) :
    (1 : ℝ) / 4 ≤
      (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
        circuitSuccessProb
          ((groverCircuit hp idx diffAnc hdisj phaseOracleCirc k).eval (ket base)) idx f) /
        (Nat.sqrt (2 ^ p) + 1 : ℕ) := by
  have hterm : ∀ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
      circuitSuccessProb
        ((groverCircuit hp idx diffAnc hdisj phaseOracleCirc k).eval (ket base)) idx f =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p) (weight f)) ^ 2 := fun k _ ↦
    circuitSuccessProb_groverCircuit_eq_sin_sq hp idx diffAnc hdisj phaseOracleCirc base
      hbase_idx hbase_anc f horacle k
  rw [Finset.sum_congr rfl hterm]
  have hrg := (randomGrover_search (N := 2 ^ p) (by positivity)).2.2 f hex
  rw [sum_regProb_run_randomGrover (by positivity) le_rfl f] at hrg
  exact hrg

/-! ### Direct Instantiations on the Three Concrete Paper Oracles ($P_\psi, P_\varphi, P_\rho$) -/

/-- Exact `sin²` success probability of Grover search over shifts `j : Fin (2^p)` using the
concrete elementary-gate $P_\psi$ oracle (`pPsiCircuit`, Fig. 3). -/
theorem circuitSuccessProb_grover_pPsi {m p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (jReg : Fin p ↪ Fin m) (diffAnc : Fin (p - 1) ↪ Fin m)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (uPsiAncSize p w) ↪ Fin m)
    (hjd_diff : Disjoint (Finset.univ.image jReg) (Finset.univ.image diffAnc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (base : Fin m → Bool)
    (hbase_j : ∀ b : Fin p, base (jReg b) = false)
    (hbase_diff : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (hbase_out : base out = false)
    (hbase_anc : ∀ i : Fin (uPsiAncSize p w), base (anc i) = false)
    (hd : decodeBits (base ∘ dReg) ≤ 2 ^ p) (k : ℕ) :
    circuitSuccessProb
      ((groverCircuit hp jReg diffAnc hjd_diff
        (pPsiCircuit hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja
          hxy hxd hxo hxa hyd hyo hya hdo hda hao) k).eval (ket base))
      jReg (fun j : Fin (2 ^ p) ↦
        psiPred (readStr base xStr) (readStr base yStr) j.val (decodeBits (base ∘ dReg))) =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p) (weight (fun j : Fin (2 ^ p) ↦
        psiPred (readStr base xStr) (readStr base yStr) j.val
          (decodeBits (base ∘ dReg))))) ^ 2 := by
  refine circuitSuccessProb_groverCircuit_eq_sin_sq hp jReg diffAnc hjd_diff _ base hbase_j
    hbase_diff _ (fun j ↦ ?_) k
  have hj_out : setIdx base jReg j out = false := by
    rw [setIdx_of_notMem _ _ _ hjo, hbase_out]
  have hj_anc : ∀ i : Fin (uPsiAncSize p w), setIdx base jReg j (anc i) = false := fun i ↦ by
    rw [setIdx_of_notMem _ _ _ (fun hm ↦ Finset.disjoint_left.mp hja hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hbase_anc i]
  have hj_d : setIdx base jReg j ∘ dReg = base ∘ dReg := funext fun i ↦
    setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hjd hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hj_x : readStr (setIdx base jReg j) xStr = readStr base xStr := by
    funext r c
    exact setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hjx hm
      (image_embRow_subset xStr r (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hj_y : readStr (setIdx base jReg j) yStr = readStr base yStr := by
    funext r c
    exact setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hjy hm
      (image_embRow_subset yStr r (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hP := eval_pPsiCircuit_ket hw jReg xStr yStr dReg out anc hjx hjy hjd hjo hja
    hxy hxd hxo hxa hyd hyo hya hdo hda hao (setIdx base jReg j) hj_out hj_anc (by rwa [hj_d])
  simpa [hj_x, hj_y, hj_d, decodeBits_setIdx] using hP

/-- Exact `sin²` success probability of Grover search over positions `i : Fin (2^p)` using the
repaired elementary-gate $P_\varphi$ oracle (`pPhiCircuit`, Section 4.2). -/
theorem circuitSuccessProb_grover_pPhi {m p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (diffAnc : Fin (p - 1) ↪ Fin m)
    (jReg : Fin p ↪ Fin m) (xStr yStr : Fin (2 ^ p * w) ↪ Fin m)
    (dReg : Fin (p + 1) ↪ Fin m) (out : Fin m) (anc : Fin (uPhiAncSize p w) ↪ Fin m)
    (hid_diff : Disjoint (Finset.univ.image iReg) (Finset.univ.image diffAnc))
    (hij : Disjoint (Finset.univ.image iReg) (Finset.univ.image jReg))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hiy : Disjoint (Finset.univ.image iReg) (Finset.univ.image yStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hjx : Disjoint (Finset.univ.image jReg) (Finset.univ.image xStr))
    (hjy : Disjoint (Finset.univ.image jReg) (Finset.univ.image yStr))
    (hjd : Disjoint (Finset.univ.image jReg) (Finset.univ.image dReg))
    (hjo : out ∉ Finset.univ.image jReg)
    (hja : Disjoint (Finset.univ.image jReg) (Finset.univ.image anc))
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hyo : out ∉ Finset.univ.image yStr)
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (base : Fin m → Bool)
    (hbase_i : ∀ b : Fin p, base (iReg b) = false)
    (hbase_diff : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (hbase_out : base out = false)
    (hbase_anc : ∀ i : Fin (uPhiAncSize p w), base (anc i) = false)
    (hd : decodeBits (base ∘ dReg) ≤ 2 ^ p) (k : ℕ) :
    circuitSuccessProb
      ((groverCircuit hp iReg diffAnc hid_diff
        (pPhiCircuit hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
          hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao) k).eval (ket base))
      iReg (fun i : Fin (2 ^ p) ↦
        phiPred (readStr base xStr) (readStr base yStr) i.val
          (decodeBits (base ∘ jReg)) (decodeBits (base ∘ dReg))) =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p) (weight (fun i : Fin (2 ^ p) ↦
        phiPred (readStr base xStr) (readStr base yStr) i.val
          (decodeBits (base ∘ jReg)) (decodeBits (base ∘ dReg))))) ^ 2 := by
  refine circuitSuccessProb_groverCircuit_eq_sin_sq hp iReg diffAnc hid_diff _ base hbase_i
    hbase_diff _ (fun i ↦ ?_) k
  have hi_out : setIdx base iReg i out = false := by
    rw [setIdx_of_notMem _ _ _ hio, hbase_out]
  have hi_anc : ∀ t : Fin (uPhiAncSize p w), setIdx base iReg i (anc t) = false := fun t ↦ by
    rw [setIdx_of_notMem _ _ _ (fun hm ↦ Finset.disjoint_left.mp hia hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))), hbase_anc t]
  have hi_j : setIdx base iReg i ∘ jReg = base ∘ jReg := funext fun t ↦
    setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hij hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hi_d : setIdx base iReg i ∘ dReg = base ∘ dReg := funext fun t ↦
    setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hid hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hi_x : readStr (setIdx base iReg i) xStr = readStr base xStr := by
    funext r c
    exact setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hix hm
      (image_embRow_subset xStr r (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hi_y : readStr (setIdx base iReg i) yStr = readStr base yStr := by
    funext r c
    exact setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hiy hm
      (image_embRow_subset yStr r (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hP := eval_pPhiCircuit_ket hw iReg jReg xStr yStr dReg out anc hij hix hiy hid hio hia
    hjx hjy hjd hjo hja hxy hxd hxo hxa hyd hyo hya hdo hda hao
    (setIdx base iReg i) hi_out hi_anc (by rwa [hi_d])
  simpa [hi_x, hi_y, hi_j, hi_d, decodeBits_setIdx] using hP

/-- Exact `sin²` success probability of Grover search over positions `i : Fin (2^p)` using the
elementary-gate $P_\rho$ oracle (`pRhoCircuit`, Section 5, LPS). -/
theorem circuitSuccessProb_grover_pRho {m p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (iReg : Fin p ↪ Fin m) (diffAnc : Fin (p - 1) ↪ Fin m)
    (xStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (uRhoAncSize p w) ↪ Fin m)
    (hid_diff : Disjoint (Finset.univ.image iReg) (Finset.univ.image diffAnc))
    (hix : Disjoint (Finset.univ.image iReg) (Finset.univ.image xStr))
    (hid : Disjoint (Finset.univ.image iReg) (Finset.univ.image dReg))
    (hio : out ∉ Finset.univ.image iReg)
    (hia : Disjoint (Finset.univ.image iReg) (Finset.univ.image anc))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxo : out ∉ Finset.univ.image xStr)
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hdo : out ∉ Finset.univ.image dReg)
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hao : out ∉ Finset.univ.image anc)
    (base : Fin m → Bool)
    (hbase_i : ∀ b : Fin p, base (iReg b) = false)
    (hbase_diff : ∀ i : Fin (p - 1), base (diffAnc i) = false)
    (hbase_out : base out = false)
    (hbase_anc : ∀ i : Fin (uRhoAncSize p w), base (anc i) = false)
    (hd : decodeBits (base ∘ dReg) ≤ 2 ^ p) (k : ℕ) :
    circuitSuccessProb
      ((groverCircuit hp iReg diffAnc hid_diff
        (pRhoCircuit hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa hdo hda hao) k).eval
          (ket base))
      iReg (fun i : Fin (2 ^ p) ↦
        rhoPred (readStr base xStr) i.val (decodeBits (base ∘ dReg))) =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p) (weight (fun i : Fin (2 ^ p) ↦
        rhoPred (readStr base xStr) i.val (decodeBits (base ∘ dReg))))) ^ 2 := by
  refine circuitSuccessProb_groverCircuit_eq_sin_sq hp iReg diffAnc hid_diff _ base hbase_i
    hbase_diff _ (fun i ↦ ?_) k
  have hi_out : setIdx base iReg i out = false := by
    rw [setIdx_of_notMem _ _ _ hio, hbase_out]
  have hi_anc : ∀ t : Fin (uRhoAncSize p w), setIdx base iReg i (anc t) = false := fun t ↦ by
    rw [setIdx_of_notMem _ _ _ (fun hm ↦ Finset.disjoint_left.mp hia hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))), hbase_anc t]
  have hi_d : setIdx base iReg i ∘ dReg = base ∘ dReg := funext fun t ↦
    setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hid hm
      (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have hi_x : readStr (setIdx base iReg i) xStr = readStr base xStr := by
    funext r c
    exact setIdx_of_notMem _ _ _ fun hm ↦ Finset.disjoint_left.mp hix hm
      (image_embRow_subset xStr r (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hP := eval_pRhoCircuit_ket hw iReg xStr dReg out anc hix hid hio hia hxd hxo hxa
    hdo hda hao (setIdx base iReg i) hi_out hi_anc (by rwa [hi_d])
  simpa [hi_x, hi_d, decodeBits_setIdx] using hP

end

end Papers.arxiv_2309_01250
