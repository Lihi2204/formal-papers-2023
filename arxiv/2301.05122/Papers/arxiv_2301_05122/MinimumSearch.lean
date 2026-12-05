module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton S. Albino, Lucas Q. Galvão, Ethan
   Hansen, Mauro Q. Nooblath Neto, Clebson Cruz, "Quantum algorithm for finding minimum values
   in a Quantum Random Access Memory", arXiv:2301.05122, https://arxiv.org/abs/2301.05122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05122.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum Minimum Search (QMS) in a QRAM and Complexity Analysis (`arXiv:2301.05122`, Section II)

Formalizes Section II of Albino, Galvão, Hansen, Nooblath Neto, and Cruz (`arXiv:2301.05122`):

1. **QRAM synthesis and state preparation (`main.tex:106-118`, Equations (1)–(2), Figure 2)**:
   normalization of `qramInitReg`, preparation `qramRegUnitary y (qramInitReg n m) =
   qramLoadedReg y`, involutivity of `qramRegUnitary`, synthesis from multi-controlled NOT gates
   `mcxCellPerm`, and preservation of `minWord` under sentinel padding `padDatabase`.
2. **Phase kickback, open-control synthesis, and QRAM-Grover evolution (`main.tex:119-237`,
   Figure 1, Algorithm 1, Figures 3, 5, 6)**: `X`-conjugation realization of open-circle MSB-prefix
   controls, intertwining of `qmsGroverStep` with `Cslib.Quantum.grover`, zero-match stationarity,
   `O(√(2^n / t))` per-stage amplification, and `c`-bit adaptive QMS correctness.
3. **Complete symbolic analysis of the 5-item QRAM example (`main.tex:178-235`, Figures 2–7)**:
   verifies Iterations 1, 2, and 3/4 for `y = [5, 4, 12, 10, 8]` stored in a 3-address, 4-data
   qubit QRAM (`y_min = 4` at `|001⟩`).
4. **Classical vs. quantum complexity analysis (`main.tex:239-249`, Figure 8)**: `N`-query classical
   deterministic decision-tree lower bound, `N - 1` sequential comparison bound, `3k - 2`
   simultaneous min-max tournament bound on `2k` items, `Ω(√(2^n))` quantum QRAM query lower bound,
   and Figure 8 crossover thresholds (`c_q ∈ {6, 14}`).
-/

public section

namespace Papers.arxiv_2301_05122

open Finset Real PaperLib PaperLib.Quantum Cslib Cslib.BitString Cslib.Quantum

/-! ### 1. QRAM loading, MCX decomposition, and sentinel padding (Section II.A) -/

section QramLoading

/-- Every `BitString m` is its own additive inverse (`-w = w`) under bitwise XOR. -/
theorem qramData_neg_eq_self {m : ℕ} (w : QramData m) : -w = w :=
  neg_eq_iff_add_eq_zero.mpr (BitString.add_self w)

/-- Subtracting `w` on `QramData m` coincides with XOR addition `z + w`. -/
theorem qramData_sub_eq_add {m : ℕ} (z w : QramData m) : z - w = z + w := by
  rw [sub_eq_add_neg, qramData_neg_eq_self]

/-- **Equation (1) normalization**: `qramInitReg n m` is a unit quantum state. -/
theorem norm_qramInitReg (n m : ℕ) : ‖qramInitReg n m‖ = 1 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hsq : ‖qramInitReg n m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner : ∀ x : QramAddr n,
        (∑ z : QramData m, ‖(qramInitReg n m).ofLp (x, z)‖ ^ 2) = (2 ^ n : ℝ)⁻¹ := fun x ↦ by
      rw [Finset.sum_eq_single (0 : QramData m)
        (fun z _ hz ↦ by rw [qramInitReg_ne_zero x hz]; simp) (by simp)]
      simp [Real.sq_sqrt h2n.le]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ h2n.ne']
  nlinarith [norm_nonneg (qramInitReg n m)]

/-- **Equation (2) (`main.tex:113-115`)**: applying the QRAM operator `qramRegUnitary y` (`U_X`)
to `qramInitReg n m` (`|\psi_0\rangle`) produces the loaded superposition `qramLoadedReg y`
(`|\psi_1\rangle`). -/
theorem qramRegUnitary_qramInitReg {n m : ℕ} (y : QramAddr n → QramData m) :
    qramRegUnitary y (qramInitReg n m) = qramLoadedReg y := by
  ext ⟨x, z⟩
  rw [qramRegUnitary_ofLp, qramLoadedReg_ofLp]
  by_cases hzy : z = y x
  · subst hzy
    simp
  · have hne : z + y x ≠ 0 := fun h ↦
      hzy (by simpa [BitString.add_cancel_right] using congrArg (· + y x) h)
    simp [qramInitReg_ne_zero x hne, hzy]

/-- `qramRegUnitary y` is self-inverse (`U_X (U_X \psi) = \psi`). -/
theorem qramRegUnitary_involutive {n m : ℕ} (y : QramAddr n → QramData m)
    (ψ : QramRegState n m) :
    qramRegUnitary y (qramRegUnitary y ψ) = ψ := by
  ext ⟨x, z⟩
  rw [qramRegUnitary_ofLp, qramRegUnitary_ofLp, BitString.add_cancel_right]

/-- Composing elementary MCX gates `mcxCellPerm x₀ j` over all set bits `j` of a word `w`
implements the single-cell block `(x, z) ↦ (x, if x = x₀ then z + w else z)` (gray block of
Figure 2 `uxcircuit`, `main.tex:182-188`). -/
theorem listProd_mcxCellPerm_apply {n m : ℕ} (x₀ : QramAddr n) (w : QramData m)
    (xz : QramAddr n × QramData m) :
    ((List.finRange m).map fun j ↦
      if w j then mcxCellPerm x₀ j else 1).prod xz =
      (xz.1, if xz.1 = x₀ then xz.2 + w else xz.2) := by
  have hexpand : w = ∑ j : Fin m, if w j then Pi.single j true else 0 := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · cases w k
      · simp; rfl
      · simp
    · intro j _ hjk
      cases w j
      · simp
      · simp [Pi.single_eq_of_ne hjk.symm]
    · simp
  have hact : ∀ (L : List (Fin m)) (p : QramAddr n × QramData m),
      (L.map fun j ↦ if w j then mcxCellPerm x₀ j else 1).prod p =
        (p.1, if p.1 = x₀ then
          p.2 + (L.map fun j ↦ if w j then Pi.single j true else (0 : QramData m)).sum
        else p.2) := by
    intro L
    induction L with
    | nil =>
      rintro ⟨x, z⟩
      by_cases hx : x = x₀ <;> simp [hx]
    | cons j tl ih =>
      rintro ⟨x, z⟩
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.sum_cons]
      by_cases hx : x = x₀
      · cases w j <;> simp [hx, add_left_comm, add_comm]
      · cases w j <;> simp [hx]
  rw [hact, ← Fin.sum_univ_def]
  congr 1
  split_ifs
  · rw [← hexpand]
  · rfl

/-- Unsigned value of `maxData m` is `2 ^ m - 1` (the maximum `m`-bit integer). -/
theorem val_equivFin_maxData (m : ℕ) :
    (BitString.equivFin m (maxData m) : ℕ) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [val_equivFin_succ]
    have hinit : Fin.init (maxData (m + 1)) = maxData m := rfl
    have hlast : maxData (m + 1) (Fin.last m) = true := rfl
    rw [hinit, ih, hlast, Bool.toNat_true, one_mul, pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    omega

/-- Every `m`-bit word has unsigned value at most `maxData m`. -/
theorem equivFin_le_maxData {m : ℕ} (w : QramData m) :
    BitString.equivFin m w ≤ BitString.equivFin m (maxData m) := by
  rw [Fin.le_iff_val_le_val, val_equivFin_maxData]
  have hlt := (BitString.equivFin m w).isLt
  omega

/-- **Sentinel padding correctness**: for any nonempty dataset `raw : Fin K → QramData m` fitting
in a `2 ^ n`-cell QRAM (`1 ≤ K ≤ 2 ^ n`), the minimum over `padDatabase n m raw` equals the exact
minimum `minWord raw` of the unpadded dataset. -/
theorem minWord_padDatabase {K n m : ℕ} [NeZero K] (hK : K ≤ 2 ^ n)
    (raw : Fin K → QramData m) :
    minWord (padDatabase n m raw) = minWord raw := by
  symm
  apply eq_minWord_of_le
  · obtain ⟨i, hi⟩ := exists_eq_minWord raw
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hK⟩, ?_⟩
    rw [padDatabase_of_lt raw i.isLt, hi]
  · intro x
    by_cases hx : x.val < K
    · rw [padDatabase_of_lt raw hx]
      exact equivFin_minWord_le raw ⟨x.val, hx⟩
    · rw [padDatabase_of_ge raw hx]
      exact equivFin_le_maxData (minWord raw)

end QramLoading

/-! ### 2. Open-control synthesis, phase kickback, and QRAM-Grover evolution (Section II.B) -/

section QmsCircuitEvolution

/-- **Figures 3, 5, 6 gate synthesis**: conjugating the all-`1`-controlled prefix NOT gate
`closedPrefixFlipPerm hk` by the Pauli-`X` mask `dataXorPerm (openControlMask hk p)` on the `0`-bits
of `p` realizes `prefixFlipPerm hk p`. -/
theorem prefixFlipPerm_eq_conj_openControlMask {n m k : ℕ} (hk : k ≤ m) (p : BitString k) :
    (dataXorPerm (n := n) (openControlMask hk p) *
        closedPrefixFlipPerm hk *
        dataXorPerm (n := n) (openControlMask hk p)) =
      prefixFlipPerm hk p := by
  ext ⟨x, z, b⟩ : 1
  simp only [Equiv.Perm.mul_apply, dataXorPerm_apply, closedPrefixFlipPerm_apply,
    prefixFlipPerm_apply, BitString.add_cancel_right]
  have hiff : msbPrefix k hk (z + openControlMask hk p) = (fun _ ↦ true) ↔
      msbPrefix k hk z = p := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hj : m - k ≤ m - k + i.val := Nat.le_add_right _ _
    have hidx : (m - k + i.val) - (m - k) = i.val := by omega
    change xor (z ⟨m - k + i.val, by omega⟩)
        (openControlMask hk p ⟨m - k + i.val, by omega⟩) = true ↔
      z ⟨m - k + i.val, by omega⟩ = p i
    rw [openControlMask_of_le hk p hj]
    have hfin : (⟨(m - k + i.val) - (m - k), by omega⟩ : Fin k) = i := Fin.ext hidx
    rw [hfin]
    cases z ⟨m - k + i.val, by omega⟩ <;> cases p i <;> decide
  by_cases h : msbPrefix k hk z = p
  · simp [h, hiff.mpr h]
  · have hnot : ¬msbPrefix k hk (z + openControlMask hk p) = (fun _ ↦ true) :=
      fun hc ↦ h (hiff.mp hc)
    simp [h, hnot]

/-- Three-register QRAM unitary `qramUnitary y` is self-inverse (`U_X^2 = I`). -/
theorem qramUnitary_self {n m : ℕ} (y : QramAddr n → QramData m) (ψ : QmsState n m) :
    qramUnitary y (qramUnitary y ψ) = ψ := by
  ext ⟨x, z, b⟩
  rw [qramUnitary_ofLp, qramUnitary_ofLp, qramData_sub_eq_add, qramData_sub_eq_add,
    BitString.add_cancel_right]

/-- The adjoint `(qramUnitary y).symm` (`U_X^\dagger`) coincides with `qramUnitary y`. -/
@[simp]
theorem qramUnitary_symm {n m : ℕ} (y : QramAddr n → QramData m) :
    (qramUnitary y).symm = qramUnitary y := by
  ext ψ : 1
  exact (qramUnitary y).symm_apply_eq.mpr (qramUnitary_self y ψ).symm

/-- Embedding `uniform (2 ^ n)` via `qmsEmbedGrover n m` recovers `qmsInitState n m`
(Algorithm 1, Step 2). -/
theorem qmsEmbedGrover_uniform (n m : ℕ) :
    qmsEmbedGrover n m (uniform (2 ^ n)) = qmsInitState n m := by
  ext ⟨x, z, b⟩
  rw [qmsEmbedGrover_ofLp, qmsInitState_ofLp]
  simp [uniform]

/-- `qmsInitState n m` is a unit vector (`‖|\psi_0\rangle‖ = 1`). -/
theorem norm_qmsInitState (n m : ℕ) : ‖qmsInitState n m‖ = 1 := by
  rw [← qmsEmbedGrover_uniform, LinearIsometry.norm_map]
  exact norm_uniform (pow_pos zero_lt_two n)

/-- **Algorithm 1, Step 3 (`main.tex:150`)**: applying `qramUnitary y` to `qmsInitState n m`
produces `qmsLoadedState y`. -/
theorem qramUnitary_qmsInitState {n m : ℕ} (y : QramAddr n → QramData m) :
    qramUnitary y (qmsInitState n m) = qmsLoadedState y := by
  ext ⟨x, z, b⟩
  rw [qramUnitary_ofLp, qramData_sub_eq_add, qmsInitState_ofLp, qmsLoadedState_ofLp]
  have hiff : z + y x = 0 ↔ z = y x := by
    constructor
    · intro h
      simpa [BitString.add_cancel_right] using congrArg (· + y x) h
    · rintro rfl
      exact BitString.add_self (y x)
  simp [hiff]

/-- **Algorithm 1, Step 4 (`main.tex:152`, Figure 1)**: conjugating `prefixPhaseGate hk p` by
`qramUnitary y` (`U_X^\dagger P_p U_X`) on any embedded control-`true` state `qmsEmbedGrover n m φ`
implements `phaseOracle (prefixPred hk y p)` on the address state `φ` while uncomputing the QRAM
data register back to `|0^m⟩` and keeping the ancilla in `|-⟩`. -/
theorem qmsPhaseKickback_embed {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) {φ : State (2 ^ n) Unit}
    (hctrl : ∀ x, φ.ofLp (x, false, ()) = 0) :
    (qramUnitary y).symm (prefixPhaseGate hk p (qramUnitary y (qmsEmbedGrover n m φ))) =
      qmsEmbedGrover n m (phaseOracle (prefixPred hk y p) φ) := by
  rw [qramUnitary_symm]
  ext ⟨x, z, b⟩
  rw [qramUnitary_ofLp, prefixPhaseGate_ofLp, qramUnitary_ofLp, qmsEmbedGrover_ofLp,
    qmsEmbedGrover_ofLp, qramData_sub_eq_add, qramData_sub_eq_add, BitString.add_cancel_right]
  by_cases hz : z = 0
  · subst hz
    rw [zero_add]
    have hxor : (if msbPrefix k hk (y x) = p then !b else b) =
        xor b (prefixPred hk y p x) := by
      rw [prefixPred_apply]
      by_cases hp : msbPrefix k hk (y x) = p <;> simp [hp]
    simp only [↓reduceIte, hctrl x, zero_mul, add_zero, phaseOracle_apply, Bool.true_and,
      Bool.false_and, Bool.false_eq_true, one_mul, hxor, ketMinus_xor]
    ring
  · simp [hz]

/-- **Algorithm 1, Step 5 (`main.tex:154`)**: `qmsDiffuser n m` intertwines `qmsEmbedGrover n m`
with `Cslib.Quantum.diffusion (2 ^ n)` on all control-`true` Grover states. -/
theorem qmsDiffuser_embed {n m : ℕ} {φ : State (2 ^ n) Unit}
    (hctrl : ∀ x, φ.ofLp (x, false, ()) = 0) :
    qmsDiffuser n m (qmsEmbedGrover n m φ) =
      qmsEmbedGrover n m (diffusion (2 ^ n) φ) := by
  have h2n : 0 < 2 ^ n := pow_pos zero_lt_two n
  ext ⟨x, z, b⟩
  rw [qmsDiffuser_ofLp, qmsEmbedGrover_ofLp, qmsEmbedGrover_ofLp]
  by_cases hz : z = 0
  · subst hz
    have hdiff_t := diffusion_apply h2n φ (x, true, ())
    have hdiff_f := diffusion_apply h2n φ (x, false, ())
    simp only [groverControl_mk, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_sub,
      hctrl x, neg_zero] at hdiff_t hdiff_f
    have hsum_eq : (∑ q : QramAddr n × Bool × Unit,
        if groverControl q then φ.ofLp q else 0) =
        ∑ x' : QramAddr n, φ.ofLp (x', true, ()) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp
    rw [hsum_eq, Nat.cast_pow, Nat.cast_ofNat] at hdiff_t
    have hslice : ∀ x' : QramAddr n,
        (qmsEmbedGrover n m φ).ofLp (x', 0, b) =
          φ.ofLp (x', true, ()) * ketMinus.ofLp b := fun x' ↦ by
      rw [qmsEmbedGrover_ofLp]
      simp [hctrl x']
    simp_rw [hslice]
    simp only [↓reduceIte, hctrl x, hdiff_f, zero_mul, add_zero, ← Finset.sum_mul, hdiff_t]
    ring
  · have hslice : ∀ x' : QramAddr n, (qmsEmbedGrover n m φ).ofLp (x', z, b) = 0 := fun x' ↦ by
      rw [qmsEmbedGrover_ofLp]
      simp [hz]
    simp [hslice, hz]

private theorem run_grover_ctrl_false {N : ℕ} (hN : 0 < N) (f : Fin N → Bool)
    (r : ℕ) (x : Fin N) :
    (run (grover N) (uniform N) f r).ofLp (x, false, ()) = 0 := by
  rw [run_grover_of_weight hN f r (x, false, ())]
  simp

/-- **Full Figure 1 Circuit Evolution Theorem**: iterating `qmsGroverStep y hk p` `r` times from
`qmsInitState n m` produces `qmsEmbedGrover n m` applied to `r` steps of `Cslib.Quantum.grover`
for `prefixPred hk y p`. -/
theorem iterate_qmsGroverStep_qmsInitState {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (r : ℕ) :
    (qmsGroverStep y hk p)^[r] (qmsInitState n m) =
      qmsEmbedGrover n m
        (run (grover (2 ^ n)) (uniform (2 ^ n)) (prefixPred hk y p) r) := by
  have h2n : 0 < 2 ^ n := pow_pos zero_lt_two n
  induction r with
  | zero =>
    simp [run, grover, qmsEmbedGrover_uniform]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, qmsGroverStep_apply]
    have hctrl : ∀ x,
        (run (grover (2 ^ n)) (uniform (2 ^ n)) (prefixPred hk y p) r).ofLp (x, false, ()) = 0 :=
      run_grover_ctrl_false h2n (prefixPred hk y p) r
    have hctrl_po : ∀ x,
        (phaseOracle (prefixPred hk y p)
          (run (grover (2 ^ n)) (uniform (2 ^ n)) (prefixPred hk y p) r)).ofLp
          (x, false, ()) = 0 := fun x ↦ by
      simp [hctrl x]
    rw [qmsPhaseKickback_embed y hk p hctrl, qmsDiffuser_embed hctrl_po]
    simp [run, grover]

/-- Measuring the top `n` address qubits of `qmsEmbedGrover n m φ` on any control-`true` state `φ`
has the exact outcome distribution `Cslib.Quantum.regProb φ`. -/
theorem qmsAddrProb_embed {n m : ℕ} {φ : State (2 ^ n) Unit}
    (hctrl : ∀ x, φ.ofLp (x, false, ()) = 0) (x : QramAddr n) :
    qmsAddrProb (qmsEmbedGrover n m φ) x = regProb φ x := by
  rw [qmsAddrProb_eq_sum, Finset.sum_eq_single (0 : QramData m)
    (fun z _ hz ↦ by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [qmsEmbedGrover_ofLp]
      simp [hz]) (by simp),
    regProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  rw [qmsEmbedGrover_ofLp, qmsEmbedGrover_ofLp]
  simp only [↓reduceIte, hctrl x, zero_mul, add_zero, norm_mul, mul_pow,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hkm : ‖ketMinus.ofLp true‖ ^ 2 + ‖ketMinus.ofLp false‖ ^ 2 = 1 := by
    have h1 := norm_ketMinus
    have h2 : ‖ketMinus‖ ^ 2 = 1 := by rw [h1, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fintype.sum_bool] at h2
  linear_combination ‖φ.ofLp (x, true, ())‖ ^ 2 * hkm

/-- Address measurement probability after `r` QRAM-Grover steps equals `regProb` of `grover`. -/
theorem qmsAddrProb_iterate {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (r : ℕ) (x : QramAddr n) :
    qmsAddrProb ((qmsGroverStep y hk p)^[r] (qmsInitState n m)) x =
      regProb (run (grover (2 ^ n)) (uniform (2 ^ n)) (prefixPred hk y p) r) x := by
  rw [iterate_qmsGroverStep_qmsInitState]
  exact qmsAddrProb_embed (run_grover_ctrl_false (pow_pos zero_lt_two n) _ r) x

/-- **Closed-form QMS prefix stage probability**: after `r` QRAM-Grover steps, the total probability
of measuring an address whose value matches `k`-bit MSB prefix `p` is
`sin ((2 * r + 1) * searchAngle (2 ^ n) t) ^ 2`, where `t = weight (prefixPred hk y p)`. -/
theorem sum_qmsAddrProb_prefix {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (r : ℕ) :
    (∑ x with prefixPred hk y p x = true,
      qmsAddrProb ((qmsGroverStep y hk p)^[r] (qmsInitState n m)) x) =
      Real.sin ((2 * r + 1) * searchAngle (2 ^ n) (weight (prefixPred hk y p))) ^ 2 := by
  simp_rw [qmsAddrProb_iterate]
  exact sum_regProb_run_grover (pow_pos zero_lt_two n) (prefixPred hk y p) r

/-- **Zero-match stationarity (`main.tex:218`)**: when no QRAM entry has `k`-bit MSB prefix `p`,
every iteration of `qmsGroverStep y hk p` leaves `qmsInitState n m` unchanged (zero rotation), and
measuring any address `x` has uniform probability `1 / 2 ^ n`. -/
theorem qmsGroverStep_no_match {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (hnone : ∀ x, msbPrefix k hk (y x) ≠ p) (r : ℕ) :
    (qmsGroverStep y hk p)^[r] (qmsInitState n m) = qmsInitState n m ∧
      ∀ x : QramAddr n,
        qmsAddrProb ((qmsGroverStep y hk p)^[r] (qmsInitState n m)) x = (2 ^ n : ℝ)⁻¹ := by
  have hpred : prefixPred hk y p = fun _ ↦ false := by
    funext x
    rw [prefixPred_apply]
    exact decide_eq_false (hnone x)
  have h2n : 0 < 2 ^ n := pow_pos zero_lt_two n
  have hstate : (qmsGroverStep y hk p)^[r] (qmsInitState n m) = qmsInitState n m := by
    rw [iterate_qmsGroverStep_qmsInitState, hpred, run_grover_false h2n, qmsEmbedGrover_uniform]
  refine ⟨hstate, fun x ↦ ?_⟩
  rw [qmsAddrProb_iterate, hpred, run_grover_false h2n, regProb_eq_sum,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton]
  have hpos : (0 : ℝ) ≤ 2 ^ n := by positivity
  simp [uniform, Real.sq_sqrt hpos]

/-- **Per-stage `O(√(2^n / t))` amplification (`main.tex:85, 96, 152-156, 236`)**: if `t ≥ 1`
cells in the QRAM match `k`-bit MSB prefix `p`, running `T = groverOptIter (2 ^ n) t` QRAM-Grover
iterations (`T ≤ (π / 4) * √(2 ^ n / t)`, using `2 * T` QRAM queries) amplifies the probability of
measuring a matching cell to at least `max (1 - t / 2 ^ n) (1 / 2)`. -/
theorem qms_stage_amplification {n m k : ℕ} (y : QramAddr n → QramData m)
    (hk : k ≤ m) (p : BitString k) (hex : ∃ x, msbPrefix k hk (y x) = p) :
    let t := weight (prefixPred hk y p)
    let T := groverOptIter (2 ^ n) t
    1 - (t : ℝ) / (2 ^ n : ℝ) ≤
        (∑ x with prefixPred hk y p x = true,
          qmsAddrProb ((qmsGroverStep y hk p)^[T] (qmsInitState n m)) x) ∧
      1 / 2 ≤
        (∑ x with prefixPred hk y p x = true,
          qmsAddrProb ((qmsGroverStep y hk p)^[T] (qmsInitState n m)) x) ∧
      (T : ℝ) ≤ Real.pi * Real.sqrt ((2 ^ n : ℝ) / t) / 4 := by
  obtain ⟨x₀, hx₀⟩ := hex
  have hex_pred : ∃ x, prefixPred hk y p x = true := by
    refine ⟨x₀, ?_⟩
    rw [prefixPred_apply]
    exact decide_eq_true hx₀
  have h := grover_of_weight_success (pow_pos zero_lt_two n) (prefixPred hk y p) hex_pred
  simp_rw [qmsAddrProb_iterate]
  simpa using h

/-- **Algorithm 1 (`main.tex:141-175, 236, 241`) end-to-end correctness and query complexity**:
given an initial sampled cell `x₀ : QramAddr n` whose stored value `y x₀` requires `c ≤ m` binary
digits (`val(y x₀) < 2 ^ c`), the `c`-stage adaptive QMS procedure `quantumMinWordPMF` finds the
exact minimum `minWord y` with probability at least `(1 - (9 / 16) ^ R) ^ c` using
`c * R * orRange (2 ^ n) ≤ 4 * c * R * √(2 ^ n) + 4 * c * R` oracle stages. -/
theorem qms_algorithm_correctness {n m c : ℕ} (hc : c ≤ m)
    (y : QramAddr n → QramData m) {x₀ : QramAddr n}
    (hx₀ : (BitString.equivFin m (y x₀) : ℕ) < 2 ^ c) (R : ℕ) :
    (1 - (9 / 16 : ℝ) ^ R) ^ c ≤
        (quantumMinWordPMF (pow_pos zero_lt_two n) y c hc R (minWord y)).toReal ∧
      ((c * R * orRange (2 ^ n) : ℕ) : ℝ) ≤
        4 * c * R * Real.sqrt (2 ^ n) + 4 * c * R := by
  refine ⟨quantumMinWordPMF_minWord_ge hc y hx₀ R, ?_⟩
  have hsqrt : (Nat.sqrt (2 ^ n) : ℝ) ≤ Real.sqrt (2 ^ n : ℕ) := Real.nat_sqrt_le_real_sqrt
  have hnonneg : (0 : ℝ) ≤ 4 * (c : ℝ) * R := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsqrt hnonneg
  simp only [orRange, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_pow] at hmul ⊢
  linarith

end QmsCircuitEvolution

/-! ### 3. Complete worked example `[5, 4, 12, 10, 8]` (`main.tex:178-235`, Figures 2–7) -/

section WorkedExample

/-- Raw 5-element dataset `[5, 4, 12, 10, 8]` from `main.tex:178` encoded as 4-bit unsigned words
`{|0101⟩, |0100⟩, |1100⟩, |1010⟩, |1000⟩}`. -/
def exampleRawDataset : Fin 5 → QramData 4
  | 0 => (BitString.equivFin 4).symm 5
  | 1 => (BitString.equivFin 4).symm 4
  | 2 => (BitString.equivFin 4).symm 12
  | 3 => (BitString.equivFin 4).symm 10
  | 4 => (BitString.equivFin 4).symm 8

/-- 3-address-qubit (`2 ^ 3 = 8`), 4-data-qubit QRAM storing `[5, 4, 12, 10, 8]` at addresses
`0..4` with sentinel `15 = |1111⟩` at unused addresses `5..7` (`main.tex:178-235`, Figure 2). -/
def exampleQram : QramAddr 3 → QramData 4 :=
  padDatabase 3 4 exampleRawDataset

/-- The minimum value stored in `exampleQram` is `4` (`|0100⟩`), attained uniquely at address `1`
(`|001⟩`, `main.tex:228-233`). -/
theorem exampleQram_minWord :
    (BitString.equivFin 4 (minWord exampleQram) : ℕ) = 4 ∧
      exampleQram 1 = minWord exampleQram := by
  have hmin : minWord exampleQram = (BitString.equivFin 4).symm 4 := by
    symm
    apply eq_minWord_of_le
    · exact ⟨1, by decide⟩
    · intro x
      fin_cases x <;> decide
  rw [hmin]
  exact ⟨by simp, by decide⟩

/-- **Worked Example, Iteration 1 (`main.tex:189-207`, Figures 3–4)**: searching for MSB `= 0`
(`k = 1`, `p = |0⟩`) marks exactly the two addresses `0` (`5 = 0101_2`) and `1` (`4 = 0100_2`),
and one QRAM-Grover step amplifies both to exact probability `1 / 2` (total marked probability
`1`). -/
theorem exampleQram_iter1 :
    let p₁ : BitString 1 := fun _ ↦ false
    weight (prefixPred (by decide : 1 ≤ 4) exampleQram p₁) = 2 ∧
      qmsAddrProb (qmsGroverStep exampleQram (by decide) p₁ (qmsInitState 3 4)) 0 = 1 / 2 ∧
      qmsAddrProb (qmsGroverStep exampleQram (by decide) p₁ (qmsInitState 3 4)) 1 = 1 / 2 ∧
      (∑ x with prefixPred (by decide : 1 ≤ 4) exampleQram p₁ x = true,
        qmsAddrProb (qmsGroverStep exampleQram (by decide) p₁ (qmsInitState 3 4)) x) = 1 := by
  intro p₁
  have hw : weight (prefixPred (by decide : 1 ≤ 4) exampleQram p₁) = 2 := by decide
  have hangle : searchAngle 8 2 = Real.pi / 6 := by
    rw [searchAngle]
    push_cast
    rw [show (2 : ℝ) / 8 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hprob_idx : ∀ x : QramAddr 3,
      prefixPred (by decide : 1 ≤ 4) exampleQram p₁ x = true →
      qmsAddrProb (qmsGroverStep exampleQram (by decide) p₁ (qmsInitState 3 4)) x = 1 / 2 := by
    intro x hx
    have hiter := qmsAddrProb_iterate exampleQram (by decide : 1 ≤ 4) p₁ 1 x
    simp only [Function.iterate_one] at hiter
    rw [hiter, regProb_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.univ_unit, Finset.sum_singleton]
    rw [run_grover_of_weight (by decide : 0 < 2 ^ 3) _ 1 (x, true, ()),
      run_grover_of_weight (by decide : 0 < 2 ^ 3) _ 1 (x, false, ())]
    simp only [groverControl_mk, ↓reduceIte, hx, Bool.false_eq_true, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hw,
      show (2 ^ 3 : ℕ) = 8 by rfl, hangle,
      show (2 * (1 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Nat.cast_ofNat, Real.sq_sqrt zero_le_two]
    norm_num
  have hsum := sum_qmsAddrProb_prefix exampleQram (by decide : 1 ≤ 4) p₁ 1
  simp only [Function.iterate_one, hw, show (2 ^ 3 : ℕ) = 8 by rfl, hangle,
    show (2 * (1 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring,
    Real.sin_pi_div_two, one_pow] at hsum
  exact ⟨hw, hprob_idx 0 (by decide), hprob_idx 1 (by decide), hsum⟩

/-- **Worked Example, Iteration 2 (`main.tex:209-219`, Figure 5)**: after measuring `5 = |0101⟩`,
testing the 2-bit MSB prefix `|00⟩` matches zero QRAM entries, so no rotation occurs and every
address retains probability `1 / 8`. -/
theorem exampleQram_iter2_no_rotation (r : ℕ) :
    let p₂ : BitString 2 := fun _ ↦ false
    (qmsGroverStep exampleQram (by decide) p₂)^[r] (qmsInitState 3 4) = qmsInitState 3 4 ∧
      ∀ x : QramAddr 3,
        qmsAddrProb ((qmsGroverStep exampleQram (by decide) p₂)^[r] (qmsInitState 3 4)) x =
          1 / 8 := by
  intro p₂
  have hnone : ∀ x : QramAddr 3, msbPrefix 2 (by decide) (exampleQram x) ≠ p₂ := by decide
  simpa [show (2 ^ 3 : ℝ)⁻¹ = 1 / 8 by norm_num] using
    qmsGroverStep_no_match exampleQram (by decide) p₂ hnone r

/-- **Worked Example, Iteration 3/4 (`main.tex:220-234`, Figures 6–7)**: searching for prefix
`|0100⟩` (`4`, uniquely stored at address `1 = |001⟩`) achieves probability `25 / 32` after 1 step
(Figure 7 `final_dist`) and `121 / 128` after 2 steps (`groverOptIter 8 1 = 2`). -/
theorem exampleQram_iter3_4 :
    let p₄ : BitString 4 := (BitString.equivFin 4).symm 4
    weight (prefixPred le_rfl exampleQram p₄) = 1 ∧
      qmsAddrProb (qmsGroverStep exampleQram le_rfl p₄ (qmsInitState 3 4)) 1 = 25 / 32 ∧
      qmsAddrProb ((qmsGroverStep exampleQram le_rfl p₄)^[2] (qmsInitState 3 4)) 1 =
        121 / 128 := by
  intro p₄
  have hmarked : prefixPred le_rfl exampleQram p₄ = marked (1 : QramAddr 3) := by
    funext x
    fin_cases x <;> decide
  have hw : weight (prefixPred le_rfl exampleQram p₄) = 1 := by
    rw [hmarked]
    decide
  set θ := groverAngle 8
  have hs : Real.sin θ = (Real.sqrt 8)⁻¹ :=
    Real.sin_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg 8)])
      ((inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
        (Real.one_le_sqrt.mpr (by norm_num)))
  have hs2 : Real.sin θ ^ 2 = 1 / 8 := by
    rw [hs, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h3s : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
    calc Real.sin (3 * θ) = Real.sin (2 * θ + θ) := by ring_nf
      _ = Real.sin (2 * θ) * Real.cos θ + Real.cos (2 * θ) * Real.sin θ := Real.sin_add _ _
      _ = (2 * Real.sin θ * Real.cos θ) * Real.cos θ +
            (2 * Real.cos θ ^ 2 - 1) * Real.sin θ := by
          rw [Real.sin_two_mul, Real.cos_two_mul]
      _ = 4 * Real.sin θ * Real.cos θ ^ 2 - Real.sin θ := by ring
      _ = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by rw [hcos2]; ring
  have hsin3 : Real.sin (3 * θ) ^ 2 = 25 / 32 := by
    calc Real.sin (3 * θ) ^ 2
        = Real.sin θ ^ 2 * (3 - 4 * Real.sin θ ^ 2) ^ 2 := by rw [h3s]; ring
      _ = (1 / 8) * (3 - 4 * (1 / 8)) ^ 2 := by rw [hs2]
      _ = 25 / 32 := by norm_num
  have hsin5 : Real.sin (5 * θ) ^ 2 = 121 / 128 := by
    have h3c : Real.cos (3 * θ) = (1 - 4 * Real.sin θ ^ 2) * Real.cos θ := by
      calc Real.cos (3 * θ) = Real.cos (2 * θ + θ) := by ring_nf
        _ = Real.cos (2 * θ) * Real.cos θ - Real.sin (2 * θ) * Real.sin θ := Real.cos_add _ _
        _ = (2 * Real.cos θ ^ 2 - 1) * Real.cos θ -
              (2 * Real.sin θ * Real.cos θ) * Real.sin θ := by
            rw [Real.cos_two_mul, Real.sin_two_mul]
        _ = (2 * Real.cos θ ^ 2 - 1 - 2 * Real.sin θ ^ 2) * Real.cos θ := by ring
        _ = (1 - 4 * Real.sin θ ^ 2) * Real.cos θ := by rw [hcos2]; ring
    have h5 : Real.sin (5 * θ) =
        Real.sin θ * (16 * Real.sin θ ^ 4 - 20 * Real.sin θ ^ 2 + 5) := by
      calc Real.sin (5 * θ) = Real.sin (3 * θ + 2 * θ) := by ring_nf
        _ = Real.sin (3 * θ) * Real.cos (2 * θ) + Real.cos (3 * θ) * Real.sin (2 * θ) :=
            Real.sin_add _ _
        _ = (3 * Real.sin θ - 4 * Real.sin θ ^ 3) * (2 * Real.cos θ ^ 2 - 1) +
              ((1 - 4 * Real.sin θ ^ 2) * Real.cos θ) * (2 * Real.sin θ * Real.cos θ) := by
            rw [h3s, h3c, Real.cos_two_mul, Real.sin_two_mul]
        _ = (3 * Real.sin θ - 4 * Real.sin θ ^ 3) * (2 * Real.cos θ ^ 2 - 1) +
              2 * Real.sin θ * (1 - 4 * Real.sin θ ^ 2) * Real.cos θ ^ 2 := by ring
        _ = Real.sin θ * (16 * Real.sin θ ^ 4 - 20 * Real.sin θ ^ 2 + 5) := by
            rw [hcos2]; ring
    calc Real.sin (5 * θ) ^ 2
        = Real.sin θ ^ 2 * (16 * (Real.sin θ ^ 2) ^ 2 - 20 * Real.sin θ ^ 2 + 5) ^ 2 := by
          rw [h5]; ring
      _ = (1 / 8) * (16 * (1 / 8) ^ 2 - 20 * (1 / 8) + 5) ^ 2 := by rw [hs2]
      _ = 121 / 128 := by norm_num
  have hp1 := qmsAddrProb_iterate exampleQram le_rfl p₄ 1 1
  have hp2 := qmsAddrProb_iterate exampleQram le_rfl p₄ 2 1
  simp only [Function.iterate_one] at hp1
  rw [hp1, hmarked, regProb_run_grover (by decide : 2 ≤ 2 ^ 3) 1 1]
  rw [hp2, hmarked, regProb_run_grover (by decide : 2 ≤ 2 ^ 3) 1 2]
  refine ⟨hw, ?_, ?_⟩
  · rw [show (2 ^ 3 : ℕ) = 8 from rfl,
      show (2 * (1 : ℕ) + 1 : ℝ) * groverAngle 8 = 3 * θ by push_cast; ring]
    exact hsin3
  · rw [show (2 ^ 3 : ℕ) = 8 from rfl,
      show (2 * (2 : ℕ) + 1 : ℝ) * groverAngle 8 = 5 * θ by push_cast; ring]
    exact hsin5

end WorkedExample

/-! ### 4. Classical vs. quantum complexity analysis (`main.tex:239-249`, Figure 8) -/

section ComplexityComparison

private theorem card_queriedSet_le_depth {ι α β : Type*}
    [DecidableEq ι] [Fintype α] (T : ClassicalQueryTree ι α β) (y : ι → α) :
    (T.queriedSet y).card ≤ T.depth := by
  induction T with
  | leaf _ => simp
  | query i next ih =>
    simp only [ClassicalQueryTree.queriedSet_query, ClassicalQueryTree.depth_query]
    calc
      (insert i ((next (y i)).queriedSet y)).card
          ≤ 1 + ((next (y i)).queriedSet y).card := by
        linarith [Finset.card_insert_le i ((next (y i)).queriedSet y)]
      _ ≤ 1 + (next (y i)).depth := Nat.add_le_add_left (ih (y i)) 1
      _ ≤ 1 + Finset.univ.sup fun a ↦ (next a).depth :=
        Nat.add_le_add_left
          (Finset.le_sup (f := fun a ↦ (next a).depth) (Finset.mem_univ (y i))) 1

private theorem eval_eq_of_eq_on_queriedSet {ι α β : Type*}
    [DecidableEq ι] (T : ClassicalQueryTree ι α β) {y₁ y₂ : ι → α}
    (heq : ∀ i ∈ T.queriedSet y₁, y₁ i = y₂ i) :
    T.eval y₁ = T.eval y₂ := by
  induction T with
  | leaf _ => simp
  | query i next ih =>
    simp only [ClassicalQueryTree.queriedSet_query] at heq
    simp only [ClassicalQueryTree.eval_query]
    have hi : y₁ i = y₂ i := heq i (Finset.mem_insert_self i _)
    rw [← hi]
    exact ih (y₁ i) fun j hj ↦ heq j (Finset.mem_insert_of_mem hj)

/-- **Classical linear query lower bound (`main.tex:69, 85, 94, 236`)**: any deterministic
classical algorithm that correctly outputs `minWord y` on all `N`-element `m`-bit tables (`N ≥ 1`,
`m ≥ 1`) must make at least `N` memory queries in the worst case (`N ≤ T.depth`). -/
theorem classical_min_query_lower_bound {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    (T : ClassicalQueryTree (Fin N) (QramData m) (QramData m))
    (hcorr : ∀ y : Fin N → QramData m, T.eval y = minWord y) :
    N ≤ T.depth := by
  by_contra hlt
  push Not at hlt
  let yMax : Fin N → QramData m := fun _ ↦ maxData m
  have hcard : (T.queriedSet yMax).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (card_queriedSet_le_depth T yMax) hlt
  obtain ⟨i₀, _, hi₀_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let yFlip : Fin N → QramData m := Function.update yMax i₀ 0
  have heval : T.eval yMax = T.eval yFlip :=
    eval_eq_of_eq_on_queriedSet T fun j hj ↦ by
      have hne : j ≠ i₀ := fun h ↦ hi₀_not_mem (h ▸ hj)
      simp [yFlip, hne]
  have hmin_max : minWord yMax = maxData m := by
    symm
    exact eq_minWord_of_le ⟨⟨0, NeZero.pos N⟩, rfl⟩ fun _ ↦ le_rfl
  have hmin_flip : minWord yFlip = 0 := by
    symm
    refine eq_minWord_of_le ⟨i₀, by simp [yFlip]⟩ fun j ↦ ?_
    rw [Fin.le_iff_val_le_val]
    have hzero : (BitString.equivFin m (0 : QramData m) : ℕ) = 0 := val_equivFin_false m
    rw [hzero]
    exact Nat.zero_le _
  rw [hcorr yMax, hcorr yFlip, hmin_max, hmin_flip] at heval
  have hval := congrArg (fun w ↦ (BitString.equivFin m w : ℕ)) heval
  have h0 : (BitString.equivFin m (0 : QramData m) : ℕ) = 0 := val_equivFin_false m
  rw [val_equivFin_maxData, h0] at hval
  have hpow : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
  omega

/-- Sequential minimum scan with comparison counter (`N - 1` comparisons on `N ≥ 1` items,
realizing the lower classical curve `O(N - 1)` of Figure 8, `main.tex:246`). -/
def classicalSeqMin {α : Type*} [LinearOrder α] : ∀ {N : ℕ}, [NeZero N] → (Fin N → α) → α × ℕ
  | 0, h, _ => absurd rfl h.out
  | 1, _, y => (y 0, 0)
  | n + 2, _, y =>
    let prev := classicalSeqMin (fun i : Fin (n + 1) ↦ y i.castSucc)
    (if y (Fin.last (n + 1)) < prev.1 then y (Fin.last (n + 1)) else prev.1, prev.2 + 1)

/-- `classicalSeqMin` computes the exact minimum using `N - 1` comparisons (`main.tex:246`). -/
theorem classicalSeqMin_spec {α : Type*} [LinearOrder α] :
    ∀ {N : ℕ} [NeZero N] (y : Fin N → α),
      (∃ i, y i = (classicalSeqMin y).1) ∧
        (∀ i, (classicalSeqMin y).1 ≤ y i) ∧
        (classicalSeqMin y).2 = N - 1
  | 0, h, _ => absurd rfl h.out
  | 1, _, y => by
    refine ⟨⟨0, rfl⟩, fun i ↦ ?_, rfl⟩
    fin_cases i
    exact le_rfl
  | n + 2, _, y => by
    obtain ⟨⟨i₀, hi₀⟩, hle, hcnt⟩ :=
      classicalSeqMin_spec (N := n + 1) (fun i : Fin (n + 1) ↦ y i.castSucc)
    simp only [classicalSeqMin]
    split_ifs with hlt
    · refine ⟨⟨Fin.last (n + 1), rfl⟩, fun i ↦ ?_, by omega⟩
      exact Fin.lastCases le_rfl (fun j ↦ hlt.le.trans (hle j)) i
    · push Not at hlt
      refine ⟨⟨i₀.castSucc, hi₀⟩, fun i ↦ ?_, by omega⟩
      exact Fin.lastCases hlt hle i

/-- Pairwise tournament simultaneous min-max scan over `2 * (k + 1)` elements (`N = 2k + 2`),
performing `3 * (k + 1) - 2 = (3 / 2) * N - 2` comparisons (matching the upper classical curve
`O((3 / 2) N - 2)` in Figure 8, `main.tex:246`). -/
def classicalPairMinMax {α : Type*} [LinearOrder α] :
    ∀ k : ℕ, (Fin (2 * (k + 1)) → α) → α × α × ℕ
  | 0, y =>
    if y 0 ≤ y 1 then (y 0, y 1, 1) else (y 1, y 0, 1)
  | k + 1, y =>
    let prev := classicalPairMinMax k (fun i : Fin (2 * (k + 1)) ↦ y ⟨i.val, by omega⟩)
    let a := y ⟨2 * (k + 1), by omega⟩
    let b := y ⟨2 * (k + 1) + 1, by omega⟩
    let loHi := if a ≤ b then (a, b) else (b, a)
    let newMin := if loHi.1 < prev.1 then loHi.1 else prev.1
    let newMax := if prev.2.1 < loHi.2 then loHi.2 else prev.2.1
    (newMin, newMax, prev.2.2 + 3)

/-- `classicalPairMinMax k y` finds both the minimum and maximum of `2 * (k + 1)` elements in
`3 * (k + 1) - 2` comparisons (`main.tex:246`). -/
theorem classicalPairMinMax_spec {α : Type*} [LinearOrder α] :
    ∀ (k : ℕ) (y : Fin (2 * (k + 1)) → α),
      (∀ i, (classicalPairMinMax k y).1 ≤ y i) ∧
        (∀ i, y i ≤ (classicalPairMinMax k y).2.1) ∧
        (classicalPairMinMax k y).2.2 = 3 * (k + 1) - 2
  | 0, y => by
    simp only [classicalPairMinMax]
    split_ifs with h
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl⟩ <;> fin_cases i <;> simp [h]
    · push Not at h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl⟩ <;> fin_cases i <;> simp [h.le]
  | k + 1, y => by
    let sub : Fin (2 * (k + 1)) → α := fun j ↦ y ⟨j.val, by omega⟩
    obtain ⟨hmin_prev, hmax_prev, hcnt⟩ := classicalPairMinMax_spec k sub
    let prev := classicalPairMinMax k sub
    let a := y ⟨2 * (k + 1), by omega⟩
    let b := y ⟨2 * (k + 1) + 1, by omega⟩
    let loHi := if a ≤ b then (a, b) else (b, a)
    let newMin := if loHi.1 < prev.1 then loHi.1 else prev.1
    let newMax := if prev.2.1 < loHi.2 then loHi.2 else prev.2.1
    have hlo_a : loHi.1 ≤ a := by
      by_cases hab : a ≤ b
      · simp [loHi, hab]
      · simp [loHi, hab, le_of_not_ge hab]
    have hlo_b : loHi.1 ≤ b := by
      by_cases hab : a ≤ b <;> simp [loHi, hab]
    have ha_hi : a ≤ loHi.2 := by
      by_cases hab : a ≤ b <;> simp [loHi, hab]
    have hb_hi : b ≤ loHi.2 := by
      by_cases hab : a ≤ b
      · simp [loHi, hab]
      · simp [loHi, hab, le_of_not_ge hab]
    have hnewMin_lo : newMin ≤ loHi.1 := by
      by_cases h : loHi.1 < prev.1
      · simp [newMin, h]
      · simp [newMin, h, not_lt.mp h]
    have hnewMin_prev : newMin ≤ prev.1 := by
      by_cases h : loHi.1 < prev.1
      · simp [newMin, h, h.le]
      · simp [newMin, h]
    have hhi_newMax : loHi.2 ≤ newMax := by
      by_cases h : prev.2.1 < loHi.2
      · simp [newMax, h]
      · simp [newMax, h, not_lt.mp h]
    have hprev_newMax : prev.2.1 ≤ newMax := by
      by_cases h : prev.2.1 < loHi.2
      · simp [newMax, h, h.le]
      · simp [newMax, h]
    change (∀ i, newMin ≤ y i) ∧ (∀ i, y i ≤ newMax) ∧ prev.2.2 + 3 = 3 * (k + 1 + 1) - 2
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, by rw [show prev.2.2 = 3 * (k + 1) - 2 from hcnt]; omega⟩
    · by_cases hi : i.val < 2 * (k + 1)
      · exact hnewMin_prev.trans (hmin_prev ⟨i.val, hi⟩)
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hi) with heq | hgt
        · have hi_eq : y i = a := congrArg y (Fin.ext heq.symm)
          rw [hi_eq]
          exact hnewMin_lo.trans hlo_a
        · have hi_eq : y i = b := congrArg y (Fin.ext (by simp; omega))
          rw [hi_eq]
          exact hnewMin_lo.trans hlo_b
    · by_cases hi : i.val < 2 * (k + 1)
      · exact (hmax_prev ⟨i.val, hi⟩).trans hprev_newMax
      · rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hi) with heq | hgt
        · have hi_eq : y i = a := congrArg y (Fin.ext heq.symm)
          rw [hi_eq]
          exact ha_hi.trans hhi_newMax
        · have hi_eq : y i = b := congrArg y (Fin.ext (by simp; omega))
          rw [hi_eq]
          exact hb_hi.trans hhi_newMax

/-- **Quantum QRAM `Ω(√(2^n))` optimality lower bound**: for `n ≥ 2` (`2 ^ n ≥ 4` cells) and
`m ≥ 1`, any `T`-query quantum algorithm querying `qramUnitary y` (`valueOracle addStep y`) that
outputs the minimum unsigned value with probability `≥ 2 / 3` satisfies
`√(2 ^ n) + √(2 ^ n - 1) ≤ 288 * T`. -/
theorem qms_qram_query_lower_bound {n m : ℕ} {W : Type*} [Fintype W]
    (hn : 2 ≤ n) (hm : 1 ≤ m)
    (U : ℕ → ValueState (QramAddr n) (QramData m) W →ₗᵢ[ℂ]
      ValueState (QramAddr n) (QramData m) W)
    {ψ₀ : ValueState (QramAddr n) (QramData m) W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : QramAddr n × QramData m × W → Fin (2 ^ m))
    (hsucc : ∀ y : QramAddr n → QramData m, 2 / 3 ≤
      measureProb (runValue addStep U ψ₀ y T)
        (univ.filter fun p ↦ IsMinUnsignedValue y (out p))) :
    Real.sqrt (2 ^ n) + Real.sqrt (2 ^ n - 1) ≤ 288 * T := by
  have hcard : 4 ≤ Fintype.card (QramAddr n) := by
    rw [Fintype.card_fin]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right zero_lt_two hn
  simpa [Fintype.card_fin] using
    qram_minimum_query_lower_bound hm hcard U hψ₀ T out hsucc

/-- **Quadratic bit-depth crossover (`main.tex:241-248`)**: for any positive initial-guess
bit-length `c_q ≥ 1`, whenever `c_q ^ 2 + c_q < N`, the quantum bit-depth factor `c_q * √N` is
strictly below the sequential classical comparison count `N - 1`. -/
theorem quantum_bitDepth_lt_seqMin {c_q N : ℕ} (hc : 1 ≤ c_q) (hN : c_q ^ 2 + c_q < N) :
    (c_q : ℝ) * Real.sqrt N < (N : ℝ) - 1 := by
  have hN1 : 1 ≤ N := by nlinarith
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNR : (c_q : ℝ) ^ 2 + c_q + 1 ≤ N := by exact_mod_cast hN
  have hc0 : (0 : ℝ) < c_q := Nat.cast_pos.mpr hc
  have hsq : ((c_q : ℝ) * Real.sqrt N) ^ 2 < ((N : ℝ) - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hdiff : ((N : ℝ) - 1) ^ 2 - (c_q : ℝ) ^ 2 * N =
        ((N : ℝ) - ((c_q : ℝ) ^ 2 + c_q + 1)) * ((N : ℝ) + c_q - 1) +
          (c_q : ℝ) ^ 3 := by ring
    have hfac1 : 0 ≤ (N : ℝ) - ((c_q : ℝ) ^ 2 + c_q + 1) := by linarith [hNR]
    have hfac2 : 0 ≤ (N : ℝ) + c_q - 1 := by linarith [hN1R, hc0]
    have hterm : 0 < (c_q : ℝ) ^ 3 := pow_pos hc0 3
    linarith [hdiff, hterm, mul_nonneg hfac1 hfac2]
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hN1R]) hsq

/-- **Figure 8 crossover verification (`main.tex:244-248`)**: for the plotted quantum envelopes
`c_q = 6` and `c_q = 14` against both classical comparison bounds `N - 1` and `(3 / 2) * N - 2`,
`6 * √N < N - 1` holds for all `N ≥ 38` and `14 * √N < N - 1 < (3 / 2) * N - 2` holds for all
`N ≥ 198` (covering the plotted `[200, 600]` advantage regime). -/
theorem fig8_crossover_bounds :
    (∀ N : ℕ, 38 ≤ N → 6 * Real.sqrt N < (N : ℝ) - 1) ∧
      (∀ N : ℕ, 198 ≤ N →
        14 * Real.sqrt N < (N : ℝ) - 1 ∧ (N : ℝ) - 1 < (3 / 2 : ℝ) * N - 2) := by
  constructor
  · intro N hN
    have hNR : (38 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hsq : (6 * Real.sqrt N) ^ 2 < ((N : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
  · intro N hN
    have hNR : (198 : ℝ) ≤ N := Nat.cast_le.mpr hN
    refine ⟨?_, by linarith⟩
    have hsq : (14 * Real.sqrt N) ^ 2 < ((N : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq

end ComplexityComparison

end Papers.arxiv_2301_05122
