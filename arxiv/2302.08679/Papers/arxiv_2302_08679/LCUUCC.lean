module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, James K. Freericks, "Efficient
   application of the factorized form of the unitary coupled-cluster ansatz for the variational
   quantum eigensolver algorithm by using linear combination of unitaries", arXiv:2302.08679,
   https://arxiv.org/abs/2302.08679, DOI: https://doi.org/10.3390/sym15071429. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08679.PrepareCircuit
public import Papers.arxiv_2302_08679.SelectCircuit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End LCU-UCC Block Encoding and Exact OAA Theorems

This module wires together the `Prepare` circuits (`PrepareCircuit.lean`), the exact signed general
rank-`n` `Select(U)` circuit (`SelectCircuit.lean`), the Jordan–Wigner Pauli expansion
(`PauliExpansion.lean`), the Pauli `ℓ₁`-norm bounds (`PauliNorms.lean`), and the padded oblivious
amplitude amplification identity (`LCU.lean`) to establish end-to-end quantum-circuit theorems for
applying an arbitrary rank-`n` factorized UCC operator `exp(θ (A - A†))` (`arXiv:2302.08679`,
Sections 2–3).

## Main results

* `Papers.arxiv_2302_08679.sum_uccPauliCoeff_smul_rankNSelect`: the linear combination
  `∑ a, uccPauliCoeff n hn θ a • rankNSelectUnitary hn active a` equals `exp(θ (A - A†))` for every
  rank `n ≥ 1`, strictly increasing active orbitals `active`, and `θ ∈ ℝ`.
* `Papers.arxiv_2302_08679.ucc_lcu_blockEncoding`: exact LCU block encoding of `exp(θ (A - A†))`
  with subnormalization `s_Pauli(n, θ)` using `lcuPrepareCircuitL`, `lcuPrepareCircuitR`, and
  `selectRankNCircuit` on `2n + N` qubits.
* `Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_small_angle`: exact 1-step padded OAA application
  of `exp(θ (A - A†))` with probability 1 for all `|θ| ≤ π / 4`.
* `Papers.arxiv_2302_08679.ucc_lcu_oaa_exact_all_angles`: exact 4-fold angle splitting for ALL
  `θ ∈ ℝ`, reducing every angle to `φ ∈ [-π / 4, π / 4]` with `uccPauliL1Norm n hn φ ≤ 2`.
-/

public section

namespace Papers.arxiv_2302_08679

open Matrix Cslib.Quantum
open scoped Kronecker

/-- **Exact LCU linear combination theorem**: weighting `rankNSelectUnitary hn active a` by the
Pauli coefficients `uccPauliCoeff n hn θ a` reproduces `exp(θ (A - A†))` identically for every
rank `n ≥ 1`, strictly increasing active orbitals `active`, and angle `θ ∈ ℝ`. -/
theorem sum_uccPauliCoeff_smul_rankNSelect {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) (θ : ℝ) :
    (∑ a : Fin (2 * n) → Bool,
      uccPauliCoeff n hn θ a • rankNSelectUnitary hn active a) =
    NormedSpace.exp ((θ : ℂ) •
      (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) := by
  let splitHead : (Fin (2 * n) → Bool) ≃ Bool × (Fin (2 * n - 1) → Bool) :=
    { toFun := fun a ↦ (a ⟨0, by omega⟩, ancTransitionBits a)
      invFun := fun p k ↦ if h : k.val = 0 then p.1 else p.2 ⟨k.val - 1, by omega⟩
      left_inv := fun a => by
        funext k
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceDIte]; exact congrArg a (Fin.ext hk.symm)
        · simp only [hk, ↓reduceDIte, ancTransitionBits_apply]
          exact congrArg a (Fin.ext (by simp; omega))
      right_inv := fun ⟨s, b⟩ => by
        ext m
        · simp
        · simp [ancTransitionBits_apply] }
  rw [← Fintype.sum_equiv splitHead.symm _ _ fun _ => rfl, Fintype.sum_prod_type, Fintype.sum_bool]
  -- Sector `true` (`XY` sum)
  have hXY : (∑ b : Fin (2 * n - 1) → Bool,
      uccPauliCoeff n hn θ (splitHead.symm (true, b)) •
        rankNSelectUnitary hn active (splitHead.symm (true, b))) =
      ((Complex.I * Real.sin θ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ yBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Odd (boolWeight b)),
          rankNXYSign yBits • pauliStringMat (rankNXYString active yBits) := by
    have hcoeff (b : Fin (2 * n - 1) → Bool) :
        uccPauliCoeff n hn θ (splitHead.symm (true, b)) =
          (Complex.I * Real.sin θ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹ := by
      rw [uccPauliCoeff_of_head_true n hn θ (by simp [splitHead]), div_eq_mul_inv]
    have hunit (b : Fin (2 * n - 1) → Bool) :
        rankNSelectUnitary hn active (splitHead.symm (true, b)) =
          rankNXYSign (xyMaskFromTransition b) •
            pauliStringMat (rankNXYString active (xyMaskFromTransition b)) := by
      have hhead : splitHead.symm (true, b) ⟨0, by omega⟩ = true := by simp [splitHead]
      have htr : ancTransitionBits (splitHead.symm (true, b)) = b := by
        funext m; simp [splitHead, ancTransitionBits_apply]
      rw [rankNSelectUnitary_of_head_true hn active hhead, htr]
    simp only [hcoeff, hunit, ← Finset.smul_sum]
    congr 1
    have hbij := adjacentZDiff_bijective hn
    let flip0 (v : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
      fun k ↦ if k.val = 0 then !v k else v k
    have hflip_inv (v : Fin (2 * n) → Bool) : flip0 (flip0 v) = v := by
      funext k; by_cases hk : k.val = 0 <;> simp [flip0, hk]
    have hflip_odd (v : Fin (2 * n) → Bool) : Odd (boolWeight (flip0 v)) ↔ Even (boolWeight v) := by
      have hupd : flip0 v = Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) := by
        funext k
        by_cases hk : k.val = 0
        · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
          rw [hk0]; simp [flip0]
        · have hne : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
          simp [flip0, hk, hne]
      rw [hupd]
      have hsplit (f : Fin (2 * n) → Bool) :
          boolWeight f = (if f ⟨0, by omega⟩ = true then 1 else 0) +
            ((Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * n))).filter fun j ↦ f j = true).card := by
        rw [boolWeight_eq, Finset.card_filter,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n))),
          Finset.card_filter]
      have herase : ((Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * n))).filter
          fun j ↦ Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) j = true) =
          (Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * n))).filter fun j ↦ v j = true := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hu⟩, h⟩; rw [Function.update_of_ne hne] at h; exact ⟨⟨hne, hu⟩, h⟩
        · rintro ⟨⟨hne, hu⟩, h⟩; rw [Function.update_of_ne hne]; exact ⟨⟨hne, hu⟩, h⟩
      rw [hsplit, hsplit v, Function.update_self, herase]
      cases v ⟨0, by omega⟩
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
        rw [add_comm, Nat.odd_add_one, Nat.not_odd_iff_even]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [add_comm 1, Nat.even_add_one, Nat.not_even_iff_odd]
    refine Finset.sum_bij (fun b _ => xyMaskFromTransition b) ?_ ?_ ?_ ?_
    · intro b _
      have hxy : xyMaskFromTransition b = flip0 (adjacentZDiff b) :=
        funext fun k => by rw [xyMaskFromTransition_apply]
      rw [hxy]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hflip_odd (adjacentZDiff b)).mpr (adjacentZDiff_even b)⟩
    · intro b₁ _ b₂ _ heq
      have hc : adjacentZDiff b₁ = adjacentZDiff b₂ := by
        have h1 : flip0 (xyMaskFromTransition b₁) = adjacentZDiff b₁ := by
          funext k; by_cases hk : k.val = 0 <;> simp [flip0, xyMaskFromTransition_apply, hk]
        have h2 : flip0 (xyMaskFromTransition b₂) = adjacentZDiff b₂ := by
          funext k; by_cases hk : k.val = 0 <;> simp [flip0, xyMaskFromTransition_apply, hk]
        rw [← h1, ← h2, heq]
      rw [← hbij.1 b₁, ← hbij.1 b₂, hc]
    · intro y hy
      have hev : Even (boolWeight (flip0 y)) := by
        have hodd : Odd (boolWeight y) := (Finset.mem_filter.mp hy).2
        rw [← hflip_inv y] at hodd
        exact (hflip_odd (flip0 y)).mp hodd
      refine ⟨prefixXor (flip0 y), Finset.mem_univ _, ?_⟩
      funext k
      have hk := congrFun (hbij.2 (flip0 y) hev) k
      by_cases h0 : k.val = 0
      · simp [xyMaskFromTransition_apply, h0, hk, flip0]
      · simp [xyMaskFromTransition_apply, h0, hk, flip0]
    · intro _ _; rfl
  -- Sector `false` (`1 + IZ` sum)
  have hIZ : (∑ b : Fin (2 * n - 1) → Bool,
      uccPauliCoeff n hn θ (splitHead.symm (false, b)) •
        rankNSelectUnitary hn active (splitHead.symm (false, b))) =
      1 + (((Real.cos θ - 1 : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) •
        ∑ zBits ∈ Finset.univ.filter (fun b : Fin (2 * n) → Bool ↦ Even (boolWeight b)),
          rankNIZSign zBits • pauliStringMat (rankNIZString active zBits) := by
    have hunit (b : Fin (2 * n - 1) → Bool) :
        rankNSelectUnitary hn active (splitHead.symm (false, b)) =
          rankNIZSign (adjacentZDiff b) •
            pauliStringMat (rankNIZString active (adjacentZDiff b)) := by
      have hhead : splitHead.symm (false, b) ⟨0, by omega⟩ = false := by simp [splitHead]
      have htr : ancTransitionBits (splitHead.symm (false, b)) = b := by
        funext m; simp [splitHead, ancTransitionBits_apply]
      rw [rankNSelectUnitary_of_head_false hn active hhead, htr]
    have hcoeff (b : Fin (2 * n - 1) → Bool) :
        uccPauliCoeff n hn θ (splitHead.symm (false, b)) =
          (if b = fun _ ↦ false then 1 else 0) +
            (((Real.cos θ - 1 : ℝ) : ℂ) * ((2 : ℂ) ^ (2 * n - 1))⁻¹) := by
      by_cases hb0 : b = fun _ ↦ false
      · subst hb0
        have hzero : splitHead.symm (false, fun _ ↦ false) = fun _ ↦ false := by
          funext k; by_cases hk : k.val = 0 <;> simp [splitHead, hk]
        rw [hzero, uccPauliCoeff_zero, ite_eq_left rfl, div_eq_mul_inv]
      · have hne0 : splitHead.symm (false, b) ≠ fun _ ↦ false := fun h => by
          apply hb0; funext m
          have := congrFun h ⟨m.val + 1, by omega⟩
          simpa [splitHead] using this
        have hhead : splitHead.symm (false, b) ⟨0, by omega⟩ = false := by simp [splitHead]
        rw [uccPauliCoeff_of_head_false_ne_zero n hn θ hhead hne0, ite_eq_right hb0, zero_add,
          div_eq_mul_inv]
    have h0_unit : rankNIZSign (adjacentZDiff (fun _ : Fin (2 * n - 1) ↦ false)) •
        pauliStringMat (rankNIZString active (adjacentZDiff (fun _ : Fin (2 * n - 1) ↦ false))) =
        1 := by
      have hadj0 : adjacentZDiff (fun _ : Fin (2 * n - 1) ↦ false) = fun _ ↦ false :=
        adjacentZDiff_zero
      rw [hadj0]
      have hs0 : rankNIZSign (n := n) (fun _ ↦ false) = 1 := rankNIZSign_zero
      have hp0 : pauliStringMat (rankNIZString active (fun _ ↦ false)) = 1 := by
        rw [pauliStringMat_eq_tensorMat, ← tensorMat_one]
        congr 1; funext m
        by_cases hex : ∃ t : Fin (2 * n), active t = m
        · obtain ⟨t₀, rfl⟩ := hex
          rw [rankNIZString_apply_active hact]; simp
        · push Not at hex
          rw [rankNIZString_apply_inactive _ hex]; simp
      rw [hs0, one_smul, hp0]
    simp only [hcoeff, hunit, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    congr 1
    · rw [Finset.sum_eq_single (fun _ : Fin (2 * n - 1) ↦ false)]
      · simp [h0_unit]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · congr 1
      have hbij := adjacentZDiff_bijective hn
      refine Finset.sum_bij (fun b _ => adjacentZDiff b) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacentZDiff_even b⟩
      · intro b₁ _ b₂ _ heq; rw [← hbij.1 b₁, ← hbij.1 b₂, heq]
      · intro z hz
        exact ⟨prefixXor z, Finset.mem_univ _, hbij.2 z (Finset.mem_filter.mp hz).2⟩
      · intro _ _; rfl
  rw [hXY, hIZ, jwRankN_uccFactor_eq_sum hn active hact θ]
  abel

/-- **End-to-end LCU-UCC block-encoding theorem** (Eqs. (17)–(18) + Sections 3.1–3.3):
combining `lcuPrepareCircuitL`, `lcuPrepareCircuitR`, and `selectRankNCircuit` produces an exact
unitary block encoding of `exp(θ (A - A†))` with subnormalization `s_Pauli(n, θ)` on `2n + N`
qubits for every rank `n ≥ 1`, strictly increasing active orbitals `active`, and angle `θ ∈ ℝ`. -/
theorem ucc_lcu_blockEncoding {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) (θ : ℝ) :
    let B_L : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
      (lcuPrepareCircuitL n hn θ).matrix
    let B_R : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ :=
      (lcuPrepareCircuitR n hn θ).matrix
    let S := reindexAncSys (selectRankNCircuit hn active).matrix
    let W := (B_Lᴴ ⊗ₖ (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) * S *
      (B_R ⊗ₖ (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))
    let a0 : Fin (2 * n) → Bool := fun _ ↦ false
    W ∈ Matrix.unitaryGroup ((Fin (2 * n) → Bool) × (Fin N → Bool)) ℂ ∧
    ancillaProj (β := Fin N → Bool) a0 * W * ancillaProj (β := Fin N → Bool) a0 =
      (((uccPauliL1Norm n hn θ)⁻¹ : ℝ) : ℂ) •
        (ketBra a0 ⊗ₖ NormedSpace.exp ((θ : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))) := by
  intro B_L B_R S W a0
  have hS : S = lcuSelectMatrix (rankNSelectUnitary hn active) :=
    selectRankNCircuit_matrix_eq_lcuSelect hn active hact
  have hW_eq : W = lcuWalk B_L B_R (rankNSelectUnitary hn active) := by
    rw [lcuWalk_eq_prod]; simp only [W, S, hS]
  have hBL_u : B_L ∈ Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ :=
    (lcuPrepareCircuitL n hn θ).matrix.2
  have hBR_u : B_R ∈ Matrix.unitaryGroup (Fin (2 * n) → Bool) ℂ :=
    (lcuPrepareCircuitR n hn θ).matrix.2
  have hV_u := rankNSelectUnitary_mem_unitaryGroup hn active
  refine ⟨hW_eq ▸ lcuWalk_mem_unitaryGroup hBL_u hBR_u hV_u, ?_⟩
  rw [hW_eq, lcuWalk_blockEncode]
  have hcol (C : Circuit (2 * n)) (a : Fin (2 * n) → Bool) :
      (C.matrix : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ) a a0 =
        (Circuit.run C a0).ofLp a := by
    rw [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single a0]
    · simp [ket_apply]
    · intro b _ hb; simp [ket_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hsum_eq : (∑ a : Fin (2 * n) → Bool,
      (star (B_L a a0) * B_R a a0) • rankNSelectUnitary hn active a) =
      (((uccPauliL1Norm n hn θ)⁻¹ : ℝ) : ℂ) •
        NormedSpace.exp ((θ : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) := by
    have hterm (a : Fin (2 * n) → Bool) :
        (star (B_L a a0) * B_R a a0) • rankNSelectUnitary hn active a =
        (((uccPauliL1Norm n hn θ)⁻¹ : ℝ) : ℂ) •
          (uccPauliCoeff n hn θ a • rankNSelectUnitary hn active a) := by
      have hL := hcol (lcuPrepareCircuitL n hn θ) a
      have hR := hcol (lcuPrepareCircuitR n hn θ) a
      change (star ((lcuPrepareCircuitL n hn θ).matrix.1 a a0) *
          (lcuPrepareCircuitR n hn θ).matrix.1 a a0) • _ = _
      rw [hL, hR, lcuPrepareCircuit_conj_mul_eq n hn θ a, div_eq_inv_mul, Complex.ofReal_inv,
        smul_smul]
    rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.smul_sum,
      sum_uccPauliCoeff_smul_rankNSelect hn active hact θ]
  rw [hsum_eq, Matrix.kronecker_smul]

/-- **Exact 1-step padded OAA application for `|θ| ≤ π / 4`** (repaired Eq. (20), Section 2.3):
for every rank `n ≥ 1`, strictly increasing active orbitals `active`, and angle `|θ| ≤ π / 4`
(where `1 ≤ s_Pauli(n, θ) ≤ 2`), a single oblivious amplitude amplification step on the
1-qubit-padded LCU walk applies `exp(θ (A - A†))` **exactly with probability 1**. -/
theorem ucc_lcu_oaa_exact_small_angle {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / 4) (ψ : (Fin N → Bool) → ℂ) :
    let U := NormedSpace.exp ((θ : ℂ) •
      (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))
    let s := uccPauliL1Norm n hn θ
    let W := lcuWalk (lcuPrepareCircuitL n hn θ).matrix.1 (lcuPrepareCircuitR n hn θ).matrix.1
      (rankNSelectUnitary hn active)
    let e : (Bool × (Fin (2 * n) → Bool)) × (Fin N → Bool) ≃
      Bool × ((Fin (2 * n) → Bool) × (Fin N → Bool)) :=
      Equiv.prodAssoc Bool (Fin (2 * n) → Bool) (Fin N → Bool)
    let Wpad := (paddingRotation s ⊗ₖ W).submatrix e e
    let Rpad := lcuReflect (β := Fin N → Bool) (false, fun _ : Fin (2 * n) ↦ false)
    let ket0 : (Bool × (Fin (2 * n) → Bool)) → ℂ :=
      (ket (false, fun _ : Fin (2 * n) ↦ false)).ofLp
    (-(Wpad * Rpad * Wpadᴴ * Rpad * Wpad)) *ᵥ kronVec ket0 ψ =
      kronVec ket0 (U *ᵥ ψ) := by
  intro U s W e Wpad Rpad ket0
  have hU_u : U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
    (jwCAR N).uccFactor_mem_unitaryGroup θ
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_uccPauliL1Norm n hn θ)
  have hs_le2 : s ≤ 2 := uccPauliL1Norm_le_two_of_abs_le_pi_div_four n hn hθ
  have hblk_pair := ucc_lcu_blockEncoding hn active hact θ
  have hS_eq := selectRankNCircuit_matrix_eq_lcuSelect hn active hact
  have hW_u : W ∈ Matrix.unitaryGroup ((Fin (2 * n) → Bool) × (Fin N → Bool)) ℂ := by
    have := hblk_pair.1
    simpa only [hS_eq, ← lcuWalk_eq_prod] using this
  have hW_enc : ancillaProj (β := Fin N → Bool) (fun _ : Fin (2 * n) ↦ false) * W *
      ancillaProj (β := Fin N → Bool) (fun _ : Fin (2 * n) ↦ false) =
      ((s⁻¹ : ℝ) : ℂ) • (ketBra (fun _ : Fin (2 * n) ↦ false) ⊗ₖ U) := by
    have := hblk_pair.2
    simpa only [hS_eq, ← lcuWalk_eq_prod] using this
  exact oaa_padded_oneStep_exact hs_pos hs_le2 hW_u hU_u hW_enc ψ

/-- **Exact LCU-OAA application for ALL real angles `θ ∈ ℝ`**: by `2π`-periodicity and 4-fold
angle splitting `exp(θ G) = (exp((θ'/4) G))^4` with `|θ'/4| ≤ π / 4`, four applications of the
exact 1-step padded OAA operator implement `exp(θ (A - A†))` with probability 1 for arbitrary
`θ ∈ ℝ`. -/
theorem ucc_lcu_oaa_exact_all_angles {N n : ℕ} (hn : 1 ≤ n)
    (active : Fin (2 * n) → Fin N) (hact : StrictMono active) (θ : ℝ) :
    ∃ φ : ℝ, |φ| ≤ Real.pi / 4 ∧
      (NormedSpace.exp ((φ : ℂ) •
        (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))) ^ 4 =
      NormedSpace.exp ((θ : ℂ) •
        (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) ∧
      uccPauliL1Norm n hn φ ≤ 2 := by
  have hocc := occOfActive_injective hact
  have hvir := virOfActive_injective hact
  have hdisj := occOfActive_ne_virOfActive hact
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_lo : -Real.pi ≤ θ' := by
    have hle := Int.floor_le ((θ + Real.pi) / (2 * Real.pi))
    have hmul2 : (k : ℝ) * (2 * Real.pi) ≤ (θ + Real.pi) / (2 * Real.pi) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt h2pi_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hmul2
    dsimp only [θ']; linarith
  have hθ'_hi : θ' ≤ Real.pi := by
    have hlt := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
    have hmul : (θ + Real.pi) / (2 * Real.pi) * (2 * Real.pi) <
        ((k : ℝ) + 1) * (2 * Real.pi) := mul_lt_mul_of_pos_right hlt h2pi_pos
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi_pos)] at hmul
    dsimp only [θ']; linarith
  refine ⟨θ' / 4, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have h4 : (NormedSpace.exp (((θ' / 4 : ℝ) : ℂ) •
        (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))) ^ 4 =
        NormedSpace.exp ((θ' : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) := by
      have hadd := (jwCAR N).uccFactor_exp_add (occ := occOfActive active)
        (vir := virOfActive active)
      set E4 := NormedSpace.exp (((θ' / 4 : ℝ) : ℂ) •
        (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))
      set E2 := NormedSpace.exp (((θ' / 2 : ℝ) : ℂ) •
        (jwCAR N).uccGenerator (occOfActive active) (virOfActive active))
      have hsq : E4 * E4 = E2 := by
        rw [← hadd]; congr 2; push_cast; ring
      have hquad : E2 * E2 = NormedSpace.exp ((θ' : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) := by
        rw [← hadd]; congr 2; push_cast; ring
      have hpow4 : E4 ^ 4 = (E4 * E4) * (E4 * E4) := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
      rw [hpow4, hsq, hquad]
    rw [h4]
    have hper : ∀ (m : ℤ) (α : ℝ),
        NormedSpace.exp (((α + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) =
        NormedSpace.exp ((α : ℂ) •
          (jwCAR N).uccGenerator (occOfActive active) (virOfActive active)) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro α; simp
      | succ m ih =>
        intro α
        have hstep : α + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (α + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hstep, (jwCAR N).uccFactor_exp_periodic hn hocc hvir hdisj, ih]
      | pred m ih =>
        intro α
        have hstep : α + ((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
            (α + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [← ih α, hstep, (jwCAR N).uccFactor_exp_periodic hn hocc hvir hdisj]
    have hθ_eq : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ']; ring
    conv_rhs => rw [hθ_eq]
    exact (hper k θ').symm
  · exact uccPauliL1Norm_le_two_of_abs_le_pi_div_four n hn
      (by rw [abs_le]; constructor <;> linarith)

end Papers.arxiv_2302_08679
