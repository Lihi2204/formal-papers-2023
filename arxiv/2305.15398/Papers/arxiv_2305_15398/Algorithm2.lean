module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Leone, Salvatore F. E. Oliviero,
   Alioscia Hamma, "Learning t-doped stabilizer states", arXiv:2305.15398,
   https://arxiv.org/abs/2305.15398, DOI: https://doi.org/10.22331/q-2024-05-27-1361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15398.LearningAlgorithms
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Algorithm 2 (Learning Without Access to $\Xi_{\psi_t}$) & Entangled Two-Qubit Witness

This module completes the formalization of Leone, Oliviero, and Hamma,
*Learning $t$-doped stabilizer states* (`arXiv:2305.15398`):
- The pair-sum distribution `tildePairSumPMF` of two independent $\widetilde{\Xi}_\psi$-samples
  (Section 5, Eqs. (320), (338); Appendix D, Eq. (555)), its exact uniformity on $G_\psi$, and its
  hit-probability lower bound $\ge 2^{-6t}$,
- State-independent classical diagonalizer synthesis `synthDiagonalizer` ($O(n^2)$ elementary
  Clifford gates, Section 5 L343) and the exact reduced Pauli reconstruction identity
  `pureState_eq_diag_sum_padPauli`,
- **Algorithm 2** (`algorithm2Reconstruct`, `algorithm2PMF`, `algorithm2_exact_learning`;
  Section 1 L235–237; Section 5 L315–346): learns `pureState ψ` exactly using
  $16 \cdot 2^{6t} n$ $\widetilde{\Xi}$-samples, $O(2^{8t} n(n + 3t) + 2^{5t}(n + t))$ measurement
  shots, and $\le n(3n + 2)$ Clifford diagonalizer gates, with failure probability
  $\le 4 \cdot 2^{-n}$,
- Concrete non-degenerate joint non-vacuity witness (`witness_entangled_twoQubit_oneTDoped`) on
  the entangled two-qubit $1$-doped state
  $(I \otimes T)\mathrm{CNOT}_{0\to 1}(H \otimes I)|00\rangle$.
-/

public section

namespace Papers.arxiv_2305_15398

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Pair-Sum Distribution from $\widetilde{\Xi}_\psi$ (Section 5, Eq. (338)) -/

/-- Distribution of the Pauli product (sum in $\mathbb{F}_2^{2n}$) $P + P'$ of two independent
samples $P, P' \sim \widetilde{\Xi}_\psi$ (each obtained via Bell sampling on $|\psi \otimes
\psi\rangle$, Section 5 L336–339). -/
noncomputable def tildePairSumPMF {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) : PMF (PauliLabel n) :=
  (tildeCharDist ψ hψ).bind fun p ↦ (tildeCharDist ψ hψ).map fun p' ↦ p + p'

theorem tildePairSumPMF_toReal {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) (q : PauliLabel n) :
    (tildePairSumPMF ψ hψ q).toReal =
      ∑ p : PauliLabel n, ∑ p' : PauliLabel n,
        if p + p' = q then
          (tildeCharDist ψ hψ p).toReal * (tildeCharDist ψ hψ p').toReal
        else 0 := by
  classical
  simp only [tildePairSumPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun p _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun p' _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun p' _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  by_cases h : p + p' = q
  · simp [h]
  · simp [h, Ne.symm h]

/-- `tildePairSumPMF` is conditionally uniform on `stabilizerGroup ψ hψ`. -/
theorem tildePairSumPMF_uniform_on_stabilizer {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    {g : PauliLabel n} (hg : g ∈ stabilizerGroup ψ hψ) :
    tildePairSumPMF ψ hψ g = tildePairSumPMF ψ hψ 0 := by
  have hR : (tildePairSumPMF ψ hψ g).toReal = (tildePairSumPMF ψ hψ 0).toReal := by
    rw [tildePairSumPMF_toReal, tildePairSumPMF_toReal,
      tildeCharDist_pair_eq_const_on_stabilizer hψ hg,
      tildeCharDist_pair_eq_const_on_stabilizer hψ (stabilizerGroup ψ hψ).zero_mem]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hR

/-- **Section 5, Eq. (338) in PMF form**:
$\Pr_{Q \sim \mathrm{tildePairSumPMF}}(Q \in G_{\psi_t}) \ge 2^{-6t}$. -/
theorem prob_tildePairSumPMF_mem_stabilizer_ge {n t : ℕ} {ψ : Qubits n}
    (hψ_t : IsTDopedState t ψ) :
    ((2 : ℝ) ^ (6 * t))⁻¹ ≤
      ∑ g ∈ stabilizerFinset ψ (norm_of_isTDopedState hψ_t),
        (tildePairSumPMF ψ (norm_of_isTDopedState hψ_t) g).toReal := by
  classical
  have hψ := norm_of_isTDopedState hψ_t
  have hge := (prob_tildeCharDist_pair_mem_stabilizer_ge hψ_t).2
  refine hge.trans_eq ?_
  simp_rw [tildePairSumPMF_toReal]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  by_cases hmem : p + p' ∈ stabilizerFinset ψ hψ
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (p + p')]
    · simp
    · intro g _ hg; simp [Ne.symm hg]
    · intro h; exact absurd hmem h
  · simp only [hmem, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : p + p' ≠ g := fun h ↦ hmem (h ▸ hg)
    simp [hne]

/-! ### State-Independent Diagonalizer Synthesis & Reduced Tomography Identity -/

/-- State-independent classical diagonalizer synthesis (Section 5, L343): given a learned
stabilizer group `Ghat` and projector `PiHat`, produces a Clifford circuit `L` of length
`≤ finrank Ghat * (3 * n + 2)` conjugating `PiHat` to `zeroPrefixProj (finrank Ghat) n` whenever
such a circuit exists. -/
noncomputable def synthDiagonalizer {n : ℕ}
    (Ghat : Submodule (ZMod 2) (PauliLabel n))
    (PiHat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : List (CliffordGate n) := by
  classical
  let m := Module.finrank (ZMod 2) Ghat
  exact if h : ∃ L : List (CliffordGate n),
      L.length ≤ m * (3 * n + 2) ∧
      ((evalCliffordCircuit L).1 : Matrix _ _ ℂ) * PiHat *
        ((evalCliffordCircuit L).1 : Matrix _ _ ℂ)ᴴ = zeroPrefixProj m n then
    h.choose
  else []

theorem synthDiagonalizer_length_le {n : ℕ}
    (Ghat : Submodule (ZMod 2) (PauliLabel n))
    (PiHat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (synthDiagonalizer Ghat PiHat).length ≤ Module.finrank (ZMod 2) Ghat * (3 * n + 2) := by
  classical
  unfold synthDiagonalizer
  dsimp only
  split_ifs with h
  · exact h.choose_spec.1
  · simp

theorem synthDiagonalizer_conj_proj {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    let G := stabilizerGroup ψ hψ
    let D := evalCliffordCircuit (synthDiagonalizer G (stabilizerProj ψ hψ))
    (D.1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ * (D.1 : Matrix _ _ ℂ)ᴴ =
      zeroPrefixProj (Module.finrank (ZMod 2) G) n := by
  classical
  obtain ⟨L, _, hLlen, _, _, _, hProj, _, _⟩ := exists_diagonalizer hψ
  have hex : ∃ L : List (CliffordGate n),
      L.length ≤ Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) * (3 * n + 2) ∧
      ((evalCliffordCircuit L).1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ *
        ((evalCliffordCircuit L).1 : Matrix _ _ ℂ)ᴴ =
        zeroPrefixProj (Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)) n :=
    ⟨L, hLlen, hProj⟩
  dsimp only [synthDiagonalizer]
  rw [dite_eq_left hex]
  exact hex.choose_spec.2

/-- **Exact Reduced Tomography Identity (Section 5, L343)**:
for any Clifford diagonalizer $\mathcal{D} \in \mathcal{C}_n$ with
$\mathcal{D} \Pi_\psi \mathcal{D}^\dagger = |0\rangle\langle 0|^{\otimes m} \otimes I_{[n-m]}$,
the density matrix `pureState ψ` is completely determined by the $4^{n - m}$ Pauli expectation
values of $\mathcal{D}^\dagger (I_m \otimes Q) \mathcal{D}$ for $Q \in \mathbb{P}_{n-m}$. -/
theorem pureState_eq_diag_sum_padPauli {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1)
    (D : cliffordGroup n)
    (hDproj : (D.1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ * (D.1 : Matrix _ _ ℂ)ᴴ =
      zeroPrefixProj (Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)) n) :
    let m := Module.finrank (ZMod 2) (stabilizerGroup ψ hψ)
    let hm : m ≤ n := finrank_stabilizerGroup_le ψ hψ
    pureState ψ =
      (D.1 : Matrix _ _ ℂ)ᴴ *
        (((2 ^ (n - m) : ℂ)⁻¹) •
          ∑ q : PauliLabel (n - m),
            (((cliffordConjSign D (padPauli hm q) *
                pauliExpect ψ (cliffordConjLabel D (padPauli hm q)) : ℝ) : ℂ) •
              (pauliMat (padPauli hm q) * zeroPrefixProj m n))) *
        (D.1 : Matrix _ _ ℂ) := by
  intro m hm
  let ψ' := unitaryEquiv D.1 ψ
  have hUU1 : D.1.valᴴ * D.1.val = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp D.1.2
  have hDψ : pureState ψ' = (D.1 : Matrix _ _ ℂ) * pureState ψ * (D.1 : Matrix _ _ ℂ)ᴴ :=
    pureState_unitaryEquiv D.1 ψ
  have hL : stabilizerProj ψ hψ * pureState ψ = pureState ψ := stabilizerProj_mul_pureState ψ hψ
  have hR : pureState ψ * stabilizerProj ψ hψ = pureState ψ := by
    have hH_pure : (pureState ψ)ᴴ = pureState ψ := by
      ext x y; simp [Matrix.conjTranspose_apply, pureState_apply, mul_comm]
    have hH_proj : (stabilizerProj ψ hψ)ᴴ = stabilizerProj ψ hψ := by
      rw [stabilizerProj_eq_avg, conjTranspose_smul, conjTranspose_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [conjTranspose_smul, conjTranspose_pauliMat, Complex.star_def, Complex.conj_ofReal]
    calc pureState ψ * stabilizerProj ψ hψ
        = (pureState ψ)ᴴ * (stabilizerProj ψ hψ)ᴴ := by rw [hH_pure, hH_proj]
      _ = (stabilizerProj ψ hψ * pureState ψ)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (pureState ψ)ᴴ := by rw [hL]
      _ = pureState ψ := hH_pure
  have hproj_inv : zeroPrefixProj m n * pureState ψ' * zeroPrefixProj m n = pureState ψ' := by
    rw [← hDproj, hDψ]
    calc (D.1.val * stabilizerProj ψ hψ * D.1.valᴴ) * (D.1.val * pureState ψ * D.1.valᴴ) *
            (D.1.val * stabilizerProj ψ hψ * D.1.valᴴ)
        = D.1.val * stabilizerProj ψ hψ * (D.1.valᴴ * D.1.val) * pureState ψ *
            (D.1.valᴴ * D.1.val) * stabilizerProj ψ hψ * D.1.valᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.1.val * (stabilizerProj ψ hψ * pureState ψ) * stabilizerProj ψ hψ * D.1.valᴴ := by
            rw [hUU1, mul_one, mul_one]; simp only [Matrix.mul_assoc]
      _ = D.1.val * (pureState ψ * stabilizerProj ψ hψ) * D.1.valᴴ := by
            rw [hL]; simp only [Matrix.mul_assoc]
      _ = D.1.val * pureState ψ * D.1.valᴴ := by rw [hR]
  -- Expand `pureState ψ'` on the `zeroPrefixProj` subspace via its `(n - m)`-qubit block `M`.
  have hψ'_eq : pureState ψ' =
      ((2 ^ (n - m) : ℂ)⁻¹) •
        ∑ q : PauliLabel (n - m),
          (pauliExpect ψ' (padPauli hm q) : ℂ) •
            (pauliMat (padPauli hm q) * zeroPrefixProj m n) := by
    let pad : (Fin (n - m) → Bool) → (Fin n → Bool) :=
      fun u i ↦ if h : i.1 < m then false else u ⟨i.1 - m, by omega⟩
    let M : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ :=
      fun u v ↦ pureState ψ' (pad u) (pad v)
    have hpad0 : ∀ u i, i.1 < m → pad u i = false := fun u i hi ↦ by simp [pad, hi]
    have hzero_outside : ∀ x y : Fin n → Bool,
        (¬(∀ i : Fin n, i.1 < m → x i = false) ∨ ¬(∀ i : Fin n, i.1 < m → y i = false)) →
        pureState ψ' x y = 0 := by
      intro x y hnot
      rw [← hproj_inv]
      rcases hnot with hx | hy
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have h0 : (zeroPrefixProj m n * pureState ψ') x z = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [zeroPrefixProj_apply]
          by_cases hxw : x = w
          · subst hxw; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
              ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx), zero_mul]
          · simp [hxw]
        rw [h0, zero_mul]
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [zeroPrefixProj_apply]
        by_cases hzy : z = y
        · subst hzy; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy), mul_zero]
        · simp [hzy]
    have hpad_pauli : ∀ (q : PauliLabel (n - m)) (u v : Fin (n - m) → Bool),
        pauliMat (padPauli hm q) (pad u) (pad v) = pauliMat q u v := by
      intro q u v
      rw [pauliMat_apply, pauliMat_apply, yCount_padPauli hm q]
      have hiff : (pad v = pad u + vecToBool (padPauli hm q).1) ↔ (v = u + vecToBool q.1) := by
        constructor
        · intro h; ext j
          have hj := congrFun h ⟨m + j.1, by omega⟩
          have hnot : ¬(m + j.1 < m) := by omega
          simp only [pad, hnot, ↓reduceDIte, Pi.add_apply, vecToBool_apply, padPauli_fst] at hj
          have hsub : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp only; omega)
          simpa [hsub, vecToBool_apply] using hj
        · intro h; ext i
          by_cases hi : i.1 < m
          · simp [pad, hi, vecToBool_apply, padPauli_fst, Bool.add_eq_xor]
          · simp only [pad, hi, ↓reduceDIte, Pi.add_apply, vecToBool_apply, padPauli_fst]
            have hj := congrFun h ⟨i.1 - m, by omega⟩
            simpa [vecToBool_apply] using hj
      by_cases hv : v = u + vecToBool q.1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr hv) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
        congr 3
        rw [dotProduct, dotProduct,
          ← Finset.sum_subset (Finset.filter_subset (fun i : Fin n ↦ m ≤ i.1) Finset.univ)]
        · symm
          refine Finset.sum_nbij (fun j : Fin (n - m) ↦ (⟨m + j.1, by omega⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro j _; simp
          · intro j₁ _ j₂ _ h
            have hval := congrArg Fin.val h; dsimp only at hval; exact Fin.ext (by omega)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro j _
            have hnot : ¬(m + j.1 < m) := by omega
            simp [pad, padPauli_snd, hnot, vecToBool_apply]
        · intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          simp only [vecToBool_apply, padPauli_snd, hi, ↓reduceDIte, zmodToBool_zero]
          cases pad v i <;> rfl
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd (hiff.mp hp) hv),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hv)]
    have htr_M : ∀ q : PauliLabel (n - m),
        (pauliMat q * M).trace = (pauliExpect ψ' (padPauli hm q) : ℂ) := by
      intro q
      rw [← trace_pauliMat_mul_pureState]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hzero_x : ∀ x : Fin n → Bool, ¬(∀ i : Fin n, i.1 < m → x i = false) →
          ∑ z : Fin n → Bool, pauliMat (padPauli hm q) x z * pureState ψ' z x = 0 := fun x hx ↦
        Finset.sum_eq_zero fun z _ ↦ by rw [hzero_outside z x (Or.inr hx), mul_zero]
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun x : Fin n → Bool ↦ ∀ i : Fin n, i.1 < m → x i = false) Finset.univ)
        (fun x _ hx ↦ hzero_x x (by simpa using hx))]
      refine Finset.sum_nbij pad ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad0 u⟩
      · intro u₁ _ u₂ _ h; ext j
        have hj := congrFun h ⟨m + j.1, by omega⟩
        have hnot : ¬(m + j.1 < m) := by omega
        simp only [pad, hnot, ↓reduceDIte] at hj
        have hsub : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp only; omega)
        simpa [hsub] using hj
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨fun j ↦ x ⟨m + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hi : i.1 < m
        · simp [pad, hi, hx i hi]
        · simp only [pad, hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      · intro u _
        have hzero_z : ∀ z : Fin n → Bool, ¬(∀ i : Fin n, i.1 < m → z i = false) →
            pauliMat (padPauli hm q) (pad u) z * pureState ψ' z (pad u) = 0 := fun z hz ↦ by
          rw [hzero_outside z (pad u) (Or.inl hz), mul_zero]
        rw [← Finset.sum_subset (Finset.filter_subset
          (fun z : Fin n → Bool ↦ ∀ i : Fin n, i.1 < m → z i = false) Finset.univ)
          (fun z _ hz ↦ hzero_z z (by simpa using hz))]
        refine Finset.sum_nbij pad ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad0 v⟩
        · intro v₁ _ v₂ _ h; ext j
          have hj := congrFun h ⟨m + j.1, by omega⟩
          have hnot : ¬(m + j.1 < m) := by omega
          simp only [pad, hnot, ↓reduceDIte] at hj
          have hsub : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp only; omega)
          simpa [hsub] using hj
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          refine ⟨fun j ↦ z ⟨m + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext i
          by_cases hi : i.1 < m
          · simp [pad, hi, hz i hi]
          · simp only [pad, hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
        · intro v _
          rw [hpad_pauli q u v]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    by_cases hy : ∀ i : Fin n, i.1 < m → y i = false
    · by_cases hx : ∀ i : Fin n, i.1 < m → x i = false
      · let u : Fin (n - m) → Bool := fun j ↦ x ⟨m + j.1, by omega⟩
        let v : Fin (n - m) → Bool := fun j ↦ y ⟨m + j.1, by omega⟩
        have hxu : x = pad u := by
          ext i; by_cases hi : i.1 < m
          · simp [pad, hi, hx i hi]
          · simp only [pad, hi, ↓reduceDIte, u]; congr 1; exact Fin.ext (by dsimp only; omega)
        have hyv : y = pad v := by
          ext i; by_cases hi : i.1 < m
          · simp [pad, hi, hy i hi]
          · simp only [pad, hi, ↓reduceDIte, v]; congr 1; exact Fin.ext (by dsimp only; omega)
        have hMexp := congrFun (congrFun (eq_sum_trace_pauliMat M) u) v
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hMexp
        have hMuv : pureState ψ' x y = M u v := by rw [hxu, hyv]
        rw [hMuv, hMexp]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [htr_M q, Matrix.mul_apply, Finset.sum_eq_single y]
        · rw [zeroPrefixProj_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), mul_one, hxu, hyv, hpad_pauli]
        · intro w _ hw; simp [zeroPrefixProj_apply, hw]
        · intro h; exact absurd (Finset.mem_univ y) h
      · rw [hzero_outside x y (Or.inl hx)]
        symm
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hmul0 : (pauliMat (padPauli hm q) * zeroPrefixProj m n) x y = 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single y]
          · rw [zeroPrefixProj_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
              ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn), mul_one, pauliMat_apply]
            have hne : y ≠ x + vecToBool (padPauli hm q).1 := by
              intro heq; apply hx; intro i hi
              have hi' := congrFun heq i
              have hyi := hy i hi
              simp only [hyi, Pi.add_apply, vecToBool_apply, padPauli_fst, hi, ↓reduceDIte,
                zmodToBool_zero, Bool.add_eq_xor, Bool.xor_false] at hi'
              exact hi'.symm
            simp [hne]
          · intro w _ hw; simp [zeroPrefixProj_apply, hw]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hmul0, mul_zero]
    · rw [hzero_outside x y (Or.inr hy)]
      symm
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hmul0 : (pauliMat (padPauli hm q) * zeroPrefixProj m n) x y = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [zeroPrefixProj_apply]
        by_cases hwy : w = y
        · subst hwy; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy), mul_zero]
        · simp [hwy]
      rw [hmul0, mul_zero]
  have hconj_back : pureState ψ = (D.1 : Matrix _ _ ℂ)ᴴ * pureState ψ' * (D.1 : Matrix _ _ ℂ) := by
    rw [hDψ]
    calc pureState ψ = 1 * pureState ψ * 1 := by simp
      _ = (D.1.valᴴ * D.1.val) * pureState ψ * (D.1.valᴴ * D.1.val) := by rw [hUU1]
      _ = D.1.valᴴ * (D.1.val * pureState ψ * D.1.valᴴ) * D.1.val := by
          simp only [Matrix.mul_assoc]
  rw [hconj_back, hψ'_eq]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pauliExpect_clifford D ψ (padPauli hm q)]

/-! ### Algorithm 2: State-Independent Reconstructor, Joint PMF & Exact Learning Theorem -/

/-- State-independent Stage-2 Pauli query schedule for Algorithm 2 (Section 5, L343):
after synthesizing the diagonalizer `D` from Stage-1 `(Ghat, PiHat)`, schedules the
$4^{n - \hat{m}} \le 4^t$ conjugated reduced Paulis $\mathcal{D}^\dagger (I_{\hat{m}} \otimes Q)
\mathcal{D}$ for measurement across `Fin (4 ^ t)` slots (`none` for unused slots). -/
noncomputable def alg2QueryLabel {n N₁ M₁ : ℕ} (t : ℕ) (hM₁ : 0 < M₁)
    (ω₁ : Fin N₁ → PauliLabel n) (shots₁ : Fin N₁ → Fin M₁ → Bool) :
    Fin (4 ^ t) → Option (PauliLabel n) := by
  classical
  let Ghat := learnedStabilizerGroup ω₁ shots₁
  let m := Module.finrank (ZMod 2) Ghat
  let PiHat := reconstructStabilizerProj hM₁ ω₁ shots₁
  let D := evalCliffordCircuit (synthDiagonalizer Ghat PiHat)
  exact fun r ↦
    if hm : m ≤ n then
      if hnm : n - m ≤ t then
        let e : PauliLabel (n - m) ≃ Fin (Fintype.card (PauliLabel (n - m))) :=
          Fintype.equivFin (PauliLabel (n - m))
        if hr : r.1 < Fintype.card (PauliLabel (n - m)) then
          some (cliffordConjLabel D (padPauli hm (e.symm ⟨r.1, hr⟩)))
        else none
      else none
    else none

/-- State-independent classical reconstructor for **Algorithm 2** (Section 5, L343):
reconstructs $\hat{\rho} = \mathcal{D}^\dagger \bigl(2^{-(n-\hat{m})} \sum_{Q \in
\mathbb{P}_{n-\hat{m}}} s_Q \hat{\mu}_Q (I_{\hat{m}} \otimes Q)(|0\rangle\langle 0|^{\otimes
\hat{m}} \otimes I_{n-\hat{m}})\bigr) \mathcal{D}$. -/
noncomputable def algorithm2Reconstruct {n N₁ M₁ M₂ : ℕ} (t : ℕ) (hM₁ : 0 < M₁)
    (ω₁ : Fin N₁ → PauliLabel n) (shots₁ : Fin N₁ → Fin M₁ → Bool)
    (shots₂ : Fin (4 ^ t) → Fin M₂ → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ := by
  classical
  let Ghat := learnedStabilizerGroup ω₁ shots₁
  let m := Module.finrank (ZMod 2) Ghat
  let PiHat := reconstructStabilizerProj hM₁ ω₁ shots₁
  let D := evalCliffordCircuit (synthDiagonalizer Ghat PiHat)
  exact if hm : m ≤ n then
    if hnm : n - m ≤ t then
      let e : PauliLabel (n - m) ≃ Fin (Fintype.card (PauliLabel (n - m))) :=
        Fintype.equivFin (PauliLabel (n - m))
      have hcard : Fintype.card (PauliLabel (n - m)) = 4 ^ (n - m) := by
        change Fintype.card ((Fin (n - m) → ZMod 2) × (Fin (n - m) → ZMod 2)) = 4 ^ (n - m)
        rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ZMod.card, ← mul_pow]
        norm_num
      have h4le : Fintype.card (PauliLabel (n - m)) ≤ 4 ^ t := by
        rw [hcard]; exact Nat.pow_le_pow_right (by norm_num) hnm
      (D.1 : Matrix _ _ ℂ)ᴴ *
        (((2 ^ (n - m) : ℂ)⁻¹) •
          ∑ q : PauliLabel (n - m),
            let r : Fin (4 ^ t) := ⟨(e q).1, lt_of_lt_of_le (e q).2 h4le⟩
            (((cliffordConjSign D (padPauli hm q) * pauliEstimate t (shots₂ r) : ℝ) : ℂ) •
              (pauliMat (padPauli hm q) * zeroPrefixProj m n))) *
        (D.1 : Matrix _ _ ℂ)
    else 0
  else 0

/-- Full joint transcript distribution of **Algorithm 2**:
1. Stage 1: `N_pair` draws from `tildePairSumPMF ψ hψ` (i.e. `2 * N_pair` Bell-sampling draws
   from $\widetilde{\Xi}_\psi$) + `M₁` measurement shots each,
2. Stage 2: for each scheduled reduced Pauli slot `r : Fin (4 ^ t)` (`≤ 4^t` Paulis; `none` slots
   take zero measurements), `M₂` Pauli measurement shots. -/
noncomputable def algorithm2PMF {n : ℕ} (t N_pair M₁ M₂ : ℕ) (hM₁ : 0 < M₁)
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    PMF (((Fin N_pair → PauliLabel n) × (Fin N_pair → Fin M₁ → Bool)) ×
      (Fin (4 ^ t) → Fin M₂ → Bool)) :=
  (stage1PMF ψ hψ (tildePairSumPMF ψ hψ) N_pair M₁).bind fun tr₁ ↦
    (Cslib.Probability.PMF.pi (fun r : Fin (4 ^ t) ↦
      match alg2QueryLabel t hM₁ tr₁.1 tr₁.2 r with
      | none => PMF.pure (fun _ : Fin M₂ ↦ true)
      | some p => Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ p))).map
      fun shots₂ ↦ (tr₁, shots₂)

/-- **Algorithm 2 (End-to-End Exact Learning Theorem; Section 1 L235–237 & Section 5 L315–346)**:
for any $t$-doped stabilizer state $|\psi_t\rangle$ on $n$ qubits, Algorithm 2 — using ONLY
samples from $\widetilde{\Xi}_{\psi_t}$ (Bell measurements on $|\psi_t \otimes \psi_t\rangle$) and
single-copy Pauli measurements — uses:
- $2 N_{\text{pair}} = 16 \cdot 2^{6t} n$ $\widetilde{\Xi}_{\psi_t}$-samples,
- $M_1 = 4 \cdot 2^{2t}(2n + 6t + 4) + 1$ Stage-1 shots per pair and
  $M_2 = 32 \cdot 2^{3t}(n + 2t + 1)$ Stage-2 shots per reduced Pauli ($\le 4^t$ Paulis),
- a synthesized Clifford diagonalizer of length $\le n(3n + 2) = O(n^2)$ elementary gates,
and outputs the exact density matrix `pureState ψ` with failure probability at most
$4 \cdot 2^{-n}$. -/
theorem algorithm2_exact_learning {n t : ℕ} {ψ : Qubits n} (hψ_t : IsTDopedState t ψ) :
    let hψ := norm_of_isTDopedState hψ_t
    let N_pair := 8 * 2 ^ (6 * t) * n
    let M₁ := 4 * 2 ^ (2 * t) * (2 * n + 6 * t + 4) + 1
    let M₂ := 32 * 2 ^ (3 * t) * (n + 2 * t + 1)
    have hM₁ : 0 < M₁ := Nat.succ_pos _
    -- 1. Diagonalizer gate count bound ≤ n * (3 * n + 2).
    ((synthDiagonalizer (stabilizerGroup ψ hψ) (stabilizerProj ψ hψ)).length ≤ n * (3 * n + 2)) ∧
    -- 2. End-to-end failure probability ≤ 4 * 2^(-n) with exact `pureState ψ` output.
    (((algorithm2PMF t N_pair M₁ M₂ hM₁ ψ hψ).toOuterMeasure
      { tr | algorithm2Reconstruct t hM₁ tr.1.1 tr.1.2 tr.2 ≠ pureState ψ }).toReal ≤
      4 * ((2 : ℝ)⁻¹) ^ n) := by
  classical
  intro hψ N_pair M₁ M₂ hM₁
  refine ⟨?_, ?_⟩
  · exact (synthDiagonalizer_length_le _ _).trans
      (Nat.mul_le_mul_right _ (finrank_stabilizerGroup_le ψ hψ))
  · let G := stabilizerGroup ψ hψ
    let algPMF := algorithm2PMF t N_pair M₁ M₂ hM₁ ψ hψ
    let Tr₂ := ((Fin N_pair → PauliLabel n) × (Fin N_pair → Fin M₁ → Bool)) ×
      (Fin (4 ^ t) → Fin M₂ → Bool)
    let E₁ : Set Tr₂ := { tr | ¬(learnedStabilizerGroup tr.1.1 tr.1.2 = G ∧
      ∀ j : Fin N_pair, allEqualShots (tr.1.2 j) →
        tr.1.1 j ∈ G ∧ outcomeSign (tr.1.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr.1.1 j)) }
    let E₂ : Set Tr₂ := { tr | ∃ (r : Fin (4 ^ t)) (p : PauliLabel n),
      alg2QueryLabel t hM₁ tr.1.1 tr.1.2 r = some p ∧
      pauliEstimate t (tr.2 r) ≠ pauliExpect ψ p }
    have hsub : { tr : Tr₂ | algorithm2Reconstruct t hM₁ tr.1.1 tr.1.2 tr.2 ≠ pureState ψ } ⊆
        E₁ ∪ E₂ := by
      intro tr hne
      by_cases h1 : tr ∈ E₁
      · exact Or.inl h1
      · right
        by_contra h2
        simp only [E₁, Set.mem_ofPred_eq, not_not] at h1
        simp only [E₂, Set.mem_ofPred_eq, not_exists, not_and, ne_eq, not_not] at h2
        apply hne
        have hGeq : learnedStabilizerGroup tr.1.1 tr.1.2 = G := h1.1
        have hProjEq : reconstructStabilizerProj hM₁ tr.1.1 tr.1.2 = stabilizerProj ψ hψ :=
          reconstructStabilizerProj_eq hM₁ hψ h1.1 h1.2
        have hm : Module.finrank (ZMod 2) G ≤ n := finrank_stabilizerGroup_le ψ hψ
        have hnm : n - Module.finrank (ZMod 2) G ≤ t := by
          have hge : n - t ≤ Module.finrank (ZMod 2) G :=
            finrank_stabilizerGroup_ge_of_isTDoped hψ_t
          omega
        have hm' : Module.finrank (ZMod 2) (learnedStabilizerGroup tr.1.1 tr.1.2) ≤ n :=
          hGeq.symm ▸ hm
        have hnm' : n - Module.finrank (ZMod 2) (learnedStabilizerGroup tr.1.1 tr.1.2) ≤ t :=
          hGeq.symm ▸ hnm
        let D := evalCliffordCircuit (synthDiagonalizer G (stabilizerProj ψ hψ))
        have hDproj : (D.1 : Matrix _ _ ℂ) * stabilizerProj ψ hψ * (D.1 : Matrix _ _ ℂ)ᴴ =
            zeroPrefixProj (Module.finrank (ZMod 2) G) n := synthDiagonalizer_conj_proj hψ
        -- Unfold `algorithm2Reconstruct` using `hGeq`/`hProjEq`, then apply
        -- `pureState_eq_diag_sum_padPauli`.
        have hrec_eq : algorithm2Reconstruct t hM₁ tr.1.1 tr.1.2 tr.2 =
            (D.1 : Matrix _ _ ℂ)ᴴ *
              (((2 ^ (n - Module.finrank (ZMod 2) G) : ℂ)⁻¹) •
                ∑ q : PauliLabel (n - Module.finrank (ZMod 2) G),
                  (((cliffordConjSign D (padPauli hm q) *
                      pauliExpect ψ (cliffordConjLabel D (padPauli hm q)) : ℝ) : ℂ) •
                    (pauliMat (padPauli hm q) *
                      zeroPrefixProj (Module.finrank (ZMod 2) G) n))) *
              (D.1 : Matrix _ _ ℂ) := by
          dsimp only [algorithm2Reconstruct]
          rw [dite_eq_left hm', dite_eq_left hnm']
          have hmain : ∀ (G' : Submodule (ZMod 2) (PauliLabel n))
              (Pi' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (hG' : G' = G) (hPi' : Pi' = stabilizerProj ψ hψ),
              let m' := Module.finrank (ZMod 2) G'
              have hm_p : m' ≤ n := by
                rw [show m' = Module.finrank (ZMod 2) G' from rfl, hG']; exact hm
              have hnm_p : n - m' ≤ t := by
                rw [show m' = Module.finrank (ZMod 2) G' from rfl, hG']; exact hnm
              have hcard_p : Fintype.card (PauliLabel (n - m')) = 4 ^ (n - m') := by
                change Fintype.card ((Fin (n - m') → ZMod 2) × (Fin (n - m') → ZMod 2)) =
                  4 ^ (n - m')
                rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
                  Finset.card_univ, Fintype.card_fin, ZMod.card, ← mul_pow]; norm_num
              have h4le_p : Fintype.card (PauliLabel (n - m')) ≤ 4 ^ t := by
                rw [hcard_p]; exact Nat.pow_le_pow_right (by norm_num) hnm_p
              let e' := Fintype.equivFin (PauliLabel (n - m'))
              let D' := evalCliffordCircuit (synthDiagonalizer G' Pi')
              (∀ q : PauliLabel (n - m'),
                pauliEstimate t (tr.2 ⟨(e' q).1, lt_of_lt_of_le (e' q).2 h4le_p⟩) =
                  pauliExpect ψ (cliffordConjLabel D' (padPauli hm_p q))) →
              (D'.1 : Matrix _ _ ℂ)ᴴ *
                (((2 ^ (n - m') : ℂ)⁻¹) •
                  ∑ q : PauliLabel (n - m'),
                    (((cliffordConjSign D' (padPauli hm_p q) *
                        pauliEstimate t (tr.2 ⟨(e' q).1, lt_of_lt_of_le (e' q).2 h4le_p⟩) : ℝ) :
                        ℂ) •
                      (pauliMat (padPauli hm_p q) * zeroPrefixProj m' n))) *
                (D'.1 : Matrix _ _ ℂ) =
              (D.1 : Matrix _ _ ℂ)ᴴ *
                (((2 ^ (n - Module.finrank (ZMod 2) G) : ℂ)⁻¹) •
                  ∑ q : PauliLabel (n - Module.finrank (ZMod 2) G),
                    (((cliffordConjSign D (padPauli hm q) *
                        pauliExpect ψ (cliffordConjLabel D (padPauli hm q)) : ℝ) : ℂ) •
                      (pauliMat (padPauli hm q) *
                        zeroPrefixProj (Module.finrank (ZMod 2) G) n))) *
                (D.1 : Matrix _ _ ℂ) := by
            rintro G' Pi' rfl rfl
            intro m' hm_p hnm_p hcard_p h4le_p e' D' hq_est
            refine congrArg (fun (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ↦
              ((D.1 : Matrix _ _ ℂ)ᴴ *
                (((2 ^ (n - Module.finrank (ZMod 2) G) : ℂ)⁻¹) • M)) * (D.1 : Matrix _ _ ℂ)) ?_
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hq_est q]
          refine hmain (learnedStabilizerGroup tr.1.1 tr.1.2)
            (reconstructStabilizerProj hM₁ tr.1.1 tr.1.2) hGeq hProjEq fun q ↦ ?_
          have hcard' : Fintype.card (PauliLabel (n - Module.finrank (ZMod 2)
              (learnedStabilizerGroup tr.1.1 tr.1.2))) =
              4 ^ (n - Module.finrank (ZMod 2) (learnedStabilizerGroup tr.1.1 tr.1.2)) := by
            let k' := n - Module.finrank (ZMod 2) (learnedStabilizerGroup tr.1.1 tr.1.2)
            change Fintype.card ((Fin k' → ZMod 2) × (Fin k' → ZMod 2)) = 4 ^ k'
            rw [Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, ZMod.card, ← mul_pow]; norm_num
          have h4le' : Fintype.card (PauliLabel (n - Module.finrank (ZMod 2)
              (learnedStabilizerGroup tr.1.1 tr.1.2))) ≤ 4 ^ t := by
            rw [hcard']; exact Nat.pow_le_pow_right (by norm_num) hnm'
          let e' := Fintype.equivFin (PauliLabel (n - Module.finrank (ZMod 2)
            (learnedStabilizerGroup tr.1.1 tr.1.2)))
          let r : Fin (4 ^ t) := ⟨(e' q).1, lt_of_lt_of_le (e' q).2 h4le'⟩
          have hr_lt : r.1 < Fintype.card (PauliLabel (n - Module.finrank (ZMod 2)
              (learnedStabilizerGroup tr.1.1 tr.1.2))) := (e' q).2
          have hq_some : alg2QueryLabel t hM₁ tr.1.1 tr.1.2 r =
              some (cliffordConjLabel
                (evalCliffordCircuit (synthDiagonalizer (learnedStabilizerGroup tr.1.1 tr.1.2)
                  (reconstructStabilizerProj hM₁ tr.1.1 tr.1.2))) (padPauli hm' q)) := by
            dsimp only [alg2QueryLabel]
            rw [dite_eq_left hm', dite_eq_left hnm', dite_eq_left hr_lt]
            congr 3
            have : (⟨r.1, hr_lt⟩ : Fin _) = e' q := Fin.ext rfl
            rw [this, Equiv.symm_apply_apply]
          exact h2 r _ hq_some
        rw [hrec_eq]
        exact (pureState_eq_diag_sum_padPauli hψ D hDproj).symm
    -- Bound `E₁ ≤ 3 * 2^(-n)` via `prob_stage1_fail_le` + `prob_tildePairSumPMF_mem_stabilizer_ge`.
    have hE₁ : (algPMF.toOuterMeasure E₁).toReal ≤ 3 * ((2 : ℝ)⁻¹) ^ n := by
      let S₁ : Set ((Fin N_pair → PauliLabel n) × (Fin N_pair → Fin M₁ → Bool)) :=
        { tr₁ | ¬(learnedStabilizerGroup tr₁.1 tr₁.2 = G ∧
          ∀ j : Fin N_pair, allEqualShots (tr₁.2 j) →
            tr₁.1 j ∈ G ∧ outcomeSign (tr₁.2 j ⟨0, hM₁⟩) = pauliExpect ψ (tr₁.1 j)) }
      have hE₁_eq : E₁ = { tr : Tr₂ | tr.1 ∈ S₁ } := rfl
      rw [hE₁_eq,
        show algPMF = (stage1PMF ψ hψ (tildePairSumPMF ψ hψ) N_pair M₁).bind _ from rfl,
        toOuterMeasure_bind_map_fst]
      refine prob_stage1_fail_le (K := 2 * n + 6 * t + 4) (qmin := ((2 : ℝ) ^ (6 * t))⁻¹)
        (by omega : 1 ≤ M₁) hψ_t (tildePairSumPMF ψ hψ)
        (prob_tildePairSumPMF_mem_stabilizer_ge hψ_t)
        (fun g hg ↦ tildePairSumPMF_uniform_on_stabilizer hψ hg)
        ?_ (by omega) ?_ (by omega)
      · have hpos : (2 : ℝ) ^ (6 * t) ≠ 0 := by positivity
        dsimp only [N_pair]; push_cast; field_simp [hpos]; rfl
      · have hsub_k : 2 * n + 6 * t + 4 - n = n + 6 * t + 4 := by omega
        rw [hsub_k]
        have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
        dsimp only [N_pair]; push_cast
        calc 2 * (8 * (2 : ℝ) ^ (6 * t) * (n : ℝ))
            = 16 * (2 : ℝ) ^ (6 * t) * (n : ℝ) := by ring
          _ ≤ 16 * (2 : ℝ) ^ (6 * t) * (2 : ℝ) ^ n := by gcongr
          _ = (2 : ℝ) ^ (n + 6 * t + 4) := by rw [pow_add, pow_add]; norm_num; ring
    -- Bound `E₂ ≤ 2^(-n)` via union bound over the `4^t` slots and `prob_pauliEstimate_ne_le`.
    have hE₂ : (algPMF.toOuterMeasure E₂).toReal ≤ ((2 : ℝ)⁻¹) ^ n := by
      dsimp only [algPMF, algorithm2PMF]
      refine toOuterMeasure_bind_map_cond_le _ _ E₂ (((2 : ℝ)⁻¹) ^ n) fun tr₁ ↦ ?_
      let qList := alg2QueryLabel t hM₁ tr₁.1 tr₁.2
      let ν₂ := Cslib.Probability.PMF.pi (fun r : Fin (4 ^ t) ↦
        match qList r with
        | none => PMF.pure (fun _ : Fin M₂ ↦ true)
        | some p => Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ p))
      change (ν₂.toOuterMeasure { shots₂ : Fin (4 ^ t) → Fin M₂ → Bool |
          ∃ (r : Fin (4 ^ t)) (p : PauliLabel n),
            qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p }).toReal ≤ _
      have hsub₂ : { shots₂ : Fin (4 ^ t) → Fin M₂ → Bool |
          ∃ (r : Fin (4 ^ t)) (p : PauliLabel n),
            qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p } ⊆
          ⋃ r ∈ (Finset.univ : Finset (Fin (4 ^ t))),
            { shots₂ | ∃ p : PauliLabel n,
              qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p } := by
        rintro shots₂ ⟨r, p, hr, hne⟩; exact Set.mem_biUnion (Finset.mem_univ r) ⟨p, hr, hne⟩
      have hbi : (ν₂.toOuterMeasure { shots₂ : Fin (4 ^ t) → Fin M₂ → Bool |
          ∃ (r : Fin (4 ^ t)) (p : PauliLabel n),
            qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p }).toReal ≤
          ∑ r : Fin (4 ^ t), (ν₂.toOuterMeasure { shots₂ | ∃ p : PauliLabel n,
            qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p }).toReal := by
        have hle := (ν₂.toOuterMeasure.mono hsub₂).trans
          (MeasureTheory.measure_biUnion_finset_le (μ := ν₂.toOuterMeasure) Finset.univ _)
        calc (ν₂.toOuterMeasure _).toReal
            ≤ (∑ r : Fin (4 ^ t), ν₂.toOuterMeasure _).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
          _ = _ := ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
      have hsingle : ∀ r : Fin (4 ^ t),
          (ν₂.toOuterMeasure { shots₂ | ∃ p : PauliLabel n,
            qList r = some p ∧ pauliEstimate t (shots₂ r) ≠ pauliExpect ψ p }).toReal ≤
          ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
        intro r
        let Sr : Set (Fin M₂ → Bool) := { s | ∃ p : PauliLabel n,
          qList r = some p ∧ pauliEstimate t s ≠ pauliExpect ψ p }
        have hcoord : (ν₂.toOuterMeasure
            { shots₂ : Fin (4 ^ t) → Fin M₂ → Bool | shots₂ r ∈ Sr }).toReal =
            ((match qList r with
              | none => PMF.pure (fun _ : Fin M₂ ↦ true)
              | some p =>
                Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ p)).toOuterMeasure
              Sr).toReal :=
          toOuterMeasure_pi_coord (fun r' : Fin (4 ^ t) ↦
            match qList r' with
            | none => PMF.pure (fun _ : Fin M₂ ↦ true)
            | some p =>
              Cslib.Probability.PMF.pi (fun _ : Fin M₂ ↦ pauliMeasurePMF ψ hψ p)) r Sr
        change (ν₂.toOuterMeasure
          { shots₂ : Fin (4 ^ t) → Fin M₂ → Bool | shots₂ r ∈ Sr }).toReal ≤ _
        rw [hcoord]
        cases hr : qList r with
        | none =>
            have hemp : Sr = ∅ := by ext s; simp [Sr, hr]
            rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
            positivity
        | some p =>
            have hEq : Sr = { s : Fin M₂ → Bool | pauliEstimate t s ≠ pauliExpect ψ p } := by
              ext s; simp [Sr, hr]
            rw [hEq]
            refine (prob_pauliEstimate_ne_le hψ_t p).trans ?_
            have hdiv : -(M₂ : ℝ) / (32 * (2 : ℝ) ^ (3 * t)) = -((n + 2 * t + 1 : ℕ) : ℝ) := by
              dsimp only [M₂]; push_cast
              have hne : (2 : ℝ) ^ (3 * t) ≠ 0 := by positivity
              field_simp [hne]
            rw [hdiv]
            calc 2 * Real.exp (-((n + 2 * t + 1 : ℕ) : ℝ))
                ≤ 2 * ((2 : ℝ)⁻¹) ^ (n + 2 * t + 1) :=
                  mul_le_mul_of_nonneg_left (real_exp_neg_nat_le_inv_two_pow _) (by norm_num)
              _ = ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
                  rw [pow_succ, pow_add, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
                    ← inv_pow]; ring
      calc (ν₂.toOuterMeasure _).toReal
          ≤ ∑ _r : Fin (4 ^ t), ((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n :=
            hbi.trans (Finset.sum_le_sum fun r _ ↦ hsingle r)
        _ = ((4 : ℝ) ^ t) * (((4 : ℝ) ^ t)⁻¹ * ((2 : ℝ)⁻¹) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
        _ = ((2 : ℝ)⁻¹) ^ n := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hunion : (algPMF.toOuterMeasure
        { tr : Tr₂ | algorithm2Reconstruct t hM₁ tr.1.1 tr.1.2 tr.2 ≠ pureState ψ }).toReal ≤
        (algPMF.toOuterMeasure E₁).toReal + (algPMF.toOuterMeasure E₂).toReal := by
      have hle := (algPMF.toOuterMeasure.mono hsub).trans
        (MeasureTheory.measure_union_le (μ := algPMF.toOuterMeasure) E₁ E₂)
      calc (algPMF.toOuterMeasure _).toReal
          ≤ (algPMF.toOuterMeasure E₁ + algPMF.toOuterMeasure E₂).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hle
        _ = _ := ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
    linarith

/-! ### Concrete Non-Degenerate Entangled Two-Qubit Joint Non-Vacuity Witness -/

/-- The entangled two-qubit $1$-doped stabilizer state
$|\psi_{\mathrm{ent}}\rangle = (I \otimes T)\mathrm{CNOT}_{0\to 1}(H \otimes I)|00\rangle
= \frac{1}{\sqrt{2}}(|00\rangle + e^{i\pi/4}|11\rangle)$. -/
noncomputable def entangledTwoQubitOneTDoped : Qubits 2 :=
  unitaryEquiv (placedPhaseT 1)
    (unitaryEquiv (placedCNOT (0 : Fin 2) 1 (by decide)).1
      (unitaryEquiv (placedHadamard (0 : Fin 2)).1 (ket (0 : Fin 2 → Bool))))

/-- **Non-Degenerate Joint Non-Vacuity Witness**:
$|\psi_{\mathrm{ent}}\rangle = (I \otimes T)\mathrm{CNOT}_{0\to 1}(H \otimes I)|00\rangle$ is a
genuine entangled two-qubit $1$-doped non-stabilizer state with non-trivial stabilizer group
($\dim_{\mathbb{F}_2} G_{\psi_{\mathrm{ent}}} = 1$, stabilized by $Z_0 Z_1$, while
$\mathrm{tr}(X_0 X_1 \psi_{\mathrm{ent}}) = \sqrt{2}/2$), satisfying both
`algorithm1_fixed_budget_learning` and `algorithm2_exact_learning`. -/
theorem witness_entangled_twoQubit_oneTDoped :
    let ψ := entangledTwoQubitOneTDoped
    ∃ hψ : ‖ψ‖ = 1,
      IsTDopedState 1 ψ ∧
      ¬IsStabilizerState ψ ∧
      Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) = 1 ∧
      pauliExpect ψ (0, fun _ ↦ 1) = 1 ∧
      pauliExpect ψ (fun _ ↦ 1, 0) = Real.sqrt 2 / 2 ∧
      ψ.ofLp (fun _ ↦ false) * ψ.ofLp (fun _ ↦ true) ≠
        ψ.ofLp ![false, true] * ψ.ofLp ![true, false] := by
  let ψ := entangledTwoQubitOneTDoped
  have hT : IsTDopedState 1 ψ := by
    refine ⟨placedPhaseT 1 * ((placedCNOT (0 : Fin 2) 1 (by decide)).1 *
        (placedHadamard (0 : Fin 2)).1),
      .mul_phaseT 1 (.mul_clifford (placedCNOT 0 1 (by decide)) (.clifford (placedHadamard 0))),
      ?_⟩
    rw [unitaryEquiv_mul, unitaryEquiv_mul]; rfl
  have hψ : ‖ψ‖ = 1 := norm_of_isTDopedState hT
  -- Compute exact amplitudes of `ψ` on all 4 computational basis states.
  have hamp : ∀ x : Fin 2 → Bool,
      ψ.ofLp x =
        if x 0 = x 1 then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x 1 then Complex.exp (Complex.I * (Real.pi / 4)) else 1)
        else 0 := by
    intro x
    simp only [ψ, entangledTwoQubitOneTDoped, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single x]
    · rw [placedPhaseT_apply]
      simp only [↓reduceIte]
      let xc : Fin 2 → Bool := Function.update x 1 (x 1 ^^ x 0)
      rw [Finset.sum_eq_single xc]
      · rw [placedCNOT_val, cnotUnitary_apply]
        have hcond : x = Function.update xc 1 (xc 1 ^^ xc 0) := by
          ext j; fin_cases j <;> simp [xc]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), one_mul]
        rw [Finset.sum_eq_single (0 : Fin 2 → Bool)]
        · rw [ket_apply, placedHadamard_val, hadamardUnitary_apply]
          simp only [↓reduceIte, mul_one]
          by_cases h01 : x 0 = x 1
          · have hdiff : ∀ j : Fin 2, j ≠ 0 → xc j = (0 : Fin 2 → Bool) j := fun j hj ↦ by
              have hj1 : j = 1 := by fin_cases j <;> simp_all
              subst hj1; simp [xc, h01]; rfl
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hdiff hn)]
            simp only [h01, ↓reduceIte, Pi.zero_apply]
            have h0f : (xc 0 && (0 : Bool)) = false := by cases xc 0 <;> rfl
            simp only [h0f, Bool.false_eq_true, ↓reduceIte, one_mul]
            ring
          · have hnot : ¬(∀ j : Fin 2, j ≠ 0 → xc j = (0 : Fin 2 → Bool) j) := fun hall ↦ by
              have h1 := hall 1 (by decide)
              have hx1 : (x 1 ^^ x 0) = true := by cases h0 : x 0 <;> cases h1' : x 1 <;> simp_all
              simp [xc, hx1] at h1
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
            simp [h01]
        · intro z _ hz; simp [ket_apply, hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        rw [placedCNOT_val, cnotUnitary_apply]
        have hnot : x ≠ Function.update z 1 (z 1 ^^ z 0) := fun heq ↦ by
          apply hz; ext j; fin_cases j
          · have := congrFun heq 0; simpa [xc] using this.symm
          · have h0 := congrFun heq 0; have h1 := congrFun heq 1
            simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
            simp only [Function.update_self] at h1
            change z 1 = xc 1
            simp only [xc, Function.update_self, h0, h1]
            cases z 0 <;> cases z 1 <;> rfl
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [placedPhaseT_apply]; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate `pauliExpect ψ (0, fun _ ↦ 1) = 1` (`Z_0 Z_1`).
  have hZZ : pauliExpect ψ (0, fun _ ↦ 1) = 1 := by
    have htr : (pauliExpect ψ (0, fun _ ↦ 1) : ℂ) = 1 := by
      rw [← trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState_eq_inner,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have h1 : ∀ x : Fin 2 → Bool,
          (pauliMat (0, fun _ ↦ 1) *ᵥ ψ.ofLp) x = ψ.ofLp x := fun x ↦ by
        rw [mulVec, dotProduct, Finset.sum_eq_single x]
        · have hy0 : yCount ((0 : Fin 2 → ZMod 2), fun _ ↦ (1 : ZMod 2)) = 0 := yCount_zero_fst _
          rw [pauliMat_apply, hy0]
          simp only [vecToBool_zero, add_zero, ↓reduceIte, pow_zero, one_mul]
          by_cases h01 : x 0 = x 1
          · have hdot : vecToBool (fun _ : Fin 2 ↦ (1 : ZMod 2)) ⬝ᵥ x = false := by
              rw [dotProduct, Fin.sum_univ_two]
              simp only [vecToBool_apply, zmodToBool_one, Bool.mul_eq_and, Bool.true_and,
                Bool.add_eq_xor, h01, Bool.xor_self]
            rw [hdot, signVal_false, Complex.ofReal_one, one_mul]
          · rw [hamp x]; simp [h01]
        · intro z _ hz; rw [pauliMat_apply]; simp [vecToBool_zero, hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hsum : ∑ x : Fin 2 → Bool,
          star (ψ.ofLp x) * ((unitaryEquiv ⟨pauliMat (0, fun _ ↦ 1),
            pauliMat_mem_unitaryGroup _⟩ ψ).ofLp x) =
          ∑ x : Fin 2 → Bool, ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change star (ψ.ofLp x) * (pauliMat (0, fun _ ↦ 1) *ᵥ ψ.ofLp) x = _
        rw [h1 x, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hnorm_sq : ((∑ x : Fin 2 → Bool, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq ψ
        rw [hψ, one_pow] at hsq
        exact_mod_cast hsq.symm
      rw [← hnorm_sq, Complex.ofReal_sum]
      simpa only [Pi.star_apply, mul_comm] using hsum
    exact_mod_cast htr
  -- Evaluate `pauliExpect ψ (fun _ ↦ 1, 0) = √2 / 2` (`X_0 X_1`).
  have hXX : pauliExpect ψ (fun _ ↦ 1, 0) = Real.sqrt 2 / 2 := by
    have htr : (pauliExpect ψ (fun _ ↦ 1, 0) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← trace_pauliMat_mul_pureState, trace_pauliMat_mul_pureState_eq_inner,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hflip : ∀ x : Fin 2 → Bool,
          (pauliMat (fun _ ↦ 1, 0) *ᵥ ψ.ofLp) x = ψ.ofLp (fun i ↦ !x i) := fun x ↦ by
        have hxflip : x + vecToBool (fun _ : Fin 2 ↦ (1 : ZMod 2)) = fun i ↦ !x i := by
          ext i; simp [vecToBool_apply, zmodToBool_one, Bool.add_eq_xor]
        rw [mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ !x i)]
        · have hy0 : yCount ((fun _ : Fin 2 ↦ (1 : ZMod 2)), (0 : Fin 2 → ZMod 2)) = 0 := by
            rw [yCount_eq_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
              have h01 : (0 : ZMod 2) ≠ 1 := by decide
              simp [h01]
          rw [pauliMat_apply, hxflip, hy0]
          simp only [↓reduceIte, pow_zero, one_mul, vecToBool_zero, zero_dotProduct]
          rw [show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one, one_mul]
        · intro z _ hz; rw [pauliMat_apply, hxflip]; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum4 : ∑ x : Fin 2 → Bool,
          ((unitaryEquiv ⟨pauliMat (fun _ ↦ 1, 0), pauliMat_mem_unitaryGroup _⟩ ψ).ofLp x) *
            star (ψ.ofLp x) =
          (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (Real.pi / 4)) +
            star (Complex.exp (Complex.I * (Real.pi / 4)))) := by
        have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
            { ![false, false], ![false, true], ![true, false], ![true, true] } := by decide
        have h2inv : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hstep : ∀ x : Fin 2 → Bool,
            ((unitaryEquiv ⟨pauliMat (fun _ ↦ 1, 0), pauliMat_mem_unitaryGroup _⟩ ψ).ofLp x) *
              star (ψ.ofLp x) = ψ.ofLp (fun i ↦ !x i) * star (ψ.ofLp x) := fun x ↦ by
          change (pauliMat (fun _ ↦ 1, 0) *ᵥ ψ.ofLp) x * star (ψ.ofLp x) = _
          rw [hflip x]
        simp_rw [hstep, huniv]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [hamp ![false, false], hamp ![false, true], hamp ![true, false], hamp ![true, true],
          hamp (fun i ↦ !(![false, false] i)), hamp (fun i ↦ !(![false, true] i)),
          hamp (fun i ↦ !(![true, false] i)), hamp (fun i ↦ !(![true, true] i))]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, star_zero, zero_mul,
          zero_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4))))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (Complex.exp (Complex.I * (Real.pi / 4)) +
                  (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4)))) := by ring
          _ = _ := by rw [h2inv]
      simp_rw [Pi.star_apply]
      rw [hsum4]
      have hexp_re : Complex.exp (Complex.I * (Real.pi / 4)) +
          star (Complex.exp (Complex.I * (Real.pi / 4))) = (Real.sqrt 2 : ℂ) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
        rw [show Complex.I * (Real.pi / 4) = (Real.pi / 4 : ℂ) * Complex.I by ring,
          show -Complex.I * (Real.pi / 4) = -(Real.pi / 4 : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        have hcos : Complex.cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
            Real.cos_pi_div_four]
        simp only [Complex.cos_neg, Complex.sin_neg, hcos]
        push_cast; ring
      rw [hexp_re]
      push_cast; ring
    exact_mod_cast htr
  -- Deduce `¬IsStabilizerState ψ` and `finrank (stabilizerGroup ψ hψ) = 1`.
  have hnotStab : ¬IsStabilizerState ψ := by
    intro hS
    have htri := pauliExpect_mem_neg_one_zero_one_of_isStabilizerState hS (fun _ ↦ 1, 0)
    rw [hXX] at htri
    have hgt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt2 : Real.sqrt 2 < 2 := by
      have : Real.sqrt 2 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rcases htri with h | h | h <;> linarith
  have hfin1 : Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) = 1 := by
    have hle2 : Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) ≤ 2 :=
      finrank_stabilizerGroup_le ψ hψ
    have hne2 : Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) ≠ 2 := by
      intro h2
      apply hnotStab
      rw [isStabilizerState_iff_card_stabilizerGroup hψ, natCard_submodule_pauliLabel, h2]
    have hge1 : 1 ≤ Module.finrank (ZMod 2) (stabilizerGroup ψ hψ) := by
      have hge := finrank_stabilizerGroup_ge_of_isTDoped hT
      omega
    omega
  have hent : ψ.ofLp (fun _ ↦ false) * ψ.ofLp (fun _ ↦ true) ≠
      ψ.ofLp ![false, true] * ψ.ofLp ![true, false] := by
    rw [hamp (fun _ ↦ false), hamp (fun _ ↦ true), hamp ![false, true], hamp ![true, false]]
    simp only [↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.true_eq_false, mul_one, mul_zero]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (Complex.exp_ne_zero _))
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  exact ⟨hψ, hT, hnotStab, hfin1, hZZ, hXX, hent⟩

end Papers.arxiv_2305_15398
