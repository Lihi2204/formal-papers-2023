module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Saha, Om Khanna, "Intermediate-qudit
   assisted Improved quantum algorithm for string matching with an Advanced Decomposition of
   Fredkin gate", arXiv:2304.03050, https://arxiv.org/abs/2304.03050. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03050.CyclicShift
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import Mathlib.Tactic.FinCases

/-!
# Intermediate-Qudit Quantum String Matching Algorithm and Grover Bridge

Formalizes the complete end-to-end quantum string-matching algorithm (§3.2, `main.tex:324-488`)
of Amit Saha and Om Khanna (`arXiv:2304.03050`) and bridges the physical intermediate-ququart
phase-oracle circuit directly to `Cslib.Quantum.grover` and `Cslib.Quantum.grover_success` from
`CslibFrontier.Computability.QueryComplexity.Quantum.Grover`.

## Main definitions

* `IsMatchAt`, `matchBit`, `matchOracleBits`: exact substring matching predicate and Boolean search
  oracle on the `N - M + 1` valid shift indices.
* `totalWires`, `smIdxEmb`, `smTxtEmb`, `smPatEmb`, `smAncEmb`, `smOutWire`: full physical
  register layout (`n` index + `N` text + `M` pattern + `⌊N / 2⌋` ancilla + `1` output ququarts).
* `encodeTextPatternCircuit`, `hadamardInitCircuit`, `xorCompareLayer`,
  `zeroAncillaGroverOracleCircuit`, `stringMatchPhaseOracleCircuit`: explicit layered circuits for
  Steps 1–5 of §3.2 (`0` T gates, `⌊N / 2⌋` ancillas, zero extra oracle ancillas).
* `smStateFiber`: full linear isometry `State (N - M + 1) Unit →ₗᵢ[ℂ] Qudits 4 (totalWires n N M)`
  embedding the abstract Grover state space (`|+⟩` / `|-⟩` control on the output qubit) into the
  physical intermediate-ququart circuit space.

## Main results

* `xorMatches_iff_isMatchAt`, `mismatchCount_eq_zero_iff`: XOR comparison yields `0^M` iff exact
  match (`main.tex:382-390`).
* `stringMatchPhaseOracle_eval_minusOut`, `stringMatchPhaseOracle_eval_plusOut`: exact phase
  kickback (`-1` iff match on `|-⟩`, `+1` on `|+⟩`) with clean uncomputation of `txt`, `pat`,
  `anc`, and `out`.
* `stringMatchInit_eq_smStateFiber_uniform`: Steps 1–2 produce `smStateFiber (uniform (N - M + 1))`.
* `stringMatchPhaseOracle_intertwines_cslib_phaseOracle`: exact operator intertwining between
  `stringMatchPhaseOracleCircuit` and `Cslib.Quantum.phaseOracle (matchOracleBits t p hMN)`.
* `stringMatch_grover_success`, `stringMatch_grover_multi_match`: Grover amplitude amplification
  guarantees on the `N - M + 1` search space via `Cslib.Quantum.grover_success` and
  `Cslib.Quantum.run_grover_of_weight`.
* `stringMatch_nondegenerate_witness`: concrete non-degenerate witness inhabiting all hypotheses.
-/

public section

namespace Papers.arxiv_2304_03050

open Finset Cslib.Quantum

/-! ### 1. Exact String Matching Predicates and Search Oracle -/

/-- Exact substring match of length-`M` pattern `p` inside length-`N` text `t` at offset `k`. -/
def IsMatchAt {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) (k : ℕ) : Prop :=
  ∃ h : k + M ≤ N, ∀ j : Fin M, t ⟨k + j.val, by omega⟩ = p j

/-- Computable Boolean match indicator at offset `k`. -/
def matchBit {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) (k : ℕ) : Bool :=
  if h : k + M ≤ N then decide (∀ j : Fin M, t ⟨k + j.val, by omega⟩ = p j) else false

theorem matchBit_eq_true_iff {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) (k : ℕ) :
    matchBit t p k = true ↔ IsMatchAt t p k := by
  unfold matchBit IsMatchAt
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Boolean search oracle over the `N - M + 1` valid shift indices `k ∈ {0, …, N - M}`. -/
def matchOracleBits {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) (hMN : M ≤ N) :
    Fin (N - M + 1) → Bool :=
  fun k ↦ decide (∀ j : Fin M, t ⟨k.val + j.val, by omega⟩ = p j)

theorem matchOracleBits_eq_true_iff {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool)
    (hMN : M ≤ N) (k : Fin (N - M + 1)) :
    matchOracleBits t p hMN k = true ↔ IsMatchAt t p k.val := by
  simp only [matchOracleBits, decide_eq_true_eq, IsMatchAt]
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem matchOracleBits_eq_matchBit {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool)
    (hMN : M ≤ N) (k : Fin (N - M + 1)) :
    matchOracleBits t p hMN k = matchBit t p k.val := by
  have hk : k.val + M ≤ N := by omega
  simp [matchOracleBits, matchBit, hk]

/-- XOR comparison between `p` and the first `M` positions of `shiftStringLeft k t` produces `0^M`
iff `IsMatchAt t p k` (when `k + M ≤ N`, so no wrap-around occurs; `main.tex:382-390`). -/
theorem xorMatches_iff_isMatchAt {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool)
    (k : ℕ) (hk : k + M ≤ N) :
    (∀ j : Fin M, (p j ^^ shiftStringLeft k t ⟨j.val, by omega⟩) = false) ↔
      IsMatchAt t p k := by
  constructor
  · intro h
    refine ⟨hk, fun j ↦ ?_⟩
    have hj := h j
    have hlt : (⟨j.val, by omega⟩ : Fin N).val + k < N := by simp; omega
    rw [shiftStringLeft_apply_no_wrap k t ⟨j.val, by omega⟩ hlt] at hj
    have heq : (⟨k + j.val, by omega⟩ : Fin N) = ⟨(⟨j.val, by omega⟩ : Fin N).val + k, hlt⟩ :=
      Fin.ext (by simp; omega)
    rw [heq]
    cases hp : p j <;> cases ht : t ⟨(⟨j.val, by omega⟩ : Fin N).val + k, hlt⟩
    · rfl
    · simp [hp, ht] at hj
    · simp [hp, ht] at hj
    · rfl
  · rintro ⟨_, hmatch⟩ j
    have hlt : (⟨j.val, by omega⟩ : Fin N).val + k < N := by simp; omega
    rw [shiftStringLeft_apply_no_wrap k t ⟨j.val, by omega⟩ hlt]
    have heq : (⟨(⟨j.val, by omega⟩ : Fin N).val + k, hlt⟩ : Fin N) = ⟨k + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [heq, hmatch j]
    cases p j <;> rfl

/-- Number of mismatching positions (Hamming weight of XOR output; `main.tex:384-390`). -/
def mismatchCount {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) (k : ℕ) (hMN : M ≤ N) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ (p j ^^ shiftStringLeft k t ⟨j.val, by omega⟩) = true).card

theorem mismatchCount_eq_zero_iff {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool)
    (k : ℕ) (hk : k + M ≤ N) :
    mismatchCount t p k (by omega) = 0 ↔ IsMatchAt t p k := by
  rw [← xorMatches_iff_isMatchAt t p k hk, mismatchCount, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h j
    have hj := h (Finset.mem_univ j)
    cases hval : (p j ^^ shiftStringLeft k t ⟨j.val, by omega⟩)
    · rfl
    · exact absurd hval hj
  · intro h j _
    rw [h j]; decide

/-- If `z` is the unique match position in `Fin (N - M + 1)`, then `matchOracleBits` equals
`Cslib.Quantum.marked z`. -/
theorem matchOracleBits_eq_marked_of_unique {N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool)
    (hMN : M ≤ N) (z : Fin (N - M + 1))
    (huniq : ∀ k : Fin (N - M + 1), IsMatchAt t p k.val ↔ k = z) :
    matchOracleBits t p hMN = Cslib.Quantum.marked z := by
  funext k
  by_cases hkz : k = z
  · subst hkz
    have ht := (matchOracleBits_eq_true_iff t p hMN k).mpr ((huniq k).mpr rfl)
    simp [ht, Cslib.Quantum.marked]
  · have hf : matchOracleBits t p hMN k = false := by
      cases hval : matchOracleBits t p hMN k
      · rfl
      · exact absurd ((huniq k).mp ((matchOracleBits_eq_true_iff t p hMN k).mp hval)) hkz
    simp [hf, Cslib.Quantum.marked, hkz]

/-! ### 2. Parallel Single-Layer Circuit Builders (Steps 1, 2, 4, and 5) -/

/-- Parallel layer applying Pauli-`X` on `e i` for all `i < k` with `mask i = true`. -/
private def parallelXLayerAux {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (k : ℕ) → k ≤ m →
    { L : Layer 4 W //
      L.wireSet ⊆ Finset.univ.image (fun i : { i : Fin m // i.val < k } ↦ e i.1) }
  | 0, _ => ⟨Layer.empty 4 W, by simp⟩
  | k + 1, hk =>
    let rest := parallelXLayerAux e mask k (by omega)
    let idx : Fin m := ⟨k, hk⟩
    if mask idx then
      let gL : Layer 4 W := layer1 (.pauliX (by omega)) (ElemGate.arity_pauliX _) (e idx)
      have hdisj : Disjoint rest.1.wireSet gL.wireSet := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have hw1' := rest.2 hw₁
        simp only [gL, wireSet_layer1, Finset.mem_singleton] at hw₂
        subst hw₂
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1'
        rcases hw1' with ⟨⟨i, hi⟩, heq⟩
        have := congrArg Fin.val (e.injective heq); simp [idx] at this; omega
      ⟨Layer.mergeDisjoint rest.1 gL hdisj, by
        intro w hw
        rw [Layer.wireSet_mergeDisjoint, Finset.mem_union] at hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rcases hw with hw₁ | hw₂
        · have hw1' := rest.2 hw₁
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1'
          rcases hw1' with ⟨⟨i, hi⟩, rfl⟩
          exact ⟨⟨i, by omega⟩, rfl⟩
        · simp only [gL, wireSet_layer1, Finset.mem_singleton] at hw₂; subst hw₂
          exact ⟨⟨idx, by simp [idx]⟩, rfl⟩⟩
    else
      ⟨rest.1, by
        intro w hw
        have hw1' := rest.2 hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1' ⊢
        rcases hw1' with ⟨⟨i, hi⟩, rfl⟩
        exact ⟨⟨i, by omega⟩, rfl⟩⟩

/-- Single parallel Pauli-`X` layer flipping `e i` whenever `mask i = true`. -/
def parallelXLayer {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) : Layer 4 W :=
  (parallelXLayerAux e mask m le_rfl).1

private theorem parallelXLayerAux_props {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let L := (parallelXLayerAux e mask k hk).1
      L.cnotCount = 0 ∧
      L.ternaryCNOTCount = 0 ∧
      L.quaternaryCNOTCount = 0 ∧
      L.tGateCount = 0 ∧
      L.wireSet ⊆ Finset.univ.image e ∧
      ∀ x : Fin W → Bool,
        L.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ i : Fin m, i.val < k ∧ e i = w then x w ^^ mask h.choose else x w)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [parallelXLayerAux], by simp [parallelXLayerAux],
      by simp [parallelXLayerAux], by simp [parallelXLayerAux],
      by simp [parallelXLayerAux], fun x ↦ ?_⟩
    simp only [parallelXLayerAux, Layer.eval_empty]
    congr 1; congr 1; funext w
    have hnot : ¬∃ i : Fin m, i.val < 0 ∧ e i = w := by rintro ⟨_, h, _⟩; omega
    simp only [hnot, ↓reduceDIte]
  | succ k ih =>
    intro hk
    obtain ⟨hcn, hter, hqua, htg, hws, heval⟩ := ih (by omega)
    dsimp only [parallelXLayerAux]
    split_ifs with hm
    · refine ⟨by simp [hcn], by simp [hter],
        by simp [hqua], by simp [htg], ?_, ?_⟩
      · rw [Layer.wireSet_mergeDisjoint, wireSet_layer1]
        exact Finset.union_subset hws (Finset.singleton_subset_iff.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · intro x
        rw [Layer.eval_mergeDisjoint, heval x, eval_layer1_pauliX_ket']
        congr 1; funext w
        by_cases hw : w = e ⟨k, hk⟩
        · subst hw
          have hnot : ¬∃ i : Fin m, i.val < k ∧ e i = e ⟨k, hk⟩ := by
            rintro ⟨i, hi, heq⟩; have := congrArg Fin.val (e.injective heq); simp at this; omega
          have hex : ∃ i : Fin m, i.val < k + 1 ∧ e i = e ⟨k, hk⟩ := ⟨⟨k, hk⟩, by simp, rfl⟩
          have hch : hex.choose = ⟨k, hk⟩ := e.injective hex.choose_spec.2
          simp only [Function.update_self, embedBits_coord, hnot, hex, ↓reduceDIte, hch, hm]
          cases x (e ⟨k, hk⟩) <;> exact Fin.ext (by simp [flip01Perm_apply])
        · rw [Function.update_of_ne hw]
          have hiff : (∃ i : Fin m, i.val < k + 1 ∧ e i = w) ↔
              (∃ i : Fin m, i.val < k ∧ e i = w) := by
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hne : i.val ≠ k := fun h ↦ hw (congrArg e (Fin.ext h))
              exact ⟨i, by omega, rfl⟩
            · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
          by_cases h : ∃ i : Fin m, i.val < k ∧ e i = w
          · have h' := hiff.mpr h
            have hch : h'.choose = h.choose :=
              e.injective (h'.choose_spec.2.trans h.choose_spec.2.symm)
            simp only [embedBits_coord, h, h', ↓reduceDIte, hch]
          · simp only [embedBits_coord, h, mt hiff.mp h, ↓reduceDIte]
    · refine ⟨hcn, hter, hqua, htg, hws, fun x ↦ ?_⟩
      rw [heval x]
      congr 1; congr 1; funext w
      by_cases hw : w = e ⟨k, hk⟩
      · subst hw
        have hnot : ¬∃ i : Fin m, i.val < k ∧ e i = e ⟨k, hk⟩ := by
          rintro ⟨i, hi, heq⟩; have := congrArg Fin.val (e.injective heq); simp at this; omega
        have hex : ∃ i : Fin m, i.val < k + 1 ∧ e i = e ⟨k, hk⟩ := ⟨⟨k, hk⟩, by simp, rfl⟩
        have hch : hex.choose = ⟨k, hk⟩ := e.injective hex.choose_spec.2
        have hmf : mask ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hm
        simp only [hnot, hex, ↓reduceDIte, hch, hmf, Bool.xor_false]
      · have hiff : (∃ i : Fin m, i.val < k + 1 ∧ e i = w) ↔
            (∃ i : Fin m, i.val < k ∧ e i = w) := by
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hne : i.val ≠ k := fun h ↦ hw (congrArg e (Fin.ext h))
            exact ⟨i, by omega, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
        by_cases h : ∃ i : Fin m, i.val < k ∧ e i = w
        · have h' := hiff.mpr h
          have hch : h'.choose = h.choose :=
            e.injective (h'.choose_spec.2.trans h.choose_spec.2.symm)
          simp only [h, h', ↓reduceDIte, hch]
        · simp only [h, mt hiff.mp h, ↓reduceDIte]

theorem parallelXLayer_cnotCount {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (parallelXLayer e mask).cnotCount = 0 :=
  (parallelXLayerAux_props e mask m le_rfl).1

theorem parallelXLayer_ternaryCNOTCount {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (parallelXLayer e mask).ternaryCNOTCount = 0 :=
  (parallelXLayerAux_props e mask m le_rfl).2.1

theorem parallelXLayer_quaternaryCNOTCount {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (parallelXLayer e mask).quaternaryCNOTCount = 0 :=
  (parallelXLayerAux_props e mask m le_rfl).2.2.1

theorem parallelXLayer_tGateCount {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (parallelXLayer e mask).tGateCount = 0 :=
  (parallelXLayerAux_props e mask m le_rfl).2.2.2.1

theorem parallelXLayer_wireSet_subset {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool) :
    (parallelXLayer e mask).wireSet ⊆ Finset.univ.image e :=
  (parallelXLayerAux_props e mask m le_rfl).2.2.2.2.1

theorem parallelXLayer_eval_ket {W m : ℕ} (e : Fin m ↪ Fin W) (mask : Fin m → Bool)
    (x : Fin W → Bool) :
    (parallelXLayer e mask).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
        if h : ∃ i : Fin m, e i = w then x w ^^ mask h.choose else x w)) := by
  have h := (parallelXLayerAux_props e mask m le_rfl).2.2.2.2.2 x
  rw [parallelXLayer, h]
  congr 1; congr 1; funext w
  by_cases hw : ∃ i : Fin m, e i = w
  · have hw' : ∃ i : Fin m, i.val < m ∧ e i = w := by
      rcases hw with ⟨i, rfl⟩; exact ⟨i, i.isLt, rfl⟩
    have hch : hw'.choose = hw.choose := e.injective (hw'.choose_spec.2.trans hw.choose_spec.symm)
    simp only [hw, hw', ↓reduceDIte, hch]
  · have hnot : ¬∃ i : Fin m, i.val < m ∧ e i = w := by
      rintro ⟨i, _, hi⟩; exact hw ⟨i, hi⟩
    simp only [hw, hnot, ↓reduceDIte]

/-- Parallel layer applying Hadamard `H` on `e i` for all `i < k`. -/
private def parallelHadamardLayerAux {W m : ℕ} (e : Fin m ↪ Fin W) :
    (k : ℕ) → k ≤ m →
    { L : Layer 4 W //
      L.wireSet ⊆ Finset.univ.image (fun i : { i : Fin m // i.val < k } ↦ e i.1) }
  | 0, _ => ⟨Layer.empty 4 W, by simp⟩
  | k + 1, hk =>
    let rest := parallelHadamardLayerAux e k (by omega)
    let idx : Fin m := ⟨k, hk⟩
    let gL : Layer 4 W := layer1 (.hadamard (by omega)) (ElemGate.arity_hadamard _) (e idx)
    have hdisj : Disjoint rest.1.wireSet gL.wireSet := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw1' := rest.2 hw₁
      simp only [gL, wireSet_layer1, Finset.mem_singleton] at hw₂
      subst hw₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1'
      rcases hw1' with ⟨⟨i, hi⟩, heq⟩
      have := congrArg Fin.val (e.injective heq); simp [idx] at this; omega
    ⟨Layer.mergeDisjoint rest.1 gL hdisj, by
      intro w hw
      rw [Layer.wireSet_mergeDisjoint, Finset.mem_union] at hw
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rcases hw with hw₁ | hw₂
      · have hw1' := rest.2 hw₁
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1'
        rcases hw1' with ⟨⟨i, hi⟩, rfl⟩
        exact ⟨⟨i, by omega⟩, rfl⟩
      · simp only [gL, wireSet_layer1, Finset.mem_singleton] at hw₂; subst hw₂
        exact ⟨⟨idx, by simp [idx]⟩, rfl⟩⟩

/-- Single parallel Hadamard layer `H^{\otimes m}` on the wires `e : Fin m ↪ Fin W`. -/
def parallelHadamardLayer {W m : ℕ} (e : Fin m ↪ Fin W) : Layer 4 W :=
  (parallelHadamardLayerAux e m le_rfl).1

private theorem update_snoc_helper {W m k : ℕ} (hk : k < m) (e : Fin m ↪ Fin W)
    (x : Fin W → Bool) (b : Fin k → Bool) (c : Bool) :
    Function.update
      (fun w ↦ if h : ∃ i : Fin k, e ⟨i.val, by omega⟩ = w then b h.choose else x w)
      (e ⟨k, hk⟩) c =
    (fun w ↦ if h : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w then
      Fin.snoc (α := fun _ ↦ Bool) b c h.choose else x w) := by
  funext w
  by_cases hw : w = e ⟨k, hk⟩
  · subst hw
    have hex : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = e ⟨k, hk⟩ := ⟨Fin.last k, rfl⟩
    have hch : hex.choose = Fin.last k := by
      apply Fin.ext
      have := congrArg Fin.val (e.injective hex.choose_spec); simpa using this
    simp only [Function.update_self, hex, ↓reduceDIte, hch, Fin.snoc_last]
  · rw [Function.update_of_ne hw]
    by_cases h : ∃ i : Fin k, e ⟨i.val, by omega⟩ = w
    · have h' : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w := ⟨h.choose.castSucc, h.choose_spec⟩
      have hch : h'.choose = h.choose.castSucc := by
        apply Fin.ext
        have := congrArg Fin.val (e.injective (h'.choose_spec.trans h.choose_spec.symm))
        simpa using this
      simp only [h, h', ↓reduceDIte, hch, Fin.snoc_castSucc]
    · have hnot' : ¬∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w := by
        rintro ⟨i, rfl⟩
        by_cases hik : i.val < k
        · exact h ⟨⟨i.val, hik⟩, rfl⟩
        · have hik' : i.val = k := by omega
          exact hw (congrArg e (Fin.ext hik'))
      simp only [h, hnot', ↓reduceDIte]

private theorem parallelHadamardLayerAux_props {W m : ℕ} (e : Fin m ↪ Fin W) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let L := (parallelHadamardLayerAux e k hk).1
      L.cnotCount = 0 ∧
      L.ternaryCNOTCount = 0 ∧
      L.quaternaryCNOTCount = 0 ∧
      L.tGateCount = 0 ∧
      L.wireSet ⊆ Finset.univ.image e ∧
      ∀ x : Fin W → Bool, (∀ i : Fin m, i.val < k → x (e i) = false) →
        L.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          (((Real.sqrt 2)⁻¹ : ℂ) ^ k) •
            ∑ b : Fin k → Bool,
              ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
                if h : ∃ i : Fin k, e ⟨i.val, by omega⟩ = w then b h.choose else x w)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [parallelHadamardLayerAux], by simp [parallelHadamardLayerAux],
      by simp [parallelHadamardLayerAux], by simp [parallelHadamardLayerAux],
      by simp [parallelHadamardLayerAux], fun x _ ↦ ?_⟩
    simp only [parallelHadamardLayerAux, Layer.eval_empty, pow_zero, one_smul]
    rw [Finset.sum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)
      (fun b _ hb ↦ absurd (funext fun i ↦ Fin.elim0 i) hb)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    exact congrArg ket (congrArg (embedBits (by omega : 2 ≤ 4)) (funext fun w ↦ by
      have hnot : ¬∃ i : Fin 0, e ⟨i.val, by omega⟩ = w := by rintro ⟨i, _⟩; exact Fin.elim0 i
      simp only [hnot, ↓reduceDIte]))
  | succ k ih =>
    intro hk
    obtain ⟨hcn, hter, hqua, htg, hws, heval⟩ := ih (by omega)
    dsimp only [parallelHadamardLayerAux]
    refine ⟨by simp [hcn], by simp [hter],
      by simp [hqua], by simp [htg], ?_, ?_⟩
    · rw [Layer.wireSet_mergeDisjoint, wireSet_layer1]
      exact Finset.union_subset hws (Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · intro x hx0
      rw [Layer.eval_mergeDisjoint, heval x (fun i hi ↦ hx0 i (by omega)), map_smul, map_sum]
      have hterm : ∀ b : Fin k → Bool,
          (layer1 (.hadamard (by omega)) (ElemGate.arity_hadamard _) (e ⟨k, hk⟩)).eval
            (ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
              if h : ∃ i : Fin k, e ⟨i.val, by omega⟩ = w then b h.choose else x w))) =
            ((Real.sqrt 2)⁻¹ : ℂ) •
              (ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
                if h : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w then
                  Fin.snoc (α := fun _ ↦ Bool) b false h.choose else x w)) +
               ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
                if h : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w then
                  Fin.snoc (α := fun _ ↦ Bool) b true h.choose else x w))) := by
        intro b
        rw [eval_layer1_hadamard_ket]
        have hnotk : ¬∃ i : Fin k, e ⟨i.val, by omega⟩ = e ⟨k, hk⟩ := by
          rintro ⟨i, heq⟩; have := congrArg Fin.val (e.injective heq); simp at this; omega
        have hxk : (if h : ∃ i : Fin k, e ⟨i.val, by omega⟩ = e ⟨k, hk⟩
            then b h.choose else x (e ⟨k, hk⟩)) = false := by
          simp only [hnotk, ↓reduceDIte, hx0 ⟨k, hk⟩ (by simp)]
        simp only [hxk, Bool.false_eq_true, ↓reduceIte, one_smul,
          update_snoc_helper hk e x b false, update_snoc_helper hk e x b true]
      simp_rw [hterm, ← Finset.smul_sum, smul_smul, ← pow_succ]
      congr 1
      rw [Finset.sum_add_distrib]
      let equivSnoc : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
          invFun := fun f ↦ (Fin.init f, f (Fin.last k))
          left_inv := fun ⟨b, c⟩ ↦ by
            apply Prod.ext
            · funext i; simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun f ↦ Fin.snoc_init_self f }
      have hsum_eq :
          (∑ p : (Fin k → Bool) × Bool, ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w then
              Fin.snoc (α := fun _ ↦ Bool) p.1 p.2 h.choose else x w))) =
          ∑ b : Fin (k + 1) → Bool, ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ i : Fin (k + 1), e ⟨i.val, by omega⟩ = w then b h.choose else x w)) :=
        Fintype.sum_equiv equivSnoc _ _ fun p ↦ rfl
      rw [← hsum_eq, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]

theorem parallelHadamardLayer_cnotCount {W m : ℕ} (e : Fin m ↪ Fin W) :
    (parallelHadamardLayer e).cnotCount = 0 :=
  (parallelHadamardLayerAux_props e m le_rfl).1

theorem parallelHadamardLayer_ternaryCNOTCount {W m : ℕ} (e : Fin m ↪ Fin W) :
    (parallelHadamardLayer e).ternaryCNOTCount = 0 :=
  (parallelHadamardLayerAux_props e m le_rfl).2.1

theorem parallelHadamardLayer_quaternaryCNOTCount {W m : ℕ} (e : Fin m ↪ Fin W) :
    (parallelHadamardLayer e).quaternaryCNOTCount = 0 :=
  (parallelHadamardLayerAux_props e m le_rfl).2.2.1

theorem parallelHadamardLayer_tGateCount {W m : ℕ} (e : Fin m ↪ Fin W) :
    (parallelHadamardLayer e).tGateCount = 0 :=
  (parallelHadamardLayerAux_props e m le_rfl).2.2.2.1

theorem parallelHadamardLayer_eval_ket {W m : ℕ} (e : Fin m ↪ Fin W) (x : Fin W → Bool)
    (hx0 : ∀ i : Fin m, x (e i) = false) :
    (parallelHadamardLayer e).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      (((Real.sqrt 2)⁻¹ : ℂ) ^ m) •
        ∑ b : Fin m → Bool,
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ i : Fin m, e i = w then b h.choose else x w)) := by
  simpa [parallelHadamardLayer] using
    (parallelHadamardLayerAux_props e m le_rfl).2.2.2.2.2 x (fun i _ ↦ hx0 i)

/-- Parallel layer of `M` pairwise-disjoint binary CNOTs from `src j` to `dst j` (Step 4). -/
private def parallelXorLayerAux {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    (k : ℕ) → k ≤ M →
    { L : Layer 4 W //
      L.wireSet ⊆
        Finset.univ.image (fun i : { i : Fin M // i.val < k } ↦ src i.1) ∪
        Finset.univ.image (fun i : { i : Fin M // i.val < k } ↦ dst i.1) }
  | 0, _ => ⟨Layer.empty 4 W, by simp⟩
  | k + 1, hk =>
    let rest := parallelXorLayerAux src dst hdisj k (by omega)
    let idx : Fin M := ⟨k, hk⟩
    let gL : Layer 4 W :=
      layer2 (.binaryCNOT (by omega)) (ElemGate.arity_binaryCNOT _)
        (src idx) (dst idx) (hdisj idx idx)
    have hdisjL : Disjoint rest.1.wireSet gL.wireSet := by
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hw1' := rest.2 hw₁
      simp only [gL, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hw₂
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw1'
      rcases hw1' with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨i, hi⟩, rfl⟩
      · rcases hw₂ with heq | heq
        · have := congrArg Fin.val (src.injective heq); simp [idx] at this; omega
        · exact hdisj i idx heq
      · rcases hw₂ with heq | heq
        · exact hdisj idx i heq.symm
        · have := congrArg Fin.val (dst.injective heq); simp [idx] at this; omega
    ⟨Layer.mergeDisjoint rest.1 gL hdisjL, by
      intro w hw
      rw [Layer.wireSet_mergeDisjoint, Finset.mem_union] at hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rcases hw with hw₁ | hw₂
      · have hw1' := rest.2 hw₁
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw1'
        rcases hw1' with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨i, hi⟩, rfl⟩
        · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
        · exact Or.inr ⟨⟨i, by omega⟩, rfl⟩
      · simp only [gL, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hw₂
        rcases hw₂ with rfl | rfl
        · exact Or.inl ⟨⟨idx, by simp [idx]⟩, rfl⟩
        · exact Or.inr ⟨⟨idx, by simp [idx]⟩, rfl⟩⟩

/-- Single parallel XOR-comparison layer applying `CNOT(src j, dst j)` for all `j : Fin M`
(Step 4, `main.tex:380-390`; depth 1, `M` CNOTs, `0` T gates). -/
def parallelXorLayer {W M : ℕ} (src dst : Fin M ↪ Fin W) (hdisj : ∀ i j, src i ≠ dst j) :
    Layer 4 W :=
  (parallelXorLayerAux src dst hdisj M le_rfl).1

private theorem parallelXorLayerAux_props {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    ∀ (k : ℕ) (hk : k ≤ M),
      let L := (parallelXorLayerAux src dst hdisj k hk).1
      L.cnotCount = k ∧
      L.ternaryCNOTCount = 0 ∧
      L.quaternaryCNOTCount = 0 ∧
      L.tGateCount = 0 ∧
      ∀ x : Fin W → Bool,
        L.eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
          ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
            if h : ∃ j : Fin M, j.val < k ∧ dst j = w then
              x w ^^ x (src h.choose) else x w)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨by simp [parallelXorLayerAux], by simp [parallelXorLayerAux],
      by simp [parallelXorLayerAux], by simp [parallelXorLayerAux], fun x ↦ ?_⟩
    simp only [parallelXorLayerAux, Layer.eval_empty]
    congr 1; congr 1; funext w
    have hnot : ¬∃ j : Fin M, j.val < 0 ∧ dst j = w := by rintro ⟨_, h, _⟩; omega
    simp only [hnot, ↓reduceDIte]
  | succ k ih =>
    intro hk
    obtain ⟨hcn, hter, hqua, htg, heval⟩ := ih (by omega)
    dsimp only [parallelXorLayerAux]
    refine ⟨by simp [hcn], by simp [hter],
      by simp [hqua], by simp [htg], fun x ↦ ?_⟩
    rw [Layer.eval_mergeDisjoint, heval x, eval_layer2_binaryCNOT_ket]
    congr 1; funext w
    by_cases hw : w = dst ⟨k, hk⟩
    · subst hw
      have hnot_src : ¬∃ j : Fin M, j.val < k ∧ dst j = src ⟨k, hk⟩ := by
        rintro ⟨j, _, heq⟩; exact hdisj ⟨k, hk⟩ j heq.symm
      have hnot_dst : ¬∃ j : Fin M, j.val < k ∧ dst j = dst ⟨k, hk⟩ := by
        rintro ⟨j, hj, heq⟩; have := congrArg Fin.val (dst.injective heq); simp at this; omega
      have hex : ∃ j : Fin M, j.val < k + 1 ∧ dst j = dst ⟨k, hk⟩ := ⟨⟨k, hk⟩, by simp, rfl⟩
      have hch : hex.choose = ⟨k, hk⟩ := dst.injective hex.choose_spec.2
      simp only [Function.update_self, embedBits_coord, hnot_src, hnot_dst, hex, ↓reduceDIte, hch]
      cases x (src ⟨k, hk⟩) <;> cases x (dst ⟨k, hk⟩) <;>
        exact Fin.ext (by simp [flip01Perm_apply])
    · rw [Function.update_of_ne hw]
      have hiff : (∃ j : Fin M, j.val < k + 1 ∧ dst j = w) ↔
          (∃ j : Fin M, j.val < k ∧ dst j = w) := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hne : j.val ≠ k := fun h ↦ hw (congrArg dst (Fin.ext h))
          exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
      by_cases h : ∃ j : Fin M, j.val < k ∧ dst j = w
      · have h' := hiff.mpr h
        have hch : h'.choose = h.choose :=
          dst.injective (h'.choose_spec.2.trans h.choose_spec.2.symm)
        simp only [embedBits_coord, h, h', ↓reduceDIte, hch]
      · simp only [embedBits_coord, h, mt hiff.mp h, ↓reduceDIte]

theorem parallelXorLayer_cnotCount {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    (parallelXorLayer src dst hdisj).cnotCount = M :=
  (parallelXorLayerAux_props src dst hdisj M le_rfl).1

theorem parallelXorLayer_ternaryCNOTCount {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    (parallelXorLayer src dst hdisj).ternaryCNOTCount = 0 :=
  (parallelXorLayerAux_props src dst hdisj M le_rfl).2.1

theorem parallelXorLayer_quaternaryCNOTCount {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    (parallelXorLayer src dst hdisj).quaternaryCNOTCount = 0 :=
  (parallelXorLayerAux_props src dst hdisj M le_rfl).2.2.1

theorem parallelXorLayer_tGateCount {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) :
    (parallelXorLayer src dst hdisj).tGateCount = 0 :=
  (parallelXorLayerAux_props src dst hdisj M le_rfl).2.2.2.1

theorem parallelXorLayer_eval_ket {W M : ℕ} (src dst : Fin M ↪ Fin W)
    (hdisj : ∀ i j, src i ≠ dst j) (x : Fin W → Bool) :
    (parallelXorLayer src dst hdisj).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
        if h : ∃ j : Fin M, dst j = w then x w ^^ x (src h.choose) else x w)) := by
  have h := (parallelXorLayerAux_props src dst hdisj M le_rfl).2.2.2.2 x
  rw [parallelXorLayer, h]
  congr 1; congr 1; funext w
  by_cases hw : ∃ j : Fin M, dst j = w
  · have hw' : ∃ j : Fin M, j.val < M ∧ dst j = w := by
      rcases hw with ⟨j, rfl⟩; exact ⟨j, j.isLt, rfl⟩
    have hch : hw'.choose = hw.choose := dst.injective (hw'.choose_spec.2.trans hw.choose_spec.symm)
    simp only [hw, hw', ↓reduceDIte, hch]
  · have hnot : ¬∃ j : Fin M, j.val < M ∧ dst j = w := by
      rintro ⟨j, _, hj⟩; exact hw ⟨j, hj⟩
    simp only [hw, hnot, ↓reduceDIte]

/-! ### 3. Full Register Layout and Steps 1–5 Circuits (§3.2, `main.tex:324-410`) -/

/-- Total physical ququarts in the proposed string-matching circuit:
`n` index + `N` text + `M` pattern + `⌊N / 2⌋` ancilla + `1` output qubit (`Table 2`). -/
@[expose]
def totalWires (n N M : ℕ) : ℕ := n + N + M + N / 2 + 1

/-- Index register embedding (`n` qubits). -/
def smIdxEmb (n N M : ℕ) : Fin n ↪ Fin (totalWires n N M) :=
  ⟨fun j ↦ ⟨j.val, by unfold totalWires; omega⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Text register embedding (`N` qubits). -/
def smTxtEmb (n N M : ℕ) : Fin N ↪ Fin (totalWires n N M) :=
  ⟨fun i ↦ ⟨n + i.val, by unfold totalWires; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Prefix of `M` text wires (`M ≤ N`) compared against the pattern in Step 4. -/
def smTxtPrefEmb (n N M : ℕ) (hMN : M ≤ N) : Fin M ↪ Fin (totalWires n N M) :=
  ⟨fun j ↦ ⟨n + j.val, by unfold totalWires; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Pattern register embedding (`M` qubits). -/
def smPatEmb (n N M : ℕ) : Fin M ↪ Fin (totalWires n N M) :=
  ⟨fun j ↦ ⟨n + N + j.val, by unfold totalWires; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Ancilla register embedding (`⌊N / 2⌋` qubits; saving `M` ancillas vs. `\cite{string}`). -/
def smAncEmb (n N M : ℕ) : Fin (N / 2) ↪ Fin (totalWires n N M) :=
  ⟨fun l ↦ ⟨n + N + M + l.val, by unfold totalWires; omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Output phase-kickback qubit `|o⟩` (last wire `n + N + M + ⌊N / 2⌋`). -/
def smOutWire (n N M : ℕ) : Fin (totalWires n N M) :=
  ⟨n + N + M + N / 2, by unfold totalWires; omega⟩

@[simp] theorem smIdxEmb_val (n N M : ℕ) (j : Fin n) : (smIdxEmb n N M j).val = j.val := by rfl
@[simp] theorem smTxtEmb_val (n N M : ℕ) (i : Fin N) : (smTxtEmb n N M i).val = n + i.val := by rfl
@[simp] theorem smTxtPrefEmb_val (n N M : ℕ) (hMN : M ≤ N) (j : Fin M) :
    (smTxtPrefEmb n N M hMN j).val = n + j.val := by rfl
@[simp] theorem smPatEmb_val (n N M : ℕ) (j : Fin M) :
    (smPatEmb n N M j).val = n + N + j.val := by rfl
@[simp] theorem smAncEmb_val (n N M : ℕ) (l : Fin (N / 2)) :
    (smAncEmb n N M l).val = n + N + M + l.val := by rfl
@[simp] theorem smOutWire_val (n N M : ℕ) :
    (smOutWire n N M).val = n + N + M + N / 2 := by rfl

/-- Embedding of the `(n + N + N / 2)`-wire controlled cyclic shift register into the full
string-matching register. -/
def smShiftEmb (n N M : ℕ) : Fin (n + N + N / 2) ↪ Fin (totalWires n N M) :=
  ⟨fun w ↦
    if h1 : w.val < n then smIdxEmb n N M ⟨w.val, h1⟩
    else if h2 : w.val < n + N then smTxtEmb n N M ⟨w.val - n, by omega⟩
    else smAncEmb n N M ⟨w.val - (n + N), by omega⟩, by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp only at hv
    split_ifs at hv <;> simp at hv <;> omega⟩

@[simp]
theorem smShiftEmb_apply (n N M : ℕ) (w : Fin (n + N + N / 2)) :
    smShiftEmb n N M w =
      if h1 : w.val < n then smIdxEmb n N M ⟨w.val, h1⟩
      else if h2 : w.val < n + N then smTxtEmb n N M ⟨w.val - n, by omega⟩
      else smAncEmb n N M ⟨w.val - (n + N), by omega⟩ := by rfl

/-- Embedding of the `(M + 1)`-wire intermediate-ququart MCT register `(pat_0, …, pat_{M-1}, out)`
into the full string-matching register. -/
def smMctEmb (n N M : ℕ) : Fin (M + 1) ↪ Fin (totalWires n N M) :=
  ⟨fun i ↦ if h : i.val < M then smPatEmb n N M ⟨i.val, h⟩ else smOutWire n N M, by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp only at hv
    split_ifs at hv <;> simp at hv <;> omega⟩

@[simp]
theorem smMctEmb_apply (n N M : ℕ) (i : Fin (M + 1)) :
    smMctEmb n N M i =
      if h : i.val < M then smPatEmb n N M ⟨i.val, h⟩ else smOutWire n N M := by rfl

/-- Pack index `k`, text `t`, pattern `p`, ancilla `a`, and output bit `o` into a computational
basis bitstring on `totalWires n N M`. -/
def packSMState {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) : Fin (totalWires n N M) → Bool :=
  fun w ↦
    if h1 : w.val < n then k ⟨w.val, h1⟩
    else if h2 : w.val < n + N then t ⟨w.val - n, by omega⟩
    else if h3 : w.val < n + N + M then p ⟨w.val - (n + N), by omega⟩
    else if h4 : w.val < n + N + M + N / 2 then a ⟨w.val - (n + N + M), by omega⟩
    else o

/-- Physical register state with output qubit in `|-⟩ = H|1⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def minusOutState {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool)
    (p : Fin M → Bool) (a : Fin (N / 2) → Bool) : Qudits 4 (totalWires n N M) :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
    (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a false)) -
      ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a true)))

/-- Physical register state with output qubit in `|+⟩ = H|0⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plusOutState {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool)
    (p : Fin M → Bool) (a : Fin (N / 2) → Bool) : Qudits 4 (totalWires n N M) :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
    (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a false)) +
      ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a true)))

@[simp]
theorem packSMState_idx {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) (j : Fin n) :
    packSMState k t p a o (smIdxEmb n N M j) = k j := by
  simp [packSMState]

@[simp]
theorem packSMState_txt {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) (i : Fin N) :
    packSMState k t p a o (smTxtEmb n N M i) = t i := by
  have h1 : ¬n + i.val < n := by omega
  have h2 : n + i.val < n + N := by omega
  simp [packSMState, h1, h2]

@[simp]
theorem packSMState_txtPref {n N M : ℕ} (hMN : M ≤ N) (k : Fin n → Bool) (t : Fin N → Bool)
    (p : Fin M → Bool) (a : Fin (N / 2) → Bool) (o : Bool) (j : Fin M) :
    packSMState k t p a o (smTxtPrefEmb n N M hMN j) = t ⟨j.val, by omega⟩ := by
  have h1 : ¬n + j.val < n := by omega
  have h2 : n + j.val < n + N := by omega
  simp [packSMState, h1, h2]

@[simp]
theorem packSMState_pat {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) (j : Fin M) :
    packSMState k t p a o (smPatEmb n N M j) = p j := by
  have h1 : ¬n + N + j.val < n := by omega
  have h2 : ¬n + N + j.val < n + N := by omega
  have h3 : n + N + j.val < n + N + M := by omega
  simp [packSMState, h1, h2, h3]

@[simp]
theorem packSMState_anc {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) (l : Fin (N / 2)) :
    packSMState k t p a o (smAncEmb n N M l) = a l := by
  have h1 : ¬n + N + M + l.val < n := by omega
  have h2 : ¬n + N + M + l.val < n + N := by omega
  have h3 : ¬n + N + M + l.val < n + N + M := by omega
  have h4 : n + N + M + l.val < n + N + M + N / 2 := by omega
  simp [packSMState, h1, h2, h3, h4]

@[simp]
theorem packSMState_out {n N M : ℕ} (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool)
    (a : Fin (N / 2) → Bool) (o : Bool) :
    packSMState k t p a o (smOutWire n N M) = o := by
  have h1 : ¬n + N + M + N / 2 < n := by omega
  have h2 : ¬n + N + M + N / 2 < n + N := by omega
  have h3 : ¬n + N + M + N / 2 < n + N + M := by omega
  simp [packSMState, h1, h2, h3]

private theorem smTxtPref_ne_pat (n N M : ℕ) (hMN : M ≤ N) (i j : Fin M) :
    smTxtPrefEmb n N M hMN i ≠ smPatEmb n N M j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- **Step 1 circuit** (`main.tex:341-345`): encodes text `t` and pattern `p` from `|0^N⟩|0^M⟩`
via a single parallel Pauli-`X` layer (`depth = 1`, `0` CNOTs, `0` T gates). -/
def encodeTextPatternCircuit {n N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) :
    LayeredCircuit 4 (totalWires n N M) :=
  let Lt := parallelXLayer (smTxtEmb n N M) t
  let Lp := parallelXLayer (smPatEmb n N M) p
  have hdisj : Disjoint Lt.wireSet Lp.wireSet := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := parallelXLayer_wireSet_subset (smTxtEmb n N M) t hw₁
    have h2 := parallelXLayer_wireSet_subset (smPatEmb n N M) p hw₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with ⟨j, heq⟩
    have := congrArg Fin.val heq; simp at this; omega
  [Layer.mergeDisjoint Lt Lp hdisj]

/-- **Step 2 circuit** (`main.tex:349-360`): applies `H^{\otimes n}` on the index register and
prepares the output qubit in `|-⟩ = H X |0⟩` (`depth = 2`, `0` CNOTs, `0` T gates). -/
def hadamardInitCircuit (n N M : ℕ) : LayeredCircuit 4 (totalWires n N M) :=
  let Lh := parallelHadamardLayer (smIdxEmb n N M)
  let Lho := layer1 (.hadamard (by omega)) (ElemGate.arity_hadamard _) (smOutWire n N M)
  have hdisj : Disjoint Lh.wireSet Lho.wireSet := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (parallelHadamardLayerAux_props (smIdxEmb n N M) n le_rfl).2.2.2.2.1 hw₁
    simp only [Lho, wireSet_layer1, Finset.mem_singleton] at hw₂
    subst hw₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1
    rcases h1 with ⟨j, hj⟩
    have := congrArg Fin.val hj; simp at this; omega
  [layer1 (.pauliX (by omega)) (ElemGate.arity_pauliX _) (smOutWire n N M),
    Layer.mergeDisjoint Lh Lho hdisj]

/-- **Step 4 layer** (`main.tex:380-390`): `M` parallel binary CNOTs comparing the first `M`
shifted text qubits against the `M` pattern qubits (`depth = 1`, `M` CNOTs, `0` T gates). -/
def xorCompareLayer (n N M : ℕ) (hMN : M ≤ N) : Layer 4 (totalWires n N M) :=
  parallelXorLayer (smTxtPrefEmb n N M hMN) (smPatEmb n N M) (smTxtPref_ne_pat n N M hMN)

/-- **Step 5 zero-ancilla Grover oracle** (`main.tex:391-409`): flips `|o⟩` iff `pat = 0^M` using
`X^{\otimes M} ; ququartMCTCircuit M ; X^{\otimes M}` with `0` extra ancillas, `0` T gates, and
depth `≤ 4 * Nat.log 2 M + 3`. -/
def zeroAncillaGroverOracleCircuit (n N M : ℕ) (hM : 1 ≤ M) :
    LayeredCircuit 4 (totalWires n N M) :=
  let flipPat := parallelXLayer (smPatEmb n N M) (fun _ ↦ true)
  [flipPat] ++ (ququartMCTCircuit M hM).mapWires (smMctEmb n N M) ++ [flipPat]

/-- **Full intermediate-qudit string-matching phase oracle circuit** (Steps 3–5 + uncomputation,
`main.tex:362-410`):
`S ; XOR ; ZeroAncillaOracle ; XOR⁻¹ ; S⁻¹`. -/
def stringMatchPhaseOracleCircuit (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    LayeredCircuit 4 (totalWires n N M) :=
  let S : LayeredCircuit 4 (totalWires n N M) :=
    (controlledCyclicShiftCircuit n N (by omega)).mapWires (smShiftEmb n N M)
  let X : LayeredCircuit 4 (totalWires n N M) := [xorCompareLayer n N M hMN]
  S ++ X ++ zeroAncillaGroverOracleCircuit n N M hM ++ X.inverse ++ S.inverse

/-! ### 4. Exact Semantics of Steps 1–5 and Phase-Kickback Oracle -/

theorem encodeTextPattern_eval_ket {n N M : ℕ} (t : Fin N → Bool) (p : Fin M → Bool) :
    (encodeTextPatternCircuit (n := n) t p).eval
      (ket (embedBits (by omega : 2 ≤ 4) (fun _ ↦ false))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState (fun _ ↦ false) t p (fun _ ↦ false) false)) := by
  unfold encodeTextPatternCircuit
  simp only [LayeredCircuit.eval_cons, LayeredCircuit.eval_nil, Layer.eval_mergeDisjoint,
    parallelXLayer_eval_ket]
  congr 1; congr 1; funext w
  by_cases h1 : w.val < n
  · have ht : ¬∃ i : Fin N, smTxtEmb n N M i = w := by
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
    have hp : ¬∃ j : Fin M, smPatEmb n N M j = w := by
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
    simp [ht, hp, packSMState, h1]
  · by_cases h2 : w.val < n + N
    · have ht : ∃ i : Fin N, smTxtEmb n N M i = w :=
        ⟨⟨w.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
      have hcht : ht.choose = ⟨w.val - n, by omega⟩ :=
        (smTxtEmb n N M).injective (by rw [ht.choose_spec]; exact Fin.ext (by simp; omega))
      have hp : ¬∃ j : Fin M, smPatEmb n N M j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      simp [ht, hcht, hp, packSMState, h1, h2]
    · by_cases h3 : w.val < n + N + M
      · have ht : ¬∃ i : Fin N, smTxtEmb n N M i = w := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
        have hp : ∃ j : Fin M, smPatEmb n N M j = w :=
          ⟨⟨w.val - (n + N), by omega⟩, Fin.ext (by simp; omega)⟩
        have hchp : hp.choose = ⟨w.val - (n + N), by omega⟩ :=
          (smPatEmb n N M).injective (by rw [hp.choose_spec]; exact Fin.ext (by simp; omega))
        simp [ht, hp, hchp, packSMState, h1, h2, h3]
      · have ht : ¬∃ i : Fin N, smTxtEmb n N M i = w := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp at this; omega
        have hp : ¬∃ j : Fin M, smPatEmb n N M j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        by_cases h4 : w.val < n + N + M + N / 2 <;> simp [ht, hp, packSMState, h1, h2, h3, h4]

private theorem eval_smShiftEmb_ket (n N M : ℕ) (hN : 1 ≤ N)
    (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool) (o : Bool) :
    ((controlledCyclicShiftCircuit n N hN).mapWires (smShiftEmb n N M)).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p (fun _ ↦ false) o))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k (shiftStringLeft (indexVal k) t) p (fun _ ↦ false) o)) := by
  have hcomp_in : embedBits (by omega : 2 ≤ 4) (packSMState k t p (fun _ ↦ false) o) ∘
      smShiftEmb n N M =
      embedBits (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false)) := by
    funext w
    change embedBit (by omega : 2 ≤ 4) (packSMState k t p (fun _ ↦ false) o (smShiftEmb n N M w)) =
      embedBit (by omega : 2 ≤ 4) (packShiftState k t (fun _ ↦ false) w)
    rw [smShiftEmb_apply]
    split_ifs with h1 h2
    · rw [packSMState_idx]
      have hw : w = shiftIdxEmb n N ⟨w.val, h1⟩ := Fin.ext (by simp)
      conv_rhs => rw [hw]
      rw [packShiftState_idx]
    · rw [packSMState_txt]
      have hw : w = shiftTxtEmb n N ⟨w.val - n, by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hw]
      rw [packShiftState_txt]
    · rw [packSMState_anc]
      have hw : w = shiftAncEmb n N ⟨w.val - (n + N), by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hw]
      rw [packShiftState_anc]
  have hcomp_out : embedBits (by omega : 2 ≤ 4)
      (packSMState k (shiftStringLeft (indexVal k) t) p (fun _ ↦ false) o) ∘
      smShiftEmb n N M =
      embedBits (by omega : 2 ≤ 4)
        (packShiftState k (shiftStringLeft (indexVal k) t) (fun _ ↦ false)) := by
    funext w
    change embedBit (by omega : 2 ≤ 4) (packSMState k _ p (fun _ ↦ false) o (smShiftEmb n N M w)) =
      embedBit (by omega : 2 ≤ 4) (packShiftState k _ (fun _ ↦ false) w)
    rw [smShiftEmb_apply]
    split_ifs with h1 h2
    · rw [packSMState_idx]
      have hw : w = shiftIdxEmb n N ⟨w.val, h1⟩ := Fin.ext (by simp)
      conv_rhs => rw [hw]
      rw [packShiftState_idx]
    · rw [packSMState_txt]
      have hw : w = shiftTxtEmb n N ⟨w.val - n, by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hw]
      rw [packShiftState_txt]
    · rw [packSMState_anc]
      have hw : w = shiftAncEmb n N ⟨w.val - (n + N), by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hw]
      rw [packShiftState_anc]
  refine LayeredCircuit.eval_mapWires_ket (smShiftEmb n N M)
    (controlledCyclicShiftCircuit n N hN) _ _ ?_ ?_
  · rw [hcomp_in, hcomp_out]
    exact controlledCyclicShift_eval_ket n N hN k t
  · intro j hj
    have hnot1 : ¬j.val < n := fun h ↦ hj ⟨⟨j.val, by omega⟩, Fin.ext (by
      change (if h1 : j.val < n then smIdxEmb n N M ⟨j.val, h1⟩ else _).val = j.val
      simp [h])⟩
    have hnot2 : ¬j.val < n + N := fun h ↦ hj ⟨⟨j.val, by omega⟩, Fin.ext (by
      change (if h1 : j.val < n then _ else if h2 : j.val < n + N then
        smTxtEmb n N M ⟨j.val - n, by omega⟩ else _).val = j.val
      simp only [hnot1, h, ↓reduceDIte, smTxtEmb_val]; omega)⟩
    simp [embedBits_coord, packSMState, hnot1, hnot2]

theorem xorCompareLayer_eval_ket (n N M : ℕ) (hMN : M ≤ N)
    (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool) (a : Fin (N / 2) → Bool) (o : Bool) :
    (xorCompareLayer n N M hMN).eval (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a o))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k t (fun j ↦ p j ^^ t ⟨j.val, by omega⟩) a o)) := by
  unfold xorCompareLayer
  rw [parallelXorLayer_eval_ket]
  congr 1; congr 1; funext w
  by_cases h1 : w.val < n
  · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
      rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
    simp [hnot, packSMState, h1]
  · by_cases h2 : w.val < n + N
    · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      simp [hnot, packSMState, h1, h2]
    · by_cases h3 : w.val < n + N + M
      · have hex : ∃ j : Fin M, smPatEmb n N M j = w :=
          ⟨⟨w.val - (n + N), by omega⟩, Fin.ext (by simp; omega)⟩
        have hch : hex.choose = ⟨w.val - (n + N), by omega⟩ :=
          (smPatEmb n N M).injective (by rw [hex.choose_spec]; exact Fin.ext (by simp; omega))
        simp only [hex, ↓reduceDIte, hch, packSMState_txtPref]
        simp [packSMState, h1, h2, h3]
      · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        simp [hnot, packSMState, h1, h2, h3]

theorem zeroAncillaGroverOracle_eval_ket (n N M : ℕ) (hM : 1 ≤ M)
    (k : Fin n → Bool) (t : Fin N → Bool) (p : Fin M → Bool) (a : Fin (N / 2) → Bool) (o : Bool) :
    (zeroAncillaGroverOracleCircuit n N M hM).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p a o))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k t p a (o ^^ decide (∀ j : Fin M, p j = false)))) := by
  unfold zeroAncillaGroverOracleCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
  have hflip : ∀ (p' : Fin M → Bool) (o' : Bool),
      (parallelXLayer (smPatEmb n N M) (fun _ ↦ true)).eval
        (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p' a o'))) =
        ket (embedBits (by omega : 2 ≤ 4) (packSMState k t (fun j ↦ !p' j) a o')) := by
    intro p' o'
    rw [parallelXLayer_eval_ket]
    congr 1; congr 1; funext w
    by_cases h1 : w.val < n
    · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      simp [hnot, packSMState, h1]
    · by_cases h2 : w.val < n + N
      · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        simp [hnot, packSMState, h1, h2]
      · by_cases h3 : w.val < n + N + M
        · have hex : ∃ j : Fin M, smPatEmb n N M j = w :=
            ⟨⟨w.val - (n + N), by omega⟩, Fin.ext (by simp; omega)⟩
          simp [hex, packSMState, h1, h2, h3]
        · have hnot : ¬∃ j : Fin M, smPatEmb n N M j = w := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
          simp [hnot, packSMState, h1, h2, h3]
  rw [hflip p o]
  have hmct : ((ququartMCTCircuit M hM).mapWires (smMctEmb n N M)).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t (fun j ↦ !p j) a o))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k t (fun j ↦ !p j) a (o ^^ decide (∀ j : Fin M, p j = false)))) := by
    let x_loc : Fin (M + 1) → Bool := fun i ↦ if h : i.val < M then !p ⟨i.val, h⟩ else o
    have hcomp_in : embedBits (by omega : 2 ≤ 4) (packSMState k t (fun j ↦ !p j) a o) ∘
        smMctEmb n N M = embedBits (by omega : 2 ≤ 4) x_loc := by
      funext i
      change embedBit (by omega : 2 ≤ 4)
          (packSMState k t (fun j ↦ !p j) a o (smMctEmb n N M i)) =
        embedBit (by omega : 2 ≤ 4) (x_loc i)
      rw [smMctEmb_apply]
      dsimp only [x_loc]
      split_ifs <;> simp
    have hall_iff : (∀ i : Fin M, x_loc i.castSucc = true) ↔ (∀ j : Fin M, p j = false) := by
      refine forall_congr' fun j ↦ ?_
      simp [x_loc]
    have hcomp_out : embedBits (by omega : 2 ≤ 4)
        (packSMState k t (fun j ↦ !p j) a (o ^^ decide (∀ j : Fin M, p j = false))) ∘
        smMctEmb n N M = embedBits (by omega : 2 ≤ 4) (mctFun M x_loc) := by
      funext i
      change embedBit (by omega : 2 ≤ 4) (packSMState k t (fun j ↦ !p j) a _ (smMctEmb n N M i)) =
        embedBit (by omega : 2 ≤ 4) (mctFun M x_loc i)
      by_cases hi : i.val < M
      · let j : Fin M := ⟨i.val, hi⟩
        have hjc : j.castSucc = i := Fin.ext rfl
        rw [← hjc, mctFun_ctrl, smMctEmb_apply]
        simp [hi, x_loc, j]
      · have hlast : i = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp only; omega)
        subst hlast
        rw [mctFun_target, smMctEmb_apply]
        simp only [lt_self_iff_false, ↓reduceDIte, packSMState_out, x_loc, hall_iff]
    refine LayeredCircuit.eval_mapWires_ket (smMctEmb n N M) (ququartMCTCircuit M hM) _ _ ?_ ?_
    · rw [hcomp_in, hcomp_out]
      exact ququartMCT_eval_ket M hM x_loc
    · intro w hw
      have hnot_out : w ≠ smOutWire n N M := fun h ↦ hw ⟨⟨M, Nat.lt_succ_self M⟩, by
        rw [h]; exact Fin.ext (by
          change (if h' : M < M then _ else smOutWire n N M).val = (smOutWire n N M).val
          simp)⟩
      have hnot_out_val : w.val < n + N + M + N / 2 := by
        have hlt := w.isLt; unfold totalWires at hlt
        have hne : w.val ≠ n + N + M + N / 2 := fun h ↦ hnot_out (Fin.ext h)
        omega
      simp only [embedBits_coord, packSMState]
      split_ifs <;> rfl
  rw [hmct, hflip]
  have hinv : (fun j : Fin M ↦ !(!p j)) = p := funext fun j ↦ Bool.not_not (p j)
  rw [hinv]

/-- **Exact computational-basis action of the full string-matching oracle circuit** (Steps 3–5 +
uncomputation): flips the output qubit iff `matchBit t p (indexVal k) = true` (equivalently
`IsMatchAt t p (indexVal k)`) and cleanly restores `txt`, `pat`, and all `⌊N / 2⌋` ancillas. -/
theorem stringMatchPhaseOracle_eval_ket (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N)
    (k : Fin n → Bool) (hk : indexVal k + M ≤ N)
    (t : Fin N → Bool) (p : Fin M → Bool) (o : Bool) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).eval
      (ket (embedBits (by omega : 2 ≤ 4) (packSMState k t p (fun _ ↦ false) o))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k t p (fun _ ↦ false) (o ^^ matchBit t p (indexVal k)))) := by
  unfold stringMatchPhaseOracleCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
  rw [eval_smShiftEmb_ket n N M (by omega) k t p o,
    xorCompareLayer_eval_ket n N M hMN k (shiftStringLeft (indexVal k) t) p (fun _ ↦ false) o,
    zeroAncillaGroverOracle_eval_ket n N M hM]
  have hdec : decide (∀ j : Fin M,
      (p j ^^ shiftStringLeft (indexVal k) t ⟨j.val, by omega⟩) = false) =
      matchBit t p (indexVal k) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, xorMatches_iff_isMatchAt t p (indexVal k) hk,
      matchBit_eq_true_iff]
  rw [hdec]
  have hxor_back : LayeredCircuit.eval [xorCompareLayer n N M hMN]
      (ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k (shiftStringLeft (indexVal k) t) p (fun _ ↦ false)
          (o ^^ matchBit t p (indexVal k))))) =
      ket (embedBits (by omega : 2 ≤ 4)
        (packSMState k (shiftStringLeft (indexVal k) t)
          (fun j ↦ p j ^^ shiftStringLeft (indexVal k) t ⟨j.val, by omega⟩) (fun _ ↦ false)
          (o ^^ matchBit t p (indexVal k)))) := by
    simp only [LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
    exact xorCompareLayer_eval_ket n N M hMN k (shiftStringLeft (indexVal k) t) p (fun _ ↦ false) _
  rw [← hxor_back, LayeredCircuit.eval_inverse_eval,
    ← eval_smShiftEmb_ket n N M (by omega) k t p (o ^^ matchBit t p (indexVal k)),
    LayeredCircuit.eval_inverse_eval]

/-- **Phase-kickback action on `|-⟩`**: multiplies `minusOutState k t p 0` by `-1` iff
`matchBit t p (indexVal k) = true` (i.e., `IsMatchAt t p (indexVal k)`) while restoring all text,
pattern, ancilla, and output wires. -/
theorem stringMatchPhaseOracle_eval_minusOut (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N)
    (k : Fin n → Bool) (hk : indexVal k + M ≤ N) (t : Fin N → Bool) (p : Fin M → Bool) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).eval (minusOutState k t p (fun _ ↦ false)) =
      (if matchBit t p (indexVal k) then (-1 : ℂ) else 1) •
        minusOutState k t p (fun _ ↦ false) := by
  unfold minusOutState
  rw [map_smul, map_sub,
    stringMatchPhaseOracle_eval_ket n N M hM hMN k hk t p false,
    stringMatchPhaseOracle_eval_ket n N M hM hMN k hk t p true]
  cases matchBit t p (indexVal k)
  · simp
  · simp [← smul_neg]

/-- **Phase-kickback action on `|+⟩`**: leaves `plusOutState k t p 0` invariant regardless of
whether `indexVal k` is a match. -/
theorem stringMatchPhaseOracle_eval_plusOut (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N)
    (k : Fin n → Bool) (hk : indexVal k + M ≤ N) (t : Fin N → Bool) (p : Fin M → Bool) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).eval (plusOutState k t p (fun _ ↦ false)) =
      plusOutState k t p (fun _ ↦ false) := by
  unfold plusOutState
  rw [map_smul, map_add,
    stringMatchPhaseOracle_eval_ket n N M hM hMN k hk t p false,
    stringMatchPhaseOracle_eval_ket n N M hM hMN k hk t p true]
  cases matchBit t p (indexVal k)
  · simp
  · simp [add_comm]

/-! ### 5. Exact Depth and Gate-Count Bounds of the String-Matching Oracle -/

theorem zeroAncillaGroverOracle_depth_le (n N M : ℕ) (hM : 1 ≤ M) :
    (zeroAncillaGroverOracleCircuit n N M hM).depth ≤ 4 * Nat.log 2 M + 3 := by
  unfold zeroAncillaGroverOracleCircuit
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_cons, LayeredCircuit.depth_nil,
    LayeredCircuit.depth_mapWires]
  have h := ququartMCT_depth_le M hM
  omega

theorem stringMatchPhaseOracle_depth_le (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).depth ≤
      2 * (n * (2 * Nat.clog 2 (N / 2 + 1) + 10)) + (4 * Nat.log 2 M + 5) := by
  unfold stringMatchPhaseOracleCircuit
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_inverse, LayeredCircuit.depth_cons,
    LayeredCircuit.depth_nil, LayeredCircuit.depth_mapWires]
  have hS := controlledCyclicShift_depth_le n N (by omega)
  have hO := zeroAncillaGroverOracle_depth_le n N M hM
  omega

theorem stringMatchPhaseOracle_tGateCount (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).tGateCount = 0 := by
  unfold stringMatchPhaseOracleCircuit zeroAncillaGroverOracleCircuit xorCompareLayer
  simp [controlledCyclicShift_tGateCount, parallelXorLayer_tGateCount,
    parallelXLayer_tGateCount, ququartMCT_tGateCount]

theorem stringMatchPhaseOracle_cnotCount_le (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).cnotCount ≤
      2 * (n * (2 * (N / 2) + 2 * (N - 1))) + 2 * M := by
  unfold stringMatchPhaseOracleCircuit zeroAncillaGroverOracleCircuit xorCompareLayer
  simp only [LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_inverse,
    LayeredCircuit.cnotCount_cons, LayeredCircuit.cnotCount_nil, LayeredCircuit.cnotCount_mapWires,
    parallelXorLayer_cnotCount, parallelXLayer_cnotCount, ququartMCT_cnotCount]
  have hS := controlledCyclicShift_cnotCount_le n N (by omega)
  omega

theorem stringMatchPhaseOracle_ternaryCNOTCount_le (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).ternaryCNOTCount ≤
      2 * (n * (3 * (N - 1))) + (2 * M - 1) := by
  unfold stringMatchPhaseOracleCircuit zeroAncillaGroverOracleCircuit xorCompareLayer
  simp only [LayeredCircuit.ternaryCNOTCount_append, LayeredCircuit.ternaryCNOTCount_inverse,
    LayeredCircuit.ternaryCNOTCount_cons, LayeredCircuit.ternaryCNOTCount_nil,
    LayeredCircuit.ternaryCNOTCount_mapWires, parallelXorLayer_ternaryCNOTCount,
    parallelXLayer_ternaryCNOTCount]
  have hS := controlledCyclicShift_ternaryCNOTCount_le n N (by omega)
  have hMCT : (ququartMCTCircuit M hM).ternaryCNOTCount ≤ 2 * M - 1 := by
    have h1 := LayeredCircuit.ternaryCNOTCount_le_gateCount (ququartMCTCircuit M hM)
    rw [ququartMCT_gateCount M hM] at h1
    exact h1
  omega

theorem stringMatchPhaseOracle_quaternaryCNOTCount_le (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).quaternaryCNOTCount ≤ 2 * M - 1 := by
  unfold stringMatchPhaseOracleCircuit zeroAncillaGroverOracleCircuit xorCompareLayer
  simp only [LayeredCircuit.quaternaryCNOTCount_append, LayeredCircuit.quaternaryCNOTCount_inverse,
    LayeredCircuit.quaternaryCNOTCount_cons, LayeredCircuit.quaternaryCNOTCount_nil,
    LayeredCircuit.quaternaryCNOTCount_mapWires, controlledCyclicShift_quaternaryCNOTCount,
    parallelXorLayer_quaternaryCNOTCount, parallelXLayer_quaternaryCNOTCount]
  have hMCT : (ququartMCTCircuit M hM).quaternaryCNOTCount ≤ 2 * M - 1 := by
    have h1 := LayeredCircuit.quaternaryCNOTCount_le_gateCount (ququartMCTCircuit M hM)
    rw [ququartMCT_gateCount M hM] at h1
    exact h1
  omega

/-! ### 6. Direct Isometric Bridge to `Cslib.Quantum.phaseOracle` and `Cslib.Quantum.grover` -/

/-- Basis fiber vector for `q : Fin (N - M + 1) × Bool × Unit` inside
`Qudits 4 (totalWires n N M)`: maps `(i, true, ())` to `minusOutState k_i t p 0` and
`(i, false, ())` to `plusOutState k_i t p 0`. -/
private noncomputable def smFiberBasis {n N M : ℕ} (hpow : N - M + 1 = 2 ^ n)
    (t : Fin N → Bool) (p : Fin M → Bool) (q : Fin (N - M + 1) × Bool × Unit) :
    Qudits 4 (totalWires n N M) :=
  let k := (indexEquiv n).symm (q.1.cast hpow)
  if q.2.1 then minusOutState k t p (fun _ ↦ false) else plusOutState k t p (fun _ ↦ false)

private theorem smFiberBasis_orthonormal {n N M : ℕ} (hpow : N - M + 1 = 2 ^ n)
    (t : Fin N → Bool) (p : Fin M → Bool) :
    Orthonormal ℂ (smFiberBasis (n := n) hpow t p) := by
  have hpack_eq : ∀ (k₁ k₂ : Fin n → Bool) (o₁ o₂ : Bool),
      embedBits (by omega : 2 ≤ 4) (packSMState k₁ t p (fun _ ↦ false) o₁) =
      embedBits (by omega : 2 ≤ 4) (packSMState k₂ t p (fun _ ↦ false) o₂) ↔
      k₁ = k₂ ∧ o₁ = o₂ := by
    intro k₁ k₂ o₁ o₂
    constructor
    · intro h
      have hbit := embedBits_injective (by omega : 2 ≤ 4) h
      refine ⟨funext fun j ↦ by simpa using congrFun hbit (smIdxEmb n N M j),
        by simpa using congrFun hbit (smOutWire n N M)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hinner_ket : ∀ (k₁ k₂ : Fin n → Bool) (o₁ o₂ : Bool),
      inner ℂ (ket (embedBits (by omega : 2 ≤ 4) (packSMState k₁ t p (fun _ ↦ false) o₁)))
        (ket (embedBits (by omega : 2 ≤ 4) (packSMState k₂ t p (fun _ ↦ false) o₂))) =
        if k₁ = k₂ ∧ o₁ = o₂ then (1 : ℂ) else 0 := by
    intro k₁ k₂ o₁ o₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single
      (embedBits (by omega : 2 ≤ 4) (packSMState k₂ t p (fun _ ↦ false) o₂))]
    · simp [ket_apply, hpack_eq, eq_comm]
    · intro w _ hw; simp [ket_apply, hw]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, b₁, ⟨⟩⟩ ⟨i₂, b₂, ⟨⟩⟩
  dsimp only [smFiberBasis]
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, plusOutState, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, hinner_ket, hconj]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [and_self, ↓reduceIte, and_false, zero_add]
      rw [← mul_add, ← mul_assoc, hsq]; norm_num
    · simp [hi]
  · simp only [Bool.false_eq_true, ↓reduceIte, plusOutState, minusOutState, inner_smul_left,
      inner_smul_right, inner_add_left, inner_sub_right, hinner_ket, hconj]
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi]
  · simp only [Bool.false_eq_true, ↓reduceIte, plusOutState, minusOutState, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_add_right, hinner_ket, hconj]
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi]
  · simp only [↓reduceIte, minusOutState, inner_smul_left, inner_smul_right,
      inner_sub_left, inner_sub_right, hinner_ket, hconj]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_false,
        sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
      rw [← mul_add, ← mul_assoc, hsq]; norm_num
    · simp [hi]

/-- **Isometric embedding** of the abstract Grover search space
`Cslib.Quantum.State (N - M + 1) Unit` into the physical intermediate-ququart circuit space
`Qudits 4 (totalWires n N M)`. -/
noncomputable def smStateFiber {n N M : ℕ} (hpow : N - M + 1 = 2 ^ n)
    (t : Fin N → Bool) (p : Fin M → Bool) :
    Cslib.Quantum.State (N - M + 1) Unit →ₗᵢ[ℂ] Qudits 4 (totalWires n N M) :=
  LinearMap.isometryOfInner
    { toFun := fun ψ ↦ ∑ q, ψ.ofLp q • smFiberBasis (n := n) hpow t p q
      map_add' := fun ψ φ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by simp [smul_smul, Finset.smul_sum] }
    (fun ψ φ ↦ by
      have hon := smFiberBasis_orthonormal (n := n) hpow t p
      rw [orthonormal_iff_ite] at hon
      simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right, hon,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm])

/-- **Steps 1–2 Initialization Theorem (`main.tex:341-360`)**: executing
`encodeTextPatternCircuit t p ++ hadamardInitCircuit n N M` on `|0^{totalWires}⟩` prepares the exact
image of `Cslib.Quantum.uniform (N - M + 1)` under `smStateFiber`. -/
theorem stringMatchInit_eq_smStateFiber_uniform {n N M : ℕ} (hpow : N - M + 1 = 2 ^ n)
    (t : Fin N → Bool) (p : Fin M → Bool) :
    (encodeTextPatternCircuit (n := n) t p ++ hadamardInitCircuit n N M).eval
      (ket (embedBits (by omega : 2 ≤ 4) (fun _ ↦ false))) =
      smStateFiber (n := n) hpow t p (Cslib.Quantum.uniform (N - M + 1)) := by
  rw [LayeredCircuit.eval_append, encodeTextPattern_eval_ket]
  unfold hadamardInitCircuit
  simp only [LayeredCircuit.eval_cons, LayeredCircuit.eval_nil, eval_layer1_pauliX_ket']
  have hflipO : Function.update (embedBits (by omega : 2 ≤ 4)
        (packSMState (fun _ ↦ false) t p (fun _ ↦ false) false)) (smOutWire n N M)
        (flip01Perm (by omega : 2 ≤ 4)
          (embedBits (by omega : 2 ≤ 4)
            (packSMState (fun _ ↦ false) t p (fun _ ↦ false) false) (smOutWire n N M))) =
      embedBits (by omega : 2 ≤ 4) (packSMState (fun _ ↦ false) t p (fun _ ↦ false) true) := by
    funext w
    by_cases hw : w = smOutWire n N M
    · subst hw; exact Fin.ext (by simp [embedBits_coord, flip01Perm_apply])
    · rw [Function.update_of_ne hw]
      have hlt : w.val < n + N + M + N / 2 := by
        have h1 := w.isLt; unfold totalWires at h1
        have hne : w.val ≠ n + N + M + N / 2 := fun h ↦ hw (Fin.ext h)
        omega
      simp only [embedBits_coord, packSMState]
      split_ifs <;> rfl
  rw [hflipO, Layer.eval_mergeDisjoint,
    parallelHadamardLayer_eval_ket _ _ (fun j ↦ packSMState_idx _ _ _ _ _ j), map_smul, map_sum]
  have hterm : ∀ k : Fin n → Bool,
      (layer1 (.hadamard (by omega)) (ElemGate.arity_hadamard _) (smOutWire n N M)).eval
        (ket (embedBits (by omega : 2 ≤ 4) (fun w ↦
          if h : ∃ j : Fin n, smIdxEmb n N M j = w then k h.choose
          else packSMState (fun _ ↦ false) t p (fun _ ↦ false) true w))) =
        minusOutState k t p (fun _ ↦ false) := by
    intro k
    have heq_state : (fun w ↦
        if h : ∃ j : Fin n, smIdxEmb n N M j = w then k h.choose
        else packSMState (fun _ ↦ false) t p (fun _ ↦ false) true w) =
        packSMState k t p (fun _ ↦ false) true := by
      funext w
      by_cases h1 : w.val < n
      · have hex : ∃ j : Fin n, smIdxEmb n N M j = w := ⟨⟨w.val, h1⟩, Fin.ext rfl⟩
        have hch : hex.choose = ⟨w.val, h1⟩ :=
          (smIdxEmb n N M).injective (by rw [hex.choose_spec]; exact Fin.ext rfl)
        simp [hex, hch, packSMState, h1]
      · have hnot : ¬∃ j : Fin n, smIdxEmb n N M j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        simp [hnot, packSMState, h1]
    rw [heq_state, eval_layer1_hadamard_ket]
    have hout : packSMState k t p (fun _ ↦ false) true (smOutWire n N M) = true :=
      packSMState_out _ _ _ _ _
    have hupd0 : Function.update (packSMState k t p (fun _ ↦ false) true) (smOutWire n N M) false =
        packSMState k t p (fun _ ↦ false) false := by
      funext w
      by_cases hw : w = smOutWire n N M
      · subst hw; simp
      · rw [Function.update_of_ne hw]
        have hlt : w.val < n + N + M + N / 2 := by
          have h1 := w.isLt; unfold totalWires at h1
          have hne : w.val ≠ n + N + M + N / 2 := fun h ↦ hw (Fin.ext h)
          omega
        simp only [packSMState]; split_ifs <;> rfl
    have hupd1 : Function.update (packSMState k t p (fun _ ↦ false) true) (smOutWire n N M) true =
        packSMState k t p (fun _ ↦ false) true := by
      funext w
      by_cases hw : w = smOutWire n N M
      · subst hw; simp
      · rw [Function.update_of_ne hw]
    simp only [hout, ↓reduceIte, hupd0, hupd1, neg_one_smul, ← sub_eq_add_neg, minusOutState]
  simp_rw [hterm]
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℂ) ^ n) =
      (((Real.sqrt ((N - M + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    have hsqrt_pow : Real.sqrt 2 ^ n = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_cast
    have hr : (Real.sqrt 2)⁻¹ ^ n = (Real.sqrt ((N - M + 1 : ℕ) : ℝ))⁻¹ := by
      rw [hpow, inv_pow, hsqrt_pow]
    exact_mod_cast hr
  rw [hsqrt]
  change (((Real.sqrt ((N - M + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ k : Fin n → Bool,
      minusOutState k t p (fun _ ↦ false) =
    ∑ q : Fin (N - M + 1) × Bool × Unit,
      (Cslib.Quantum.uniform (N - M + 1)).ofLp q • smFiberBasis (n := n) hpow t p q
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
    Cslib.Quantum.uniform, Cslib.Quantum.groverControl_mk, PiLp.toLp_apply, ↓reduceIte,
    Bool.false_eq_true, zero_smul, add_zero, smFiberBasis]
  rw [Finset.smul_sum]
  let eIdx : (Fin n → Bool) ≃ Fin (N - M + 1) :=
    (indexEquiv n).trans (finCongr hpow.symm)
  exact Fintype.sum_equiv eIdx _ _ fun k ↦ by
    have h1 : (eIdx k).cast hpow = indexEquiv n k := by
      apply Fin.ext; simp [eIdx]
    rw [h1, Equiv.symm_apply_apply]

/-- **Operator Intertwining Theorem**: on the isometric image of
`Cslib.Quantum.State (N - M + 1) Unit`, our physical intermediate-ququart circuit
`stringMatchPhaseOracleCircuit` acts **identically** to
`Cslib.Quantum.phaseOracle (matchOracleBits t p hMN)`. -/
theorem stringMatchPhaseOracle_intertwines_cslib_phaseOracle
    {n N M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hpow : N - M + 1 = 2 ^ n)
    (t : Fin N → Bool) (p : Fin M → Bool) (ψ : Cslib.Quantum.State (N - M + 1) Unit) :
    (stringMatchPhaseOracleCircuit n N M hM hMN).eval (smStateFiber (n := n) hpow t p ψ) =
      smStateFiber (n := n) hpow t p (Cslib.Quantum.phaseOracle (matchOracleBits t p hMN) ψ) := by
  change (stringMatchPhaseOracleCircuit n N M hM hMN).eval
      (∑ q, ψ.ofLp q • smFiberBasis (n := n) hpow t p q) =
    ∑ q, (Cslib.Quantum.phaseOracle (matchOracleBits t p hMN) ψ).ofLp q •
      smFiberBasis (n := n) hpow t p q
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases q with ⟨i, b, ⟨⟩⟩
  rw [map_smul, Cslib.Quantum.phaseOracle_apply]
  let k := (indexEquiv n).symm (i.cast hpow)
  have hk_val : indexVal k = i.val := by
    rw [← indexEquiv_apply_val k, Equiv.apply_symm_apply, Fin.val_cast]
  have hk_le : indexVal k + M ≤ N := by omega
  dsimp only [smFiberBasis]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, one_mul]
    rw [stringMatchPhaseOracle_eval_plusOut n N M hM hMN k hk_le t p]
  · simp only [↓reduceIte, Bool.true_and]
    rw [stringMatchPhaseOracle_eval_minusOut n N M hM hMN k hk_le t p, smul_smul, mul_comm,
      hk_val, matchOracleBits_eq_matchBit t p hMN i]

/-- **Grover Amplification Success for Unique-Match String Matching** (Abstract, §3.2, §4.1;
via `Cslib.Quantum.grover_success`): for any `1 ≤ M ≤ N` with `2 ≤ N - M + 1` and a unique match
at `z : Fin (N - M + 1)`, running `T = ⌊π / (4 * groverAngle (N - M + 1))⌋₊` Grover iterations
succeeds with probability `≥ 1 - (N - M + 1)⁻¹` using `T ≤ π * √(N - M + 1) / 4` oracle queries. -/
theorem stringMatch_grover_success {N M : ℕ} (hMN : M ≤ N) (h2 : 2 ≤ N - M + 1)
    (t : Fin N → Bool) (p : Fin M → Bool) (z : Fin (N - M + 1))
    (huniq : ∀ k : Fin (N - M + 1), IsMatchAt t p k.val ↔ k = z) :
    let K := N - M + 1
    let T := ⌊Real.pi / (4 * Cslib.Quantum.groverAngle K)⌋₊
    1 - (K : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover K) (Cslib.Quantum.uniform K)
          (matchOracleBits t p hMN) T) z ∧
    (T : ℝ) ≤ Real.pi * Real.sqrt K / 4 := by
  rw [matchOracleBits_eq_marked_of_unique t p hMN z huniq]
  exact Cslib.Quantum.grover_success h2 z

/-- Exact success probability formula after `r` Grover iterations for unique-match string matching
(via `Cslib.Quantum.regProb_run_grover`). -/
theorem stringMatch_grover_prob {N M : ℕ} (hMN : M ≤ N) (h2 : 2 ≤ N - M + 1)
    (t : Fin N → Bool) (p : Fin M → Bool) (z : Fin (N - M + 1))
    (huniq : ∀ k : Fin (N - M + 1), IsMatchAt t p k.val ↔ k = z) (r : ℕ) :
    let K := N - M + 1
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover K) (Cslib.Quantum.uniform K)
        (matchOracleBits t p hMN) r) z =
      Real.sin ((2 * r + 1) * Cslib.Quantum.groverAngle K) ^ 2 := by
  rw [matchOracleBits_eq_marked_of_unique t p hMN z huniq]
  exact Cslib.Quantum.regProb_run_grover h2 z r

/-- General multi-match Grover state evolution on `N - M + 1` search indices (via
`Cslib.Quantum.run_grover_of_weight`). -/
theorem stringMatch_grover_multi_match {N M : ℕ} (hMN : M ≤ N)
    (t : Fin N → Bool) (p : Fin M → Bool) (r : ℕ)
    (q : Fin (N - M + 1) × Bool × Unit) :
    (Cslib.Quantum.run (Cslib.Quantum.grover (N - M + 1)) (Cslib.Quantum.uniform (N - M + 1))
        (matchOracleBits t p hMN) r).ofLp q =
      if Cslib.Quantum.groverControl q then
        (((if matchOracleBits t p hMN q.1 then
          Real.sin ((2 * r + 1) * Cslib.Quantum.searchAngle (N - M + 1)
            (Cslib.BitString.weight (matchOracleBits t p hMN))) /
            Real.sqrt (Cslib.BitString.weight (matchOracleBits t p hMN))
        else
          Real.cos ((2 * r + 1) * Cslib.Quantum.searchAngle (N - M + 1)
            (Cslib.BitString.weight (matchOracleBits t p hMN))) /
            Real.sqrt ((N - M + 1 : ℕ) -
              Cslib.BitString.weight (matchOracleBits t p hMN))) : ℝ) : ℂ)
      else 0 :=
  Cslib.Quantum.run_grover_of_weight (by omega) (matchOracleBits t p hMN) r q

/-! ### 7. Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate concrete witness (`N = 8`, `M = 5`, `n = 2`, `N - M + 1 = 4 = 2^2`, unique
match at `z = 2`) jointly inhabiting every hypothesis of `stringMatch_grover_success` and
`stringMatchPhaseOracle_intertwines_cslib_phaseOracle`. -/
theorem stringMatch_nondegenerate_witness :
    ∃ (n N M : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) (hpow : N - M + 1 = 2 ^ n)
      (_ : 2 ≤ N - M + 1) (t : Fin N → Bool) (p : Fin M → Bool) (z : Fin (N - M + 1)),
      (∀ k : Fin (N - M + 1), IsMatchAt t p k.val ↔ k = z) ∧
      (stringMatchPhaseOracleCircuit n N M hM hMN).tGateCount = 0 ∧
      (∀ ψ : Cslib.Quantum.State (N - M + 1) Unit,
        (stringMatchPhaseOracleCircuit n N M hM hMN).eval (smStateFiber (n := n) hpow t p ψ) =
          smStateFiber (n := n) hpow t p
            (Cslib.Quantum.phaseOracle (matchOracleBits t p hMN) ψ)) ∧
      1 - ((N - M + 1 : ℕ) : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (Cslib.Quantum.grover (N - M + 1))
            (Cslib.Quantum.uniform (N - M + 1)) (matchOracleBits t p hMN)
            ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (N - M + 1))⌋₊) z := by
  let t : Fin 8 → Bool := fun i ↦ decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 5)
  let p : Fin 5 → Bool := fun j ↦ decide (j.val = 0 ∨ j.val = 2 ∨ j.val = 3)
  let z : Fin (8 - 5 + 1) := ⟨2, by omega⟩
  have huniq : ∀ k : Fin (8 - 5 + 1), IsMatchAt t p k.val ↔ k = z := by
    intro k
    fin_cases k <;>
      simp [IsMatchAt, t, p, z, Fin.forall_fin_succ]
  refine ⟨2, 8, 5, by omega, by omega, by decide, by omega, t, p, z, huniq,
    stringMatchPhaseOracle_tGateCount 2 8 5 (by omega) (by omega),
    fun ψ ↦ stringMatchPhaseOracle_intertwines_cslib_phaseOracle (by omega) (by omega)
      (by decide) t p ψ,
    (stringMatch_grover_success (by omega) (by omega) t p z huniq).1⟩

end Papers.arxiv_2304_03050
