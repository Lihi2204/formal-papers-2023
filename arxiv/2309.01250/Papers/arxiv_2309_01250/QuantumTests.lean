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

public import Papers.arxiv_2309_01250.GroverBridge

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 3-Phase LCS & 2-Phase LPS Quantum Tests and Discrepancies #2–#3

This module instantiates the concrete elementary-gate quantum circuits of `arXiv:2309.01250` on
canonical disjoint qubit layouts (`lcsTotalQubits`, `lpsTotalQubits`) and proves:

1. **Discrepancy #2 counterexample** (`fixed_grover_fails_unknown_multiplicity`): on `n = 4 = 2²`
   binary strings `x = 0111` and `y = 0001` at `d = 1` (multiplicity `t = 3`), the paper's fixed
   Grover iteration count `k = ⌊(π/4) √4⌋ = 1` (`main.tex:330, 456, 470`) yields **zero** marked
   probability in both `Cslib.Quantum.grover` and the concrete elementary-gate circuit
   `lcsSearchCircuit`, whereas the BBHT randomized schedule achieves `≥ 1/4`.
2. **Discrepancy #3 circuit witness** (`uPhiFig5Circuit_ne_uPhiCircuit_witness`): on concrete
   elementary-gate circuits, literal Fig. 5 (`lcsFig5FinalCheckCircuit`) disagrees with Eq. (2)
   on `100$` and `000%` at `i = 1, j = 0, d = 2`, while repaired `lcsFinalCheckCircuit` agrees.
3. **Amplified one-sided-error 3-phase LCS & 2-phase LPS quantum tests** (`lcsAmpAcceptProb_spec`,
   `lpsAmpAcceptProb_spec`): zero false positives and true-positive probability `≥ 7/8`.
4. **Exact worst-case circuit depth bounds** (`depth_lcsSearchCircuit_le`,
   `depth_lcsVerifyCircuit_le`, `depth_lcsFinalCheckCircuit_le`, `depth_lpsSearchCircuit_le`,
   `depth_lpsFinalCheckCircuit_le`).
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum Cslib.BitString

public section

/-! ### Canonical Disjoint Qubit Layouts for LCS and LPS Circuits -/

/-- Total scratch ancillas shared sequentially by $U_\psi$ and $U_\varphi$ in LCS. -/
@[expose] def lcsAncSize (p w : ℕ) : ℕ :=
  max (uPsiAncSize p w) (uPhiAncSize p w)

/-- Total qubits in the canonical elementary-gate LCS quantum register layout. -/
@[expose] def lcsTotalQubits (p w : ℕ) : ℕ :=
  p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + lcsAncSize p w

/-- Embedding of the `|i⟩` register in the LCS layout. -/
@[expose] def lcsIReg (p w : ℕ) : Fin p ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) 0 (by simp [lcsTotalQubits]; omega)

/-- Embedding of the `|j⟩` register in the LCS layout. -/
@[expose] def lcsJReg (p w : ℕ) : Fin p ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) p (by simp [lcsTotalQubits]; omega)

/-- Embedding of the Grover diffuser ancillas in the LCS layout. -/
@[expose] def lcsDiffAnc (p w : ℕ) : Fin (p - 1) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + p) (by simp [lcsTotalQubits]; omega)

/-- Embedding of the `|x⟩` string register in the LCS layout. -/
@[expose] def lcsXStr (p w : ℕ) : Fin (2 ^ p * w) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + p + (p - 1)) (by simp [lcsTotalQubits]; omega)

/-- Embedding of the `|y⟩` string register in the LCS layout. -/
@[expose] def lcsYStr (p w : ℕ) : Fin (2 ^ p * w) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + p + (p - 1) + 2 ^ p * w)
    (by simp [lcsTotalQubits]; omega)

/-- Embedding of the `|d⟩` length-bound register in the LCS layout. -/
@[expose] def lcsDReg (p w : ℕ) : Fin (p + 1) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w)
    (by simp [lcsTotalQubits]; omega)

/-- Output qubit `|out⟩` in the LCS layout. -/
@[expose] def lcsOut (p w : ℕ) : Fin (lcsTotalQubits p w) :=
  ⟨p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1), by simp [lcsTotalQubits]; omega⟩

/-- Shared scratch ancilla block in the LCS layout. -/
@[expose] def lcsAnc (p w : ℕ) : Fin (lcsAncSize p w) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1)
    (by simp [lcsTotalQubits])

/-- Slice of `lcsAnc` used by `U_ψ` / `P_ψ`. -/
@[expose] def lcsPsiAnc (p w : ℕ) : Fin (uPsiAncSize p w) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (lcsAnc p w) 0 (by simp [lcsAncSize])

/-- Slice of `lcsAnc` used by `U_φ` / `P_φ`. -/
@[expose] def lcsPhiAnc (p w : ℕ) : Fin (uPhiAncSize p w) ↪ Fin (lcsTotalQubits p w) :=
  embSlice (lcsAnc p w) 0 (by simp [lcsAncSize])

private theorem disjoint_refl_slice {M off₁ B₁ off₂ B₂ : ℕ}
    (h₁ : off₁ + B₁ ≤ M) (h₂ : off₂ + B₂ ≤ M) (hsep : off₁ + B₁ ≤ off₂) :
    Disjoint (Finset.univ.image (embSlice (Function.Embedding.refl (Fin M)) off₁ h₁))
      (Finset.univ.image (embSlice (Function.Embedding.refl (Fin M)) off₂ h₂)) :=
  disjoint_embSlice (Function.Embedding.refl (Fin M)) h₁ h₂ hsep

private theorem notMem_refl_slice {M off B k : ℕ} (h : off + B ≤ M) (hk : k < M)
    (hsep : off + B ≤ k ∨ k < off) :
    (⟨k, hk⟩ : Fin M) ∉ Finset.univ.image (embSlice (Function.Embedding.refl (Fin M)) off h) := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
  have hv := congrArg Fin.val hi
  simp only [embSlice_apply, Function.Embedding.refl_apply] at hv
  omega

private theorem disj_anc_sub {M off₁ B₁ off₂ B₂ B₃ : ℕ}
    (h₁ : off₁ + B₁ ≤ M) (h₂ : off₂ + B₂ ≤ M) (h₃ : 0 + B₃ ≤ B₂) (hsep : off₁ + B₁ ≤ off₂) :
    Disjoint (Finset.univ.image (embSlice (Function.Embedding.refl (Fin M)) off₁ h₁))
      (Finset.univ.image (embSlice (embSlice (Function.Embedding.refl (Fin M)) off₂ h₂) 0 h₃)) :=
  Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice h₁ h₂ hsep)

private theorem notMem_anc_sub {M off B B₃ k : ℕ} (h : off + B ≤ M) (h₃ : 0 + B₃ ≤ B)
    (hk : k < M) (hsep : off + B ≤ k ∨ k < off) :
    (⟨k, hk⟩ : Fin M) ∉
      Finset.univ.image (embSlice (embSlice (Function.Embedding.refl (Fin M)) off h) 0 h₃) :=
  fun hm ↦ notMem_refl_slice h hk hsep (image_embSlice_subset _ _ _ hm)

/-- Concrete elementary-gate Phase-1 LCS search circuit (Grover on `P_ψ` for `k` iterations). -/
noncomputable def lcsSearchCircuit {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    LayeredCircuit (lcsTotalQubits p w) :=
  groverCircuit hp (lcsJReg p w) (lcsDiffAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (pPsiCircuit hw (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w) (lcsOut p w)
      (lcsPsiAnc p w)
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm)))
    k

/-- Concrete elementary-gate Phase-2 LCS verification circuit (Grover on repaired `P_φ`). -/
noncomputable def lcsVerifyCircuit {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    LayeredCircuit (lcsTotalQubits p w) :=
  groverCircuit hp (lcsIReg p w) (lcsDiffAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (pPhiCircuit hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w)
      (lcsOut p w) (lcsPhiAnc p w)
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
      (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm)))
    k

/-- Concrete elementary-gate Phase-3 LCS final-check circuit (repaired Boolean oracle `U_φ`). -/
noncomputable def lcsFinalCheckCircuit {p w : ℕ} (hw : 1 ≤ w) :
    LayeredCircuit (lcsTotalQubits p w) :=
  uPhiCircuit hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w)
    (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm))

/-- Literal Fig. 5 (`main.tex:527-535`) Boolean oracle circuit on the LCS layout (used to exhibit
Discrepancy #3 directly on elementary-gate circuits). -/
noncomputable def lcsFig5FinalCheckCircuit {p w : ℕ} (hw : 1 ≤ w) :
    LayeredCircuit (lcsTotalQubits p w) :=
  uPhiFig5Circuit hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w)
    (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm))

private theorem eval_lcsFinalCheckCircuit_ket {p w : ℕ} (hw : 1 ≤ w)
    (s : Fin (lcsTotalQubits p w) → Bool)
    (hclean : ∀ t : Fin (uPhiAncSize p w), s (lcsPhiAnc p w t) = false)
    (hd : decodeBits (s ∘ lcsDReg p w) ≤ 2 ^ p) :
    (lcsFinalCheckCircuit hw).eval (ket s) =
      ket (Function.update s (lcsOut p w)
        (s (lcsOut p w) ^^
          phiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w))
            (decodeBits (s ∘ lcsIReg p w)) (decodeBits (s ∘ lcsJReg p w))
            (decodeBits (s ∘ lcsDReg p w)))) :=
  eval_uPhiCircuit_ket hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w)
    (lcsDReg p w) (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (notMem_anc_sub _ _ _ (Or.inr (by omega))) s hclean hd

private theorem eval_lcsFig5FinalCheckCircuit_ket {p w : ℕ} (hw : 1 ≤ w)
    (s : Fin (lcsTotalQubits p w) → Bool)
    (hclean : ∀ t : Fin (uPhiAncSize p w), s (lcsPhiAnc p w t) = false)
    (hd : decodeBits (s ∘ lcsDReg p w) ≤ 2 ^ p) :
    (lcsFig5FinalCheckCircuit hw).eval (ket s) =
      ket (Function.update s (lcsOut p w)
        (s (lcsOut p w) ^^
          phiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w))
            ((2 ^ p - decodeBits (s ∘ lcsIReg p w) % 2 ^ p) % 2 ^ p)
            (decodeBits (s ∘ lcsJReg p w)) (decodeBits (s ∘ lcsDReg p w)))) :=
  eval_uPhiFig5Circuit_ket hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w)
    (lcsDReg p w) (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (notMem_anc_sub _ _ _ (Or.inr (by omega))) s hclean hd

private theorem circuitSuccessProb_lcsSearchCircuit {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (s : Fin (lcsTotalQubits p w) → Bool)
    (hj : ∀ b : Fin p, s (lcsJReg p w b) = false)
    (hdiff : ∀ t : Fin (p - 1), s (lcsDiffAnc p w t) = false)
    (hout : s (lcsOut p w) = false)
    (hanc : ∀ t : Fin (uPsiAncSize p w), s (lcsPsiAnc p w t) = false)
    (hd : decodeBits (s ∘ lcsDReg p w) ≤ 2 ^ p) (k : ℕ) :
    circuitSuccessProb ((lcsSearchCircuit hp hw k).eval (ket s)) (lcsJReg p w)
      (fun j : Fin (2 ^ p) ↦
        psiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w)) j.val
          (decodeBits (s ∘ lcsDReg p w))) =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p)
        (weight fun j : Fin (2 ^ p) ↦
          psiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w)) j.val
            (decodeBits (s ∘ lcsDReg p w)))) ^ 2 :=
  circuitSuccessProb_grover_pPsi hp hw (lcsJReg p w) (lcsDiffAnc p w) (lcsXStr p w)
    (lcsYStr p w) (lcsDReg p w) (lcsOut p w) (lcsPsiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (notMem_anc_sub _ _ _ (Or.inr (by omega)))
    s hj hdiff hout hanc hd k

private theorem circuitSuccessProb_lcsVerifyCircuit {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (s : Fin (lcsTotalQubits p w) → Bool)
    (hi : ∀ b : Fin p, s (lcsIReg p w b) = false)
    (hdiff : ∀ t : Fin (p - 1), s (lcsDiffAnc p w t) = false)
    (hout : s (lcsOut p w) = false)
    (hanc : ∀ t : Fin (uPhiAncSize p w), s (lcsPhiAnc p w t) = false)
    (hd : decodeBits (s ∘ lcsDReg p w) ≤ 2 ^ p) (k : ℕ) :
    circuitSuccessProb ((lcsVerifyCircuit hp hw k).eval (ket s)) (lcsIReg p w)
      (fun i : Fin (2 ^ p) ↦
        phiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w)) i.val
          (decodeBits (s ∘ lcsJReg p w)) (decodeBits (s ∘ lcsDReg p w))) =
      Real.sin ((2 * k + 1) * searchAngle (2 ^ p)
        (weight fun i : Fin (2 ^ p) ↦
          phiPred (readStr s (lcsXStr p w)) (readStr s (lcsYStr p w)) i.val
            (decodeBits (s ∘ lcsJReg p w)) (decodeBits (s ∘ lcsDReg p w)))) ^ 2 :=
  circuitSuccessProb_grover_pPhi hp hw (lcsIReg p w) (lcsDiffAnc p w) (lcsJReg p w)
    (lcsXStr p w) (lcsYStr p w) (lcsDReg p w) (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disj_anc_sub _ _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disj_anc_sub _ _ _ (by omega)) (notMem_anc_sub _ _ _ (Or.inr (by omega)))
    s hi hdiff hout hanc hd k

/-- Computational-basis initialization of the LCS quantum register layout encoding strings `x, y`,
indices `iVal, jVal`, length bound `dVal`, and clean `|0⟩` ancillas and output qubit. -/
@[expose] def initLCSBasis {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    Fin (lcsTotalQubits p w) → Bool := fun q ↦
  if h1 : q.val < p then
    encodeBits p iVal ⟨q.val, h1⟩
  else if h2 : q.val < p + p then
    encodeBits p jVal ⟨q.val - p, by omega⟩
  else if h3 : q.val < p + p + (p - 1) then
    false
  else if h4 : q.val < p + p + (p - 1) + 2 ^ p * w then
    let idx := q.val - (p + p + (p - 1))
    x ⟨idx / w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [idx]; omega)⟩
      ⟨idx % w, Nat.mod_lt _ hw⟩
  else if h5 : q.val < p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w then
    let idx := q.val - (p + p + (p - 1) + 2 ^ p * w)
    y ⟨idx / w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [idx]; omega)⟩
      ⟨idx % w, Nat.mod_lt _ hw⟩
  else if h6 : q.val < p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) then
    encodeBits (p + 1) dVal ⟨q.val - (p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w), by omega⟩
  else
    false

private theorem initLCSBasis_iReg {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    initLCSBasis hw x y iVal jVal dVal ∘ lcsIReg p w = encodeBits p iVal := by
  funext b
  simp only [Function.comp_apply, initLCSBasis, lcsIReg, embSlice_apply,
    Function.Embedding.refl_apply, Nat.zero_add, b.isLt, ↓reduceDIte]

private theorem initLCSBasis_jReg {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    initLCSBasis hw x y iVal jVal dVal ∘ lcsJReg p w = encodeBits p jVal := by
  funext b
  simp only [Function.comp_apply, initLCSBasis, lcsJReg, embSlice_apply,
    Function.Embedding.refl_apply, show ¬ p + b.val < p by omega, show p + b.val < p + p by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem initLCSBasis_diffAnc {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) (b : Fin (p - 1)) :
    initLCSBasis hw x y iVal jVal dVal (lcsDiffAnc p w b) = false := by
  simp only [initLCSBasis, lcsDiffAnc, embSlice_apply, Function.Embedding.refl_apply,
    show ¬ p + p + b.val < p by omega, show ¬ p + p + b.val < p + p by omega,
    show p + p + b.val < p + p + (p - 1) by omega, ↓reduceDIte]

private theorem str_idx_div_mod {A w : ℕ} (hw : 1 ≤ w) (x : Fin A → Fin w → Bool)
    (r : Fin A) (c : Fin w) (h : (r.val * w + c.val) / w < A) :
    x ⟨(r.val * w + c.val) / w, h⟩ ⟨(r.val * w + c.val) % w, Nat.mod_lt _ hw⟩ = x r c := by
  have hdiv : (r.val * w + c.val) / w = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt c.isLt, zero_add]
  have hmod : (r.val * w + c.val) % w = c.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem initLCSBasis_xStr {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    readStr (initLCSBasis hw x y iVal jVal dVal) (lcsXStr p w) = x := by
  funext r c
  have hlt : r.val * w + c.val < 2 ^ p * w := by
    have : r.val * w + w ≤ 2 ^ p * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w r.isLt
    omega
  change initLCSBasis hw x y iVal jVal dVal
    ⟨p + p + (p - 1) + (r.val * w + c.val), by simp [lcsTotalQubits]; omega⟩ = x r c
  simp only [initLCSBasis,
    show ¬ p + p + (p - 1) + (r.val * w + c.val) < p by omega,
    show ¬ p + p + (p - 1) + (r.val * w + c.val) < p + p by omega,
    show ¬ p + p + (p - 1) + (r.val * w + c.val) < p + p + (p - 1) by omega,
    show p + p + (p - 1) + (r.val * w + c.val) < p + p + (p - 1) + 2 ^ p * w by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]
  exact str_idx_div_mod hw x r c _

private theorem initLCSBasis_yStr {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    readStr (initLCSBasis hw x y iVal jVal dVal) (lcsYStr p w) = y := by
  funext r c
  have hlt : r.val * w + c.val < 2 ^ p * w := by
    have : r.val * w + w ≤ 2 ^ p * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w r.isLt
    omega
  change initLCSBasis hw x y iVal jVal dVal
    ⟨p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val), by simp [lcsTotalQubits]; omega⟩ = y r c
  simp only [initLCSBasis,
    show ¬ p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val) < p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val) < p + p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val) < p + p + (p - 1) by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val) <
      p + p + (p - 1) + 2 ^ p * w by omega,
    show p + p + (p - 1) + 2 ^ p * w + (r.val * w + c.val) <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]
  exact str_idx_div_mod hw y r c _

private theorem initLCSBasis_dReg {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    initLCSBasis hw x y iVal jVal dVal ∘ lcsDReg p w = encodeBits (p + 1) dVal := by
  funext b
  simp only [Function.comp_apply, initLCSBasis, lcsDReg, embSlice_apply,
    Function.Embedding.refl_apply,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val < p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val < p + p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val < p + p + (p - 1) by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val <
      p + p + (p - 1) + 2 ^ p * w by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w by omega,
    show p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + b.val <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem initLCSBasis_out {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) :
    initLCSBasis hw x y iVal jVal dVal (lcsOut p w) = false := by
  simp only [initLCSBasis, lcsOut,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) < p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) < p + p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) < p + p + (p - 1) by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) <
      p + p + (p - 1) + 2 ^ p * w by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte]

private theorem initLCSBasis_anc {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (iVal jVal dVal : ℕ) (b : Fin (lcsAncSize p w)) :
    initLCSBasis hw x y iVal jVal dVal (lcsAnc p w b) = false := by
  simp only [initLCSBasis, lcsAnc, embSlice_apply, Function.Embedding.refl_apply,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val < p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val < p + p by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val <
      p + p + (p - 1) by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val <
      p + p + (p - 1) + 2 ^ p * w by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w by omega,
    show ¬ p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) + 1 + b.val <
      p + p + (p - 1) + 2 ^ p * w + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte]

/-- Total qubits in the canonical elementary-gate LPS quantum register layout. -/
@[expose] def lpsTotalQubits (p w : ℕ) : ℕ :=
  p + (p - 1) + 2 ^ p * w + (p + 1) + 1 + uRhoAncSize p w

/-- Embedding of the `|i⟩` register in the LPS layout. -/
@[expose] def lpsIReg (p w : ℕ) : Fin p ↪ Fin (lpsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) 0 (by simp [lpsTotalQubits]; omega)

/-- Embedding of the Grover diffuser ancillas in the LPS layout. -/
@[expose] def lpsDiffAnc (p w : ℕ) : Fin (p - 1) ↪ Fin (lpsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) p (by simp [lpsTotalQubits]; omega)

/-- Embedding of the `|x⟩` string register in the LPS layout. -/
@[expose] def lpsXStr (p w : ℕ) : Fin (2 ^ p * w) ↪ Fin (lpsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + (p - 1)) (by simp [lpsTotalQubits]; omega)

/-- Embedding of the `|d⟩` length-bound register in the LPS layout. -/
@[expose] def lpsDReg (p w : ℕ) : Fin (p + 1) ↪ Fin (lpsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + (p - 1) + 2 ^ p * w) (by simp [lpsTotalQubits]; omega)

/-- Output qubit `|out⟩` in the LPS layout. -/
@[expose] def lpsOut (p w : ℕ) : Fin (lpsTotalQubits p w) :=
  ⟨p + (p - 1) + 2 ^ p * w + (p + 1), by simp [lpsTotalQubits]; omega⟩

/-- Scratch ancillas for `U_ρ` / `P_ρ` in the LPS layout. -/
@[expose] def lpsAnc (p w : ℕ) : Fin (uRhoAncSize p w) ↪ Fin (lpsTotalQubits p w) :=
  embSlice (Function.Embedding.refl _) (p + (p - 1) + 2 ^ p * w + (p + 1) + 1)
    (by simp [lpsTotalQubits])

/-- Concrete elementary-gate Phase-1 LPS search circuit (Grover on `P_ρ` for `k` iterations). -/
noncomputable def lpsSearchCircuit {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    LayeredCircuit (lpsTotalQubits p w) :=
  groverCircuit hp (lpsIReg p w) (lpsDiffAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (pRhoCircuit hw (lpsIReg p w) (lpsXStr p w) (lpsDReg p w) (lpsOut p w) (lpsAnc p w)
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inl (by omega)))
      (disjoint_refl_slice _ _ (by omega))
      (notMem_refl_slice _ _ (Or.inr (by omega))))
    k

/-- Concrete elementary-gate Phase-2 LPS final-check circuit (Boolean oracle `U_ρ`). -/
noncomputable def lpsFinalCheckCircuit {p w : ℕ} (hw : 1 ≤ w) :
    LayeredCircuit (lpsTotalQubits p w) :=
  uRhoCircuit hw (lpsIReg p w) (lpsXStr p w) (lpsDReg p w) (lpsOut p w) (lpsAnc p w)
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inr (by omega)))

/-- Computational-basis initialization of the LPS quantum register layout. -/
@[expose] def initLPSBasis {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) :
    Fin (lpsTotalQubits p w) → Bool := fun q ↦
  if h1 : q.val < p then
    encodeBits p iVal ⟨q.val, h1⟩
  else if h2 : q.val < p + (p - 1) then
    false
  else if h3 : q.val < p + (p - 1) + 2 ^ p * w then
    let idx := q.val - (p + (p - 1))
    x ⟨idx / w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [idx]; omega)⟩
      ⟨idx % w, Nat.mod_lt _ hw⟩
  else if h4 : q.val < p + (p - 1) + 2 ^ p * w + (p + 1) then
    encodeBits (p + 1) dVal ⟨q.val - (p + (p - 1) + 2 ^ p * w), by omega⟩
  else
    false

private theorem initLPSBasis_iReg {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) :
    initLPSBasis hw x iVal dVal ∘ lpsIReg p w = encodeBits p iVal := by
  funext b
  simp only [Function.comp_apply, initLPSBasis, lpsIReg, embSlice_apply,
    Function.Embedding.refl_apply, Nat.zero_add, b.isLt, ↓reduceDIte]

private theorem initLPSBasis_diffAnc {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) (b : Fin (p - 1)) :
    initLPSBasis hw x iVal dVal (lpsDiffAnc p w b) = false := by
  simp only [initLPSBasis, lpsDiffAnc, embSlice_apply, Function.Embedding.refl_apply,
    show ¬ p + b.val < p by omega, show p + b.val < p + (p - 1) by omega, ↓reduceDIte]

private theorem initLPSBasis_xStr {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) :
    readStr (initLPSBasis hw x iVal dVal) (lpsXStr p w) = x := by
  funext r c
  have hlt : r.val * w + c.val < 2 ^ p * w := by
    have : r.val * w + w ≤ 2 ^ p * w := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w r.isLt
    omega
  change initLPSBasis hw x iVal dVal
    ⟨p + (p - 1) + (r.val * w + c.val), by simp [lpsTotalQubits]; omega⟩ = x r c
  simp only [initLPSBasis,
    show ¬ p + (p - 1) + (r.val * w + c.val) < p by omega,
    show ¬ p + (p - 1) + (r.val * w + c.val) < p + (p - 1) by omega,
    show p + (p - 1) + (r.val * w + c.val) < p + (p - 1) + 2 ^ p * w by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]
  exact str_idx_div_mod hw x r c _

private theorem initLPSBasis_dReg {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) :
    initLPSBasis hw x iVal dVal ∘ lpsDReg p w = encodeBits (p + 1) dVal := by
  funext b
  simp only [Function.comp_apply, initLPSBasis, lpsDReg, embSlice_apply,
    Function.Embedding.refl_apply,
    show ¬ p + (p - 1) + 2 ^ p * w + b.val < p by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + b.val < p + (p - 1) by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + b.val < p + (p - 1) + 2 ^ p * w by omega,
    show p + (p - 1) + 2 ^ p * w + b.val < p + (p - 1) + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem initLPSBasis_out {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) :
    initLPSBasis hw x iVal dVal (lpsOut p w) = false := by
  simp only [initLPSBasis, lpsOut,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) < p by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) < p + (p - 1) by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) < p + (p - 1) + 2 ^ p * w by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) < p + (p - 1) + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte]

private theorem initLPSBasis_anc {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (iVal dVal : ℕ) (b : Fin (uRhoAncSize p w)) :
    initLPSBasis hw x iVal dVal (lpsAnc p w b) = false := by
  simp only [initLPSBasis, lpsAnc, embSlice_apply, Function.Embedding.refl_apply,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) + 1 + b.val < p by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) + 1 + b.val < p + (p - 1) by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) + 1 + b.val < p + (p - 1) + 2 ^ p * w by omega,
    show ¬ p + (p - 1) + 2 ^ p * w + (p + 1) + 1 + b.val <
      p + (p - 1) + 2 ^ p * w + (p + 1) by omega,
    ↓reduceDIte]

/-! ### Discrepancy #2 Counterexample (Fixed Grover Iterations Fail at Unknown Multiplicity) -/

/-- **Counterexample for Discrepancy #2 (`main.tex:330, 456, 470`)**:
on length-`4 = 2²` binary strings `x = 0111` and `y = 0001` at `d = 1`, three of the four shifts
are marked (`weight = 3`, `HasCircCommonSubstr x y 1`), so `searchAngle 4 3 = π/3`. Running
Grover for the paper's fixed iteration count `k = ⌊(π/4) √4⌋ = 1` yields **zero** marked
measurement probability (failure probability `1`, not `O(1/n)`), both in `Cslib.Quantum.grover`
and on the concrete elementary-gate circuit `lcsSearchCircuit`, whereas the BBHT randomized
schedule over `k ∈ {0, 1, 2}` succeeds with probability `≥ 1/4`. -/
theorem fixed_grover_fails_unknown_multiplicity :
    let x : Fin (2 ^ 2) → Fin 1 → Bool := fun r _ ↦ decide (r.val ≠ 0)
    let y : Fin (2 ^ 2) → Fin 1 → Bool := fun r _ ↦ decide (r.val = 3)
    let f : Fin (2 ^ 2) → Bool := fun j ↦ psiPred x y j.val 1
    let kFixed : ℕ := Nat.floor ((Real.pi / 4) * Real.sqrt 4)
    HasCircCommonSubstr x y 1 ∧
      weight f = 3 ∧
      kFixed = 1 ∧
      (∑ j : Fin (2 ^ 2) with f j = true,
        regProb (run (grover (2 ^ 2)) (uniform (2 ^ 2)) f kFixed) j) = 0 ∧
      circuitSuccessProb
        ((lcsSearchCircuit (p := 2) (w := 1) (by omega) le_rfl kFixed).eval
          (ket (initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1)))
        (lcsJReg 2 1) f = 0 ∧
      (1 : ℝ) / 4 ≤
        (∑ k ∈ Finset.range (Nat.sqrt (2 ^ 2) + 1),
          circuitSuccessProb
            ((lcsSearchCircuit (p := 2) (w := 1) (by omega) le_rfl k).eval
              (ket (initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1)))
            (lcsJReg 2 1) f) / (Nat.sqrt (2 ^ 2) + 1 : ℕ) := by
  let x : Fin (2 ^ 2) → Fin 1 → Bool := fun r _ ↦ decide (r.val ≠ 0)
  let y : Fin (2 ^ 2) → Fin 1 → Bool := fun r _ ↦ decide (r.val = 3)
  let f : Fin (2 ^ 2) → Bool := fun j ↦ psiPred x y j.val 1
  have hf0 : f 0 = true := by decide
  have hf1 : f 1 = true := by decide
  have hf2 : f 2 = true := by decide
  have hf3 : f 3 = false := by decide
  have hcirc : HasCircCommonSubstr x y 1 :=
    (exists_psiPred_iff_hasCircCommonSubstr x y 1).mp ⟨0, hf0⟩
  have hwt : weight f = 3 := by decide
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk : Nat.floor ((Real.pi / 4) * Real.sqrt 4) = 1 := by
    rw [hsqrt4, Nat.floor_eq_iff (by positivity)]
    have hgt := Real.pi_gt_three
    have hlt := Real.pi_lt_four
    constructor <;> norm_num <;> linarith
  have hang : searchAngle (2 ^ 2) (weight f) = Real.pi / 3 := by
    rw [hwt, searchAngle]
    have hval : Real.sqrt ((3 : ℕ) / (2 ^ 2 : ℕ) : ℝ) = Real.sin (Real.pi / 3) := by
      rw [Real.sin_pi_div_three]
      push_cast
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hval, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hsin0 : Real.sin ((2 * (1 : ℕ) + 1) * searchAngle (2 ^ 2) (weight f)) ^ 2 = 0 := by
    rw [hang]
    have harg : (2 * (1 : ℕ) + 1 : ℝ) * (Real.pi / 3) = Real.pi := by push_cast; ring
    rw [harg, Real.sin_pi, sq, zero_mul]
  have hbase_j : ∀ b : Fin 2, initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1
      (lcsJReg 2 1 b) = false := fun b ↦ by
    have := congrFun (initLCSBasis_jReg (p := 2) (w := 1) le_rfl x y 0 0 1) b
    simpa using this
  have hbase_anc : ∀ i : Fin (uPsiAncSize 2 1), initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1
      (lcsPsiAnc 2 1 i) = false := fun i ↦ by
    rw [lcsPsiAnc, embSlice_apply]; exact initLCSBasis_anc le_rfl x y 0 0 1 _
  have hd_eq : decodeBits (initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1 ∘ lcsDReg 2 1) = 1 := by
    rw [initLCSBasis_dReg, decodeBits_encodeBits 1 (by norm_num)]
  have hcirc_sin : ∀ k : ℕ,
      circuitSuccessProb
        ((lcsSearchCircuit (p := 2) (w := 1) (by omega) le_rfl k).eval
          (ket (initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1)))
        (lcsJReg 2 1) f = Real.sin ((2 * k + 1) * searchAngle (2 ^ 2) (weight f)) ^ 2 := fun k ↦ by
    have h := circuitSuccessProb_lcsSearchCircuit (p := 2) (w := 1) (by omega) le_rfl
      (initLCSBasis le_rfl x y 0 0 1) hbase_j (initLCSBasis_diffAnc le_rfl x y 0 0 1)
      (initLCSBasis_out le_rfl x y 0 0 1) hbase_anc (by rw [hd_eq]; norm_num) k
    simpa only [initLCSBasis_xStr, initLCSBasis_yStr, hd_eq] using h
  refine ⟨hcirc, hwt, hk, ?_, ?_, ?_⟩
  · rw [hk, sum_regProb_run_grover (by norm_num) f 1]
    simpa using hsin0
  · rw [hk, hcirc_sin 1]
    simpa using hsin0
  · change (1 : ℝ) / 4 ≤
      (∑ k ∈ Finset.range (Nat.sqrt (2 ^ 2) + 1),
        circuitSuccessProb
          ((lcsSearchCircuit (p := 2) (w := 1) (by omega) le_rfl k).eval
            (ket (initLCSBasis (p := 2) (w := 1) le_rfl x y 0 0 1)))
          (lcsJReg 2 1) f) / (Nat.sqrt (2 ^ 2) + 1 : ℕ)
    simp only [hcirc_sin]
    have hrg := (randomGrover_search (N := 2 ^ 2) (by norm_num)).2.2 f ⟨0, hf0⟩
    rw [sum_regProb_run_randomGrover (by norm_num) le_rfl f] at hrg
    exact hrg

/-! ### Discrepancy #3 Concrete Elementary-Gate Circuit Witness -/

/-- **Concrete circuit witness for Discrepancy #3 (`main.tex:527-535`, Fig. 5)**:
on the length-`4 = 2²` sentinel-padded binary strings `x = 100$` and `y = 000%` (`w = 2`,
encoding `0 ↦ 00, 1 ↦ 10, $ ↦ 01, % ↦ 11`) at `i = 1, j = 0, d = 2`:
- the repaired elementary-gate circuit `lcsFinalCheckCircuit` (`uPhiCircuit`) maps `|out = 0⟩` to
  `|out = 1⟩` (matching Eq. (2): `phiPred x y 1 0 2 = true`);
- the literal Fig. 5 elementary-gate circuit `lcsFig5FinalCheckCircuit` (`uPhiFig5Circuit`) leaves
  `|out = 0⟩` unchanged (`false`), disagreeing with Eq. (2). -/
theorem uPhiFig5Circuit_ne_uPhiCircuit_witness :
    let x : Fin (2 ^ 2) → Fin 2 → Bool := fun r c ↦
      match r.val, c.val with
      | 0, 0 => true | 3, 1 => true | _, _ => false
    let y : Fin (2 ^ 2) → Fin 2 → Bool := fun r c ↦
      match r.val, c.val with
      | 3, 0 => true | 3, 1 => true | _, _ => false
    let s0 := initLCSBasis (p := 2) (w := 2) (by omega) x y 1 0 2
    phiPred x y 1 0 2 = true ∧
      (lcsFinalCheckCircuit (p := 2) (w := 2) (by omega)).eval (ket s0) =
        ket (Function.update s0 (lcsOut 2 2) true) ∧
      (lcsFig5FinalCheckCircuit (p := 2) (w := 2) (by omega)).eval (ket s0) =
        ket s0 := by
  let x : Fin (2 ^ 2) → Fin 2 → Bool := fun r c ↦
    match r.val, c.val with
    | 0, 0 => true | 3, 1 => true | _, _ => false
  let y : Fin (2 ^ 2) → Fin 2 → Bool := fun r c ↦
    match r.val, c.val with
    | 3, 0 => true | 3, 1 => true | _, _ => false
  let s0 := initLCSBasis (p := 2) (w := 2) (by omega) x y 1 0 2
  have hphi_true : phiPred x y 1 0 2 = true := by decide
  have hphi_neg : phiPred x y ((2 ^ 2 - 1 % 2 ^ 2) % 2 ^ 2) 0 2 = false := by decide
  have hi_eq : decodeBits (s0 ∘ lcsIReg 2 2) = 1 := by
    rw [initLCSBasis_iReg, decodeBits_encodeBits 1 (by norm_num)]
  have hj_eq : decodeBits (s0 ∘ lcsJReg 2 2) = 0 := by
    rw [initLCSBasis_jReg, decodeBits_encodeBits 0 (by norm_num)]
  have hd_eq : decodeBits (s0 ∘ lcsDReg 2 2) = 2 := by
    rw [initLCSBasis_dReg, decodeBits_encodeBits 2 (by norm_num)]
  have hclean : ∀ i : Fin (uPhiAncSize 2 2), s0 (lcsPhiAnc 2 2 i) = false := fun i ↦ by
    rw [lcsPhiAnc, embSlice_apply]; exact initLCSBasis_anc (by omega) x y 1 0 2 _
  have hout0 : s0 (lcsOut 2 2) = false := initLCSBasis_out (by omega) x y 1 0 2
  refine ⟨hphi_true, ?_, ?_⟩
  · have h := eval_lcsFinalCheckCircuit_ket (p := 2) (w := 2) (by omega) s0 hclean
      (by rw [hd_eq]; norm_num)
    change (lcsFinalCheckCircuit (p := 2) (w := 2) (by omega)).eval (ket s0) =
      ket (Function.update s0 (lcsOut 2 2) true)
    rw [h, initLCSBasis_xStr, initLCSBasis_yStr, hi_eq, hj_eq, hd_eq,
      hout0, hphi_true, Bool.false_xor]
  · have h := eval_lcsFig5FinalCheckCircuit_ket (p := 2) (w := 2) (by omega) s0 hclean
      (by rw [hd_eq]; norm_num)
    have hupd : Function.update s0 (lcsOut 2 2) false = s0 := by
      rw [← hout0, Function.update_eq_self]
    change (lcsFig5FinalCheckCircuit (p := 2) (w := 2) (by omega)).eval (ket s0) = ket s0
    rw [h, initLCSBasis_xStr, initLCSBasis_yStr, hi_eq, hj_eq, hd_eq,
      hout0, hphi_neg, Bool.false_xor, hupd]

/-! ### Exact 3-Phase LCS and 2-Phase LPS Quantum Decision Tests -/

/-- Probability of measuring `|1⟩` (`true`) on a single output qubit `out` of state `φ`. -/
noncomputable def circuitOutProb {m : ℕ} (φ : Qubits m) (out : Fin m) : ℝ :=
  ∑ z : Fin m → Bool with z out = true, ‖φ.ofLp z‖ ^ 2

private theorem circuitOutProb_ket {m : ℕ} (z : Fin m → Bool) (out : Fin m) :
    circuitOutProb (ket z) out = if z out then 1 else 0 := by
  rw [circuitOutProb]
  have hterm : ∀ w : Fin m → Bool, ‖(ket z).ofLp w‖ ^ 2 = if w = z then 1 else 0 := fun w ↦ by
    rw [ket_apply]
    by_cases hw : w = z <;> simp [hw]
  simp only [hterm]
  by_cases hz : z out = true
  · rw [Finset.sum_eq_single z]
    · simp [hz]
    · intro w _ hne; simp [hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩) hnot
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw_out := (Finset.mem_filter.mp hw).2
    have hne : w ≠ z := fun h ↦ by subst h; exact hz hw_out
    simp [hne]

/-- Phase-1 BBHT probability of measuring shift `j : Fin (2^p)` from `lcsSearchCircuit`. -/
noncomputable def lcsPhase1Prob {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) (j : Fin (2 ^ p)) : ℝ :=
  (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
    circuitRegProb ((lcsSearchCircuit hp hw k).eval (ket (initLCSBasis hw x y 0 0 d)))
      (lcsJReg p w) j) / (Nat.sqrt (2 ^ p) + 1 : ℕ)

/-- Phase-2 BBHT probability of measuring position `i : Fin (2^p)` from `lcsVerifyCircuit` given
shift `j`. -/
noncomputable def lcsPhase2Prob {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) (j i : Fin (2 ^ p)) : ℝ :=
  (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
    circuitRegProb ((lcsVerifyCircuit hp hw k).eval (ket (initLCSBasis hw x y 0 j.val d)))
      (lcsIReg p w) i) / (Nat.sqrt (2 ^ p) + 1 : ℕ)

/-- Single-trial acceptance probability of the complete 3-phase LCS quantum test (`Fig. 2`,
`Fig. 4`): Phase 1 (`lcsSearchCircuit`) → Phase 2 (`lcsVerifyCircuit`) → Phase 3 Final Check
(`lcsFinalCheckCircuit`). -/
noncomputable def lcsTrialAcceptProb {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ p), lcsPhase1Prob hp hw x y d j *
    ∑ i : Fin (2 ^ p), lcsPhase2Prob hp hw x y d j i *
      circuitOutProb ((lcsFinalCheckCircuit hw).eval
        (ket (initLCSBasis hw x y i.val j.val d))) (lcsOut p w)

/-- Constant-trial amplified (`R = 33` independent trials) acceptance probability of the 3-phase
LCS quantum test. -/
noncomputable def lcsAmpAcceptProb {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) : ℝ :=
  1 - (1 - lcsTrialAcceptProb hp hw x y d) ^ 33

private theorem lcsFinalCheck_outProb {p w : ℕ} (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (i j : Fin (2 ^ p)) {d : ℕ} (hd : d ≤ 2 ^ p) :
    circuitOutProb ((lcsFinalCheckCircuit hw).eval
      (ket (initLCSBasis hw x y i.val j.val d))) (lcsOut p w) =
      if phiPred x y i.val j.val d then 1 else 0 := by
  have hd_lt : d < 2 ^ (p + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
  have hi_eq : decodeBits (initLCSBasis hw x y i.val j.val d ∘ lcsIReg p w) = i.val := by
    rw [initLCSBasis_iReg, decodeBits_encodeBits i.val i.isLt]
  have hj_eq : decodeBits (initLCSBasis hw x y i.val j.val d ∘ lcsJReg p w) = j.val := by
    rw [initLCSBasis_jReg, decodeBits_encodeBits j.val j.isLt]
  have hd_eq : decodeBits (initLCSBasis hw x y i.val j.val d ∘ lcsDReg p w) = d := by
    rw [initLCSBasis_dReg, decodeBits_encodeBits d hd_lt]
  have hclean : ∀ t : Fin (uPhiAncSize p w),
      initLCSBasis hw x y i.val j.val d (lcsPhiAnc p w t) = false := fun t ↦ by
    rw [lcsPhiAnc, embSlice_apply]; exact initLCSBasis_anc hw x y i.val j.val d _
  have hU := eval_lcsFinalCheckCircuit_ket hw (initLCSBasis hw x y i.val j.val d) hclean
    (by rwa [hd_eq])
  rw [hU, circuitOutProb_ket, Function.update_self, initLCSBasis_out,
    Bool.false_xor, initLCSBasis_xStr, initLCSBasis_yStr, hi_eq, hj_eq, hd_eq]

private theorem lcsPhase1_sum_marked {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    (∑ j : Fin (2 ^ p) with psiPred x y j.val d = true, lcsPhase1Prob hp hw x y d j) =
      (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
        Real.sin ((2 * k + 1) * searchAngle (2 ^ p)
          (weight (fun j : Fin (2 ^ p) ↦ psiPred x y j.val d))) ^ 2) /
        (Nat.sqrt (2 ^ p) + 1 : ℕ) := by
  simp only [lcsPhase1Prob]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_lt : d < 2 ^ (p + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
  have hd_eq : decodeBits (initLCSBasis hw x y 0 0 d ∘ lcsDReg p w) = d := by
    rw [initLCSBasis_dReg, decodeBits_encodeBits d hd_lt]
  have hbase_j : ∀ b : Fin p, initLCSBasis hw x y 0 0 d (lcsJReg p w b) = false := fun b ↦ by
    have := congrFun (initLCSBasis_jReg hw x y 0 0 d) b
    simpa using this
  have hbase_anc : ∀ t : Fin (uPsiAncSize p w),
      initLCSBasis hw x y 0 0 d (lcsPsiAnc p w t) = false := fun t ↦ by
    rw [lcsPsiAnc, embSlice_apply]; exact initLCSBasis_anc hw x y 0 0 d _
  have h := circuitSuccessProb_lcsSearchCircuit hp hw (initLCSBasis hw x y 0 0 d) hbase_j
    (initLCSBasis_diffAnc hw x y 0 0 d) (initLCSBasis_out hw x y 0 0 d) hbase_anc
    (by rwa [hd_eq]) k
  rw [← circuitSuccessProb_eq_sum]
  simpa only [initLCSBasis_xStr, initLCSBasis_yStr, hd_eq] using h

private theorem lcsPhase2_sum_marked {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (j : Fin (2 ^ p)) {d : ℕ} (hd : d ≤ 2 ^ p) :
    (∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true, lcsPhase2Prob hp hw x y d j i) =
      (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
        Real.sin ((2 * k + 1) * searchAngle (2 ^ p)
          (weight (fun i : Fin (2 ^ p) ↦ phiPred x y i.val j.val d))) ^ 2) /
        (Nat.sqrt (2 ^ p) + 1 : ℕ) := by
  simp only [lcsPhase2Prob]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_lt : d < 2 ^ (p + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
  have hj_eq : decodeBits (initLCSBasis hw x y 0 j.val d ∘ lcsJReg p w) = j.val := by
    rw [initLCSBasis_jReg, decodeBits_encodeBits j.val j.isLt]
  have hd_eq : decodeBits (initLCSBasis hw x y 0 j.val d ∘ lcsDReg p w) = d := by
    rw [initLCSBasis_dReg, decodeBits_encodeBits d hd_lt]
  have hbase_i : ∀ b : Fin p, initLCSBasis hw x y 0 j.val d (lcsIReg p w b) = false := fun b ↦ by
    have := congrFun (initLCSBasis_iReg hw x y 0 j.val d) b
    simpa using this
  have hbase_anc : ∀ t : Fin (uPhiAncSize p w),
      initLCSBasis hw x y 0 j.val d (lcsPhiAnc p w t) = false := fun t ↦ by
    rw [lcsPhiAnc, embSlice_apply]; exact initLCSBasis_anc hw x y 0 j.val d _
  have h := circuitSuccessProb_lcsVerifyCircuit hp hw (initLCSBasis hw x y 0 j.val d) hbase_i
    (initLCSBasis_diffAnc hw x y 0 j.val d) (initLCSBasis_out hw x y 0 j.val d) hbase_anc
    (by rwa [hd_eq]) k
  rw [← circuitSuccessProb_eq_sum]
  simpa only [initLCSBasis_xStr, initLCSBasis_yStr, hj_eq, hd_eq] using h

private theorem avg_sin_sq_le_one (N : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.range (N + 1), Real.sin ((2 * k + 1) * θ) ^ 2) / (N + 1 : ℕ) ≤ 1 := by
  have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  rw [div_le_one hpos]
  calc ∑ k ∈ Finset.range (N + 1), Real.sin ((2 * k + 1) * θ) ^ 2
      ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Real.sin_sq_le_one _
    _ = (N + 1 : ℕ) := by simp

private theorem lcsPhase1Prob_nonneg {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) (j : Fin (2 ^ p)) :
    0 ≤ lcsPhase1Prob hp hw x y d j :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ circuitRegProb_nonneg _ _ _) (by positivity)

private theorem lcsPhase2Prob_nonneg {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) (j i : Fin (2 ^ p)) :
    0 ≤ lcsPhase2Prob hp hw x y d j i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ circuitRegProb_nonneg _ _ _) (by positivity)

/-- Exact characterization of the single-trial 3-phase LCS quantum test:
- `0 ≤ p ≤ 1`;
- **zero false positives** when `¬ HasCircCommonSubstr x y d`;
- **true-positive probability `≥ 1 / 16`** whenever `HasCircCommonSubstr x y d` (`d ≤ 2 ^ p`). -/
theorem lcsTrialAcceptProb_spec {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    0 ≤ lcsTrialAcceptProb hp hw x y d ∧
      lcsTrialAcceptProb hp hw x y d ≤ 1 ∧
      (¬ HasCircCommonSubstr x y d → lcsTrialAcceptProb hp hw x y d = 0) ∧
      (HasCircCommonSubstr x y d → (1 : ℝ) / 16 ≤ lcsTrialAcceptProb hp hw x y d) := by
  have hinner : ∀ j : Fin (2 ^ p),
      (∑ i : Fin (2 ^ p), lcsPhase2Prob hp hw x y d j i *
        circuitOutProb ((lcsFinalCheckCircuit hw).eval
          (ket (initLCSBasis hw x y i.val j.val d))) (lcsOut p w)) =
      ∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true, lcsPhase2Prob hp hw x y d j i :=
    fun j ↦ by
      simp only [lcsFinalCheck_outProb hw x y _ j hd, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
  have hrew : lcsTrialAcceptProb hp hw x y d =
      ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true,
        lcsPhase1Prob hp hw x y d j *
          ∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true,
            lcsPhase2Prob hp hw x y d j i := by
    rw [lcsTrialAcceptProb]
    simp only [hinner]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpsi : psiPred x y j.val d = true
    · simp [hpsi]
    · simp only [hpsi]
      have hnone : ∀ i : Fin (2 ^ p), phiPred x y i.val j.val d ≠ true := fun i hi ↦
        hpsi ((psiPred_eq_true_iff x y j.val d).mpr ⟨i, hi⟩)
      have hfilt : Finset.univ.filter (fun i : Fin (2 ^ p) ↦ phiPred x y i.val j.val d = true) =
          ∅ := Finset.filter_eq_empty_iff.mpr fun i _ ↦ hnone i
      simp [hfilt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrew]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (lcsPhase1Prob_nonneg hp hw x y d j)
        (Finset.sum_nonneg fun i _ ↦ lcsPhase2Prob_nonneg hp hw x y d j i)
  · rw [hrew]
    calc ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true,
          lcsPhase1Prob hp hw x y d j *
            ∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true,
              lcsPhase2Prob hp hw x y d j i
        ≤ ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true,
            lcsPhase1Prob hp hw x y d j * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
            (lcsPhase1Prob_nonneg hp hw x y d j)
          rw [lcsPhase2_sum_marked hp hw x y j hd]
          exact avg_sin_sq_le_one _ _
      _ = ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true, lcsPhase1Prob hp hw x y d j := by
          simp
      _ ≤ 1 := by
          rw [lcsPhase1_sum_marked hp hw x y hd]
          exact avg_sin_sq_le_one _ _
  · intro hno
    rw [hrew]
    have hnone : ∀ j : Fin (2 ^ p), psiPred x y j.val d ≠ true := fun j hj ↦
      hno ((exists_psiPred_iff_hasCircCommonSubstr x y d).mp ⟨j, hj⟩)
    have hfilt : Finset.univ.filter (fun j : Fin (2 ^ p) ↦ psiPred x y j.val d = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ hnone j
    simp [hfilt]
  · intro hyes
    rw [hrew]
    have hex1 : ∃ j : Fin (2 ^ p), psiPred x y j.val d = true :=
      (exists_psiPred_iff_hasCircCommonSubstr x y d).mpr hyes
    have h1 : (1 : ℝ) / 4 ≤
        ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true, lcsPhase1Prob hp hw x y d j := by
      rw [lcsPhase1_sum_marked hp hw x y hd]
      have hrg := (randomGrover_search (N := 2 ^ p) (Nat.two_pow_pos p)).2.2
        (fun j : Fin (2 ^ p) ↦ psiPred x y j.val d) hex1
      rwa [sum_regProb_run_randomGrover (Nat.two_pow_pos p) le_rfl] at hrg
    have h2 : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 ^ p) ↦ psiPred x y j.val d = true),
        (1 : ℝ) / 4 ≤ ∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true,
          lcsPhase2Prob hp hw x y d j i := fun j hj ↦ by
      rw [lcsPhase2_sum_marked hp hw x y j hd]
      have hex2 : ∃ i : Fin (2 ^ p), phiPred x y i.val j.val d = true :=
        (psiPred_eq_true_iff x y j.val d).mp (Finset.mem_filter.mp hj).2
      have hrg := (randomGrover_search (N := 2 ^ p) (Nat.two_pow_pos p)).2.2
        (fun i : Fin (2 ^ p) ↦ phiPred x y i.val j.val d) hex2
      rwa [sum_regProb_run_randomGrover (Nat.two_pow_pos p) le_rfl] at hrg
    calc (1 : ℝ) / 16 = ((1 : ℝ) / 4) * ((1 : ℝ) / 4) := by norm_num
      _ ≤ (∑ j : Fin (2 ^ p) with psiPred x y j.val d = true, lcsPhase1Prob hp hw x y d j) *
            ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true,
            lcsPhase1Prob hp hw x y d j * ((1 : ℝ) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin (2 ^ p) with psiPred x y j.val d = true,
            lcsPhase1Prob hp hw x y d j *
              ∑ i : Fin (2 ^ p) with phiPred x y i.val j.val d = true,
                lcsPhase2Prob hp hw x y d j i :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (h2 j hj) (lcsPhase1Prob_nonneg hp hw x y d j)

/-- Amplified (`R = 33` trials) 3-phase LCS quantum decision test achieves one-sided error
`(0, ≤ 1/8)`: zero false positives and true-positive probability `≥ 7/8`. -/
theorem lcsAmpAcceptProb_spec {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x y : Fin (2 ^ p) → Fin w → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    0 ≤ lcsAmpAcceptProb hp hw x y d ∧
      lcsAmpAcceptProb hp hw x y d ≤ 1 ∧
      (¬ HasCircCommonSubstr x y d → lcsAmpAcceptProb hp hw x y d = 0) ∧
      (HasCircCommonSubstr x y d → (7 : ℝ) / 8 ≤ lcsAmpAcceptProb hp hw x y d) := by
  obtain ⟨h0, h1, hfp, htp⟩ := lcsTrialAcceptProb_spec hp hw x y hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lcsAmpAcceptProb]
    have hpow : (1 - lcsTrialAcceptProb hp hw x y d) ^ 33 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  · rw [lcsAmpAcceptProb]
    have hpow : 0 ≤ (1 - lcsTrialAcceptProb hp hw x y d) ^ 33 := pow_nonneg (by linarith) 33
    linarith
  · intro hno; simp [lcsAmpAcceptProb, hfp hno]
  · intro hyes
    rw [lcsAmpAcceptProb]
    have hle : 1 - lcsTrialAcceptProb hp hw x y d ≤ 15 / 16 := by linarith [htp hyes]
    have hpow : (1 - lcsTrialAcceptProb hp hw x y d) ^ 33 ≤ ((15 : ℝ) / 16) ^ 33 :=
      pow_le_pow_left₀ (by linarith) hle 33
    have hnum : ((15 : ℝ) / 16) ^ 33 ≤ 1 / 8 := by norm_num
    linarith

/-- Phase-1 BBHT probability of measuring position `i : Fin (2^p)` from `lpsSearchCircuit`. -/
noncomputable def lpsPhase1Prob {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) (i : Fin (2 ^ p)) : ℝ :=
  (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
    circuitRegProb ((lpsSearchCircuit hp hw k).eval (ket (initLPSBasis hw x 0 d)))
      (lpsIReg p w) i) / (Nat.sqrt (2 ^ p) + 1 : ℕ)

/-- Single-trial acceptance probability of the 2-phase LPS quantum test (`Section 5`):
Phase 1 (`lpsSearchCircuit`) → Phase 2 Final Check (`lpsFinalCheckCircuit`). -/
noncomputable def lpsTrialAcceptProb {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) : ℝ :=
  ∑ i : Fin (2 ^ p), lpsPhase1Prob hp hw x d i *
    circuitOutProb ((lpsFinalCheckCircuit hw).eval (ket (initLPSBasis hw x i.val d))) (lpsOut p w)

/-- Constant-trial amplified (`R = 8` independent trials) acceptance probability of the 2-phase
LPS quantum test. -/
noncomputable def lpsAmpAcceptProb {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (d : ℕ) : ℝ :=
  1 - (1 - lpsTrialAcceptProb hp hw x d) ^ 8

private theorem lpsFinalCheck_outProb {p w : ℕ} (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) (i : Fin (2 ^ p)) {d : ℕ} (hd : d ≤ 2 ^ p) :
    circuitOutProb ((lpsFinalCheckCircuit hw).eval
      (ket (initLPSBasis hw x i.val d))) (lpsOut p w) =
      if rhoPred x i.val d then 1 else 0 := by
  have hd_lt : d < 2 ^ (p + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
  have hi_eq : decodeBits (initLPSBasis hw x i.val d ∘ lpsIReg p w) = i.val := by
    rw [initLPSBasis_iReg, decodeBits_encodeBits i.val i.isLt]
  have hd_eq : decodeBits (initLPSBasis hw x i.val d ∘ lpsDReg p w) = d := by
    rw [initLPSBasis_dReg, decodeBits_encodeBits d hd_lt]
  have hU := eval_uRhoCircuit_ket hw (lpsIReg p w) (lpsXStr p w) (lpsDReg p w) (lpsOut p w)
    (lpsAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inr (by omega)))
    (initLPSBasis hw x i.val d) (initLPSBasis_anc hw x i.val d) (by rwa [hd_eq])
  rw [lpsFinalCheckCircuit, hU, circuitOutProb_ket, Function.update_self, initLPSBasis_out,
    Bool.false_xor, initLPSBasis_xStr, hi_eq, hd_eq]

private theorem lpsPhase1_sum_marked {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    (∑ i : Fin (2 ^ p) with rhoPred x i.val d = true, lpsPhase1Prob hp hw x d i) =
      (∑ k ∈ Finset.range (Nat.sqrt (2 ^ p) + 1),
        Real.sin ((2 * k + 1) * searchAngle (2 ^ p)
          (weight (fun i : Fin (2 ^ p) ↦ rhoPred x i.val d))) ^ 2) /
        (Nat.sqrt (2 ^ p) + 1 : ℕ) := by
  simp only [lpsPhase1Prob]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd_lt : d < 2 ^ (p + 1) := by rw [pow_succ]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow; omega
  have hd_eq : decodeBits (initLPSBasis hw x 0 d ∘ lpsDReg p w) = d := by
    rw [initLPSBasis_dReg, decodeBits_encodeBits d hd_lt]
  have hbase_i : ∀ b : Fin p, initLPSBasis hw x 0 d (lpsIReg p w b) = false := fun b ↦ by
    have := congrFun (initLPSBasis_iReg hw x 0 d) b
    simpa using this
  have h := circuitSuccessProb_grover_pRho hp hw (lpsIReg p w) (lpsDiffAnc p w) (lpsXStr p w)
    (lpsDReg p w) (lpsOut p w) (lpsAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inr (by omega)))
    (initLPSBasis hw x 0 d) hbase_i (initLPSBasis_diffAnc hw x 0 d)
    (initLPSBasis_out hw x 0 d) (initLPSBasis_anc hw x 0 d) (by rwa [hd_eq]) k
  rw [← circuitSuccessProb_eq_sum]
  simpa only [lpsSearchCircuit, initLPSBasis_xStr, hd_eq] using h

/-- Exact characterization of the amplified (`R = 8` trials) 2-phase LPS quantum test:
zero false positives and true-positive probability `≥ 7/8`. -/
theorem lpsAmpAcceptProb_spec {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (x : Fin (2 ^ p) → Fin w → Bool) {d : ℕ} (hd : d ≤ 2 ^ p) :
    0 ≤ lpsAmpAcceptProb hp hw x d ∧
      lpsAmpAcceptProb hp hw x d ≤ 1 ∧
      ((¬ ∃ i : Fin (2 ^ p), rhoPred x i.val d = true) → lpsAmpAcceptProb hp hw x d = 0) ∧
      ((∃ i : Fin (2 ^ p), rhoPred x i.val d = true) →
        (7 : ℝ) / 8 ≤ lpsAmpAcceptProb hp hw x d) := by
  have hrew : lpsTrialAcceptProb hp hw x d =
      ∑ i : Fin (2 ^ p) with rhoPred x i.val d = true, lpsPhase1Prob hp hw x d i := by
    rw [lpsTrialAcceptProb]
    simp only [lpsFinalCheck_outProb hw x _ hd, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  have h0 : 0 ≤ lpsTrialAcceptProb hp hw x d := by
    rw [hrew]
    exact Finset.sum_nonneg fun i _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ circuitRegProb_nonneg _ _ _) (by positivity)
  have h1 : lpsTrialAcceptProb hp hw x d ≤ 1 := by
    rw [hrew, lpsPhase1_sum_marked hp hw x hd]
    exact avg_sin_sq_le_one _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lpsAmpAcceptProb]
    have hpow : (1 - lpsTrialAcceptProb hp hw x d) ^ 8 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  · rw [lpsAmpAcceptProb]
    have hpow : 0 ≤ (1 - lpsTrialAcceptProb hp hw x d) ^ 8 := pow_nonneg (by linarith) 8
    linarith
  · intro hno
    have htrial0 : lpsTrialAcceptProb hp hw x d = 0 := by
      rw [hrew]
      have hfilt : Finset.univ.filter (fun i : Fin (2 ^ p) ↦ rhoPred x i.val d = true) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hno ⟨i, hi⟩
      simp [hfilt]
    simp [lpsAmpAcceptProb, htrial0]
  · intro hex
    have htrial : (1 : ℝ) / 4 ≤ lpsTrialAcceptProb hp hw x d := by
      rw [hrew, lpsPhase1_sum_marked hp hw x hd]
      have hrg := (randomGrover_search (N := 2 ^ p) (Nat.two_pow_pos p)).2.2
        (fun i : Fin (2 ^ p) ↦ rhoPred x i.val d) hex
      rwa [sum_regProb_run_randomGrover (Nat.two_pow_pos p) le_rfl] at hrg
    rw [lpsAmpAcceptProb]
    have hle : 1 - lpsTrialAcceptProb hp hw x d ≤ 3 / 4 := by linarith
    have hpow : (1 - lpsTrialAcceptProb hp hw x d) ^ 8 ≤ ((3 : ℝ) / 4) ^ 8 :=
      pow_le_pow_left₀ (by linarith) hle 8
    have hnum : ((3 : ℝ) / 4) ^ 8 ≤ 1 / 8 := by norm_num
    linarith

/-! ### Exact Concrete Circuit Depth Bounds for LCS and LPS Phases -/

/-- Exact worst-case depth bound for one Phase-1 LCS Grover circuit (`lcsSearchCircuit`). -/
theorem depth_lcsSearchCircuit_le {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    (lcsSearchCircuit hp hw k).depth ≤
      k * (76 * p ^ 2 + 4 * p * Nat.clog 2 w + 280 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p +
        236) + 1 := by
  unfold lcsSearchCircuit
  refine (depth_groverCircuit_le hp (lcsJReg p w) (lcsDiffAnc p w) _ _ k).trans ?_
  have hpsi := depth_pPsiCircuit_le hw (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w)
    (lcsOut p w) (lcsPsiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm))
  rw [Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1

/-- Exact worst-case depth bound for one Phase-2 LCS Grover circuit (`lcsVerifyCircuit`). -/
theorem depth_lcsVerifyCircuit_le {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    (lcsVerifyCircuit hp hw k).depth ≤
      k * (12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p +
        36) + 1 := by
  unfold lcsVerifyCircuit
  refine (depth_groverCircuit_le hp (lcsIReg p w) (lcsDiffAnc p w) _ _ k).trans ?_
  have hphi := depth_pPhiCircuit_le hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w)
    (lcsDReg p w) (lcsOut p w) (lcsPhiAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (notMem_refl_slice _ _ (Or.inl (by omega)))
    (Disjoint.mono_right (image_embSlice_subset _ _ _) (disjoint_refl_slice _ _ (by omega)))
    (fun hm ↦ notMem_refl_slice _ _ (Or.inr (by omega)) (image_embSlice_subset _ _ _ hm))
  rw [Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1

/-- Exact worst-case depth bound for the Phase-3 LCS final check (`lcsFinalCheckCircuit`). -/
theorem depth_lcsFinalCheckCircuit_le {p w : ℕ} (hw : 1 ≤ w) :
    (lcsFinalCheckCircuit (p := p) hw).depth ≤
      12 * p ^ 2 + 12 * p * Nat.clog 2 w + 58 * p + 2 * Nat.clog 2 w + 23 :=
  depth_uPhiCircuit_le hw (lcsIReg p w) (lcsJReg p w) (lcsXStr p w) (lcsYStr p w) (lcsDReg p w)
    (lcsOut p w) (lcsPhiAnc p w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact worst-case depth bound for one Phase-1 LPS Grover circuit (`lpsSearchCircuit`). -/
theorem depth_lpsSearchCircuit_le {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (k : ℕ) :
    (lpsSearchCircuit hp hw k).depth ≤
      k * (8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 2 * Nat.clog 2 p +
        38) + 1 := by
  unfold lpsSearchCircuit
  refine (depth_groverCircuit_le hp (lpsIReg p w) (lpsDiffAnc p w) _ _ k).trans ?_
  have hrho := depth_pRhoCircuit_le hw (lpsIReg p w) (lpsXStr p w) (lpsDReg p w) (lpsOut p w)
    (lpsAnc p w)
    (disjoint_refl_slice _ _ (by omega)) (disjoint_refl_slice _ _ (by omega))
    (notMem_refl_slice _ _ (Or.inl (by omega))) (disjoint_refl_slice _ _ (by omega))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inl (by omega)))
    (disjoint_refl_slice _ _ (by omega)) (notMem_refl_slice _ _ (Or.inr (by omega)))
  rw [Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1

/-- Exact worst-case depth bound for the Phase-2 LPS final check (`lpsFinalCheckCircuit`). -/
theorem depth_lpsFinalCheckCircuit_le {p w : ℕ} (hw : 1 ≤ w) :
    (lpsFinalCheckCircuit (p := p) hw).depth ≤
      8 * p ^ 2 + 8 * p * Nat.clog 2 w + 42 * p + 2 * Nat.clog 2 w + 25 :=
  depth_uRhoCircuit_le hw (lpsIReg p w) (lpsXStr p w) (lpsDReg p w) (lpsOut p w) (lpsAnc p w)
    _ _ _ _ _ _ _ _ _ _

end

end Papers.arxiv_2309_01250
