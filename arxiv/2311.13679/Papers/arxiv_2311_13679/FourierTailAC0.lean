module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_13679.AncillaFree
public import Papers.arxiv_2311_13679.BernoulliSwitching
public import Papers.arxiv_2311_13679.Defs
public import Papers.arxiv_2311_13679.MultiSwitching
import CslibFrontier.Computability.DecisionTree.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Fourier Tail Bound for `AC0`, Corollary 2 (`cor:afq-gac`), and Intro Theorem

Unconditional proofs (under standard Lean axioms) of:

- Multi-layer `AC0` Bernoulli restriction shallowness via `MultiSwitching` and single top-gate
  switching (`ac0_shallow_bernoulliProb_le`).
- Bernoulli-to-Fourier-tail conversion via `expect_sum_fourierCoeff_piecewise_sq` and Chebyshev's
  inequality (`fourierTail_le_of_bernoulliProb_shallow`).
- **Tal (2017) Theorem 1.1 (`tal_fourier_tail_bound`)**: tight Fourier tail bound
  `W^{≥ k}[f] ≤ 2 * exp(-k / (8192 * (1536 * log (max 2 s)) ^ (d - 1)))` for every `AC0` circuit
  of AND/OR depth at most `d` and size at most `s`.
- **Corollary 2 (`cor:afq-gac`)** (`ancilla_free_ac0_correlation_bound`) and **Intro Theorem
  (`thm:ancilla-free-intro`)** (`ancilla_free_ac0_intro`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Cslib Cslib.BitString Cslib.DecisionTree Cslib.Logic.PL
open Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Cslib.Circuits.Boolean (Shallow)
open scoped BigOperators

/-! ### Elementary exponential & logarithm helpers -/

private theorem one_add_inv_pow_le {q t : ℕ} (hq : 2 ≤ q) :
    (1 + 1 / (8 * (q : ℝ))) ^ (t + 2 * q) ≤ 2 * (2 : ℝ) ^ t := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (1 + 1 / (8 * (q : ℝ))) ^ (t + 2 * q) ≤
      Real.exp (((t + 2 * q : ℕ) : ℝ) * (1 / (8 * (q : ℝ)))) := by
    calc
      (1 + 1 / (8 * (q : ℝ))) ^ (t + 2 * q)
        ≤ (Real.exp (1 / (8 * (q : ℝ)))) ^ (t + 2 * q) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (8 * (q : ℝ)))]) _
      _ = Real.exp (((t + 2 * q : ℕ) : ℝ) * (1 / (8 * (q : ℝ)))) := by
          rw [← Real.exp_nat_mul]
  have h2 : ((t + 2 * q : ℕ) : ℝ) * (1 / (8 * (q : ℝ))) ≤
      Real.log 2 + (t : ℝ) * Real.log 2 := by
    push_cast
    have ha : (2 * (q : ℝ)) * (1 / (8 * (q : ℝ))) = 1 / 4 := by
      field_simp [hq0.ne']; ring
    have hb : (t : ℝ) * (1 / (8 * (q : ℝ))) ≤ (t : ℝ) * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hc : (t : ℝ) * (1 / 2) ≤ (t : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg t)
    linarith [show ((t : ℝ) + 2 * (q : ℝ)) * (1 / (8 * (q : ℝ))) =
      (t : ℝ) * (1 / (8 * (q : ℝ))) + (2 * (q : ℝ)) * (1 / (8 * (q : ℝ))) by ring]
  calc
    (1 + 1 / (8 * (q : ℝ))) ^ (t + 2 * q)
      ≤ Real.exp (((t + 2 * q : ℕ) : ℝ) * (1 / (8 * (q : ℝ)))) := h1
    _ ≤ Real.exp (Real.log 2 + (t : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2
    _ = Real.exp (Real.log 2) * Real.exp ((t : ℝ) * Real.log 2) := Real.exp_add _ _
    _ = 2 * (2 : ℝ) ^ t := by
        rw [Real.exp_log (by norm_num), Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem qParam_le_three_log (s : ℕ) :
    ((max 2 (Nat.log 2 (max 2 s) + 1) : ℕ) : ℝ) ≤ 3 * Real.log ((max 2 s : ℕ) : ℝ) := by
  set m := max 2 s
  have hm2 : 2 ≤ m := le_max_left 2 s
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hmR
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog_pow : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have h1 : (2 : ℝ) ≤ 3 * Real.log (m : ℝ) := by linarith
  have h2 : ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 3 * Real.log (m : ℝ) := by
    push_cast
    have hmul : ((Nat.log 2 m : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log (m : ℝ) := by linarith
    have hmul2 : ((Nat.log 2 m : ℝ) + 1) * (2 / 3) ≤ ((Nat.log 2 m : ℝ) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (by positivity)
    linarith
  exact_mod_cast (max_le h1 h2 : max (2 : ℝ) ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 3 * Real.log (m : ℝ))

/-! ### Multi-layer `AC0` Bernoulli switching -/

/-- Per-layer Bernoulli survival probability: `1 / 512` at layer `0` (depth-1 gates of literals)
and `1 / (512 * q)` at every subsequent layer. -/
private noncomputable def pLayer (q : ℕ) : ℕ → ℝ
  | 0 => 1 / 512
  | _ + 1 => 1 / (512 * (q : ℝ))

/-- Cumulative Bernoulli survival probability after `j` stages. -/
private noncomputable def prodLayer (q : ℕ) (j : ℕ) : ℝ :=
  ∏ m ∈ Finset.range j, pLayer q m

private theorem pLayer_nonneg (q : ℕ) (j : ℕ) : 0 ≤ pLayer q j := by
  cases j <;> simp [pLayer]

private theorem pLayer_le_half {q : ℕ} (hq : 2 ≤ q) (j : ℕ) : pLayer q j ≤ 1 / 2 := by
  cases j with
  | zero => simp [pLayer]; norm_num
  | succ _ =>
    simp only [pLayer]
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

private theorem prodLayer_nonneg (q : ℕ) (j : ℕ) : 0 ≤ prodLayer q j :=
  Finset.prod_nonneg fun m _ => pLayer_nonneg q m

private theorem prodLayer_succ (q j : ℕ) :
    prodLayer q (j + 1) = prodLayer q j * pLayer q j :=
  Finset.prod_range_succ _ j

private theorem prodLayer_le_one {q : ℕ} (hq : 2 ≤ q) (j : ℕ) : prodLayer q j ≤ 1 := by
  induction j with
  | zero => simp [prodLayer]
  | succ j ih =>
    rw [prodLayer_succ]
    calc
      prodLayer q j * pLayer q j ≤ 1 * 1 :=
        mul_le_mul ih ((pLayer_le_half hq j).trans (by norm_num)) (pLayer_nonneg q j) zero_le_one
      _ = 1 := one_mul 1

private theorem prodLayer_eq_formula (q : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    prodLayer q d = (1 / 512 : ℝ) * (1 / (512 * (q : ℝ))) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  clear hd
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp [prodLayer, pLayer]
  | succ k ih =>
    rw [prodLayer_succ, ih, pow_succ, mul_assoc]
    rfl

private theorem depth_restrictTree_le {ι α : Type*} (ρ : PartialAssignment ι)
    (T : DecisionTree ι α) : (restrictTree ρ T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTree_node, DecisionTree.depth_node]
    cases ρ i with
    | none =>
      simp only [DecisionTree.depth_node]
      omega
    | some b =>
      cases b
      · exact ih₀.trans (by omega)
      · exact ih₁.trans (by omega)

private theorem eval_restrictTree {ι α : Type*} (ρ : PartialAssignment ι)
    (T : DecisionTree ι α) (x : ι → Bool) :
    (restrictTree ρ T).eval x = T.eval (ρ.fill x) := by
  induction T with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTree_node, DecisionTree.eval_node]
    cases hρ : ρ i with
    | none =>
      simp only [DecisionTree.eval_node, PartialAssignment.fill_of_eq_none hρ]
      cases x i <;> simp [ih₀, ih₁]
    | some b =>
      cases b <;> simp [PartialAssignment.fill_of_eq_some hρ, ih₀, ih₁]

private theorem bindTree_leaf_depth {ι α β : Type*} (T : DecisionTree ι α) (f : α → β) :
    (bindTree T (fun a => DecisionTree.leaf (f a))).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [bindTree_node, DecisionTree.depth_node, ih₀, ih₁]

/-- Good invariant after `j` Bernoulli restriction stages: there exists a path tree `T` starting
from `ρ` of depth `0` (for `j = 0`) or `≤ D` (for `j ≥ 1`) such that at every leaf `π`, every gate
of AND/OR depth at most `j` is `2`-shallow (for `j = 0`) or `q`-shallow (for `j ≥ 1`). -/
private def GoodLayer {n g : ℕ} (p : Program signature n g) (j q D : ℕ)
    (ρ : PartialAssignment (Fin n)) : Prop :=
  ∃ T : DecisionTree (Fin n) (PartialAssignment (Fin n)),
    IsPathTree ρ T ∧
    (if j = 0 then T.depth = 0 else T.depth ≤ D) ∧
    ∀ π, MemLeaf π T → ∀ k : Fin g, p.depthsWith andOrCost k ≤ j →
      Shallow (if j = 0 then 2 else q) π (fun x => p.eval interpretation x k)

/-- Count of nonempty AND/OR layers strictly below `j + 1`. -/
private def nonemptyLayers {n g : ℕ} (p : Program signature n g) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun m =>
    ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = m + 1).card

private theorem nonemptyLayers_le_gates {n g : ℕ} (p : Program signature n g) (j : ℕ) :
    nonemptyLayers p j ≤ g := by
  classical
  let S := (Finset.range j).filter fun m =>
    ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = m + 1
  have hcard : S.card ≤ (Finset.univ : Finset (Fin g)).card := by
    have himg : S ⊆ (Finset.univ : Finset (Fin g)).image
        (fun k => p.depthsWith andOrCost k - 1) := by
      intro m hm
      obtain ⟨k, _, hk⟩ := (Finset.mem_filter.mp hm).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by omega⟩
    exact (Finset.card_le_card himg).trans Finset.card_image_le
  simpa [nonemptyLayers, S] using hcard

/-- One layer step of the `AC0` Bernoulli Multi-Switching induction. -/
private theorem goodLayer_step {n g q t : ℕ} (p : Program signature n g)
    (hq : 2 ≤ q) (hg : g ≤ 2 ^ q) (j : ℕ) (ρ₁ : PartialAssignment (Fin n))
    (hgood : GoodLayer p j q (t + 2 * q) ρ₁) :
    bernoulliProb (pLayer q j) (fun ρ₂ =>
        ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂)) ≤
      if ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1 then
        2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t
      else 0 := by
  obtain ⟨T, hTpath, hTdepth, hTshal⟩ := hgood
  have hp0 : 0 ≤ pLayer q j := pLayer_nonneg q j
  have hp1 : pLayer q j ≤ 1 / 2 := pLayer_le_half hq j
  have hple1 : pLayer q j ≤ 1 := by linarith
  by_cases hnonempty : ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1
  · rw [ite_eq_left hnonempty]
    -- Enumerate all AND/OR gates at layer `j + 1`.
    let Layer := (Finset.univ : Finset (Fin g)).filter fun k =>
      (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1
    let M := Layer.card
    have hM_le : M ≤ 2 ^ q :=
      ((Finset.card_filter_le _ _).trans (by simp)).trans hg
    let e : Fin M ≃ {k : Fin g // k ∈ Layer} := (Fintype.equivFinOfCardEq (by simp [M])).symm
    let w : ℕ := if j = 0 then 1 else q
    let sIn : ℕ := if j = 0 then 2 else q
    -- For every leaf `π` of `T`, each layer-`(j + 1)` AND/OR gate is (up to negation) a width-`w`
    -- `Nodup` DNF.
    have hexDNF : ∀ (π : PartialAssignment (Fin n)) (i : Fin M), MemLeaf π T →
        ∃ (D : DNF (Fin n)) (b : Bool),
          (∀ term ∈ D, term.length ≤ w ∧ (term.map Prod.fst).Nodup) ∧
          ∀ y, DNF.eval y D = (p.eval interpretation (π.fill y) (e i).1 != b) := by
      intro π i hπ
      have hk := (Finset.mem_filter.mp (e i).2).2
      have hargs : ∀ a : Fin (p.lines (e i).1).op.arity,
          Shallow sIn π fun x => p.trace interpretation x ((p.lines (e i).1).wires a) := by
        intro a
        have hlt : p.wireDepthsWith andOrCost ((p.lines (e i).1).wires a) + 1 ≤
            p.depthsWith andOrCost (e i).1 := by
          have := p.wireDepthsWith_lines_add_le andOrCost (e i).1 a
          rwa [andOrCost_eq_one_of_ne_not hk.1] at this
        have hwle : p.wireDepthsWith andOrCost ((p.lines (e i).1).wires a) ≤ j := by omega
        exact shallow_trace_of_forall_ne_not (by cases j <;> simp; omega)
          (fun k' _ hk' => hTshal π hπ k' hk') _ hwle
      obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hk.1 hargs
      refine ⟨D, b, fun term ht => ⟨?_, (hD term ht).2⟩, fun y => ?_⟩
      · have := (hD term ht).1
        cases j <;> simp [w, sIn] at this ⊢ <;> omega
      · rw [heval y]
        congr 1
        exact p.lines_eval interpretation (π.fill y) (e i).1
    -- Build the family of width-`w` DNFs at every `π` (using empty DNF outside leaves of `T`).
    let Fs : PartialAssignment (Fin n) → Fin M → DNF (Fin n) := fun π i =>
      @dite _ (MemLeaf π T) (Classical.propDecidable _)
        (fun hπ => Classical.choose (hexDNF π i hπ)) (fun _ => [])
    let bs : PartialAssignment (Fin n) → Fin M → Bool := fun π i =>
      @dite _ (MemLeaf π T) (Classical.propDecidable _)
        (fun hπ => Classical.choose (Classical.choose_spec (hexDNF π i hπ))) (fun _ => false)
    have hFs_spec : ∀ (π : PartialAssignment (Fin n)) (hπ : MemLeaf π T) (i : Fin M),
        (∀ term ∈ Fs π i, term.length ≤ w ∧ (term.map Prod.fst).Nodup) ∧
        ∀ y, DNF.eval y (Fs π i) = (p.eval interpretation (π.fill y) (e i).1 != bs π i) := by
      intro π hπ i
      dsimp only [Fs, bs]
      rw [dite_eq_left hπ, dite_eq_left hπ]
      exact Classical.choose_spec (Classical.choose_spec (hexDNF π i hπ))
    have hq1 : 1 ≤ q := by omega
    -- Whenever the combined tree has depth `≤ t + 2 * q`, `GoodLayer` holds at `j + 1`.
    have himp : ∀ ρ₂ : PartialAssignment (Fin n),
        ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂) →
        BadOnTree T
          (fun π r ρ₂' => r ≤ (commonTree (Fs π) q (compRestriction π ρ₂')).depth)
          (t + 2 * q + 1) ρ₂ := by
      intro ρ₂ hnot
      refine depth_bindTree_restrictTree_imp_badOnTree T
        (fun π ρ₂' => commonTree (Fs π) q (compRestriction π ρ₂')) ρ₂ (t + 2 * q + 1) ?_
      by_contra hlt
      push Not at hlt
      apply hnot
      refine ⟨bindTree (restrictTree ρ₂ T)
        (fun π => commonTree (Fs π) q (compRestriction π ρ₂)), ?_, by simp; omega, ?_⟩
      · exact hTpath.bind_restrict ρ₂ _ fun π hπ =>
          isPathTree_commonTree (fun i term ht => ((hFs_spec π hπ i).1 term ht).2) q hq1 _
      · intro π' hπ' k hk
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        obtain ⟨π, hπres, hπ'leaf⟩ := memLeaf_bindTree_iff.mp hπ'
        have hπ : MemLeaf π T := memLeaf_restrictTree hπres
        have hπ'_ext_comp : π'.Extends (compRestriction π ρ₂) :=
          (isPathTree_commonTree (fun i term ht => ((hFs_spec π hπ i).1 term ht).2)
            q hq1 (compRestriction π ρ₂)).leaf_extends hπ'leaf
        have hπ'_ext : π'.Extends π := hπ'_ext_comp.trans (compRestriction_extends_left π ρ₂)
        have hgate : Shallow q π' fun x => p.trace interpretation x (.gate k) := by
          refine shallow_trace_of_forall_ne_not hq (j := j + 1) (fun k' hop' hk' => ?_) (.gate k) hk
          by_cases hk'j : p.depthsWith andOrCost k' ≤ j
          · have hsh := (hTshal π hπ k' hk'j).mono hπ'_ext
            exact hsh.of_le (by cases j <;> simp; omega)
          · have hk'mem : k' ∈ Layer := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop', by omega⟩
            let i := e.symm ⟨k', hk'mem⟩
            have hei : (e i).1 = k' := by simp [i]
            have hlt_q := complexity_lt_of_memLeaf_commonTree
              (fun idx term ht => ((hFs_spec π hπ idx).1 term ht).2) q hq1
              (compRestriction π ρ₂) hπ'leaf i
            have heval_eq : (fun x => DNF.eval (π'.fill x) (Fs π i)) =
                (· != bs π i) ∘ fun x => p.eval interpretation (π'.fill x) k' := by
              funext x
              have h1 := (hFs_spec π hπ i).2 (π'.fill x)
              rw [PartialAssignment.fill_fill_of_extends hπ'_ext, hei] at h1
              exact h1
            rw [heval_eq, complexity_comp_of_injective (by cases bs π i <;> decide)] at hlt_q
            exact hlt_q
        exact hgate
    -- Bound `BadOnTree` via `bernoulliProb_badOnTree_le` and `multiSwitching_bernoulli_le`.
    have hL : LeafIndep ρ₁.support T
        (fun π r ρ₂ => r ≤ (commonTree (Fs π) q (compRestriction π ρ₂)).depth) :=
      hTpath.leafIndep (fun π r θ => r ≤ (commonTree (Fs π) q θ).depth)
    have h128 : 128 * pLayer q j * (w : ℝ) = 1 / 4 := by
      cases j with
      | zero => simp [pLayer, w]; norm_num
      | succ _ =>
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        simp only [pLayer, w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        field_simp [hq0]; ring
    have hleaf : ∀ π, MemLeaf π T → ∀ r,
        bernoulliProb (pLayer q j) (fun ρ₂ =>
          r ≤ (commonTree (Fs π) q (compRestriction π ρ₂)).depth) ≤
        (2 : ℝ) ^ q * (1 / 4 : ℝ) ^ r := by
      intro π hπ r
      have hms := multiSwitching_bernoulli_le hq1 hM_le
        (fun i term ht => ((hFs_spec π hπ i).1 term ht).1)
        (fun i term ht => ((hFs_spec π hπ i).1 term ht).2) π hp0 hp1 r
      rwa [h128] at hms
    have htree := bernoulliProb_badOnTree_le (a0 := (1 / 4 : ℝ)) (c := (2 : ℝ) ^ q)
      hp0 hple1 (one_le_pow₀ (by norm_num)) (by norm_num) hL hleaf (t + 2 * q + 1)
    have hpow_depth : (1 + 2 * pLayer q j / (1 / 4 : ℝ)) ^ T.depth ≤ 2 * (2 : ℝ) ^ t := by
      cases j with
      | zero =>
        simp only [↓reduceIte] at hTdepth
        rw [hTdepth, pow_zero]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hTdepth
        have hqR : (0 : ℝ) < q := by positivity
        have hratio : 2 * pLayer q (j' + 1) / (1 / 4 : ℝ) ≤ 1 / (8 * (q : ℝ)) := by
          simp only [pLayer]
          field_simp [hqR.ne']
          norm_num
        have hbase : 1 ≤ 1 + 2 * pLayer q (j' + 1) / (1 / 4 : ℝ) := by
          have : 0 ≤ 2 * pLayer q (j' + 1) / (1 / 4 : ℝ) := by positivity
          linarith
        calc
          (1 + 2 * pLayer q (j' + 1) / (1 / 4 : ℝ)) ^ T.depth
            ≤ (1 + 2 * pLayer q (j' + 1) / (1 / 4 : ℝ)) ^ (t + 2 * q) :=
              pow_le_pow_right₀ hbase hTdepth
          _ ≤ (1 + 1 / (8 * (q : ℝ))) ^ (t + 2 * q) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ 2 * (2 : ℝ) ^ t := one_add_inv_pow_le hq
    calc
      bernoulliProb (pLayer q j) (fun ρ₂ =>
          ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂))
        ≤ bernoulliProb (pLayer q j) (BadOnTree T
            (fun π r ρ₂' => r ≤ (commonTree (Fs π) q (compRestriction π ρ₂')).depth)
            (t + 2 * q + 1)) := bernoulliProb_mono hp0 hple1 himp
      _ ≤ (2 : ℝ) ^ q * (1 / 4 : ℝ) ^ (t + 2 * q + 1) *
            (1 + 2 * pLayer q j / (1 / 4 : ℝ)) ^ T.depth := htree
      _ ≤ (2 : ℝ) ^ q * (1 / 4 : ℝ) ^ (t + 2 * q + 1) * (2 * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hpow_depth (by positivity)
      _ ≤ 2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t := by
          have h4 : (1 / 4 : ℝ) ^ (t + 2 * q + 1) =
              (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) ^ 2) ^ q * (1 / 4 : ℝ) := by
            rw [pow_succ, pow_add, pow_mul]
          rw [h4]
          have hcomb1 : (1 / 4 : ℝ) ^ t * (2 : ℝ) ^ t = (1 / 2 : ℝ) ^ t := by
            rw [← mul_pow]; norm_num
          have hcomb2 : (2 : ℝ) ^ q * ((1 / 4 : ℝ) ^ 2) ^ q = (1 / 8 : ℝ) ^ q := by
            rw [← mul_pow]; norm_num
          have hlhs : (2 : ℝ) ^ q * ((1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) ^ 2) ^ q * (1 / 4 : ℝ)) *
              (2 * (2 : ℝ) ^ t) =
              (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t := by
            calc
              _ = ((2 : ℝ) ^ q * ((1 / 4 : ℝ) ^ 2) ^ q) * ((1 / 4 : ℝ) ^ t * (2 : ℝ) ^ t) *
                    (1 / 4 * 2) := by ring
              _ = (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) := by
                    rw [hcomb1, hcomb2]; norm_num
              _ = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t := by ring
          rw [hlhs]
          have hpos : 0 ≤ (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t := by positivity
          linarith
  · -- No AND/OR gates at layer `j + 1`: `GoodLayer` propagates deterministically!
    rw [ite_eq_right hnonempty]
    have hzero : ∀ ρ₂ : PartialAssignment (Fin n),
        GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂) := by
      intro ρ₂
      refine ⟨bindTree (restrictTree ρ₂ T) (fun π => DecisionTree.leaf (compRestriction π ρ₂)),
        hTpath.bind_restrict ρ₂ _ (fun π _ => IsPathTree.leaf _), ?_, ?_⟩
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, bindTree_leaf_depth]
        refine (depth_restrictTree_le ρ₂ T).trans ?_
        cases j
        · simp only [↓reduceIte] at hTdepth; omega
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hTdepth
          exact hTdepth
      · intro π' hπ' k hk
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        obtain ⟨π, hπres, hπ'eq⟩ := memLeaf_bindTree_iff.mp hπ'
        have hπ : MemLeaf π T := memLeaf_restrictTree hπres
        have hπ'r : π' = compRestriction π ρ₂ := (memLeaf_leaf _ _).mp hπ'eq
        subst hπ'r
        have hext : (compRestriction π ρ₂).Extends π := compRestriction_extends_left π ρ₂
        exact shallow_trace_of_forall_ne_not hq (j := j + 1) (fun k' hop' hk' => by
          have hk'le : p.depthsWith andOrCost k' ≤ j := by
            by_contra hgt
            exact hnonempty ⟨k', hop', by omega⟩
          exact ((hTshal π hπ k' hk'le).mono hext).of_le (by cases j <;> simp; omega))
          (.gate k) hk
    rw [bernoulliProb_eq_sum]
    refine (Finset.sum_eq_zero fun ρ₂ hρ₂ =>
      absurd (hzero ρ₂) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hρ₂).2).le

/-- Cumulative multi-layer failure probability after `j` stages. -/
private theorem bernoulliProb_not_goodLayer_le {n g q t : ℕ} (p : Program signature n g)
    (hq : 2 ≤ q) (hg : g ≤ 2 ^ q) (j : ℕ) :
    bernoulliProb (prodLayer q j) (fun ρ => ¬ GoodLayer p j q (t + 2 * q) ρ) ≤
      (nonemptyLayers p j : ℝ) * (2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t) := by
  induction j with
  | zero =>
    have hall : ∀ ρ : PartialAssignment (Fin n), GoodLayer p 0 q (t + 2 * q) ρ := fun ρ =>
      ⟨DecisionTree.leaf ρ, IsPathTree.leaf ρ, by simp, fun π hπ k hk => by
        have hEq : π = ρ := (memLeaf_leaf _ _).mp hπ
        subst π
        simpa using shallow_two_trace_of_wireDepthsWith_eq_zero ρ (.gate k) (Nat.le_zero.mp hk)⟩
    have h0 : bernoulliProb (prodLayer q 0) (fun ρ => ¬ GoodLayer p 0 q (t + 2 * q) ρ) = 0 := by
      rw [bernoulliProb_eq_sum]
      exact Finset.sum_eq_zero fun ρ hρ =>
        absurd (hall ρ) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hρ).2
    rw [h0]
    simp [nonemptyLayers]
  | succ j ih =>
    rw [prodLayer_succ, bernoulliProb_compRestriction]
    have hP0 := prodLayer_nonneg q j
    have hP1 := prodLayer_le_one hq j
    have hp0 := pLayer_nonneg q j
    have hp1 : pLayer q j ≤ 1 := (pLayer_le_half hq j).trans (by norm_num)
    let δ : ℝ := if ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1 then
      2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t else 0
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; split_ifs <;> positivity
    have hsum : ∑ ρ₁ : PartialAssignment (Fin n),
        bernoulliWeight (prodLayer q j) ρ₁ *
          bernoulliProb (pLayer q j) (fun ρ₂ =>
            ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂)) ≤
        bernoulliProb (prodLayer q j) (fun ρ₁ => ¬ GoodLayer p j q (t + 2 * q) ρ₁) + δ := by
      let BadP : PartialAssignment (Fin n) → Prop := fun ρ₁ => ¬ GoodLayer p j q (t + 2 * q) ρ₁
      have hterm : ∀ ρ₁ : PartialAssignment (Fin n),
          bernoulliWeight (prodLayer q j) ρ₁ *
            bernoulliProb (pLayer q j) (fun ρ₂ =>
              ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂)) ≤
          bernoulliWeight (prodLayer q j) ρ₁ *
            ((@ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁) 1 0) + δ) := by
        intro ρ₁
        refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hP0 hP1 ρ₁)
        by_cases hgood : GoodLayer p j q (t + 2 * q) ρ₁
        · have hnb : ¬ BadP ρ₁ := not_not.mpr hgood
          rw [ite_eq_right hnb, zero_add]
          exact goodLayer_step p hq hg j ρ₁ hgood
        · have hb : BadP ρ₁ := hgood
          rw [ite_eq_left hb]
          linarith [bernoulliProb_le_one hp0 hp1
            (fun ρ₂ => ¬ GoodLayer p (j + 1) q (t + 2 * q) (compRestriction ρ₁ ρ₂))]
      calc
        _ ≤ ∑ ρ₁ : PartialAssignment (Fin n),
              bernoulliWeight (prodLayer q j) ρ₁ *
                ((@ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁) 1 0) + δ) :=
            Finset.sum_le_sum fun ρ₁ _ => hterm ρ₁
        _ = (∑ ρ₁ : PartialAssignment (Fin n),
              @ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁)
                (bernoulliWeight (prodLayer q j) ρ₁) 0) +
            (∑ ρ₁ : PartialAssignment (Fin n), bernoulliWeight (prodLayer q j) ρ₁) * δ := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ρ₁ _ => by
              by_cases h : BadP ρ₁
              · rw [ite_eq_left h, ite_eq_left h]; ring
              · rw [ite_eq_right h, ite_eq_right h]; ring
        _ = bernoulliProb (prodLayer q j) BadP + δ := by
            rw [sum_bernoulliWeight, one_mul, bernoulliProb_eq_sum, Finset.sum_filter]
    have hlayer_step : (nonemptyLayers p (j + 1) : ℝ) * (2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t) =
        (nonemptyLayers p j : ℝ) * (2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t) + δ := by
      have hcard : nonemptyLayers p (j + 1) = nonemptyLayers p j +
          if ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1 then 1
          else 0 := by
        simp only [nonemptyLayers, Finset.range_add_one, Finset.filter_insert]
        by_cases hc : ∃ k : Fin g, (p.lines k).op ≠ .not ∧ p.depthsWith andOrCost k = j + 1
        · rw [ite_eq_left hc, ite_eq_left hc, Finset.card_insert_of_notMem]
          simp
        · rw [ite_eq_right hc, ite_eq_right hc, Nat.add_zero]
      rw [hcard]
      dsimp only [δ]
      split_ifs <;> push_cast <;> ring
    linarith

/-- Any wire of AND/OR depth at most `j + 1` in a program whose gates of AND/OR depth at most `j`
are `sIn`-shallow under `π` computes (up to negation) a width-`w` `Nodup` DNF under `π`. -/
private theorem exists_dnf_of_wire_good {n g j sIn w : ℕ} (p : Program signature n g)
    (hs2 : 2 ≤ sIn) (hw1 : 1 ≤ w) (hsw : sIn ≤ w + 1) (π : PartialAssignment (Fin n))
    (hgood : ∀ k : Fin g, p.depthsWith andOrCost k ≤ j →
      Shallow sIn π (fun x => p.eval interpretation x k))
    (wire : Wire n g) (hwire : p.wireDepthsWith andOrCost wire ≤ j + 1) :
    ∃ (D : DNF (Fin n)) (b : Bool),
      (∀ term ∈ D, term.length ≤ w ∧ (term.map Prod.fst).Nodup) ∧
      ∀ y, DNF.eval y D = (p.trace interpretation (π.fill y) wire != b) := by
  refine p.wire_induction (P := fun w₀ => p.wireDepthsWith andOrCost w₀ ≤ j + 1 →
      ∃ (D : DNF (Fin n)) (b : Bool),
        (∀ term ∈ D, term.length ≤ w ∧ (term.map Prod.fst).Nodup) ∧
        ∀ y, DNF.eval y D = (p.trace interpretation (π.fill y) w₀ != b))
    ?_ ?_ wire hwire
  · intro i _
    cases hπi : π i with
    | none =>
      refine ⟨[[(i, true)]], false, fun term ht => ?_, fun y => ?_⟩
      · simp only [List.mem_singleton] at ht; subst ht; simp [hw1]
      · simp [DNF.eval, Term.eval, Program.trace_input, PartialAssignment.fill_of_eq_none hπi]
    | some c =>
      refine ⟨[], c, by simp, fun y => ?_⟩
      simp [DNF.eval, Program.trace_input, PartialAssignment.fill_of_eq_some hπi]
  · intro k ih hk
    by_cases hop : (p.lines k).op = .not
    · have hsub : p.wireDepthsWith andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) ≤ j + 1 :=
        (Nat.le_add_right _ _).trans ((p.wireDepthsWith_lines_add_le andOrCost k _).trans hk)
      obtain ⟨D, b, hD, heval⟩ := ih ⟨0, by simp [hop]⟩ hsub
      refine ⟨D, !b, hD, fun y => ?_⟩
      rw [heval y, p.trace_gate interpretation (π.fill y) k,
        interpretation_of_op_eq_not hop (p.trace interpretation (π.fill y))]
      cases p.trace interpretation (π.fill y) ((p.lines k).wires ⟨0, by simp [hop]⟩) <;>
        cases b <;> rfl
    · have hargs : ∀ a : Fin (p.lines k).op.arity,
          Shallow sIn π fun x => p.trace interpretation x ((p.lines k).wires a) := by
        intro a
        have hlt := p.wireDepthsWith_lines_add_le andOrCost k a
        rw [andOrCost_eq_one_of_ne_not hop] at hlt
        change p.depthsWith andOrCost k ≤ j + 1 at hk
        exact shallow_trace_of_forall_ne_not hs2 (fun k' _ hk' => hgood k' hk') _ (by omega)
      obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_shallow hop hargs
      refine ⟨D, b, fun term ht => ⟨by have := (hD term ht).1; omega, (hD term ht).2⟩, fun y => ?_⟩
      rw [heval y, p.trace_gate interpretation (π.fill y) k]

/-- **Multi-layer `AC0` Bernoulli shallowness bound**: for any Boolean function `f` computed by an
unbounded fan-in circuit `C` of AND/OR depth at most `d ≥ 1` and size at most `s`, with
`q = max 2 (Nat.log 2 (max 2 s) + 1)` and `P = (1 / 512) * (1 / (512 * q)) ^ (d - 1)`,
every `t ≥ 1` satisfies `Pr_{ρ ~ R_P}[DT(f|_ρ) ≥ t] ≤ (1 / 2) * 2 ^ (-t)`. -/
theorem ac0_shallow_bernoulliProb_le {n d s : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1} (hC : C.Computes interpretation (single f))
    (hd1 : 1 ≤ d) (hd : C.depthWith andOrCost ≤ d) (hs : C.size ≤ s) {t : ℕ} (ht : 1 ≤ t) :
    let q := max 2 (Nat.log 2 (max 2 s) + 1)
    let P : ℝ := (1 / 512 : ℝ) * (1 / (512 * (q : ℝ))) ^ (d - 1)
    bernoulliProb P (fun ρ => ¬ Shallow t ρ f) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
  intro q P
  have hq : 2 ≤ q := le_max_left 2 _
  have hCsize : C.size ≤ 2 ^ q := by
    have h1 : max 2 s < 2 ^ (Nat.log 2 (max 2 s) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (max 2 s)
    have h2 : 2 ^ (Nat.log 2 (max 2 s) + 1) ≤ 2 ^ q :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right 2 _)
    exact hs.trans ((le_max_right 2 s).trans (h1.le.trans h2))
  have hPeq : P = prodLayer q d := (prodLayer_eq_formula q hd1).symm
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hPeq, hd_eq, prodLayer_succ, bernoulliProb_compRestriction]
  have hP0 := prodLayer_nonneg q (d - 1)
  have hP1 := prodLayer_le_one hq (d - 1)
  have hp0 := pLayer_nonneg q (d - 1)
  have hp1 := pLayer_le_half hq (d - 1)
  have hple1 : pLayer q (d - 1) ≤ 1 := by linarith
  -- Bound the first `d - 1` stages by `(1 / 8) * (1 / 2) ^ t`.
  have hprev : bernoulliProb (prodLayer q (d - 1))
      (fun ρ₁ => ¬ GoodLayer C.program (d - 1) q (t + 2 * q) ρ₁) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
    have h1 := bernoulliProb_not_goodLayer_le (t := t) C.program hq hCsize (d - 1)
    have hnl : (nonemptyLayers C.program (d - 1) : ℝ) ≤ (2 : ℝ) ^ q := by
      exact_mod_cast (nonemptyLayers_le_gates C.program (d - 1)).trans hCsize
    have h2 : (2 : ℝ) ^ q * (2 * (1 / 8 : ℝ) ^ q) ≤ 1 / 8 := by
      have hcomb : (2 : ℝ) ^ q * (1 / 8 : ℝ) ^ q = (1 / 4 : ℝ) ^ q := by
        rw [← mul_pow]; norm_num
      have hq4 : (1 / 4 : ℝ) ^ q ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      have heq : (2 : ℝ) ^ q * (2 * (1 / 8 : ℝ) ^ q) = 2 * (1 / 4 : ℝ) ^ q := by
        rw [← hcomb]; ring
      rw [heq]; norm_num at hq4; linarith
    calc
      bernoulliProb (prodLayer q (d - 1))
          (fun ρ₁ => ¬ GoodLayer C.program (d - 1) q (t + 2 * q) ρ₁)
        ≤ (nonemptyLayers C.program (d - 1) : ℝ) * (2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t) := h1
      _ ≤ (2 : ℝ) ^ q * (2 * (1 / 8 : ℝ) ^ q * (1 / 2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_right hnl (by positivity)
      _ = ((2 : ℝ) ^ q * (2 * (1 / 8 : ℝ) ^ q)) * (1 / 2 : ℝ) ^ t := by ring
      _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  -- Bound the final top-gate stage given `GoodLayer` at `d - 1` by `(1 / 4) * (1 / 2) ^ t`.
  have hfinal : ∀ ρ₁ : PartialAssignment (Fin n),
      GoodLayer C.program (d - 1) q (t + 2 * q) ρ₁ →
      bernoulliProb (pLayer q (d - 1)) (fun ρ₂ => ¬ Shallow t (compRestriction ρ₁ ρ₂) f) ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
    intro ρ₁ ⟨T, hTpath, hTdepth, hTshal⟩
    let w : ℕ := if d - 1 = 0 then 1 else q
    let sIn : ℕ := if d - 1 = 0 then 2 else q
    have hwire_out : C.program.wireDepthsWith andOrCost (C.outputs 0) ≤ (d - 1) + 1 := by
      have := (C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hd
      omega
    have hf_eq : ∀ x, f x = C.program.trace interpretation x (C.outputs 0) :=
      fun x => (congrFun (hC x) 0).symm
    -- At every leaf `π` of `T`, obtain a width-`w` `Nodup` DNF for `f ∘ π.fill` (up to negation).
    have hexDNF : ∀ π, MemLeaf π T → ∃ (D : DNF (Fin n)) (b : Bool),
        (∀ term ∈ D, term.length ≤ w ∧ (term.map Prod.fst).Nodup) ∧
        ∀ y, DNF.eval y D = (f (π.fill y) != b) := by
      intro π hπ
      obtain ⟨D, b, hD, heval⟩ := exists_dnf_of_wire_good (sIn := sIn) (w := w) C.program
        (by dsimp only [sIn]; split_ifs <;> omega)
        (by dsimp only [w]; split_ifs <;> omega)
        (by dsimp only [sIn, w]; split_ifs <;> omega)
        π (hTshal π hπ) (C.outputs 0) hwire_out
      exact ⟨D, b, hD, fun y => by rw [heval y, hf_eq]⟩
    -- At every `(π, ρ₂)`, pick a minimum-depth decision tree for `f ∘ (compRestriction π ρ₂).fill`.
    let leafTree : PartialAssignment (Fin n) → PartialAssignment (Fin n) →
        DecisionTree (Fin n) Bool := fun π ρ₂ =>
      Classical.choose (DecisionTree.exists_computes_depth_eq_complexity
        (fun x => f ((compRestriction π ρ₂).fill x)))
    have hleafTree_spec (π ρ₂ : PartialAssignment (Fin n)) :
        (leafTree π ρ₂).Computes (fun x => f ((compRestriction π ρ₂).fill x)) ∧
        (leafTree π ρ₂).depth =
          DecisionTree.complexity (fun x => f ((compRestriction π ρ₂).fill x)) :=
      Classical.choose_spec (DecisionTree.exists_computes_depth_eq_complexity
        (fun x => f ((compRestriction π ρ₂).fill x)))
    have himp : ∀ ρ₂ : PartialAssignment (Fin n),
        ¬ Shallow t (compRestriction ρ₁ ρ₂) f →
        BadOnTree T (fun π r ρ₂' => r ≤ (leafTree π ρ₂').depth) t ρ₂ := by
      intro ρ₂ hdeep
      refine depth_bindTree_restrictTree_imp_badOnTree T leafTree ρ₂ t ?_
      have hcomp : (bindTree (restrictTree ρ₂ T) (fun π => leafTree π ρ₂)).Computes
          (fun x => f ((compRestriction ρ₁ ρ₂).fill x)) := by
        intro x
        rw [eval_bindTree, eval_restrictTree, (hleafTree_spec _ ρ₂).1 x]
        dsimp only
        rw [compRestriction_fill, hTpath.fill_eval (ρ₂.fill x), ← compRestriction_fill]
      exact (not_lt.mp hdeep).trans (DecisionTree.complexity_le_depth hcomp)
    have hL : LeafIndep ρ₁.support T (fun π r ρ₂ => r ≤ (leafTree π ρ₂).depth) := by
      have h1 := hTpath.leafIndep (fun _ r θ => r ≤ DecisionTree.complexity fun x => f (θ.fill x))
      have hsame : (fun π r ρ₂ => r ≤ (leafTree π ρ₂).depth) =
          (fun π r ρ₂ =>
            r ≤ DecisionTree.complexity fun x => f ((compRestriction π ρ₂).fill x)) := by
        funext π r ρ₂; rw [(hleafTree_spec π ρ₂).2]
      rwa [hsame]
    have h16 : 16 * pLayer q (d - 1) * (w : ℝ) = 1 / 32 := by
      cases hd0 : d - 1 with
      | zero => simp [pLayer, w, hd0]; norm_num
      | succ k =>
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        simp only [pLayer, w, hd0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        field_simp [hq0]; ring
    have hleaf : ∀ π, MemLeaf π T → ∀ r,
        bernoulliProb (pLayer q (d - 1)) (fun ρ₂ => r ≤ (leafTree π ρ₂).depth) ≤
          1 * (1 / 32 : ℝ) ^ r := by
      intro π hπ r
      rw [one_mul]
      obtain ⟨D, b, hD, heval⟩ := hexDNF π hπ
      have hsw := hastad_switching_compRestriction_le (fun term ht => (hD term ht).1)
        (fun term ht => (hD term ht).2) π hp0 hp1 r
      rw [h16] at hsw
      refine (bernoulliProb_mono hp0 hple1 fun ρ₂ hr => ?_).trans hsw
      rw [(hleafTree_spec π ρ₂).2] at hr
      have hfeq : (fun x => DNF.eval ((compRestriction π ρ₂).fill x) D) =
          (· != b) ∘ fun x => f ((compRestriction π ρ₂).fill x) := by
        funext x
        have h1 := heval ((compRestriction π ρ₂).fill x)
        rwa [PartialAssignment.fill_fill_of_extends (compRestriction_extends_left π ρ₂)] at h1
      rw [hfeq, complexity_comp_of_injective (by cases b <;> decide)]
      exact hr
    have htree := bernoulliProb_badOnTree_le (a0 := (1 / 32 : ℝ)) (c := 1)
      hp0 hple1 le_rfl (by norm_num) hL hleaf t
    have hpow_depth : (1 + 2 * pLayer q (d - 1) / (1 / 32 : ℝ)) ^ T.depth ≤ 2 * (2 : ℝ) ^ t := by
      cases hd0 : d - 1 with
      | zero =>
        simp only [hd0, ↓reduceIte] at hTdepth
        rw [hTdepth, pow_zero]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
        linarith
      | succ k =>
        simp only [hd0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hTdepth
        have hqR : (0 : ℝ) < q := by positivity
        have hratio : 2 * pLayer q (k + 1) / (1 / 32 : ℝ) = 1 / (8 * (q : ℝ)) := by
          simp only [pLayer]
          field_simp [hqR.ne']
          ring
        rw [hratio]
        have h1ge : 1 ≤ 1 + 1 / (8 * (q : ℝ)) := by
          have : 0 ≤ 1 / (8 * (q : ℝ)) := by positivity
          linarith
        exact (pow_le_pow_right₀ h1ge hTdepth).trans (one_add_inv_pow_le hq)
    calc
      bernoulliProb (pLayer q (d - 1)) (fun ρ₂ => ¬ Shallow t (compRestriction ρ₁ ρ₂) f)
        ≤ bernoulliProb (pLayer q (d - 1))
            (BadOnTree T (fun π r ρ₂' => r ≤ (leafTree π ρ₂').depth) t) :=
          bernoulliProb_mono hp0 hple1 himp
      _ ≤ 1 * (1 / 32 : ℝ) ^ t * (1 + 2 * pLayer q (d - 1) / (1 / 32 : ℝ)) ^ T.depth := htree
      _ ≤ 1 * (1 / 32 : ℝ) ^ t * (2 * (2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left hpow_depth (by positivity)
      _ = 2 * (1 / 16 : ℝ) ^ t := by
          rw [one_mul]
          calc
            (1 / 32 : ℝ) ^ t * (2 * (2 : ℝ) ^ t) = 2 * ((1 / 32 : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
            _ = 2 * (1 / 16 : ℝ) ^ t := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
          have h16_eq : (1 / 16 : ℝ) ^ t = (1 / 8 : ℝ) ^ t * (1 / 2 : ℝ) ^ t := by
            rw [← mul_pow]; norm_num
          have h8_le : (1 / 8 : ℝ) ^ t ≤ 1 / 8 := by
            calc
              (1 / 8 : ℝ) ^ t ≤ (1 / 8 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
              _ = 1 / 8 := pow_one _
          rw [h16_eq]
          have hpos : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
          nlinarith
  -- Combine `hprev` and `hfinal` across all `ρ₁`.
  let BadP : PartialAssignment (Fin n) → Prop :=
    fun ρ₁ => ¬ GoodLayer C.program (d - 1) q (t + 2 * q) ρ₁
  have hterm : ∀ ρ₁ : PartialAssignment (Fin n),
      bernoulliWeight (prodLayer q (d - 1)) ρ₁ *
        bernoulliProb (pLayer q (d - 1)) (fun ρ₂ => ¬ Shallow t (compRestriction ρ₁ ρ₂) f) ≤
      bernoulliWeight (prodLayer q (d - 1)) ρ₁ *
        ((@ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁) 1 0) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t) := by
    intro ρ₁
    refine mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_nonneg hP0 hP1 ρ₁)
    by_cases hg : GoodLayer C.program (d - 1) q (t + 2 * q) ρ₁
    · have hnb : ¬ BadP ρ₁ := not_not.mpr hg
      rw [ite_eq_right hnb, zero_add]
      exact hfinal ρ₁ hg
    · have hb : BadP ρ₁ := hg
      rw [ite_eq_left hb]
      have h1 := bernoulliProb_le_one hp0 hple1
        (fun ρ₂ => ¬ Shallow t (compRestriction ρ₁ ρ₂) f)
      have h2 : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
      linarith
  calc
    ∑ ρ₁ : PartialAssignment (Fin n),
        bernoulliWeight (prodLayer q (d - 1)) ρ₁ *
          bernoulliProb (pLayer q (d - 1)) (fun ρ₂ => ¬ Shallow t (compRestriction ρ₁ ρ₂) f)
      ≤ ∑ ρ₁ : PartialAssignment (Fin n),
          bernoulliWeight (prodLayer q (d - 1)) ρ₁ *
            ((@ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁) 1 0) +
              (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t) := Finset.sum_le_sum fun ρ₁ _ => hterm ρ₁
    _ = bernoulliProb (prodLayer q (d - 1)) BadP + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have hsplit : ∑ ρ₁ : PartialAssignment (Fin n),
            bernoulliWeight (prodLayer q (d - 1)) ρ₁ *
              ((@ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁) 1 0) +
                (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t) =
            (∑ ρ₁ : PartialAssignment (Fin n),
              @ite ℝ (BadP ρ₁) (Classical.decPred BadP ρ₁)
                (bernoulliWeight (prodLayer q (d - 1)) ρ₁) 0) +
            (∑ ρ₁ : PartialAssignment (Fin n), bernoulliWeight (prodLayer q (d - 1)) ρ₁) *
              ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ₁ _ => by
            by_cases h : BadP ρ₁
            · rw [ite_eq_left h, ite_eq_left h]; ring
            · rw [ite_eq_right h, ite_eq_right h]; ring
        rw [hsplit, sum_bernoulliWeight, one_mul, bernoulliProb_eq_sum, Finset.sum_filter]
    _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t := by linarith
    _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
        linarith

/-! ### Bernoulli-to-Fourier-tail conversion via Chebyshev's inequality -/

/-- Binomial weight `p ^ |J| * (1 - p) ^ (n - |J|)` of a subset `J ⊆ Fin n`. -/
private def binomWeight {n : ℕ} (p : ℝ) (J : Finset (Fin n)) : ℝ :=
  p ^ #J * (1 - p) ^ (n - #J)

private theorem binomWeight_eq_prod {n : ℕ} (p : ℝ) (J : Finset (Fin n)) :
    binomWeight p J = ∏ i : Fin n, if i ∈ J then p else 1 - p := by
  rw [binomWeight, ← Finset.prod_mul_prod_compl J]
  have h1 : ∏ i ∈ J, (if i ∈ J then p else 1 - p) = p ^ #J := by
    calc
      ∏ i ∈ J, (if i ∈ J then p else 1 - p) = ∏ _i ∈ J, p :=
        Finset.prod_congr rfl fun i hi => by simp [hi]
      _ = p ^ #J := Finset.prod_const p
  have h2 : ∏ i ∈ Jᶜ, (if i ∈ J then p else 1 - p) = (1 - p) ^ (n - #J) := by
    calc
      ∏ i ∈ Jᶜ, (if i ∈ J then p else 1 - p) = ∏ _i ∈ Jᶜ, (1 - p) :=
        Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
      _ = (1 - p) ^ #Jᶜ := Finset.prod_const _
      _ = (1 - p) ^ (n - #J) := by rw [Finset.card_compl, Fintype.card_fin]
  rw [h1, h2]

private theorem sum_binomWeight_mul_prod_centered {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    ∑ J : Finset (Fin n), binomWeight p J *
        (∏ i ∈ A, ((if i ∈ J then (1 : ℝ) else 0) - p)) =
      if A = ∅ then 1 else 0 := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun J i => decide (i ∈ J)
      invFun := fun b => Finset.univ.filter fun i => b i = true
      left_inv := fun J => by ext i; simp
      right_inv := fun b => by funext i; simp }
  rw [← e.symm.sum_comp]
  have hterm (b : Fin n → Bool) :
      binomWeight p (e.symm b) * (∏ i ∈ A, ((if i ∈ e.symm b then (1 : ℝ) else 0) - p)) =
      ∏ i : Fin n, (if b i then p else 1 - p) *
        (if i ∈ A then ((if b i then (1 : ℝ) else 0) - p) else 1) := by
    rw [binomWeight_eq_prod, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by simp [e]
    · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hfil : Finset.univ.filter (· ∈ A) = A := by ext i; simp
      rw [hfil]
      exact Finset.prod_congr rfl fun i _ => by simp [e]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun (i : Fin n) (b : Bool) =>
    (if b = true then p else 1 - p) *
      (if i ∈ A then ((if b = true then (1 : ℝ) else 0) - p) else 1))]
  have hcoord (i : Fin n) :
      ∑ b : Bool, (if b = true then p else 1 - p) *
        (if i ∈ A then ((if b = true then (1 : ℝ) else 0) - p) else 1) =
      if i ∈ A then 0 else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ A
    · simp [hi]; ring
    · simp [hi]
  simp_rw [hcoord]
  by_cases hA : A = ∅
  · subst hA; simp
  · rw [ite_eq_right hA]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem sum_binomWeight {n : ℕ} (p : ℝ) :
    ∑ J : Finset (Fin n), binomWeight p J = 1 := by
  simpa using sum_binomWeight_mul_prod_centered (n := n) p ∅

/-- Chebyshev lower bound for binomial intersection size: if `0 < p ≤ 1`, `k ≤ #U`, and
`8 ≤ k * p`, then `Pr_{J ~ Bin(n, p)}[⌊k * p / 2⌋ ≤ #(U ∩ J)] ≥ 1 / 2`. -/
private theorem half_le_sum_binomWeight_inter {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) (hU : k ≤ #U) (hkp : 8 ≤ (k : ℝ) * p) :
    (1 / 2 : ℝ) ≤ ∑ J : Finset (Fin n) with ⌊(k : ℝ) * p / 2⌋₊ ≤ #(U ∩ J), binomWeight p J := by
  let t := ⌊(k : ℝ) * p / 2⌋₊
  have hbw0 (J : Finset (Fin n)) : 0 ≤ binomWeight p J := by
    rw [binomWeight]
    have h1p : 0 ≤ 1 - p := by linarith
    exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg h1p _)
  -- Compute exact variance `E[(#(U ∩ J) - #U * p)^2] = #U * p * (1 - p)`.
  have hvar : ∑ J : Finset (Fin n), binomWeight p J * ((#(U ∩ J) : ℝ) - (#U : ℝ) * p) ^ 2 =
      (#U : ℝ) * p * (1 - p) := by
    have hdiff (J : Finset (Fin n)) :
        (#(U ∩ J) : ℝ) - (#U : ℝ) * p = ∑ i ∈ U, ((if i ∈ J then (1 : ℝ) else 0) - p) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
      congr 1
    simp_rw [hdiff, sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (i : Fin n) (hi : i ∈ U) :
        ∑ J : Finset (Fin n), ∑ j ∈ U,
          binomWeight p J * (((if i ∈ J then (1 : ℝ) else 0) - p) *
            ((if j ∈ J then (1 : ℝ) else 0) - p)) =
        p * (1 - p) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · -- Diagonal term `j = i`: `E[(1_{i ∈ J} - p)^2] = p * (1 - p)`.
        have hsq (J : Finset (Fin n)) :
            ((if i ∈ J then (1 : ℝ) else 0) - p) * ((if i ∈ J then (1 : ℝ) else 0) - p) =
            (1 - 2 * p) * ((if i ∈ J then (1 : ℝ) else 0) - p) + p * (1 - p) := by
          by_cases h : i ∈ J <;> simp [h] <;> ring
        simp_rw [hsq, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ J : Finset (Fin n), binomWeight p J *
            ((1 - 2 * p) * ((if i ∈ J then (1 : ℝ) else 0) - p)) = 0 := by
          have := sum_binomWeight_mul_prod_centered p ({i} : Finset (Fin n))
          simp only [Finset.prod_singleton, Finset.singleton_ne_empty, ↓reduceIte] at this
          calc
            _ = (1 - 2 * p) * ∑ J : Finset (Fin n),
                  binomWeight p J * ((if i ∈ J then (1 : ℝ) else 0) - p) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by ring
            _ = 0 := by rw [this, mul_zero]
        rw [h1, zero_add, ← Finset.sum_mul, sum_binomWeight, one_mul]
      · intro j _ hji
        have hpair := sum_binomWeight_mul_prod_centered p ({i, j} : Finset (Fin n))
        have hne : ({i, j} : Finset (Fin n)) ≠ ∅ := Finset.insert_ne_empty _ _
        rw [ite_eq_right hne] at hpair
        have hprod (J : Finset (Fin n)) :
            ∏ a ∈ ({i, j} : Finset (Fin n)), ((if a ∈ J then (1 : ℝ) else 0) - p) =
            ((if i ∈ J then (1 : ℝ) else 0) - p) * ((if j ∈ J then (1 : ℝ) else 0) - p) := by
          rw [Finset.prod_pair (Ne.symm hji)]
        simpa [hprod] using hpair
      · intro hni; exact absurd hi hni
    calc
      ∑ i ∈ U, ∑ J : Finset (Fin n), ∑ j ∈ U,
          binomWeight p J * (((if i ∈ J then (1 : ℝ) else 0) - p) *
            ((if j ∈ J then (1 : ℝ) else 0) - p))
        = ∑ _i ∈ U, p * (1 - p) := Finset.sum_congr rfl hinner
      _ = (#U : ℝ) * p * (1 - p) := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Apply Chebyshev's inequality to `{J | #(U ∩ J) < t}`.
  have hUp : 8 ≤ (#U : ℝ) * p := by
    have hkU : (k : ℝ) ≤ (#U : ℝ) := by exact_mod_cast hU
    nlinarith
  have hbad_le : ∑ J : Finset (Fin n) with #(U ∩ J) < t, binomWeight p J ≤ 1 / 2 := by
    have hcheb : ((#U : ℝ) * p / 2) ^ 2 *
        (∑ J : Finset (Fin n) with #(U ∩ J) < t, binomWeight p J) ≤ (#U : ℝ) * p * (1 - p) := by
      rw [← hvar, Finset.mul_sum]
      refine (Finset.sum_le_sum fun J hJ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun J _ _ => mul_nonneg (hbw0 J) (sq_nonneg _))
      have hlt : #(U ∩ J) < t := (Finset.mem_filter.mp hJ).2
      have hle : (#(U ∩ J) : ℝ) ≤ (#U : ℝ) * p / 2 := by
        have h1 : (#(U ∩ J) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hlt.le
        have h2 : (t : ℝ) ≤ (k : ℝ) * p / 2 := Nat.floor_le (by positivity)
        have h3 : (k : ℝ) * p / 2 ≤ (#U : ℝ) * p / 2 := by
          have : (k : ℝ) ≤ (#U : ℝ) := by exact_mod_cast hU
          nlinarith
        linarith
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hbw0 J)
      have hgap : (#U : ℝ) * p / 2 ≤ (#U : ℝ) * p - (#(U ∩ J) : ℝ) := by linarith
      have hsq : ((#U : ℝ) * p / 2) ^ 2 ≤ ((#U : ℝ) * p - (#(U ∩ J) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hgap 2
      linarith [show ((#(U ∩ J) : ℝ) - (#U : ℝ) * p) ^ 2 =
        ((#U : ℝ) * p - (#(U ∩ J) : ℝ)) ^ 2 by ring]
    have hvar_le : (#U : ℝ) * p * (1 - p) ≤ (#U : ℝ) * p := by nlinarith
    have hpos : (0 : ℝ) < (#U : ℝ) * p := by linarith
    nlinarith [hcheb, hvar_le, hUp]
  have hpart : (∑ J : Finset (Fin n) with t ≤ #(U ∩ J), binomWeight p J) +
      (∑ J : Finset (Fin n) with #(U ∩ J) < t, binomWeight p J) = 1 := by
    rw [← sum_binomWeight (n := n) p, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun J : Finset (Fin n) => t ≤ #(U ∩ J))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J; simp [not_le]
  linarith

/-- Express a Bernoulli expectation over `PartialAssignment (Fin n)` via subset binomial weights
and uniform fixed bits `outside J z`. -/
private theorem bernoulliExpect_eq_sum_binomWeight {n : ℕ} (p : ℝ)
    (g : PartialAssignment (Fin n) → ℝ) :
    bernoulliExpect p g =
      ∑ J : Finset (Fin n), binomWeight p J *
        (𝔼 z : BitString n, g (PartialAssignment.outside J z)) := by
  have hrhs (J : Finset (Fin n)) :
      binomWeight p J * (𝔼 z : BitString n, g (PartialAssignment.outside J z)) =
      ∑ ρ : PartialAssignment (Fin n) with ρ.free = J, bernoulliWeight p ρ * g ρ := by
    rw [Finset.expect_eq_sum_div_card]
    have hcard : (Finset.univ : Finset (BitString n)).card = 2 ^ n := by simp
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : BitString n => PartialAssignment.outside J z)
      (t := Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ρ.free = J)
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, PartialAssignment.free_outside J z⟩)]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hfree : ρ.free = J := (Finset.mem_filter.mp hρ).2
    have hfib : ∑ z ∈ Finset.univ.filter (fun z : BitString n => PartialAssignment.outside J z = ρ),
        g (PartialAssignment.outside J z) =
        ((2 : ℝ) ^ #J) * g ρ := by
      have hconst : ∑ z ∈ Finset.univ.filter
          (fun z : BitString n => PartialAssignment.outside J z = ρ),
          g (PartialAssignment.outside J z) =
          ∑ _z ∈ Finset.univ.filter
            (fun z : BitString n => PartialAssignment.outside J z = ρ), g ρ :=
        Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcnt := PartialAssignment.card_filter_outside_eq ρ
      rw [hfree] at hcnt
      congr 1
      exact_mod_cast hcnt
    rw [hfib, bernoulliWeight_eq_pow, hfree, Fintype.card_fin, binomWeight]
    have hJn : #J ≤ n := by simpa using Finset.card_le_univ J
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ #J * (2 : ℝ) ^ (n - #J) := by
      rw [← pow_add, Nat.add_sub_cancel' hJn]
    rw [h2, div_pow]
    field_simp
  simp_rw [hrhs]
  rw [bernoulliExpect_eq_sum]
  exact (Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => ρ.free)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun ρ => bernoulliWeight p ρ * g ρ)).symm

/-- **Bernoulli shallowness implies exponential Fourier tail decay**: if `0 < P ≤ 1` and
`Pr_{ρ ~ R_P}[DT(f|_ρ) ≥ t] ≤ (1 / 2) * 2 ^ (-t)` for all `t ≥ 1`, then for every `k : ℕ`,
`W^{≥ k}[f] ≤ 2 * exp(-k * P / 16)`. -/
theorem fourierTail_le_of_bernoulliProb_shallow {n k : ℕ} {f : BooleanFunction n} {P : ℝ}
    (hP0 : 0 < P) (hP1 : P ≤ 1)
    (hshal : ∀ t : ℕ, 1 ≤ t → bernoulliProb P (fun ρ => ¬ Shallow t ρ f) ≤ (1 / 2) * (1 / 2) ^ t) :
    fourierTail k (fun x => signVal (f x)) ≤ 2 * Real.exp (-(k : ℝ) * P / 16) := by
  by_cases hkp : 8 ≤ (k : ℝ) * P
  · let t := ⌊(k : ℝ) * P / 2⌋₊
    have ht1 : 1 ≤ t := Nat.le_floor (by linarith)
    -- Step 1: relate Fourier weight under `R_P` to `bernoulliProb P (¬ Shallow t ρ f)`.
    have hstep1 : ∑ U : Finset (Fin n),
        fourierCoeff (fun x => signVal (f x)) U ^ 2 *
          (∑ J : Finset (Fin n) with t ≤ #(U ∩ J), binomWeight P J) ≤
        bernoulliProb P (fun ρ => ¬ Shallow t ρ f) := by
      let g : PartialAssignment (Fin n) → ℝ := fun ρ =>
        ∑ S : Finset (Fin n) with t ≤ #S,
          fourierCoeff (fun x => signVal (f (ρ.fill x))) S ^ 2
      have hgle : ∀ ρ : PartialAssignment (Fin n), g ρ ≤ if Shallow t ρ f then 0 else 1 := by
        intro ρ
        by_cases hsh : Shallow t ρ f
        · rw [ite_eq_left hsh]
          obtain ⟨T, hTeval, hTd⟩ := hsh.exists_tree
          have hfun : (fun x => signVal (f (ρ.fill x))) = fun x => signVal (T.eval x) :=
            funext fun x => by rw [hTeval]
          refine (Finset.sum_eq_zero fun S hS => ?_).le
          have hSt : t ≤ #S := (Finset.mem_filter.mp hS).2
          simp [hfun, DecisionTree.fourierCoeff_eq_zero_of_depth_lt signVal T (hTd.trans_le hSt)]
        · rw [ite_eq_right hsh]
          rw [← sum_fourierCoeff_sq_signVal (fun x => f (ρ.fill x))]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      have hexp_le : bernoulliExpect P g ≤ bernoulliProb P (fun ρ => ¬ Shallow t ρ f) := by
        classical
        rw [bernoulliExpect_eq_sum, bernoulliProb_eq_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hgle ρ) (bernoulliWeight_nonneg hP0.le hP1 ρ)
        by_cases hsh : Shallow t ρ f <;> simp [hsh] at h1 ⊢ <;> linarith
      have hexp_eq : bernoulliExpect P g =
          ∑ U : Finset (Fin n), fourierCoeff (fun x => signVal (f x)) U ^ 2 *
            (∑ J : Finset (Fin n) with t ≤ #(U ∩ J), binomWeight P J) := by
        rw [bernoulliExpect_eq_sum_binomWeight]
        have hinner (J : Finset (Fin n)) :
            (𝔼 z : BitString n, g (PartialAssignment.outside J z)) =
            ∑ U : Finset (Fin n) with t ≤ #(U ∩ J),
              fourierCoeff (fun x => signVal (f x)) U ^ 2 := by
          simpa [g, PartialAssignment.fill_outside] using
            BitString.expect_sum_fourierCoeff_piecewise_sq (fun x => signVal (f x)) J t
        simp_rw [hinner, Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
      rwa [← hexp_eq]
    -- Step 2: Chebyshev gives `1 / 2 ≤ ∑_{t ≤ |U ∩ J|} binomWeight P J` for every `|U| ≥ k`.
    have hstep2 : (1 / 2 : ℝ) * fourierTail k (fun x => signVal (f x)) ≤
        bernoulliProb P (fun ρ => ¬ Shallow t ρ f) := by
      refine le_trans ?_ hstep1
      rw [fourierTail_eq_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun U hU => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U _ _ =>
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun J _ => by
            rw [binomWeight]
            have h1P : 0 ≤ 1 - P := by linarith
            exact mul_nonneg (pow_nonneg hP0.le _) (pow_nonneg h1P _)))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (half_le_sum_binomWeight_inter hP0 hP1 U (Finset.mem_filter.mp hU).2 hkp) (sq_nonneg _)
    -- Step 3: convert `(1 / 2) ^ t` to `2 * exp(-k * P / 16)`.
    have htail : fourierTail k (fun x => signVal (f x)) ≤ (1 / 2 : ℝ) ^ t := by
      linarith [hstep2, hshal t ht1]
    have hexp : (1 / 2 : ℝ) ^ t ≤ 2 * Real.exp (-(k : ℝ) * P / 16) := by
      have ht_gt : (k : ℝ) * P / 2 - 1 < (t : ℝ) := by
        have := Nat.lt_floor_add_one ((k : ℝ) * P / 2)
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2t : (1 / 2 : ℝ) ^ t = Real.exp (-(t : ℝ) * Real.log 2) := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
      have h2exp : 2 * Real.exp (-(k : ℝ) * P / 16) =
          Real.exp (Real.log 2 + (-(k : ℝ) * P / 16)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h2t, h2exp]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (-(t : ℝ)) * Real.log 2 ≤ (-((k : ℝ) * P / 2) + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (-((k : ℝ) * P / 2)) * Real.log 2 ≤ -(k : ℝ) * P / 16 := by nlinarith
      linarith
    exact htail.trans hexp
  · -- Small regime `k * P < 8`: `2 * exp(-k * P / 16) > 2 * exp(-1/2) > 1 ≥ W^{≥ k}[f]`.
    push Not at hkp
    have htail1 : fourierTail k (fun x => signVal (f x)) ≤ 1 := by
      rw [fourierTail_eq_sum, ← sum_fourierCoeff_sq_signVal f]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _
    have hexp_gt : (1 : ℝ) ≤ 2 * Real.exp (-(k : ℝ) * P / 16) := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(k : ℝ) * P / 16) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        conv_lhs => rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    exact htail1.trans hexp_gt

/-! ### Tal (2017) Theorem 1.1, Corollary 2 (`cor:afq-gac`), and Intro Theorem -/

/-- **Tal (2017) Theorem 1.1 (`tal_fourier_tail_bound`)**: for any Boolean function `f` computed by
an unbounded fan-in `AC0` circuit `C` of AND/OR depth at most `d` and size at most `s`, every
`k : ℕ` satisfies `W^{≥ k}[f] ≤ 2 * exp(-k / (8192 * (1536 * log (max 2 s)) ^ (d - 1)))`. -/
theorem tal_fourier_tail_bound {n d s : ℕ} {f : BooleanFunction n}
    {C : Circuit signature n 1} (hC : C.Computes interpretation (single f))
    (hd : C.depthWith andOrCost ≤ d) (hs : C.size ≤ s) (k : ℕ) :
    fourierTail k (fun x => signVal (f x)) ≤
      2 * Real.exp (-(k : ℝ) / (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1))) := by
  have hm2 : (2 : ℝ) ≤ ((max 2 s : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 s
  have hlog_pos : 0 < Real.log ((max 2 s : ℕ) : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hm2)
  rcases eq_or_ne d 0 with rfl | hd0
  · -- Depth `0`: `f` is a literal (`DT ≤ 1`), so `W^{≥ k}[f] = 0` for `k ≥ 2`.
    simp only [Nat.zero_sub, pow_zero, mul_one]
    by_cases hk2 : 2 ≤ k
    · have hsh : Shallow 2 PartialAssignment.empty f := by
        have hf_eq : f = fun x => C.program.trace interpretation x (C.outputs 0) :=
          funext fun x => (congrFun (hC x) 0).symm
        have h0 : C.program.wireDepthsWith andOrCost (C.outputs 0) = 0 :=
          Nat.le_zero.mp ((C.wireDepthsWith_outputs_le_depthWith andOrCost 0).trans hd)
        simpa [hf_eq] using shallow_two_trace_of_wireDepthsWith_eq_zero PartialAssignment.empty
          (C.outputs 0) h0
      obtain ⟨T, hTeval, hTd⟩ := hsh.exists_tree
      have hfun : (fun x => signVal (f x)) = fun x => signVal (T.eval x) :=
        funext fun x => by simpa using congrArg signVal (hTeval x).symm
      have hzero : fourierTail k (fun x => signVal (f x)) = 0 := by
        rw [fourierTail_eq_sum]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSk : k ≤ #S := (Finset.mem_filter.mp hS).2
        simp [hfun, DecisionTree.fourierCoeff_eq_zero_of_depth_lt signVal T (S := S) (by omega)]
      rw [hzero]
      positivity
    · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      have htail1 : fourierTail k (fun x => signVal (f x)) ≤ 1 := by
        rw [fourierTail_eq_sum, ← sum_fourierCoeff_sq_signVal f]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => sq_nonneg _
      have hexp1 : (1 : ℝ) ≤ 2 * Real.exp (-(k : ℝ) / 8192) := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(k : ℝ) / 8192) := by
          rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
          exact Real.exp_le_exp.mpr (by linarith)
        linarith
      exact htail1.trans hexp1
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let q := max 2 (Nat.log 2 (max 2 s) + 1)
    let P : ℝ := (1 / 512 : ℝ) * (1 / (512 * (q : ℝ))) ^ (d - 1)
    have hq2 : 2 ≤ q := le_max_left 2 _
    have hP0 : 0 < P := by
      have : (0 : ℝ) < (q : ℝ) := by positivity
      dsimp only [P]; positivity
    have hP1 : P ≤ 1 := by
      dsimp only [P]
      rw [← prodLayer_eq_formula q hd1]
      exact prodLayer_le_one hq2 d
    have hshal : ∀ t : ℕ, 1 ≤ t →
        bernoulliProb P (fun ρ => ¬ Shallow t ρ f) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t :=
      fun _ ht => ac0_shallow_bernoulliProb_le hC hd1 hd hs ht
    have hbase := fourierTail_le_of_bernoulliProb_shallow (k := k) hP0 hP1 hshal
    refine hbase.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    -- Show `1 / (8192 * (1536 * log (max 2 s)) ^ (d - 1)) ≤ P / 16`.
    have hq_le : (512 : ℝ) * (q : ℝ) ≤ 1536 * Real.log ((max 2 s : ℕ) : ℝ) := by
      linarith [qParam_le_three_log s]
    have hpow_le : ((512 : ℝ) * (q : ℝ)) ^ (d - 1) ≤
        (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hq_le (d - 1)
    have hdenom : 8192 * ((512 : ℝ) * (q : ℝ)) ^ (d - 1) ≤
        8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    have hPdiv : P / 16 = 1 / (8192 * ((512 : ℝ) * (q : ℝ)) ^ (d - 1)) := by
      dsimp only [P]
      rw [one_div_pow]
      have hne : ((512 : ℝ) * (q : ℝ)) ^ (d - 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hinv : 1 / (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1)) ≤ P / 16 := by
      rw [hPdiv]
      exact one_div_le_one_div_of_le (by positivity) hdenom
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (k : ℝ) * (1 / (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1))) ≤
        (k : ℝ) * (P / 16) := mul_le_mul_of_nonneg_left hinv hk0
    linarith [show -(k : ℝ) * P / 16 = -((k : ℝ) * (P / 16)) by ring,
      show -(k : ℝ) / (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1)) =
        -((k : ℝ) * (1 / (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1)))) by ring]

/-- **Corollary 2 (`cor:afq-gac`, `main.tex:347-351`)**: if `U` is a depth-`t` ancilla-free `QNC0`
circuit on `n` qubits and `f : {0,1}^n → {0,1}` is computed by an `AC0` circuit of depth at most
`d` and size at most `s`, then
`|E_x[⟨U† M_{signVal ∘ f} U⟩_x · Par_n(x)]| ≤`
`√2 · exp(-n / (2^{t+1} · C₀ · (C₁ log max 2 s)^{d-1}))`
with explicit universal constants `C₀ = 8192` and `C₁ = 1536`. -/
theorem ancilla_free_ac0_correlation_bound {n t d s : ℕ} (f : BooleanFunction n)
    (C : LayeredQCircuit n) (hCt : C.depth ≤ t)
    (A : Circuit signature n 1) (hA : A.Computes interpretation (single f))
    (hAd : A.depth ≤ d) (hAs : A.size ≤ s) :
    |unitaryParityCorr C.matrix (fun x => signVal (f x))| ≤
      Real.sqrt 2 * Real.exp (-(n : ℝ) /
        ((2 : ℝ) ^ (t + 1) * (8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1)))) := by
  have h1 := ancilla_free_abs_correlation_bound (fun x => signVal (f x)) C
  let k := ⌈(n : ℝ) / (2 : ℝ) ^ C.depth⌉₊
  have htail_eq : fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) (fun x => signVal (f x)) =
      fourierTail k (fun x => signVal (f x)) := by
    rw [fourierTailReal_eq_sum, fourierTail_eq_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, k, Nat.ceil_le]
  have htal := tal_fourier_tail_bound hA
    ((A.depthWith_le_depth andOrCost_le_one).trans hAd) hAs k
  have hk_ge : (n : ℝ) / (2 : ℝ) ^ t ≤ (k : ℝ) := by
    have hpow : (2 : ℝ) ^ C.depth ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hCt
    have hdiv : (n : ℝ) / (2 : ℝ) ^ t ≤ (n : ℝ) / (2 : ℝ) ^ C.depth :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hpow
    exact hdiv.trans (Nat.le_ceil _)
  have hm2 : (2 : ℝ) ≤ ((max 2 s : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 s
  have hlog_pos : 0 < Real.log ((max 2 s : ℕ) : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hm2)
  let D : ℝ := 8192 * (1536 * Real.log ((max 2 s : ℕ) : ℝ)) ^ (d - 1)
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have htail_le : fourierTail k (fun x => signVal (f x)) ≤
      2 * Real.exp (-(n : ℝ) / ((2 : ℝ) ^ t * D)) := by
    refine htal.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [show -(n : ℝ) / ((2 : ℝ) ^ t * D) = -((n : ℝ) / (2 : ℝ) ^ t) / D by
      field_simp [hDpos.ne']]
    exact div_le_div_of_nonneg_right (neg_le_neg hk_ge) hDpos.le
  calc
    |unitaryParityCorr C.matrix (fun x => signVal (f x))|
      ≤ Real.sqrt (fourierTailReal ((n : ℝ) / (2 : ℝ) ^ C.depth) (fun x => signVal (f x))) := h1
    _ = Real.sqrt (fourierTail k (fun x => signVal (f x))) := by rw [htail_eq]
    _ ≤ Real.sqrt (2 * Real.exp (-(n : ℝ) / ((2 : ℝ) ^ t * D))) := Real.sqrt_le_sqrt htail_le
    _ = Real.sqrt 2 * Real.sqrt (Real.exp (-(n : ℝ) / ((2 : ℝ) ^ t * D))) :=
        Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * Real.exp (-(n : ℝ) / ((2 : ℝ) ^ (t + 1) * D)) := by
        congr 1
        rw [← Real.exp_half]
        congr 1
        rw [pow_succ]
        field_simp [hDpos.ne']

/-- **Intro Theorem (`thm:ancilla-free-intro`, `main.tex:191-195`)**: for any constant depths
`t, d` and polynomial size bound `p`, ancilla-free `AC0 ∘ QNC0` achieves correlation at most
`2 ^ (-n / polylog(n))` with `Par_n` (for all sufficiently large `n`, with explicit `polylog`). -/
theorem ancilla_free_ac0_intro (t d : ℕ) (p : ℕ → ℕ) (hp : PolynomiallyBounded p) :
    ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (f : BooleanFunction n) (Q : LayeredQCircuit n) (A : Circuit signature n 1),
        Q.depth ≤ t →
        A.Computes interpretation (single f) → A.depth ≤ d → A.size ≤ p n →
        |channelParityCorr f (QNC0Circuit.ofAncillaFree Q).channel| ≤
          Real.sqrt 2 * (2 : ℝ) ^ (-(n : ℝ) / (C * (Real.log (n : ℝ)) ^ c)) := by
  obtain ⟨C₀, k, hpoly⟩ := polynomiallyBounded_iff_le.mp hp
  -- For `n ≥ 2`, `p n ≤ C₀ * (n + 1) ^ k ≤ (C₀ * 2 ^ k) * n ^ k`, so
  -- `log (max 2 (p n)) ≤ B * log n` with `B = log (max 2 (C₀ * 2 ^ k)) / log 2 + k`.
  let M₀ : ℕ := max 2 (C₀ * 2 ^ k)
  let B : ℝ := Real.log (M₀ : ℝ) / Real.log 2 + (k : ℝ)
  have hBpos : 0 < B := by
    have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_max_left 2 (C₀ * 2 ^ k)
    have hlogM : Real.log 2 ≤ Real.log (M₀ : ℝ) := Real.log_le_log (by norm_num) hM2
    have h1 : 1 ≤ Real.log (M₀ : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogM
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  let C : ℝ := Real.log 2 * ((2 : ℝ) ^ (t + 1) * (8192 * (1536 * B) ^ (d - 1)))
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨d - 1, C, by dsimp only [C]; positivity, fun n hn f Q A hQt hA hAd hAs => ?_⟩
  have hcorr_eq : channelParityCorr f (QNC0Circuit.ofAncillaFree Q).channel =
      unitaryParityCorr Q.matrix (fun x => signVal (f x)) := by
    simp only [channelParityCorr_eq_expect, unitaryParityCorr_eq_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [unitaryObsExpect_eq_pmfSignExpect]
    congr 1
    exact (chi_eq_signVal_parityOn Finset.univ x).symm
  rw [hcorr_eq]
  have hbound := ancilla_free_ac0_correlation_bound f Q hQt A hA hAd hAs
  refine hbound.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn
  have hpn_le : ((max 2 (p n) : ℕ) : ℝ) ≤ (M₀ : ℝ) * (n : ℝ) ^ k := by
    have h1 : p n ≤ (C₀ * 2 ^ k) * n ^ k := calc
      p n ≤ C₀ * (n + 1) ^ k := hpoly n
      _ ≤ C₀ * (2 * n) ^ k := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) k)
      _ = (C₀ * 2 ^ k) * n ^ k := by rw [mul_pow, mul_assoc]
    have h2 : max 2 (p n) ≤ M₀ * n ^ k := by
      have hnk : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
      have hM2 : 2 ≤ M₀ := le_max_left 2 (C₀ * 2 ^ k)
      have hMC : C₀ * 2 ^ k ≤ M₀ := le_max_right 2 (C₀ * 2 ^ k)
      exact max_le (by nlinarith) (h1.trans (Nat.mul_le_mul_right _ hMC))
    exact_mod_cast h2
  have hlog_le : Real.log ((max 2 (p n) : ℕ) : ℝ) ≤ B * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < max 2 (p n) by omega)) hpn_le
    rw [Real.log_mul (by exact_mod_cast (show M₀ ≠ 0 by omega)) (by positivity), Real.log_pow] at h1
    have h2 : Real.log (M₀ : ℝ) ≤ (Real.log (M₀ : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      have hlogM_nonneg : 0 ≤ Real.log (M₀ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ M₀ by omega))
      nlinarith
    dsimp only [B]
    linarith
  have hdenom :
      (2 : ℝ) ^ (t + 1) * (8192 * (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1)) ≤
      (2 : ℝ) ^ (t + 1) * (8192 * (1536 * B) ^ (d - 1)) * (Real.log (n : ℝ)) ^ (d - 1) := by
    have hpow : (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1) ≤
        (1536 * B * Real.log (n : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by
        have : 0 < Real.log ((max 2 (p n) : ℕ) : ℝ) :=
          lt_of_lt_of_le hlog2_pos
            (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 2 _))
        positivity) (by linarith) (d - 1)
    rw [mul_pow (1536 * B)] at hpow
    have : 0 ≤ (2 : ℝ) ^ (t + 1) * 8192 := by positivity
    nlinarith
  have hlhs_pos : 0 < (2 : ℝ) ^ (t + 1) *
      (8192 * (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1)) := by
    have : 0 < Real.log ((max 2 (p n) : ℕ) : ℝ) :=
      lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast le_max_left 2 _))
    positivity
  have hdiv :
      (n : ℝ) / ((2 : ℝ) ^ (t + 1) * (8192 * (1536 * B) ^ (d - 1)) * (Real.log (n : ℝ)) ^ (d - 1)) ≤
      (n : ℝ) / ((2 : ℝ) ^ (t + 1) *
        (8192 * (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1))) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlhs_pos hdenom
  have hrhs_eq : Real.log 2 * (-(n : ℝ) / (C * (Real.log (n : ℝ)) ^ (d - 1))) =
      -((n : ℝ) / ((2 : ℝ) ^ (t + 1) * (8192 * (1536 * B) ^ (d - 1)) *
        (Real.log (n : ℝ)) ^ (d - 1))) := by
    dsimp only [C]
    field_simp [hlog2_pos.ne']
  rw [hrhs_eq]
  linarith [show -(n : ℝ) / ((2 : ℝ) ^ (t + 1) *
      (8192 * (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1))) =
    -((n : ℝ) / ((2 : ℝ) ^ (t + 1) *
      (8192 * (1536 * Real.log ((max 2 (p n) : ℕ) : ℝ)) ^ (d - 1)))) by ring]

/-- Unconditional non-degenerate witness for `ancilla_free_ac0_correlation_bound`: a depth-1,
size-1 `AND_4` circuit on 4 inputs composed with a depth-1 ancilla-free `QNC0` circuit has
`0`-correlation with `Par_4`, strictly below the Corollary 2 bound. -/
theorem fourierTailAC0_nonvacuity_witness :
    ∃ (f : BooleanFunction 4) (C : LayeredQCircuit 4) (A : Circuit signature 4 1),
      C.depth = 1 ∧ A.Computes interpretation (single f) ∧ A.depth = 1 ∧ A.size = 1 ∧
      |unitaryParityCorr C.matrix (fun x => signVal (f x))| ≤
        Real.sqrt 2 * Real.exp (-(4 : ℝ) /
          ((2 : ℝ) ^ (1 + 1) * (8192 * (1536 * Real.log ((max 2 1 : ℕ) : ℝ)) ^ (1 - 1)))) := by
  let f : BooleanFunction 4 := fun x => decide (∀ i : Fin 4, x i = true)
  let A : Circuit signature 4 1 :=
    { size := 1
      program := Program.empty.gate ⟨Op.and 4, fun i => Wire.input i⟩
      outputs := fun _ => Wire.gate 0 }
  let L : QuantumLayer 4 :=
    { gates := []
      arity_le_two := fun _ h => by simp at h
      pairwise_disjoint := List.Pairwise.nil }
  have hA : A.Computes interpretation (single f) := by
    intro x; funext i; fin_cases i
    change (Program.empty.gate ⟨Op.and 4, fun j => Wire.input j⟩).eval interpretation x
        (Fin.last 0) = f x
    rw [Program.eval_gate_last]
    rfl
  have hAd : A.depth = 1 := by decide
  exact ⟨f, [L], A, rfl, hA, hAd, rfl,
    ancilla_free_ac0_correlation_bound f [L] le_rfl A hA hAd.le le_rfl⟩

end Papers.arxiv_2311_13679
