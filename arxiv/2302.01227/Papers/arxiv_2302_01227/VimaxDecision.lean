module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.Defs
public import PaperLib.Computability.Complexity.ThreeSAT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# VIMAX Decision Problem, Canonical Encoding, Flow Bounds, and Unit-Leaf Counterexample

Formalizes the decision formulation of the All-Pairs Vitality-Maximization (VIMAX) problem
(`arXiv:2302.01227v1`, Appendix A, , lines 732–743), its prefix-free unary
bit-string encoding (`encodeVimaxInstance`), network flow-cut and leaf-reduction helper lemmas on
complete single-arc networks (`UnitHom`), and a compiling counterexample demonstrating that unit
leaf capacities in the literal Appendix A construction prevent satisfiable 3-SAT instances from
reaching threshold `C`.

## Main declarations

- **VIMAX decision problem & encoding**: `VimaxInstance`, `VimaxInstance.ext`,
  `vimaxInstanceCap`, `vimaxInstanceCap_nonneg`, `vimaxLanguage`, `mem_vimaxLanguage_iff`,
  `mem_vimaxLanguage_iff_finset`, `encodeVimaxInstance`, `encodeVimaxInstance_injective`.
- **Single-arc flow & vitality tools**: `UnitHom`, `unitEdge`, `maxFlowVal_le_outCap`,
  `maxFlowVal_le_inCap`, `pairVitality_le_outCap`, `pairVitality_le_inCap`,
  `le_maxFlowVal_of_walkSum`, `pairVitality_eq_zero_of_cutClosed`,
  `pairVitality_eq_zero_of_forwardClosed`, `pairVitality_eq_zero_of_compl_forwardClosed`,
  `maxFlowVal_eq_of_srcLeaf`, `maxFlowVal_eq_of_snkLeaf`.
- **Appendix A unit-leaf counterexample**: `literalUnitLeafM`, `literalUnitLeafNV`,
  `literalUnitLeafThreshold`, `literalUnitLeafCapRaw`, `literalUnitLeafVimaxInstance`,
  `literalUnitLeaf_satWitness_not_mem`, `exists_literalUnitLeaf_sat_not_mem`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Appendix A,
  ):
  - Decision version of VIMAX (line 732): `VimaxInstance`, `vimaxLanguage`.
  - Literal unit-capacity leaf construction (line 743): `literalUnitLeafVimaxInstance`.

## Formalization Notes

- In Appendix A (`Networks.tex`, line 743), creating `M = 8 * (m + n + n * m)` leaves with
  **unit** capacity edges to `d₁` and from `d₂` bottlenecks `z_{pq}` at `1`, invalidating the
  vitality decomposition on line 758 and making `literalUnitLeafVimaxInstance satWitnessThreeSAT`
  a no-instance (`literalUnitLeaf_satWitness_not_mem`).
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

/-! ### 1. Canonical VIMAX Decision Problem and Bit-String Encoding -/

/-- Complete single-arc quiver on a vertex type `V`, where each ordered pair `(u, w)` carries a
unique arc `.edge`. -/
inductive UnitHom (V : Type*) : V → V → Type where
  /-- Unique directed arc between any two vertices `u` and `w`. -/
  | edge {u w : V} : UnitHom V u w

/-- Decidable equality for the unique arc in `UnitHom V u w`. -/
scoped instance instDecidableEqUnitHom (V : Type*) (u w : V) : DecidableEq (UnitHom V u w)
  | .edge, .edge => isTrue rfl

/-- Finite enumeration of the unique arc in `UnitHom V u w`. -/
scoped instance instFintypeUnitHom (V : Type*) (u w : V) : Fintype (UnitHom V u w) where
  elems := {.edge}
  complete | .edge => mem_singleton_self _

/-- Uniqueness of the arc in `UnitHom V u w`. -/
scoped instance instUniqueUnitHom (V : Type*) (u w : V) : Unique (UnitHom V u w) where
  default := .edge
  uniq | .edge => rfl

/-- A finite directed integer-capacity network instance for the VIMAX decision problem: vertex count
`nV`, pairwise capacities `cap : Fin nV → Fin nV → ℕ`, key vertex `keyVertex : Fin nV`, and
vitality threshold `threshold : ℕ`. -/
structure VimaxInstance where
  /-- Number of vertices in the network. -/
  nV : ℕ
  /-- Nonnegative integer capacity on each ordered vertex pair `(u, v)`. -/
  cap : Fin nV → Fin nV → ℕ
  /-- Distinguished key vertex `k` whose all-pairs vitality is maximized. -/
  keyVertex : Fin nV
  /-- Target threshold `C` for $\mathcal{L}_k(G \setminus S) \ge C$. -/
  threshold : ℕ

/-- Extensionality for `VimaxInstance`. -/
@[ext]
theorem VimaxInstance.ext {I₁ I₂ : VimaxInstance} (hn : I₁.nV = I₂.nV)
    (hcap : HEq I₁.cap I₂.cap) (hk : HEq I₁.keyVertex I₂.keyVertex)
    (ht : I₁.threshold = I₂.threshold) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hcap hk ht; subst hn; cases hcap; cases hk; subst ht; rfl

/-- Integer-valued capacity assignment on `Fin I.nV` induced by `I : VimaxInstance`. -/
def vimaxInstanceCap (I : VimaxInstance) : Assignment (UnitHom (Fin I.nV)) ℤ :=
  fun u v _ ↦ (I.cap u v : ℤ)

theorem vimaxInstanceCap_def (I : VimaxInstance) :
    vimaxInstanceCap I = fun u v _ ↦ (I.cap u v : ℤ) := by
  unfold vimaxInstanceCap; rfl

/-- `vimaxInstanceCap I` is entrywise nonnegative. -/
theorem vimaxInstanceCap_nonneg (I : VimaxInstance) : 0 ≤ vimaxInstanceCap I :=
  fun _ _ _ ↦ Int.natCast_nonneg _

/-- The VIMAX decision language (`arXiv:2302.01227v1`, Appendix A, line 732): instances `I`
admitting a vertex subset `S` avoiding `I.keyVertex` such that
$\mathcal{L}_k(G \setminus S) \ge \text{threshold}$. -/
def vimaxLanguage : Set VimaxInstance :=
  {I | ∃ S : Set (Fin I.nV), I.keyVertex ∉ S ∧
    (I.threshold : ℤ) ≤
      allPairsVitality (deleteVertsCap (vimaxInstanceCap I) S) I.keyVertex}

theorem vimaxLanguage_def :
    vimaxLanguage =
      {I : VimaxInstance | ∃ S : Set (Fin I.nV), I.keyVertex ∉ S ∧
        (I.threshold : ℤ) ≤
          allPairsVitality (deleteVertsCap (vimaxInstanceCap I) S) I.keyVertex} := by
  unfold vimaxLanguage; rfl

@[simp, grind =]
theorem mem_vimaxLanguage_iff {I : VimaxInstance} :
    I ∈ vimaxLanguage ↔
      ∃ S : Set (Fin I.nV), I.keyVertex ∉ S ∧
        (I.threshold : ℤ) ≤
          allPairsVitality (deleteVertsCap (vimaxInstanceCap I) S) I.keyVertex := by
  rw [vimaxLanguage_def]; rfl

/-- `Finset`-indexed characterization of membership in `vimaxLanguage`. -/
theorem mem_vimaxLanguage_iff_finset {I : VimaxInstance} :
    I ∈ vimaxLanguage ↔
      ∃ S : Finset (Fin I.nV), I.keyVertex ∉ S ∧
        (I.threshold : ℤ) ≤
          allPairsVitality (deleteVertsCap (vimaxInstanceCap I) (S : Set (Fin I.nV)))
            I.keyVertex := by
  classical
  constructor
  · rintro ⟨S, hk, hle⟩
    let Sfin : Finset (Fin I.nV) := univ.filter (· ∈ S)
    have hSet : (Sfin : Set (Fin I.nV)) = S := by ext x; simp [Sfin]
    exact ⟨Sfin, by simpa [Sfin] using hk, hSet ▸ hle⟩
  · rintro ⟨S, hk, hle⟩
    exact ⟨(S : Set (Fin I.nV)), hk, hle⟩

private def vimaxTokens (I : VimaxInstance) : List ℕ :=
  I.nV :: I.keyVertex.1 :: I.threshold ::
    (List.finRange I.nV).flatMap fun u ↦ (List.finRange I.nV).flatMap fun v ↦ [I.cap u v]

/-- Canonical prefix-free unary bit-string encoding of `I : VimaxInstance`, serializing `I.nV`,
`I.keyVertex`, `I.threshold`, and the `I.nV × I.nV` capacity matrix in row-major order. -/
def encodeVimaxInstance (I : VimaxInstance) : List Bool :=
  Computability.encodeUnaryNat I.nV ++
  Computability.encodeUnaryNat I.keyVertex.1 ++
  Computability.encodeUnaryNat I.threshold ++
  (List.finRange I.nV).flatMap fun u ↦
    (List.finRange I.nV).flatMap fun v ↦ Computability.encodeUnaryNat (I.cap u v)

theorem encodeVimaxInstance_def (I : VimaxInstance) :
    encodeVimaxInstance I =
      Computability.encodeUnaryNat I.nV ++
      Computability.encodeUnaryNat I.keyVertex.1 ++
      Computability.encodeUnaryNat I.threshold ++
      (List.finRange I.nV).flatMap fun u ↦
        (List.finRange I.nV).flatMap fun v ↦ Computability.encodeUnaryNat (I.cap u v) := by
  unfold encodeVimaxInstance; rfl

private lemma encodeVimaxInstance_eq_flatMap_tokens (I : VimaxInstance) :
    encodeVimaxInstance I = (vimaxTokens I).flatMap Computability.encodeUnaryNat := by
  rw [encodeVimaxInstance_def, vimaxTokens, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_assoc]
  simp only [List.append_assoc]; congr 3
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.flatMap_assoc]; exact List.flatMap_congr fun v _ ↦ by simp

private lemma nthUnaryToken_encodeVimaxInstance (I : VimaxInstance) (r : ℕ) :
    Computability.nthUnaryToken (encodeVimaxInstance I) r = (vimaxTokens I).getD r 0 := by
  rw [encodeVimaxInstance_eq_flatMap_tokens, Computability.nthUnaryToken_flatMap_encodeUnaryNat]

private lemma getElem?_flatMap_const_len {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_len hf as k j hj

private lemma vimaxTokens_cap_entry (I : VimaxInstance) (u v : Fin I.nV) :
    (vimaxTokens I).getD (3 + (u.1 * I.nV + v.1)) 0 = I.cap u v := by
  rw [vimaxTokens, show 3 + (u.1 * I.nV + v.1) = ((u.1 * I.nV + v.1) + 1) + 1 + 1 by omega,
    List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD]
  have hlen : ∀ x : Fin I.nV,
      ((List.finRange I.nV).flatMap fun y : Fin I.nV ↦ [I.cap x y]).length = I.nV := fun _ ↦ by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  rw [getElem?_flatMap_const_len hlen (List.finRange I.nV) u.1 v.1 v.2]
  have hu_get : (List.finRange I.nV)[u.1]? = some ⟨u.1, u.2⟩ := by
    rw [List.getElem?_eq_getElem (by simp [u.2]), List.getElem_finRange]; simp [Fin.cast]
  rw [hu_get, Option.bind_some]
  have h1 : ∀ y : Fin I.nV, ([I.cap u y] : List ℕ).length = 1 := fun _ ↦ rfl
  rw [show v.1 = v.1 * 1 + 0 by omega,
    getElem?_flatMap_const_len h1 (List.finRange I.nV) v.1 0 (by omega)]
  have hv_get : (List.finRange I.nV)[v.1]? = some ⟨v.1, v.2⟩ := by
    rw [List.getElem?_eq_getElem (by simp [v.2]), List.getElem_finRange]; simp [Fin.cast]
  rw [hv_get]; simp

/-- `encodeVimaxInstance` is injective on `VimaxInstance`. -/
theorem encodeVimaxInstance_injective : Function.Injective encodeVimaxInstance := by
  intro I₁ I₂ heq
  have hn : I₁.nV = I₂.nV := by
    simpa [nthUnaryToken_encodeVimaxInstance, vimaxTokens] using
      congrArg (fun s ↦ Computability.nthUnaryToken s 0) heq
  cases I₁ with | mk n₁ cap₁ k₁ t₁ =>
  cases I₂ with | mk n₂ cap₂ k₂ t₂ =>
  dsimp only at hn; subst hn
  have hk : k₁.1 = k₂.1 := by
    simpa [nthUnaryToken_encodeVimaxInstance, vimaxTokens] using
      congrArg (fun s ↦ Computability.nthUnaryToken s 1) heq
  have ht : t₁ = t₂ := by
    simpa [nthUnaryToken_encodeVimaxInstance, vimaxTokens] using
      congrArg (fun s ↦ Computability.nthUnaryToken s 2) heq
  have hcap : cap₁ = cap₂ := by
    funext u v
    have h0 := congrArg (fun s ↦ Computability.nthUnaryToken s (3 + (u.1 * n₁ + v.1))) heq
    rw [nthUnaryToken_encodeVimaxInstance, nthUnaryToken_encodeVimaxInstance,
      vimaxTokens_cap_entry, vimaxTokens_cap_entry] at h0
    exact h0
  subst ht; subst hcap; obtain rfl : k₁ = k₂ := Fin.ext hk; rfl

/-! ### 2. Flow Upper Bounds, Walk-Sum Flows, and Leaf-Equivalence Lemmas -/

section FlowHelpers

/-- Maximum `s`–`t` flow value is bounded above by the total outgoing capacity from `s`. -/
theorem maxFlowVal_le_outCap {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) (s t : V) :
    maxFlowVal cap s t ≤ ∑ w : V, cap (.edge : UnitHom V s w) := by
  classical
  rcases eq_or_ne s t with rfl | hst
  · rw [maxFlowVal_self]; exact sum_nonneg fun w _ ↦ hcap s w .edge
  · calc
      maxFlowVal cap s t ≤ arrowSum cap {s} {s}ᶜ :=
        maxFlowVal_le_arrowSum hcap (mem_singleton_self s) (by simp [hst.symm])
      _ = ∑ w ∈ ({s}ᶜ : Finset V), cap (.edge : UnitHom V s w) := by rw [arrowSum_def]; simp
      _ ≤ ∑ w : V, cap (.edge : UnitHom V s w) :=
          sum_le_univ_sum_of_nonneg fun w ↦ hcap s w .edge

/-- Maximum `s`–`t` flow value is bounded above by the total incoming capacity into `t`. -/
theorem maxFlowVal_le_inCap {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) (s t : V) :
    maxFlowVal cap s t ≤ ∑ u : V, cap (.edge : UnitHom V u t) := by
  classical
  rcases eq_or_ne s t with rfl | hst
  · rw [maxFlowVal_self]; exact sum_nonneg fun u _ ↦ hcap u s .edge
  · calc
      maxFlowVal cap s t ≤ arrowSum cap ({t}ᶜ : Finset V) ({t}ᶜ)ᶜ :=
        maxFlowVal_le_arrowSum hcap (by simp [hst]) (by simp)
      _ = ∑ u ∈ ({t}ᶜ : Finset V), cap (.edge : UnitHom V u t) := by
          rw [compl_compl, arrowSum_def]; simp
      _ ≤ ∑ u : V, cap (.edge : UnitHom V u t) :=
          sum_le_univ_sum_of_nonneg fun u ↦ hcap u t .edge

/-- Pairwise vitality between `s` and `t` after deleting `S` is bounded above by the total
outgoing capacity from `s`. -/
theorem pairVitality_le_outCap {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) (S : Set V) (k s t : V) :
    pairVitality (deleteVertsCap cap S) k s t ≤ ∑ w : V, cap (.edge : UnitHom V s w) := by
  calc
    pairVitality (deleteVertsCap cap S) k s t ≤ maxFlowVal (deleteVertsCap cap S) s t := by
      rw [pairVitality_def]
      linarith [maxFlowVal_nonneg (deleteVertsCap (deleteVertsCap cap S) {k}) s t]
    _ ≤ maxFlowVal cap s t :=
      maxFlowVal_mono (deleteVertsCap_nonneg hcap S) (deleteVertsCap_le hcap S) s t
    _ ≤ ∑ w : V, cap (.edge : UnitHom V s w) := maxFlowVal_le_outCap hcap s t

/-- Pairwise vitality between `s` and `t` after deleting `S` is bounded above by the total
incoming capacity into `t`. -/
theorem pairVitality_le_inCap {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) (S : Set V) (k s t : V) :
    pairVitality (deleteVertsCap cap S) k s t ≤ ∑ u : V, cap (.edge : UnitHom V u t) := by
  calc
    pairVitality (deleteVertsCap cap S) k s t ≤ maxFlowVal (deleteVertsCap cap S) s t := by
      rw [pairVitality_def]
      linarith [maxFlowVal_nonneg (deleteVertsCap (deleteVertsCap cap S) {k}) s t]
    _ ≤ maxFlowVal cap s t :=
      maxFlowVal_mono (deleteVertsCap_nonneg hcap S) (deleteVertsCap_le hcap S) s t
    _ ≤ ∑ u : V, cap (.edge : UnitHom V u t) := maxFlowVal_le_inCap hcap s t

/-- Any family of weighted directed walks from `s` to `t` (`s ≠ t`) whose cumulative arc usage
respects `cap` certifies `∑ i ∈ I, q i ≤ maxFlowVal cap s t`. -/
theorem le_maxFlowVal_of_walkSum {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {ι : Type*} (I : Finset ι) (p : ι → ArrowWalk (UnitHom V) s t) (q : ι → ℤ)
    (hq : ∀ i ∈ I, 0 ≤ q i)
    (hle : ∀ u w, (∑ i ∈ I, walkAssignment (p i) (q i) (.edge : UnitHom V u w)) ≤
      cap (.edge : UnitHom V u w)) :
    (∑ i ∈ I, q i) ≤ maxFlowVal cap s t := by
  classical
  let fFun : Assignment (UnitHom V) ℤ := ∑ i ∈ I, walkAssignment (p i) (q i)
  have hfNonneg : 0 ≤ fFun := fun u w .edge ↦ by
    dsimp only [fFun]; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact sum_nonneg fun i hi ↦ walkAssignment_nonneg (p i) (hq i hi) u w .edge
  have hfLeCap : fFun ≤ cap := fun u w .edge ↦ by
    dsimp only [fFun]; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]; exact hle u w
  have hexcess : ∀ v : V, excessAt fFun v = (if v = t then ∑ i ∈ I, q i else 0) -
      (if v = s then ∑ i ∈ I, q i else 0) := fun v ↦ by
    have hmap : excessHom (UnitHom V) ℤ fFun v =
        ∑ i ∈ I, excessHom (UnitHom V) ℤ (walkAssignment (p i) (q i)) v := by
      rw [map_sum, Finset.sum_apply]
    simp only [excessHom_apply] at hmap; rw [hmap]
    simp only [excessAt_walkAssignment, sum_sub_distrib]
    split_ifs <;> simp
  let f : Flow cap s t :=
    { toFun := fFun, mem_Icc := ⟨hfNonneg, hfLeCap⟩
      conserve := fun v hvs hvt ↦ by simp [hexcess v, hvs, hvt]
      excessAt_sink_nonneg := by
        rw [hexcess t]; simp only [↓reduceIte, hst.symm, sub_zero]; exact sum_nonneg hq }
  have hval : f.val = ∑ i ∈ I, q i := by
    rw [BoundedFlow.val_def]; dsimp only [f]
    rw [hexcess t]; simp only [↓reduceIte, hst.symm, sub_zero]
  exact hval ▸ le_maxFlowVal_of_flow hcap f

/-- If `W` has zero outgoing capacity to `Wᶜ`, then any pair `(s, t)` inside `A ∈ {W, Wᶜ}` with
`k ∉ A` has zero pairwise vitality `pairVitality cap k s t = 0`. -/
theorem pairVitality_eq_zero_of_cutClosed {V : Type*} [Fintype V] [DecidableEq V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) {k : V} {A W : Finset V} (hkA : k ∉ A)
    (hclosed : ∀ u ∈ W, ∀ w ∉ W, cap (.edge : UnitHom V u w) = 0)
    (hAW : A = W ∨ A = Wᶜ) {s t : V} (hs : s ∈ A) (ht : t ∈ A) :
    pairVitality cap k s t = 0 := by
  rcases eq_or_ne s t with rfl | hst
  · exact pairVitality_self cap k s
  · refine le_antisymm ?_ (pairVitality_nonneg hcap k s t)
    rw [pairVitality_def, sub_nonpos]
    obtain ⟨f, _, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap s t
    rw [← hval]
    have hWWc : arrowSum f.toFun W Wᶜ = 0 :=
      (arrowSum_eq_zero_iff_of_nonneg f.mem_Icc.1).mpr fun u hu w hw .edge ↦
        le_antisymm
          ((f.le_upper (.edge : UnitHom V u w)).trans
            (hclosed u hu w (mem_compl.mp hw) ▸ le_rfl))
          (f.nonneg (.edge : UnitHom V u w))
    have hsumW : ∑ v ∈ W, excessAt f.toFun v = 0 := by
      rcases hAW with rfl | rfl
      · have hsplit : ∑ v ∈ A, excessAt f.toFun v =
            excessAt f.toFun s +
              (excessAt f.toFun t + ∑ v ∈ (A.erase s).erase t, excessAt f.toFun v) := by
          rw [← sum_erase_add A _ hs, ← sum_erase_add (A.erase s) _ (mem_erase.mpr ⟨hst.symm, ht⟩)]
          ring
        have hmid : ∑ v ∈ (A.erase s).erase t, excessAt f.toFun v = 0 := sum_eq_zero fun v hv ↦
          f.conserve v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
        rw [hsplit, hmid, f.toBoundedFlow.excessAt_source, ← BoundedFlow.val_def f.toBoundedFlow]
        ring
      · refine sum_eq_zero fun v hv ↦ f.conserve v ?_ ?_
        · rintro rfl; exact mem_compl.mp hs hv
        · rintro rfl; exact mem_compl.mp ht hv
    have hWcW : arrowSum f.toFun Wᶜ W = 0 := by
      rw [sum_excessAt_eq_arrowSum_sub, hWWc, sub_zero] at hsumW; exact hsumW
    have hfZeroCross : ∀ u w, (u ∈ A ∧ w ∉ A) ∨ (u ∉ A ∧ w ∈ A) →
        f.toFun (.edge : UnitHom V u w) = 0 := by
      rcases hAW with rfl | rfl
      · rintro u w (⟨hu, hw⟩ | ⟨hu, hw⟩)
        · exact (arrowSum_eq_zero_iff_of_nonneg f.mem_Icc.1).mp hWWc u hu w (mem_compl.mpr hw)
            .edge
        · exact (arrowSum_eq_zero_iff_of_nonneg f.mem_Icc.1).mp hWcW u (mem_compl.mpr hu) w hw
            .edge
      · simp only [mem_compl, not_not]
        rintro u w (⟨hu, hw⟩ | ⟨hu, hw⟩)
        · exact (arrowSum_eq_zero_iff_of_nonneg f.mem_Icc.1).mp hWcW u (mem_compl.mpr hu) w hw
            .edge
        · exact (arrowSum_eq_zero_iff_of_nonneg f.mem_Icc.1).mp hWWc u hu w (mem_compl.mpr hw)
            .edge
    let gFun : Assignment (UnitHom V) ℤ :=
      fun u w .edge ↦ if u ∈ A ∧ w ∈ A then f.toFun (.edge : UnitHom V u w) else 0
    have hgNonneg : 0 ≤ gFun := fun u w .edge ↦ by
      dsimp only [gFun]; simp only [Pi.zero_apply]; split_ifs
      · exact f.nonneg (.edge : UnitHom V u w)
      · exact le_rfl
    have hgLeCap : gFun ≤ deleteVertsCap cap {k} := fun u w .edge ↦ by
      dsimp only [gFun]; split_ifs with h
      · rw [deleteVertsCap_apply_of_notMem cap
          (fun h1 ↦ by rw [Set.mem_singleton_iff] at h1; subst h1; exact hkA h.1)
          (fun h2 ↦ by rw [Set.mem_singleton_iff] at h2; subst h2; exact hkA h.2)]
        exact f.le_upper (.edge : UnitHom V u w)
      · exact deleteVertsCap_nonneg hcap {k} u w .edge
    have hexcessIn : ∀ v ∈ A, excessAt gFun v = excessAt f.toFun v := fun v hv ↦ by
      rw [excessAt_def, excessAt_def]; simp only [Fintype.sum_unique]; congr 1
      · refine sum_congr rfl fun u _ ↦ ?_; dsimp only [gFun]
        by_cases hu : u ∈ A
        · simp [hu, hv]
        · simp only [hu, false_and, ↓reduceIte]; exact (hfZeroCross u v (Or.inr ⟨hu, hv⟩)).symm
      · refine sum_congr rfl fun w _ ↦ ?_; dsimp only [gFun]
        by_cases hw : w ∈ A
        · simp [hv, hw]
        · simp only [hw, and_false, ↓reduceIte]; exact (hfZeroCross v w (Or.inl ⟨hv, hw⟩)).symm
    let g : Flow (deleteVertsCap cap {k}) s t :=
      { toFun := gFun, mem_Icc := ⟨hgNonneg, hgLeCap⟩
        conserve := fun v hvs hvt ↦ by
          by_cases hv : v ∈ A
          · rw [hexcessIn v hv]; exact f.conserve v hvs hvt
          · rw [excessAt_def]; simp [gFun, hv]
        excessAt_sink_nonneg := by rw [hexcessIn t ht]; exact f.excessAt_sink_nonneg }
    have hgval : g.val = f.val := by
      rw [BoundedFlow.val_def, BoundedFlow.val_def]; exact hexcessIn t ht
    exact hgval ▸ le_maxFlowVal_of_flow (deleteVertsCap_nonneg hcap {k}) g

/-- If `W` avoids `k` and has zero outgoing capacity to `Wᶜ`, then every pair `(s, t)` with
`s ∈ W` has zero pairwise vitality `pairVitality cap k s t = 0`. -/
theorem pairVitality_eq_zero_of_forwardClosed {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) {k : V} {W : Finset V} (hkW : k ∉ W)
    (hclosed : ∀ u ∈ W, ∀ w ∉ W, cap (.edge : UnitHom V u w) = 0) {s t : V} (hs : s ∈ W) :
    pairVitality cap k s t = 0 := by
  classical
  by_cases ht : t ∈ W
  · exact pairVitality_eq_zero_of_cutClosed hcap hkW hclosed (Or.inl rfl) hs ht
  · refine le_antisymm ?_ (pairVitality_nonneg hcap k s t)
    rw [pairVitality_def, sub_nonpos]
    have h0 : maxFlowVal cap s t = 0 := le_antisymm ((maxFlowVal_le_arrowSum hcap hs ht).trans
      ((arrowSum_eq_zero_iff_of_nonneg hcap).mpr fun u hu w hw .edge ↦
        hclosed u hu w (mem_compl.mp hw)).le) (maxFlowVal_nonneg cap s t)
    rw [h0]; exact maxFlowVal_nonneg _ s t

/-- If `W` contains `k` and has zero outgoing capacity to `Wᶜ`, then every pair `(s, t)` outside
`W` has zero pairwise vitality `pairVitality cap k s t = 0`. -/
theorem pairVitality_eq_zero_of_compl_forwardClosed {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap) {k : V} {W : Finset V} (hkW : k ∈ W)
    (hclosed : ∀ u ∈ W, ∀ w ∉ W, cap (.edge : UnitHom V u w) = 0)
    {s t : V} (hs : s ∉ W) (ht : t ∉ W) :
    pairVitality cap k s t = 0 := by
  classical
  exact pairVitality_eq_zero_of_cutClosed hcap (by simp [hkW]) hclosed (Or.inr rfl)
    (mem_compl.mpr hs) (mem_compl.mpr ht)

/-- A source leaf `p` whose sole outgoing arc `(p, d₁)` dominates the total outgoing capacity of
`d₁` has `maxFlowVal cap p t = maxFlowVal cap d₁ t`. -/
theorem maxFlowVal_eq_of_srcLeaf {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap)
    {p d₁ t : V} (hpd₁ : p ≠ d₁) (htp : t ≠ p) (htd₁ : t ≠ d₁)
    (hin : ∀ x, cap (.edge : UnitHom V x p) = 0)
    (hout : ∀ y, y ≠ d₁ → cap (.edge : UnitHom V p y) = 0)
    (hbound : ∑ w : V, cap (.edge : UnitHom V d₁ w) ≤ cap (.edge : UnitHom V p d₁)) :
    maxFlowVal cap p t = maxFlowVal cap d₁ t := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hd₁W, htW, hW⟩ := exists_cut_arrowSum_eq_maxFlowVal htd₁.symm hcap
    calc
      maxFlowVal cap p t ≤ arrowSum cap (insert p W) (insert p W)ᶜ :=
        maxFlowVal_le_arrowSum hcap (mem_insert_self p W) (by simp [htp, htW])
      _ ≤ arrowSum cap W Wᶜ := by
        rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
        refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun .edge _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · rcases mem_insert.mp h1.1 with rfl | huW
          · rw [hout w (fun h ↦ mem_compl.mp h1.2 (mem_insert.mpr (Or.inr (h ▸ hd₁W))))]
          · exact False.elim (h2 ⟨huW, mem_compl.mpr fun hwW ↦
              mem_compl.mp h1.2 (mem_insert.mpr (Or.inr hwW))⟩)
        · exact hcap u w .edge
        · exact le_rfl
      _ = maxFlowVal cap d₁ t := hW.symm
  · obtain ⟨U, hpU, htU, hU⟩ := exists_cut_arrowSum_eq_maxFlowVal htp.symm hcap
    by_cases hd₁U : d₁ ∈ U
    · calc
        maxFlowVal cap d₁ t ≤ arrowSum cap (U.erase p) (U.erase p)ᶜ :=
          maxFlowVal_le_arrowSum hcap (mem_erase.mpr ⟨hpd₁.symm, hd₁U⟩)
            (fun h ↦ htU (mem_of_mem_erase h))
        _ ≤ arrowSum cap U Uᶜ := by
          rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
          refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun .edge _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · by_cases hwp : w = p
            · subst hwp; rw [hin u]
            · exact False.elim (h2 ⟨mem_of_mem_erase h1.1,
                mem_compl.mpr fun hwU ↦ mem_compl.mp h1.2 (mem_erase.mpr ⟨hwp, hwU⟩)⟩)
          · exact hcap u w .edge
          · exact le_rfl
        _ = maxFlowVal cap p t := hU.symm
    · calc
        maxFlowVal cap d₁ t ≤ ∑ w : V, cap (.edge : UnitHom V d₁ w) :=
          maxFlowVal_le_outCap hcap d₁ t
        _ ≤ cap (.edge : UnitHom V p d₁) := hbound
        _ ≤ arrowSum cap U Uᶜ :=
            single_le_arrowSum hcap hpU (mem_compl.mpr hd₁U) (.edge : UnitHom V p d₁)
        _ = maxFlowVal cap p t := hU.symm

/-- A sink leaf `q` whose sole incoming arc `(d₂, q)` dominates the total incoming capacity of `d₂`
has `maxFlowVal cap s q = maxFlowVal cap s d₂`. -/
theorem maxFlowVal_eq_of_snkLeaf {V : Type*} [Fintype V]
    {cap : Assignment (UnitHom V) ℤ} (hcap : 0 ≤ cap)
    {q d₂ s : V} (hqd₂ : q ≠ d₂) (hsq : s ≠ q) (hsd₂ : s ≠ d₂)
    (hout : ∀ y, cap (.edge : UnitHom V q y) = 0)
    (hin : ∀ x, x ≠ d₂ → cap (.edge : UnitHom V x q) = 0)
    (hbound : ∑ u : V, cap (.edge : UnitHom V u d₂) ≤ cap (.edge : UnitHom V d₂ q)) :
    maxFlowVal cap s q = maxFlowVal cap s d₂ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hsW, hd₂W, hW⟩ := exists_cut_arrowSum_eq_maxFlowVal hsd₂ hcap
    calc
      maxFlowVal cap s q ≤ arrowSum cap (W.erase q) (W.erase q)ᶜ :=
        maxFlowVal_le_arrowSum hcap (mem_erase.mpr ⟨hsq, hsW⟩) (notMem_erase q W)
      _ ≤ arrowSum cap W Wᶜ := by
        rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
        refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun .edge _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · by_cases hwq : w = q
          · subst hwq; rw [hin u (fun h ↦ hd₂W (h ▸ mem_of_mem_erase h1.1))]
          · exact False.elim (h2 ⟨mem_of_mem_erase h1.1,
              mem_compl.mpr fun hwW ↦ mem_compl.mp h1.2 (mem_erase.mpr ⟨hwq, hwW⟩)⟩)
        · exact hcap u w .edge
        · exact le_rfl
      _ = maxFlowVal cap s d₂ := hW.symm
  · obtain ⟨U, hsU, hqU, hU⟩ := exists_cut_arrowSum_eq_maxFlowVal hsq hcap
    by_cases hd₂U : d₂ ∈ U
    · calc
        maxFlowVal cap s d₂ ≤ ∑ u : V, cap (.edge : UnitHom V u d₂) := maxFlowVal_le_inCap hcap s d₂
        _ ≤ cap (.edge : UnitHom V d₂ q) := hbound
        _ ≤ arrowSum cap U Uᶜ :=
            single_le_arrowSum hcap hd₂U (mem_compl.mpr hqU) (.edge : UnitHom V d₂ q)
        _ = maxFlowVal cap s q := hU.symm
    · calc
        maxFlowVal cap s d₂ ≤ arrowSum cap (insert q U) (insert q U)ᶜ :=
          maxFlowVal_le_arrowSum hcap (mem_insert.mpr (Or.inr hsU)) (by simp [hqd₂.symm, hd₂U])
        _ ≤ arrowSum cap U Uᶜ := by
          rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
          refine sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ sum_le_sum fun .edge _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · rcases mem_insert.mp h1.1 with rfl | huU
            · rw [hout w]
            · exact False.elim (h2 ⟨huU, mem_compl.mpr fun hwU ↦
                mem_compl.mp h1.2 (mem_insert.mpr (Or.inr hwU))⟩)
          · exact hcap u w .edge
          · exact le_rfl
        _ = maxFlowVal cap s q := hU.symm

end FlowHelpers

/-! ### 3. Counterexample to Literal Unit-Capacity Leaf Edges (`README.md` §3) -/

section LiteralAppendixAErratum

/-- Literal leaf multiplicity `M = 8 * (m + n + n * m)` stated in Appendix A
(`arXiv:2302.01227v1`, `Networks.tex`, line 743). -/
def literalUnitLeafM (Φ : Computability.ThreeSATInstance) : ℕ :=
  8 * (Φ.clauses.length + Φ.numVars + Φ.numVars * Φ.clauses.length)

/-- Vertex count `3 + 4 * n + 2 * m + 2 * M` for the literal Appendix A construction. -/
def literalUnitLeafNV (Φ : Computability.ThreeSATInstance) : ℕ :=
  3 + 4 * Φ.numVars + 2 * Φ.clauses.length + 2 * literalUnitLeafM Φ

/-- Threshold `C = (M + 1) ^ 2 * (n + m)` for the literal Appendix A construction. -/
def literalUnitLeafThreshold (Φ : Computability.ThreeSATInstance) : ℕ :=
  (literalUnitLeafM Φ + 1) ^ 2 * (Φ.numVars + Φ.clauses.length)

private def litClauseHasLit (Φ : Computability.ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (Computability.clauseLit1Var Φ j = i) && (Computability.clauseLit1Pol Φ j == pol)) ||
  (decide (Computability.clauseLit2Var Φ j = i) && (Computability.clauseLit2Pol Φ j == pol)) ||
  (decide (Computability.clauseLit3Var Φ j = i) && (Computability.clauseLit3Pol Φ j == pol))

/-- Literal capacity matrix from Appendix A (`Networks.tex`, lines 741–743), with **unit**
capacities `1` on leaf edges `(srcLeaf p, d₁)` and `(d₂, snkLeaf q)`. -/
def literalUnitLeafCapRaw (Φ : Computability.ThreeSATInstance) (u v : ℕ) : ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let M := literalUnitLeafM Φ
  let bVar := 3 + 4 * n
  let bCl := bVar + 2 * m
  let bSrc := bCl + M
  let bSnk := bSrc + M
  let isVar (r x : ℕ) : Bool :=
    (decide (3 ≤ x) && decide (x < bVar)) && decide ((x - 3) % 4 = r)
  let isCl (r x : ℕ) : Bool :=
    (decide (bVar ≤ x) && decide (x < bCl)) && decide ((x - bVar) % 2 = r)
  let uCl := (u - bVar) / 2
  let vCl := (v - bVar) / 2
  let uVar := (u - 3) / 4
  let vVar := (v - 3) / 4
  if decide (u = 1) && decide (v = 2) then n + m
  else if (decide (u = 0) && isVar 0 v) ||
      (isVar 0 u && (decide (v = u + 2) || decide (v = u + 3))) then 2
  else if (((isVar 2 u || isVar 3 u) &&
        (decide (v = 4 * uVar + 4) || decide (v = 2))) ||
      ((isVar 1 u && decide (v = 1)) ||
      ((decide (u = 0) && isCl 0 v) ||
      ((isCl 1 u && decide (v = 1)) ||
      (((isCl 0 u && isVar 2 v) && litClauseHasLit Φ uCl vVar true) ||
      (((isCl 0 u && isVar 3 v) && litClauseHasLit Φ uCl vVar false) ||
      (((isVar 2 u && isCl 1 v) && litClauseHasLit Φ vCl uVar true) ||
      (((isVar 3 u && isCl 1 v) && litClauseHasLit Φ vCl uVar false) ||
      (((decide (bCl ≤ u) && decide (u < bSrc)) && decide (v = 0)) ||
       (decide (u = 2) && (decide (bSrc ≤ v) && decide (v < bSnk)))))))))))) then 1
  else 0

/-- Literal VIMAX instance constructed by Appendix A (`Networks.tex`, lines 741–743). -/
def literalUnitLeafVimaxInstance (Φ : Computability.ThreeSATInstance) : VimaxInstance where
  nV := literalUnitLeafNV Φ
  cap := fun u v ↦ literalUnitLeafCapRaw Φ u.1 v.1
  keyVertex := ⟨1, by unfold literalUnitLeafNV; omega⟩
  threshold := literalUnitLeafThreshold Φ

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℤ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 : (s ∪ t) \ s ⊆ t := fun x hx ↦
    (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  have h2 : ∑ x ∈ s ∪ t, f x = ∑ x ∈ s, f x + ∑ x ∈ (s ∪ t) \ s, f x := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset subset_union_left]
  exact h2.le.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg h1 fun x _ _ ↦ hf x))

private lemma literalUnitLeafCapRaw_le_two (Φ : Computability.ThreeSATInstance) {u v : ℕ}
    (h1 : ¬(u = 1 ∧ v = 2)) : literalUnitLeafCapRaw Φ u v ≤ 2 := by
  unfold literalUnitLeafCapRaw; dsimp only
  rw [ite_eq_right fun hc ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc]
  split_ifs <;> omega

private lemma literalUnitLeafCapRaw_le_one (Φ : Computability.ThreeSATInstance) {u v : ℕ}
    (h1 : ¬(u = 1 ∧ v = 2))
    (h2a : ¬(u = 0 ∧ ((3 ≤ v ∧ v < 3 + 4 * Φ.numVars) ∧ (v - 3) % 4 = 0)))
    (h2b : ¬(((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 0) ∧
      (v = u + 2 ∨ v = u + 3))) :
    literalUnitLeafCapRaw Φ u v ≤ 1 := by
  unfold literalUnitLeafCapRaw; dsimp only
  rw [ite_eq_right fun hc ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc,
      ite_eq_right fun hc ↦ by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.elim h2a h2b]
  split_ifs <;> omega

private lemma literalUnitLeafCapRaw_eq_zero_of (Φ : Computability.ThreeSATInstance) {u v : ℕ}
    (h1 : ¬(u = 1 ∧ v = 2))
    (h2a : ¬(u = 0 ∧ ((3 ≤ v ∧ v < 3 + 4 * Φ.numVars) ∧ (v - 3) % 4 = 0)))
    (h2b : ¬(((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 0) ∧
      (v = u + 2 ∨ v = u + 3)))
    (h3a : ¬((((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 2) ∨
        ((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 3)) ∧
      (v = 4 * ((u - 3) / 4) + 4 ∨ v = 2)))
    (h3b : ¬(((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 1) ∧ v = 1))
    (h3c : ¬(u = 0 ∧ ((3 + 4 * Φ.numVars ≤ v ∧
      v < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧ (v - (3 + 4 * Φ.numVars)) % 2 = 0)))
    (h3d : ¬(((3 + 4 * Φ.numVars ≤ u ∧ u < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (u - (3 + 4 * Φ.numVars)) % 2 = 1) ∧ v = 1))
    (h3e1 : ¬(((3 + 4 * Φ.numVars ≤ u ∧ u < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (u - (3 + 4 * Φ.numVars)) % 2 = 0) ∧
      ((3 ≤ v ∧ v < 3 + 4 * Φ.numVars) ∧ (v - 3) % 4 = 2)))
    (h3e2 : ¬(((3 + 4 * Φ.numVars ≤ u ∧ u < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (u - (3 + 4 * Φ.numVars)) % 2 = 0) ∧
      ((3 ≤ v ∧ v < 3 + 4 * Φ.numVars) ∧ (v - 3) % 4 = 3)))
    (h3f1 : ¬(((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 2) ∧
      ((3 + 4 * Φ.numVars ≤ v ∧ v < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (v - (3 + 4 * Φ.numVars)) % 2 = 1)))
    (h3f2 : ¬(((3 ≤ u ∧ u < 3 + 4 * Φ.numVars) ∧ (u - 3) % 4 = 3) ∧
      ((3 + 4 * Φ.numVars ≤ v ∧ v < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length) ∧
      (v - (3 + 4 * Φ.numVars)) % 2 = 1)))
    (h4a : ¬((3 + 4 * Φ.numVars + 2 * Φ.clauses.length ≤ u ∧
      u < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + literalUnitLeafM Φ) ∧ v = 0))
    (h4b : ¬(u = 2 ∧
      (3 + 4 * Φ.numVars + 2 * Φ.clauses.length + literalUnitLeafM Φ ≤ v ∧
      v < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length + literalUnitLeafM Φ + literalUnitLeafM Φ))) :
    literalUnitLeafCapRaw Φ u v = 0 := by
  unfold literalUnitLeafCapRaw; dsimp only
  rw [ite_eq_right fun hc ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc,
      ite_eq_right fun hc ↦ by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.elim h2a h2b,
      ite_eq_right fun hc ↦ ?_]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact h3a h
  · exact h3b h
  · exact h3c h
  · exact h3d h
  · exact h3e1 h.1
  · exact h3e2 h.1
  · exact h3f1 h.1
  · exact h3f2 h.1
  · exact h4a h
  · exact h4b h

private lemma satWitness_numVars : Computability.satWitnessThreeSAT.numVars = 1 := by decide
private lemma satWitness_clauses_len : Computability.satWitnessThreeSAT.clauses.length = 1 := by
  decide
private lemma satWitness_literalUnitLeafM :
    literalUnitLeafM Computability.satWitnessThreeSAT = 24 := by decide

private lemma satWitness_literalCap_le_one {u v : ℕ}
    (h1 : ¬(u = 1 ∧ v = 2)) (h2 : ¬(u = 0 ∧ v = 3)) (h3 : ¬(u = 3 ∧ (v = 5 ∨ v = 6))) :
    literalUnitLeafCapRaw Computability.satWitnessThreeSAT u v ≤ 1 := by
  refine literalUnitLeafCapRaw_le_one Computability.satWitnessThreeSAT h1 ?_ ?_
  · rw [satWitness_numVars]; intro h; apply h2; omega
  · rw [satWitness_numVars]; intro h; apply h3; omega

private lemma satWitness_literalCap_zero {u v : ℕ}
    (h1 : ¬(u = 1 ∧ v = 2)) (h2 : ¬(u = 0 ∧ v = 3)) (h3 : ¬(u = 3 ∧ (v = 5 ∨ v = 6)))
    (h4 : ¬((u = 5 ∨ u = 6) ∧ (v = 4 ∨ v = 2))) (h5 : ¬(u = 4 ∧ v = 1)) (h6 : ¬(u = 0 ∧ v = 7))
    (h7 : ¬(u = 8 ∧ v = 1)) (h8 : ¬(u = 7 ∧ (v = 5 ∨ v = 6))) (h9 : ¬((u = 5 ∨ u = 6) ∧ v = 8))
    (h10 : ¬(9 ≤ u ∧ u < 33 ∧ v = 0)) (h11 : ¬(u = 2 ∧ 33 ≤ v ∧ v < 57)) :
    literalUnitLeafCapRaw Computability.satWitnessThreeSAT u v = 0 := by
  refine literalUnitLeafCapRaw_eq_zero_of Computability.satWitnessThreeSAT h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · rw [satWitness_numVars]; intro h; exact h2 (by omega)
  · rw [satWitness_numVars]; intro h; exact h3 (by omega)
  · rw [satWitness_numVars]; intro h; exact h4 (by omega)
  · rw [satWitness_numVars]; intro h; exact h5 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h6 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h7 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h8 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h8 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h9 (by omega)
  · rw [satWitness_clauses_len, satWitness_numVars]; intro h; exact h9 (by omega)
  · rw [satWitness_literalUnitLeafM, satWitness_clauses_len, satWitness_numVars]
    intro h; exact h10 (by omega)
  · rw [satWitness_literalUnitLeafM, satWitness_clauses_len, satWitness_numVars]
    intro h; exact h11 (by omega)

/-- **Appendix A Unit-Leaf Counterexample (`arXiv:2302.01227v1`, `Networks.tex`, line 743)**:
on the satisfiable 3-SAT witness `Computability.satWitnessThreeSAT` (`n = 1`, `m = 1`, `M = 24`,
`C = 1250`), unit-capacity leaf edges bottleneck all leaf pairs at flow `≤ 1`, so
`allPairsVitality` never reaches `1250` for any removal subset `S` and
`literalUnitLeafVimaxInstance Computability.satWitnessThreeSAT ∉ vimaxLanguage`. -/
theorem literalUnitLeaf_satWitness_not_mem :
    literalUnitLeafVimaxInstance Computability.satWitnessThreeSAT ∉ vimaxLanguage := by
  classical
  let Φ := Computability.satWitnessThreeSAT
  have hNV : (literalUnitLeafVimaxInstance Φ).nV = 57 := by decide
  have hThr : (literalUnitLeafVimaxInstance Φ).threshold = 1250 := by decide
  rw [mem_vimaxLanguage_iff]
  rintro ⟨S, hkS, hC⟩
  let I := literalUnitLeafVimaxInstance Φ
  have hI57 : I.nV = 57 := hNV
  let cap : Assignment (UnitHom (Fin I.nV)) ℤ := vimaxInstanceCap I
  let capS : Assignment (UnitHom (Fin I.nV)) ℤ := deleteVertsCap cap S
  have hcap : 0 ≤ cap := vimaxInstanceCap_nonneg I
  let hCapLeOne := @satWitness_literalCap_le_one
  let hCapZero := @satWitness_literalCap_zero
  have hCapD1 : ∀ w : ℕ, literalUnitLeafCapRaw Φ 0 w ≤ 2 := fun w ↦
    literalUnitLeafCapRaw_le_two Φ (by omega)
  have hCapA : ∀ w : ℕ, literalUnitLeafCapRaw Φ 3 w ≤ 2 := fun w ↦
    literalUnitLeafCapRaw_le_two Φ (by omega)
  let R : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ x.1 = 2 ∨ 33 ≤ x.1
  let KR : Finset (Fin I.nV) := insert I.keyVertex R
  have hkR : I.keyVertex ∉ R := by
    intro h
    have hval := (mem_filter.mp h).2
    have h1 : I.keyVertex.1 = 1 := rfl
    omega
  have hkKR : I.keyVertex ∈ KR := mem_insert_self _ _
  have hClosedR : ∀ u ∈ R, ∀ w ∉ R, cap (.edge : UnitHom _ u w) = 0 := by
    intro u hu w hw
    simp only [R, mem_filter, mem_univ, true_and] at hu hw
    change ((literalUnitLeafCapRaw Φ u.1 w.1 : ℕ) : ℤ) = 0
    have huB : u.1 < 57 := hI57 ▸ u.2
    have hwB : w.1 < 57 := hI57 ▸ w.2
    have h0 : literalUnitLeafCapRaw Φ u.1 w.1 = 0 := by apply hCapZero <;> omega
    simp [h0]
  have hClosedKR : ∀ u ∈ KR, ∀ w ∉ KR, cap (.edge : UnitHom _ u w) = 0 := by
    intro u hu w hw
    rcases mem_insert.mp hu with hEq | huR
    · have hwR : w ∉ R := fun h ↦ hw (mem_insert.mpr (Or.inr h))
      simp only [R, mem_filter, mem_univ, true_and, not_or] at hwR
      change ((literalUnitLeafCapRaw Φ u.1 w.1 : ℕ) : ℤ) = 0
      have hu1 : u.1 = 1 := congrArg Fin.val hEq
      have hw2 : w.1 ≠ 2 := hwR.1
      have h0 : literalUnitLeafCapRaw Φ u.1 w.1 = 0 := by apply hCapZero <;> omega
      simp [h0]
    · exact hClosedR u huR w (fun h ↦ hw (mem_insert.mpr (Or.inr h)))
  have hSumEq : allPairsVitality capS I.keyVertex =
      ∑ s ∈ univ \ KR, ∑ t ∈ R, pairVitality capS I.keyVertex s t := by
    rw [allPairsVitality_eq_sum_erase]
    have hSub : univ \ KR ⊆ univ.erase I.keyVertex := fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hx).2 (h ▸ hkKR), mem_univ x⟩
    rw [← sum_subset hSub]
    · refine sum_congr rfl fun s hs ↦ ?_
      have hSubR : R ⊆ univ.erase I.keyVertex := fun t ht ↦
        mem_erase.mpr ⟨fun h ↦ hkR (h ▸ ht), mem_univ t⟩
      rw [← sum_subset hSubR]
      intro t ht htNotR
      exact pairVitality_eq_zero_of_compl_forwardClosed
        (deleteVertsCap_nonneg hcap S) hkKR
        (fun u hu w hw ↦ by
          by_cases h0 : cap (.edge : UnitHom _ u w) = 0
          · exact le_antisymm ((deleteVertsCap_le hcap S u w _).trans_eq h0)
              (deleteVertsCap_nonneg hcap S u w _)
          · exact absurd (hClosedKR u hu w hw) h0)
        (mem_sdiff.mp hs).2
        (fun h ↦ (mem_insert.mp h).elim (mem_erase.mp ht).1 htNotR)
    · intro s hsErase hsKR
      exact sum_eq_zero fun t _ ↦ pairVitality_eq_zero_of_forwardClosed
        (deleteVertsCap_nonneg hcap S) hkR
        (fun u hu w hw ↦ by
          by_cases h0 : cap (.edge : UnitHom _ u w) = 0
          · exact le_antisymm ((deleteVertsCap_le hcap S u w _).trans_eq h0)
              (deleteVertsCap_nonneg hcap S u w _)
          · exact absurd (hClosedR u hu w hw) h0)
        (by
          by_contra hsNotR
          exact hsKR (mem_sdiff.mpr ⟨mem_univ s,
            fun h ↦ (mem_insert.mp h).elim (fun heq ↦ (mem_erase.mp hsErase).1 heq) hsNotR⟩))
  let SZero : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ x.1 = 0
  let SSrc : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ 9 ≤ x.1 ∧ x.1 < 33
  let SMid : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ 3 ≤ x.1 ∧ x.1 ≤ 8
  let RD2 : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ x.1 = 2
  let RSnk : Finset (Fin I.nV) := univ.filter fun x : Fin I.nV ↦ 33 ≤ x.1
  have hSZeroCard : SZero.card ≤ 1 := by
    calc SZero.card ≤ ({⟨0, by omega⟩} : Finset (Fin I.nV)).card :=
          card_le_card fun x hx ↦ mem_singleton.mpr (Fin.ext (mem_filter.mp hx).2)
      _ = 1 := card_singleton _
  have hSSrcCard : SSrc.card ≤ 24 := by
    calc SSrc.card = (SSrc.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Ico 9 33).card := card_le_card fun n hn ↦ by
          rcases mem_image.mp hn with ⟨x, hx, rfl⟩
          exact mem_Ico.mpr (mem_filter.mp hx).2
      _ = 24 := by simp
  have hSMidCard : SMid.card ≤ 6 := by
    calc SMid.card = (SMid.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Icc 3 8).card := card_le_card fun n hn ↦ by
          rcases mem_image.mp hn with ⟨x, hx, rfl⟩
          exact mem_Icc.mpr (mem_filter.mp hx).2
      _ = 6 := by simp
  have hRD2Card : RD2.card ≤ 1 := by
    calc RD2.card ≤ ({⟨2, by omega⟩} : Finset (Fin I.nV)).card :=
          card_le_card fun x hx ↦ mem_singleton.mpr (Fin.ext (mem_filter.mp hx).2)
      _ = 1 := card_singleton _
  have hRSnkCard : RSnk.card ≤ 24 := by
    calc RSnk.card = (RSnk.image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Ico 33 57).card := card_le_card fun n hn ↦ by
          rcases mem_image.mp hn with ⟨x, hx, rfl⟩
          have hx57 : x.1 < 57 := hI57 ▸ x.2
          exact mem_Ico.mpr ⟨(mem_filter.mp hx).2, hx57⟩
      _ = 24 := by simp
  have hInSnk : ∀ q : Fin I.nV, 33 ≤ q.1 →
      ∑ u : Fin I.nV, cap (.edge : UnitHom _ u q) ≤ 1 := by
    intro q hq
    have hq57 : q.1 < 57 := hI57 ▸ q.2
    let d2 : Fin I.nV := ⟨2, by omega⟩
    rw [← sum_subset (subset_univ {d2}) fun u _ hu ↦ by
      have hu2 : u.1 ≠ 2 := fun h ↦ hu (mem_singleton.mpr (Fin.ext h))
      change ((literalUnitLeafCapRaw Φ u.1 q.1 : ℕ) : ℤ) = 0
      have h0 : literalUnitLeafCapRaw Φ u.1 q.1 = 0 := by apply hCapZero <;> omega
      simp [h0], sum_singleton]
    change ((literalUnitLeafCapRaw Φ 2 q.1 : ℕ) : ℤ) ≤ 1
    have h1 : literalUnitLeafCapRaw Φ 2 q.1 ≤ 1 := by apply hCapLeOne <;> omega
    exact_mod_cast h1
  have hOutSrc : ∀ p : Fin I.nV, 9 ≤ p.1 → p.1 < 33 →
      ∑ w : Fin I.nV, cap (.edge : UnitHom _ p w) ≤ 1 := by
    intro p hp1 hp2
    let d1 : Fin I.nV := ⟨0, by omega⟩
    rw [← sum_subset (subset_univ {d1}) fun w _ hw ↦ by
      have hw0 : w.1 ≠ 0 := fun h ↦ hw (mem_singleton.mpr (Fin.ext h))
      change ((literalUnitLeafCapRaw Φ p.1 w.1 : ℕ) : ℤ) = 0
      have h0 : literalUnitLeafCapRaw Φ p.1 w.1 = 0 := by apply hCapZero <;> omega
      simp [h0], sum_singleton]
    change ((literalUnitLeafCapRaw Φ p.1 0 : ℕ) : ℤ) ≤ 1
    have h1 : literalUnitLeafCapRaw Φ p.1 0 ≤ 1 := by apply hCapLeOne <;> omega
    exact_mod_cast h1
  have hOutD1 : ∀ s : Fin I.nV, s.1 = 0 →
      ∑ w : Fin I.nV, cap (.edge : UnitHom _ s w) ≤ 3 := by
    intro s hs
    let targets : Finset (Fin I.nV) := {⟨3, by omega⟩, ⟨7, by omega⟩}
    rw [← sum_subset (subset_univ targets) fun w _ hw ↦ by
      simp only [targets, mem_insert, mem_singleton, not_or, Fin.ext_iff] at hw
      change ((literalUnitLeafCapRaw Φ s.1 w.1 : ℕ) : ℤ) = 0
      have h0 : literalUnitLeafCapRaw Φ s.1 w.1 = 0 := by apply hCapZero <;> omega
      simp [h0]]
    have hle : ∑ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 ≤ 3 := by
      rw [sum_insert (by simp [Fin.ext_iff]), sum_singleton]
      dsimp only
      have ha : literalUnitLeafCapRaw Φ s.1 3 ≤ 2 := hs ▸ hCapD1 3
      have hu : literalUnitLeafCapRaw Φ s.1 7 ≤ 1 := by apply hCapLeOne <;> omega
      omega
    change ∑ w ∈ targets, (literalUnitLeafCapRaw Φ s.1 w.1 : ℤ) ≤ 3
    exact_mod_cast hle
  have hOutMid : ∀ s : Fin I.nV, 3 ≤ s.1 → s.1 ≤ 8 →
      ∑ w : Fin I.nV, cap (.edge : UnitHom _ s w) ≤ 4 := by
    intro s hs1 hs2
    let targets : Finset (Fin I.nV) :=
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩}
    rw [← sum_subset (subset_univ targets) fun w _ hw ↦ by
      simp only [targets, mem_insert, mem_singleton, not_or, Fin.ext_iff] at hw
      change ((literalUnitLeafCapRaw Φ s.1 w.1 : ℕ) : ℤ) = 0
      have h0 : literalUnitLeafCapRaw Φ s.1 w.1 = 0 := by apply hCapZero <;> omega
      simp [h0]]
    change ∑ w ∈ targets, (literalUnitLeafCapRaw Φ s.1 w.1 : ℤ) ≤ 4
    have hle : ∑ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 ≤ 4 := by
      have hSumTwoZero : ∀ (z₁ z₂ : Fin I.nV), z₁ ∈ targets → z₂ ∈ targets → z₁ ≠ z₂ →
          literalUnitLeafCapRaw Φ s.1 z₁.1 = 0 → literalUnitLeafCapRaw Φ s.1 z₂.1 = 0 →
          (∀ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 ≤ 1) →
          ∑ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 ≤ 4 := by
        intro z₁ z₂ hz₁ hz₂ hne h01 h02 hbound
        have hEqSub : ∑ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 =
            ∑ w ∈ (targets.erase z₁).erase z₂, literalUnitLeafCapRaw Φ s.1 w.1 := by
          rw [← sum_erase_add targets (fun w ↦ literalUnitLeafCapRaw Φ s.1 w.1) hz₁, h01,
            add_zero, ← sum_erase_add (targets.erase z₁)
              (fun w ↦ literalUnitLeafCapRaw Φ s.1 w.1) (mem_erase.mpr ⟨hne.symm, hz₂⟩),
            h02, add_zero]
        have hcard : ((targets.erase z₁).erase z₂).card ≤ 4 := by
          have hc1 : (targets.erase z₁).card + 1 = targets.card := card_erase_add_one hz₁
          have hc2 : ((targets.erase z₁).erase z₂).card + 1 = (targets.erase z₁).card :=
            card_erase_add_one (mem_erase.mpr ⟨hne.symm, hz₂⟩)
          have htc : targets.card ≤ 6 := by
            refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
            refine (card_insert_le _ _).trans (Nat.succ_le_succ (by simp))
          omega
        calc
          ∑ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1
              = ∑ w ∈ (targets.erase z₁).erase z₂, literalUnitLeafCapRaw Φ s.1 w.1 := hEqSub
          _ ≤ ∑ _w ∈ (targets.erase z₁).erase z₂, 1 :=
              sum_le_sum fun w hw ↦ hbound w (mem_of_mem_erase (mem_of_mem_erase hw))
          _ = ((targets.erase z₁).erase z₂).card := by simp
          _ ≤ 4 := hcard
      by_cases hs3 : s.1 = 3
      · rw [hs3]
        let t3 : Finset (Fin I.nV) := {⟨5, by omega⟩, ⟨6, by omega⟩}
        have ht3 : t3 ⊆ targets := fun w hw ↦ by
          simp only [t3, targets, mem_insert, mem_singleton] at hw ⊢
          rcases hw with rfl | rfl <;> simp
        rw [← sum_subset ht3 fun w hw hwNot ↦ by
          simp only [t3, mem_insert, mem_singleton, not_or, Fin.ext_iff] at hwNot
          apply hCapZero <;> omega]
        rw [sum_insert (by simp [Fin.ext_iff]), sum_singleton]
        dsimp only
        have h5 := hCapA 5; have h6 := hCapA 6; omega
      · have hle1 : ∀ w ∈ targets, literalUnitLeafCapRaw Φ s.1 w.1 ≤ 1 := fun w _ ↦ by
          apply hCapLeOne <;> omega
        rcases (show s.1 = 4 ∨ s.1 = 5 ∨ s.1 = 6 ∨ s.1 = 7 ∨ s.1 = 8 by omega) with
          hs0 | hs0 | hs0 | hs0 | hs0
        · refine hSumTwoZero ⟨2, by omega⟩ ⟨4, by omega⟩ (by simp [targets])
            (by simp [targets]) (by simp [Fin.ext_iff]) (by dsimp only; apply hCapZero <;> omega)
            (by dsimp only; apply hCapZero <;> omega) hle1
        · refine hSumTwoZero ⟨1, by omega⟩ ⟨6, by omega⟩ (by simp [targets])
            (by simp [targets]) (by simp [Fin.ext_iff]) (by dsimp only; apply hCapZero <;> omega)
            (by dsimp only; apply hCapZero <;> omega) hle1
        · refine hSumTwoZero ⟨1, by omega⟩ ⟨5, by omega⟩ (by simp [targets])
            (by simp [targets]) (by simp [Fin.ext_iff]) (by dsimp only; apply hCapZero <;> omega)
            (by dsimp only; apply hCapZero <;> omega) hle1
        · refine hSumTwoZero ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [targets])
            (by simp [targets]) (by simp [Fin.ext_iff]) (by dsimp only; apply hCapZero <;> omega)
            (by dsimp only; apply hCapZero <;> omega) hle1
        · refine hSumTwoZero ⟨2, by omega⟩ ⟨4, by omega⟩ (by simp [targets])
            (by simp [targets]) (by simp [Fin.ext_iff]) (by dsimp only; apply hCapZero <;> omega)
            (by dsimp only; apply hCapZero <;> omega) hle1
    exact_mod_cast hle
  have hLeftSub : univ \ KR ⊆ SZero ∪ SSrc ∪ SMid := by
    intro s hs
    have hsNotKR := (mem_sdiff.mp hs).2
    simp only [KR, R, mem_insert, mem_filter, mem_univ, true_and, not_or, Fin.ext_iff]
      at hsNotKR
    have hk1 : I.keyVertex.1 = 1 := rfl
    have hs33 : s.1 < 33 := by omega
    have hs1 : s.1 ≠ 1 := by omega
    have hs2 : s.1 ≠ 2 := hsNotKR.2.1
    simp only [mem_union, SZero, SSrc, SMid, mem_filter, mem_univ, true_and]
    omega
  have hRightSub : R ⊆ RD2 ∪ RSnk := fun t ht ↦ by
    simp only [R, RD2, RSnk, mem_union, mem_filter, mem_univ, true_and] at ht ⊢
    exact ht
  have hPairNonneg : ∀ s t, 0 ≤ pairVitality capS I.keyVertex s t := fun s t ↦
    pairVitality_nonneg (deleteVertsCap_nonneg hcap S) I.keyVertex s t
  have hRowD1 : ∀ s ∈ SZero, (∑ t ∈ R, pairVitality capS I.keyVertex s t) ≤ 27 := fun s hs ↦ by
    have hs0 : s.1 = 0 := (mem_filter.mp hs).2
    calc
      ∑ t ∈ R, pairVitality capS I.keyVertex s t
          ≤ ∑ t ∈ RD2 ∪ RSnk, pairVitality capS I.keyVertex s t :=
            sum_le_sum_of_subset_of_nonneg hRightSub fun t _ _ ↦ hPairNonneg s t
      _ ≤ (∑ t ∈ RD2, pairVitality capS I.keyVertex s t) +
            (∑ t ∈ RSnk, pairVitality capS I.keyVertex s t) :=
          sum_union_le_of_nonneg RD2 RSnk _ fun t ↦ hPairNonneg s t
      _ ≤ (∑ _t ∈ RD2, (3 : ℤ)) + (∑ _t ∈ RSnk, (1 : ℤ)) :=
          add_le_add
            (sum_le_sum fun t _ ↦
              (pairVitality_le_outCap hcap S I.keyVertex s t).trans (hOutD1 s hs0))
            (sum_le_sum fun t ht ↦
              (pairVitality_le_inCap hcap S I.keyVertex s t).trans
                (hInSnk t (mem_filter.mp ht).2))
      _ = (RD2.card : ℤ) * 3 + (RSnk.card : ℤ) * 1 := by simp
      _ ≤ 27 := by omega
  have hRowSrc : ∀ s ∈ SSrc, (∑ t ∈ R, pairVitality capS I.keyVertex s t) ≤ 25 := fun s hs ↦ by
    obtain ⟨hs1, hs2⟩ := (mem_filter.mp hs).2
    calc
      ∑ t ∈ R, pairVitality capS I.keyVertex s t
          ≤ ∑ _t ∈ R, (1 : ℤ) := sum_le_sum fun t _ ↦
            (pairVitality_le_outCap hcap S I.keyVertex s t).trans (hOutSrc s hs1 hs2)
      _ = (R.card : ℤ) := by simp
      _ ≤ ((RD2 ∪ RSnk).card : ℤ) := by exact_mod_cast card_le_card hRightSub
      _ ≤ (RD2.card : ℤ) + (RSnk.card : ℤ) := by
          exact_mod_cast card_union_le RD2 RSnk
      _ ≤ 25 := by omega
  have hRowMid : ∀ s ∈ SMid, (∑ t ∈ R, pairVitality capS I.keyVertex s t) ≤ 100 := fun s hs ↦ by
    obtain ⟨hs1, hs2⟩ := (mem_filter.mp hs).2
    calc
      ∑ t ∈ R, pairVitality capS I.keyVertex s t
          ≤ ∑ _t ∈ R, (4 : ℤ) := sum_le_sum fun t _ ↦
            (pairVitality_le_outCap hcap S I.keyVertex s t).trans (hOutMid s hs1 hs2)
      _ = (R.card : ℤ) * 4 := by simp
      _ ≤ ((RD2.card : ℤ) + (RSnk.card : ℤ)) * 4 := by
          have hrc : R.card ≤ RD2.card + RSnk.card :=
            (card_le_card hRightSub).trans (card_union_le _ _)
          have hrcZ : (R.card : ℤ) ≤ (RD2.card : ℤ) + (RSnk.card : ℤ) := by exact_mod_cast hrc
          linarith
      _ ≤ 100 := by omega
  have hBound : allPairsVitality capS I.keyVertex ≤ 1227 := by
    rw [hSumEq]
    calc
      ∑ s ∈ univ \ KR, ∑ t ∈ R, pairVitality capS I.keyVertex s t
          ≤ ∑ s ∈ SZero ∪ SSrc ∪ SMid, ∑ t ∈ R, pairVitality capS I.keyVertex s t :=
            sum_le_sum_of_subset_of_nonneg hLeftSub fun s _ _ ↦ sum_nonneg fun t _ ↦ hPairNonneg s t
      _ ≤ (∑ s ∈ SZero, ∑ t ∈ R, pairVitality capS I.keyVertex s t) +
            (∑ s ∈ SSrc, ∑ t ∈ R, pairVitality capS I.keyVertex s t) +
            (∑ s ∈ SMid, ∑ t ∈ R, pairVitality capS I.keyVertex s t) := by
          have hnn : ∀ s : Fin I.nV, 0 ≤ ∑ t ∈ R, pairVitality capS I.keyVertex s t := fun s ↦
            sum_nonneg fun t _ ↦ hPairNonneg s t
          have h12 := sum_union_le_of_nonneg SZero SSrc _ hnn
          have h123 := sum_union_le_of_nonneg (SZero ∪ SSrc) SMid _ hnn
          linarith
      _ ≤ (∑ _s ∈ SZero, (27 : ℤ)) + (∑ _s ∈ SSrc, (25 : ℤ)) + (∑ _s ∈ SMid, (100 : ℤ)) :=
          add_le_add (add_le_add (sum_le_sum hRowD1) (sum_le_sum hRowSrc)) (sum_le_sum hRowMid)
      _ = (SZero.card : ℤ) * 27 + (SSrc.card : ℤ) * 25 + (SMid.card : ℤ) * 100 := by simp
      _ ≤ 1227 := by omega
  change (I.threshold : ℤ) ≤ allPairsVitality capS I.keyVertex at hC
  rw [hThr] at hC
  omega

/-- **Existence of a Literal Appendix A Counterexample**: `Computability.satWitnessThreeSAT`
belongs to `Computability.threeSATLanguage`, whereas its literal unit-capacity Appendix A VIMAX
encoding fails `vimaxLanguage`. -/
theorem exists_literalUnitLeaf_sat_not_mem :
    ∃ Φ : Computability.ThreeSATInstance,
      Φ ∈ Computability.threeSATLanguage ∧
        literalUnitLeafVimaxInstance Φ ∉ vimaxLanguage :=
  ⟨Computability.satWitnessThreeSAT, Computability.satWitnessThreeSAT_mem,
    literalUnitLeaf_satWitness_not_mem⟩

end LiteralAppendixAErratum

end Papers.arxiv_2302_01227
