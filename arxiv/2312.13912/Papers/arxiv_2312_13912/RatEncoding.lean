module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.Reduction
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Rational RMDP / TBSG Encoding, Linear-Size Reduction (Theorem 3), and Bellman LP Characterizations

This module formalizes:
1. Concrete finite rational encodings `RatPolytopicRMDP` and `RatTBSG` (Appendix B,
   `main.tex:779`) with signed-binary integer numerators/denominators (`encIntBin`) and unary
   state/action list cardinalities (`encUnary`), together with their semantic interpretations
   `RatPolytopicRMDP.toPolytopicRMDP`.
2. **Theorem 3** (`\label{thm:complexity}`, `main.tex:319-321` & Appendix B, `main.tex:770-816`):
   the computable reduction `reduceRatRMDP : RatPolytopicRMDP → RatTBSG`, proving:
   - exact Appendix B size identities for all 5 components (`States`, `Actions`,
     `Transition function`, `Reward function`, `Initial state`),
   - linear total size `G.totalSize ≤ 4 * M.totalSize`,
   - multi-tape Turing machine polynomial-time computability
     `ComputableInPolyTime reduceRatRMDP encRatRMDP encRatTBSG`, and
   - exact semantic preservation against `inducedTBSG (M.toPolytopicRMDP hM)`.
3. Direct RMDP multichain Bellman LP characterizations (`rmdpOptValLimAvg_ge_iff_exists_bellman`,
   `rmdpOptValLimAvg_lt_iff_exists_bellman`) and two-level discounted Bellman LP characterizations
   (`rmdpOptValDisc_ge_iff_exists_bellman`, `rmdpOptValDisc_lt_iff_exists_bellman`), used by
   `Complexity.lean` to prove Corollary 2 (`NP ∩ coNP`) for both long-run average and
   discounted-sum objectives without introducing irrational `√γ`.
-/

public section

open Turing.MultiTapeTM ComputableInPolyTime

namespace Papers.arxiv_2312_13912

section RationalModels

/-- Concrete finite rational representation of a polytopic RMDP (`arXiv:2312.13912`, Appendix B,
`main.tex:779`):
- `nStates` and `nActions` represent the state and action lists `S = {0, ..., nStates - 1}` and
  `A = {0, ..., nActions - 1}`,
- `init` is the initial state `s₀ < nStates`,
- `rewards[s][a] = (rNum, rDen)` encodes the rational reward `rNum / rDen` with `rDen > 0`,
- `vertices[s][a]` is a nonempty list of polytope vertex weight vectors `w : List ℤ` of length
  `nStates` with `w[s'] ≥ 0` and `w.sum > 0`, encoding `p(s') = w[s'] / w.sum`. -/
@[ext]
structure RatPolytopicRMDP where
  /-- Number of states `|S|`. -/
  nStates : ℕ
  /-- Number of actions `|A|`. -/
  nActions : ℕ
  /-- Initial state index `s₀`. -/
  init : ℕ
  /-- Rational reward table `(rNum, rDen)` indexed by `(s, a)`. -/
  rewards : List (List (ℤ × ℤ))
  /-- Polytope vertex weight lists indexed by `(s, a)`. -/
  vertices : List (List (List (List ℤ)))
  deriving DecidableEq

/-- Bitstring encoding of `RatPolytopicRMDP`: unary state/action counts and initial state, framed
lists of signed-binary integers for rewards and vertex weights. -/
enc_structure encRatRMDP : RatPolytopicRMDP where
  nStates : encUnary,
  nActions : encUnary,
  init : encUnary,
  rewards : (encList (encList (encPair encIntBin encIntBin))),
  vertices : (encList (encList (encList (encList encIntBin))))

/-- Concrete finite rational representation of a turn-based stochastic game (`arXiv:2312.13912`,
Appendix B, `main.tex:777-815`) using sparse transition tables `List (ℕ × ℤ)` so Dirac transitions
have constant `O(1)` size. -/
@[ext]
structure RatTBSG where
  /-- Number of states `|S_G|`. -/
  nStates : ℕ
  /-- Player ownership bits (`true` for Max, `false` for Min). -/
  isMax : List Bool
  /-- Number of distinct actions `|A_G|`. -/
  nActions : ℕ
  /-- Available global action indices per state. -/
  avail : List (List ℕ)
  /-- Sparse rational transition distributions `(targetState, weight)` per state and action slot. -/
  transitions : List (List (List (ℕ × ℤ)))
  /-- Rational rewards `(rNum, rDen)` per state and action slot. -/
  rewards : List (List (ℤ × ℤ))
  /-- Initial state index `s₀`. -/
  init : ℕ
  deriving DecidableEq

/-- Bitstring encoding of `RatTBSG`. -/
enc_structure encRatTBSG : RatTBSG where
  nStates : encUnary,
  isMax : encBits,
  nActions : encUnary,
  avail : (encList (encList encUnary)),
  transitions : (encList (encList (encList (encPair encUnary encIntBin)))),
  rewards : (encList (encList (encPair encIntBin encIntBin))),
  init : encUnary

/-- Safe lookup of the rational reward `(rNum, rDen)` at `(s, a)`. -/
@[expose] def RatPolytopicRMDP.rewardAt (M : RatPolytopicRMDP) (s a : ℕ) : ℤ × ℤ :=
  (M.rewards.getD s []).getD a (0, 1)

/-- Safe lookup of the vertex weight list `V_{s,a}` at `(s, a)`. -/
@[expose] def RatPolytopicRMDP.vertsAt (M : RatPolytopicRMDP) (s a : ℕ) : List (List ℤ) :=
  (M.vertices.getD s []).getD a []

/-- Decidable well-formedness check for `RatPolytopicRMDP`. -/
@[expose] def RatPolytopicRMDP.isValid (M : RatPolytopicRMDP) : Bool :=
  decide (0 < M.nStates) &&
  decide (0 < M.nActions) &&
  decide (M.init < M.nStates) &&
  decide (M.rewards.length = M.nStates) &&
  M.rewards.all (fun row ↦
    decide (row.length = M.nActions) && row.all (fun p ↦ decide (0 < p.2))) &&
  decide (M.vertices.length = M.nStates) &&
  M.vertices.all (fun row ↦
    decide (row.length = M.nActions) &&
    row.all (fun vs ↦
      !vs.isEmpty &&
      vs.all (fun w ↦
        decide (w.length = M.nStates) &&
        w.all (fun x ↦ decide (0 ≤ x)) &&
        decide (0 < w.sum))))

/-- `RatPolytopicRMDP.isValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ratRMDP_isValid :
    ComputableInPolyTime RatPolytopicRMDP.isValid encRatRMDP encBool := by
  have h : RatPolytopicRMDP.isValid = fun M ↦
      decide (0 < M.nStates) &&
      decide (0 < M.nActions) &&
      decide (M.init < M.nStates) &&
      decide (M.rewards.length = M.nStates) &&
      M.rewards.all (fun row ↦
        decide (row.length = M.nActions) && row.all (fun p ↦ decide (0 < p.2))) &&
      decide (M.vertices.length = M.nStates) &&
      M.vertices.all (fun row ↦
        decide (row.length = M.nActions) &&
        row.all (fun vs ↦
          !vs.isEmpty &&
          vs.all (fun w ↦
            decide (w.length = M.nStates) &&
            w.all (fun x ↦ decide (0 ≤ x)) &&
            decide (0 < w.sum)))) := rfl
  rw [h]
  open Papers.arxiv_2312_13912 in
  refine bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · apply allWithInput (by fun_prop)
    apply bool_and' (by fun_prop)
    apply allWithInput (by fun_prop)
    fun_prop
  · fun_prop
  · apply allWithInput (by fun_prop)
    apply bool_and' (by fun_prop)
    apply allWithInput (by fun_prop)
    apply bool_and' (by fun_prop)
    apply allWithInput (by fun_prop)
    apply bool_and' (bool_and' (by fun_prop) ?_) (by fun_prop)
    apply allWithInput (by fun_prop)
    fun_prop

/-! ### Semantic Interpretation of Valid `RatPolytopicRMDP` -/

lemma RatPolytopicRMDP.nStates_pos {M : RatPolytopicRMDP} (h : M.isValid = true) :
    0 < M.nStates := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1

lemma RatPolytopicRMDP.nActions_pos {M : RatPolytopicRMDP} (h : M.isValid = true) :
    0 < M.nActions := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.2

lemma RatPolytopicRMDP.init_lt {M : RatPolytopicRMDP} (h : M.isValid = true) :
    M.init < M.nStates := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2

lemma RatPolytopicRMDP.rewards_length {M : RatPolytopicRMDP} (h : M.isValid = true) :
    M.rewards.length = M.nStates := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2

lemma RatPolytopicRMDP.vertices_length {M : RatPolytopicRMDP} (h : M.isValid = true) :
    M.vertices.length = M.nStates := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

lemma RatPolytopicRMDP.rewards_row_length {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) :
    (M.rewards[s.1]'(by rw [M.rewards_length h]; exact s.2)).length = M.nActions := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (h.1.1.2 _ (List.getElem_mem _)).1

lemma RatPolytopicRMDP.vertices_row_length {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) :
    (M.vertices[s.1]'(by rw [M.vertices_length h]; exact s.2)).length = M.nActions := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (h.2 _ (List.getElem_mem _)).1

lemma RatPolytopicRMDP.rewardAt_eq_getElem {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) :
    M.rewardAt s.1 a.1 =
      (M.rewards[s.1]'(by rw [M.rewards_length h]; exact s.2))[a.1]'(by
        rw [M.rewards_row_length h s]; exact a.2) := by
  have hs : s.1 < M.rewards.length := by rw [M.rewards_length h]; exact s.2
  have ha : a.1 < M.rewards[s.1].length := by rw [M.rewards_row_length h s]; exact a.2
  rw [rewardAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ha]

lemma RatPolytopicRMDP.vertsAt_eq_getElem {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) :
    M.vertsAt s.1 a.1 =
      (M.vertices[s.1]'(by rw [M.vertices_length h]; exact s.2))[a.1]'(by
        rw [M.vertices_row_length h s]; exact a.2) := by
  have hs : s.1 < M.vertices.length := by rw [M.vertices_length h]; exact s.2
  have ha : a.1 < M.vertices[s.1].length := by rw [M.vertices_row_length h s]; exact a.2
  rw [vertsAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ha]

lemma RatPolytopicRMDP.rewardAt_den_pos {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) : 0 < (M.rewardAt s.1 a.1).2 := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hs : s.1 < M.rewards.length := by rw [h.1.1.1.2]; exact s.2
  have hrow := h.1.1.2 M.rewards[s.1] (List.getElem_mem hs)
  have ha : a.1 < M.rewards[s.1].length := by rw [hrow.1]; exact a.2
  have hp := hrow.2 (M.rewards[s.1][a.1]) (List.getElem_mem ha)
  simpa only [rewardAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ha] using hp

lemma RatPolytopicRMDP.vertsAt_nonempty {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) : M.vertsAt s.1 a.1 ≠ [] := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  have hs : s.1 < M.vertices.length := by rw [h.1.2]; exact s.2
  have hrow := h.2 M.vertices[s.1] (List.getElem_mem hs)
  have ha : a.1 < M.vertices[s.1].length := by rw [hrow.1]; exact a.2
  have hvs := hrow.2 (M.vertices[s.1][a.1]) (List.getElem_mem ha)
  simpa only [vertsAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ha] using hvs.1

lemma RatPolytopicRMDP.vertsAt_valid {M : RatPolytopicRMDP} (h : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) {w : List ℤ} (hw : w ∈ M.vertsAt s.1 a.1) :
    w.length = M.nStates ∧ (∀ x ∈ w, 0 ≤ x) ∧ 0 < w.sum := by
  simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hs : s.1 < M.vertices.length := by rw [h.1.2]; exact s.2
  have hrow := h.2 M.vertices[s.1] (List.getElem_mem hs)
  have ha : a.1 < M.vertices[s.1].length := by rw [hrow.1]; exact a.2
  have hvs := hrow.2 (M.vertices[s.1][a.1]) (List.getElem_mem ha)
  rw [vertsAt, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ha] at hw
  have hmem := hvs.2 w hw
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

/-- Convert a valid nonnegative integer weight vector `w` of length `n` with `0 < w.sum` to a
`PMF (Fin n)` with `p(j) = w[j] / w.sum`. -/
noncomputable def ratWeightsToPMF (n : ℕ) (w : List ℤ)
    (hlen : w.length = n) (hnn : ∀ x ∈ w, 0 ≤ x) (hpos : 0 < w.sum) : PMF (Fin n) :=
  PMF.ofFintype (fun j : Fin n ↦ ENNReal.ofReal ((w.getD j.1 0 : ℝ) / (w.sum : ℝ))) (by
    have hDpos : (0 : ℝ) < (w.sum : ℝ) := by exact_mod_cast hpos
    have hnn_j : ∀ j : Fin n, 0 ≤ (w.getD j.1 0 : ℝ) / (w.sum : ℝ) := fun j ↦ by
      apply div_nonneg _ hDpos.le
      have hj : j.1 < w.length := hlen.symm ▸ j.2
      rw [List.getD_eq_getElem _ _ hj]
      exact_mod_cast hnn w[j.1] (List.getElem_mem hj)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn_j j)]
    have hsum : ∑ j : Fin n, (w.getD j.1 0 : ℝ) / (w.sum : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hnum : (∑ j : Fin n, (w.getD j.1 0 : ℝ)) = (w.sum : ℝ) := by
        have h1 : (∑ j : Fin n, w.getD j.1 0) = w.sum := by
          subst hlen
          rw [← List.sum_ofFn (f := fun j : Fin w.length ↦ w.getD j.1 0)]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi2]
        exact_mod_cast h1
      rw [hnum, div_self hDpos.ne']
    rw [hsum, ENNReal.ofReal_one])

/-- Exact real transition probability of `ratWeightsToPMF`. -/
theorem pmfToReal_ratWeightsToPMF (n : ℕ) (w : List ℤ)
    (hlen : w.length = n) (hnn : ∀ x ∈ w, 0 ≤ x) (hpos : 0 < w.sum) (j : Fin n) :
    pmfToReal (ratWeightsToPMF n w hlen hnn hpos) j = (w.getD j.1 0 : ℝ) / (w.sum : ℝ) := by
  have hDpos : (0 : ℝ) < (w.sum : ℝ) := by exact_mod_cast hpos
  have hj : j.1 < w.length := hlen.symm ▸ j.2
  have hwj : (0 : ℝ) ≤ (w.getD j.1 0 : ℝ) := by
    rw [List.getD_eq_getElem _ _ hj]
    exact_mod_cast hnn w[j.1] (List.getElem_mem hj)
  rw [pmfToReal_eq, ratWeightsToPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg hwj hDpos.le)]

/-- Semantic interpretation of a valid `RatPolytopicRMDP` as a `PolytopicRMDP (Fin M.nStates)
(Fin M.nActions)` whose uncertainty polytope at `(s, a)` is the convex hull of its rational
vertices. -/
noncomputable def RatPolytopicRMDP.toPolytopicRMDP (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    PolytopicRMDP (Fin M.nStates) (Fin M.nActions) := by
  classical
  let verts : Fin M.nStates → Fin M.nActions → Finset (PMF (Fin M.nStates)) := fun s a ↦
    ((M.vertsAt s.1 a.1).attach.map fun ⟨w, hw⟩ ↦
      have hv := M.vertsAt_valid hM s a hw
      ratWeightsToPMF M.nStates w hv.1 hv.2.1 hv.2.2).toFinset
  exact
    { vertices := verts
      vertices_nonempty := fun s a ↦ by
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (M.vertsAt_nonempty hM s a)
        have hv := M.vertsAt_valid hM s a hw
        refine ⟨ratWeightsToPMF M.nStates w hv.1 hv.2.1 hv.2.2, ?_⟩
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩
      uncert := fun s a ↦
        {d : PMF (Fin M.nStates) | pmfToReal d ∈ convexHull ℝ (pmfToReal '' (verts s a : Set _))}
      vertices_subset := fun s a d hd ↦
        subset_convexHull ℝ _ (Set.mem_image_of_mem pmfToReal (Finset.mem_coe.mpr hd))
      uncert_subset_convexHull := fun _ _ _ hd ↦ by rcases hd with ⟨_, h, rfl⟩; exact h
      reward := fun s a ↦ ((M.rewardAt s.1 a.1).1 : ℝ) / ((M.rewardAt s.1 a.1).2 : ℝ)
      init := ⟨M.init, M.init_lt hM⟩ }

/-- Membership characterization for vertices of `M.toPolytopicRMDP hM`. -/
theorem RatPolytopicRMDP.mem_vertices_toPolytopicRMDP (M : RatPolytopicRMDP)
    (hM : M.isValid = true) (s : Fin M.nStates) (a : Fin M.nActions) (d : PMF (Fin M.nStates)) :
    d ∈ (M.toPolytopicRMDP hM).vertices s a ↔
      ∃ (w : List ℤ) (hw : w ∈ M.vertsAt s.1 a.1),
        let hv := M.vertsAt_valid hM s a hw
        d = ratWeightsToPMF M.nStates w hv.1 hv.2.1 hv.2.2 := by
  classical
  simp only [toPolytopicRMDP, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩

/-- Reward lookup for `M.toPolytopicRMDP hM`. -/
theorem RatPolytopicRMDP.reward_toPolytopicRMDP (M : RatPolytopicRMDP) (hM : M.isValid = true)
    (s : Fin M.nStates) (a : Fin M.nActions) :
    (M.toPolytopicRMDP hM).reward s a =
      ((M.rewardAt s.1 a.1).1 : ℝ) / ((M.rewardAt s.1 a.1).2 : ℝ) := by rfl

/-- Initial state of `M.toPolytopicRMDP hM`. -/
theorem RatPolytopicRMDP.init_toPolytopicRMDP (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    (M.toPolytopicRMDP hM).init = ⟨M.init, M.init_lt hM⟩ := by rfl

end RationalModels

section Theorem3LinearReduction

/-- Total number of polytope vertices `∑_{(s,a)} |V_{s,a}|` in `M`. -/
def RatPolytopicRMDP.totalVerts (M : RatPolytopicRMDP) : ℕ :=
  ((List.range M.nStates).flatMap fun s ↦
    (List.range M.nActions).flatMap fun a ↦ M.vertsAt s a).length

/-- Total number of transition-probability entries stored in `U^M`:
`∑_{(s,a)} ∑_{v ∈ V_{s,a}} |v|`. -/
def RatPolytopicRMDP.sizeUncert (M : RatPolytopicRMDP) : ℕ :=
  ((List.range M.nStates).flatMap fun s ↦
    (List.range M.nActions).flatMap fun a ↦
      (M.vertsAt s a).flatMap fun w ↦ w).length

/-- Total structural size `|S| + |A| + |U| + |r| + 1` of a polytopic RMDP (`main.tex:779`). -/
def RatPolytopicRMDP.totalSize (M : RatPolytopicRMDP) : ℕ :=
  M.nStates + M.nActions + M.sizeUncert + M.nStates * M.nActions + 1

/-- Total number of transition entries `∑_{u, act} |δ_G(u, act)|` in `G`. -/
def RatTBSG.sizeTrans (G : RatTBSG) : ℕ :=
  (G.transitions.flatMap fun row ↦ row.flatMap fun tr ↦ tr).length

/-- Total number of reward entries `|r_G|` in `G`. -/
def RatTBSG.sizeReward (G : RatTBSG) : ℕ :=
  (G.rewards.flatMap fun row ↦ row).length

/-- Total structural size `|S_G| + |A_G| + |δ_G| + |r_G| + 1` of a TBSG (`main.tex:777`). -/
def RatTBSG.totalSize (G : RatTBSG) : ℕ :=
  G.nStates + G.nActions + G.sizeTrans + G.sizeReward + 1

/-- Prefix count of vertices strictly before `(s, a)` in lexicographic order. -/
def RatPolytopicRMDP.vertOffset (M : RatPolytopicRMDP) (s a : ℕ) : ℕ :=
  ((List.range s).flatMap (fun s' ↦
      (List.range M.nActions).flatMap fun a' ↦ M.vertsAt s' a') ++
    (List.range a).flatMap fun a' ↦ M.vertsAt s a').length

/-- **Computable Reduction from Rational Polytopic RMDPs to Rational TBSGs**
(`arXiv:2312.13912`, Section 3.1 & Appendix B, `main.tex:276-297, 770-816`):
- States `0 .. n-1` are Max states `s ∈ S`; states `n + s*m + a` are Min states `(s, a) ∈ S × A`.
- Actions `0 .. m-1` are Max actions `a ∈ A`; actions `m + offset(s,a) + i` are Min actions
  `(s, a, v_i)`.
- From Max state `s` on action `a`: Dirac transition `[(n + s*m + a, 1)]` (size 1) and doubled
  reward `(2 * rNum, rDen)`.
- From Min state `(s, a)` on vertex `w ∈ V_{s,a}`: transition `(List.range n).map (s', w[s'])` and
  reward `(0, 1)`. -/
def reduceRatRMDP (M : RatPolytopicRMDP) : RatTBSG where
  nStates := M.nStates + M.nStates * M.nActions
  isMax := List.replicate M.nStates true ++ List.replicate (M.nStates * M.nActions) false
  nActions := M.nActions + M.totalVerts
  avail :=
    (List.range M.nStates).map (fun _ ↦ List.range M.nActions) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (List.range (M.vertsAt s a).length).map fun i ↦ M.nActions + M.vertOffset s a + i
  transitions :=
    (List.range M.nStates).map (fun s ↦
      (List.range M.nActions).map fun a ↦ [(M.nStates + s * M.nActions + a, (1 : ℤ))]) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (M.vertsAt s a).map fun w ↦
          (List.range M.nStates).map fun s' ↦ (s', w.getD s' 0)
  rewards :=
    (List.range M.nStates).map (fun s ↦
      (List.range M.nActions).map fun a ↦
        let p := M.rewardAt s a
        ((2 : ℤ) * p.1, p.2)) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (M.vertsAt s a).map fun _ ↦ ((0 : ℤ), (1 : ℤ))
  init := M.init

private lemma length_flatMap_range_const {α : Type*} (n : ℕ) (f : ℕ → List α) (c : ℕ)
    (hf : ∀ k < n, (f k).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)), hf k (Nat.lt_succ_self k)]
    ring

private lemma length_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x ↦ (f x).length).sum :=
  List.length_flatMap

private lemma vertsAt_totalVerts_le_sizeUncert (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    M.nStates * M.nActions ≤ M.totalVerts ∧ M.totalVerts ≤ M.sizeUncert := by
  have hn : 1 ≤ M.nStates := M.nStates_pos hM
  have h1 : ∀ s < M.nStates, ∀ a < M.nActions, 1 ≤ (M.vertsAt s a).length := fun s hs a ha ↦ by
    have hne := M.vertsAt_nonempty hM ⟨s, hs⟩ ⟨a, ha⟩
    exact Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne |>.ne')
  have h2 : ∀ s < M.nStates, ∀ a < M.nActions,
      (M.vertsAt s a).length ≤ ((M.vertsAt s a).flatMap fun w ↦ w).length := by
    intro s hs a ha
    rw [List.length_flatMap]
    have hall : ∀ w ∈ M.vertsAt s a, 1 ≤ w.length := fun w hw ↦ by
      rw [(M.vertsAt_valid hM ⟨s, hs⟩ ⟨a, ha⟩ hw).1]; exact hn
    have hsum : ∀ (L : List (List ℤ)), (∀ w ∈ L, 1 ≤ w.length) →
        L.length ≤ (L.map List.length).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hx := hL x (List.mem_cons_self ..)
        have hxs := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
        omega
    exact hsum (M.vertsAt s a) hall
  constructor
  · unfold RatPolytopicRMDP.totalVerts
    rw [List.length_flatMap]
    have hrow : ∀ s ∈ List.range M.nStates,
        M.nActions ≤ ((List.range M.nActions).flatMap fun a ↦ M.vertsAt s a).length := by
      intro s hs
      rw [List.mem_range] at hs
      rw [List.length_flatMap]
      have hgen : ∀ (L : List ℕ), (∀ a ∈ L, a < M.nActions) →
          L.length ≤ (L.map fun a ↦ (M.vertsAt s a).length).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hx := h1 s hs x (hL x (List.mem_cons_self ..))
          have hxs := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
          omega
      simpa only [List.length_range] using hgen (List.range M.nActions) (by simp)
    have hsum2 : ∀ (L : List ℕ), (∀ s ∈ L, s < M.nStates) →
        L.length * M.nActions ≤
          (L.map fun s ↦ ((List.range M.nActions).flatMap fun a ↦ M.vertsAt s a).length).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
        have hx := hrow x (List.mem_range.mpr (hL x (List.mem_cons_self ..)))
        have hxs := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
        omega
    simpa only [List.length_range] using hsum2 (List.range M.nStates) (by simp)
  · unfold RatPolytopicRMDP.totalVerts RatPolytopicRMDP.sizeUncert
    rw [List.length_flatMap, List.length_flatMap]
    have hsum_le : ∀ (L : List ℕ) (f g : ℕ → ℕ),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hfg x (List.mem_cons_self ..))
          (ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy))
    refine hsum_le (List.range M.nStates) _ _ fun s hs ↦ ?_
    rw [List.mem_range] at hs
    rw [List.length_flatMap, List.length_flatMap]
    exact hsum_le (List.range M.nActions) _ _ fun a ha ↦ h2 s hs a (List.mem_range.mp ha)

/-- **Theorem 3 (Size Bounds — Appendix B)** (`arXiv:2312.13912`, Section 3.2 & Appendix B,
`main.tex:319-321, 770-816`):
for any valid `RatPolytopicRMDP`, the reduced game `G = reduceRatRMDP M` satisfies the exact
component-wise size identities and linear total size bound:
1. `G.nStates = M.nStates + M.nStates * M.nActions` (`main.tex:784`),
2. `G.nActions = M.nActions + M.totalVerts` (`main.tex:790`),
3. `G.sizeTrans = M.nStates * M.nActions + M.sizeUncert` (`main.tex:804`),
4. `G.sizeReward = M.nStates * M.nActions + M.totalVerts` (`main.tex:808`),
5. `G.init = M.init` (`main.tex:812`),
6. `G.totalSize ≤ 4 * M.totalSize`. -/
theorem reduceRatRMDP_size_bounds (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    let G := reduceRatRMDP M
    G.nStates = M.nStates + M.nStates * M.nActions ∧
    G.nActions = M.nActions + M.totalVerts ∧
    G.sizeTrans = M.nStates * M.nActions + M.sizeUncert ∧
    G.sizeReward = M.nStates * M.nActions + M.totalVerts ∧
    G.init = M.init ∧
    G.totalSize ≤ 4 * M.totalSize := by
  have hS : (reduceRatRMDP M).nStates = M.nStates + M.nStates * M.nActions := rfl
  have hA : (reduceRatRMDP M).nActions = M.nActions + M.totalVerts := rfl
  have hI : (reduceRatRMDP M).init = M.init := rfl
  have hT : (reduceRatRMDP M).sizeTrans = M.nStates * M.nActions + M.sizeUncert := by
    unfold RatTBSG.sizeTrans reduceRatRMDP RatPolytopicRMDP.sizeUncert
    rw [List.flatMap_append, List.length_append]
    congr 1
    · rw [List.flatMap_map, length_flatMap_range_const M.nStates _ M.nActions]
      intro s _
      rw [List.flatMap_map, List.length_flatMap]
      simp
    · rw [List.flatMap_assoc, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun s hs ↦ ?_
      rw [List.mem_range] at hs
      rw [List.flatMap_map, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun a ha ↦ ?_
      rw [List.mem_range] at ha
      rw [List.flatMap_map, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun w hw ↦ ?_
      rw [List.length_map, List.length_range, (M.vertsAt_valid hM ⟨s, hs⟩ ⟨a, ha⟩ hw).1]
  have hR : (reduceRatRMDP M).sizeReward = M.nStates * M.nActions + M.totalVerts := by
    unfold RatTBSG.sizeReward reduceRatRMDP RatPolytopicRMDP.totalVerts
    rw [List.flatMap_append, List.length_append]
    congr 1
    · rw [List.flatMap_map, length_flatMap_range_const M.nStates _ M.nActions]
      intro s _; simp
    · rw [List.flatMap_assoc, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun s _ ↦ ?_
      rw [List.flatMap_map, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun a _ ↦ ?_
      simp
  obtain ⟨_, hvu⟩ := vertsAt_totalVerts_le_sizeUncert M hM
  have htot : (reduceRatRMDP M).totalSize ≤ 4 * M.totalSize := by
    unfold RatTBSG.totalSize RatPolytopicRMDP.totalSize
    rw [hS, hA, hT, hR]
    omega
  exact ⟨hS, hA, hT, hR, hI, htot⟩

/-- Safe vertex-list lookup `RatPolytopicRMDP.vertsAt` is computable in polynomial time. -/
theorem computableInPolyTime_vertsAt {α : Type} {encIn : α ↪ List Bool}
    {fM : α → RatPolytopicRMDP} {fs fa : α → ℕ}
    (hfM : ComputableInPolyTime fM encIn encRatRMDP)
    (hfs : ComputableInPolyTime fs encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (fM x).vertsAt (fs x) (fa x))
      encIn (encList (encList encIntBin)) := by
  unfold RatPolytopicRMDP.vertsAt
  open Papers.arxiv_2312_13912 in fun_prop

/-- Safe reward lookup `RatPolytopicRMDP.rewardAt` is computable in polynomial time. -/
theorem computableInPolyTime_rewardAt {α : Type} {encIn : α ↪ List Bool}
    {fM : α → RatPolytopicRMDP} {fs fa : α → ℕ}
    (hfM : ComputableInPolyTime fM encIn encRatRMDP)
    (hfs : ComputableInPolyTime fs encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (fM x).rewardAt (fs x) (fa x))
      encIn (encPair encIntBin encIntBin) := by
  unfold RatPolytopicRMDP.rewardAt
  open Papers.arxiv_2312_13912 in fun_prop

private lemma computableInPolyTime_totalVerts :
    ComputableInPolyTime RatPolytopicRMDP.totalVerts encRatRMDP encUnary := by
  unfold RatPolytopicRMDP.totalVerts
  open Papers.arxiv_2312_13912 in
  apply (ComputableInPolyTime.length (encList encIntBin)
    (encL := encList (encList encIntBin))).comp
  apply flatMapWithInput (by fun_prop)
  apply flatMapWithInput (by fun_prop)
  exact computableInPolyTime_vertsAt (by fun_prop) (by fun_prop) (by fun_prop)

private lemma computableInPolyTime_vertOffset :
    ComputableInPolyTime (fun p : (RatPolytopicRMDP × ℕ) × ℕ ↦ p.1.1.vertOffset p.1.2 p.2)
      (encPair (encPair encRatRMDP encUnary) encUnary) encUnary := by
  unfold RatPolytopicRMDP.vertOffset
  open Papers.arxiv_2312_13912 in
  apply (ComputableInPolyTime.length (encList encIntBin)
    (encL := encList (encList encIntBin))).comp
  apply listAppend'
  · apply flatMapWithInput (by fun_prop)
    apply flatMapWithInput (by fun_prop)
    exact computableInPolyTime_vertsAt (by fun_prop) (by fun_prop) (by fun_prop)
  · apply flatMapWithInput (by fun_prop)
    exact computableInPolyTime_vertsAt (by fun_prop) (by fun_prop) (by fun_prop)

private lemma computableInPolyTime_reduce_avail :
    ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).avail)
      encRatRMDP (encList (encList encUnary)) := by
  open Papers.arxiv_2312_13912 in
  change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦
    (List.range M.nStates).map (fun _ ↦ List.range M.nActions) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (List.range (M.vertsAt s a).length).map fun i ↦ M.nActions + M.vertOffset s a + i)
    encRatRMDP (encList (encList encUnary))
  apply listAppend'
  · apply mapWithInput (by fun_prop)
    fun_prop
  · apply flatMapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by
      have hlen := (ComputableInPolyTime.length (encList encIntBin)
        (encL := encList (encList encIntBin))).comp
        (computableInPolyTime_vertsAt
          (encIn := encPair (encPair encRatRMDP encUnary) encUnary)
          (fM := fun x ↦ x.1.1) (fs := fun x ↦ x.1.2) (fa := fun x ↦ x.2)
          (by fun_prop) (by fun_prop) (by fun_prop))
      exact ComputableInPolyTime.range.comp hlen)
    have h1 : ComputableInPolyTime (fun x : ((RatPolytopicRMDP × ℕ) × ℕ) × ℕ ↦
        x.1.1.1.nActions + x.1.1.1.vertOffset x.1.1.2 x.1.2)
        (encPair (encPair (encPair encRatRMDP encUnary) encUnary) encUnary) encUnary :=
      unary_add' (by fun_prop) (computableInPolyTime_vertOffset.comp (by fun_prop))
    exact unary_add' h1 (by fun_prop)

private lemma computableInPolyTime_vertToSparse :
    ComputableInPolyTime (fun p : ℕ × List ℤ ↦ (List.range p.1).map fun s' ↦ (s', p.2.getD s' 0))
      (encPair encUnary (encList encIntBin)) (encList (encPair encUnary encIntBin)) := by
  apply mapWithInput (encA := encUnary) (by fun_prop)
  have hs' : ComputableInPolyTime (fun x : (ℕ × List ℤ) × ℕ ↦ x.2)
      (encPair (encPair encUnary (encList encIntBin)) encUnary) encUnary := snd _ _
  have hw : ComputableInPolyTime (fun x : (ℕ × List ℤ) × ℕ ↦ x.1.2)
      (encPair (encPair encUnary (encList encIntBin)) encUnary) (encList encIntBin) :=
    (snd _ _).comp (fst _ _)
  exact hs'.prod (listGetDWithInput hw hs' (0 : ℤ))

private lemma computableInPolyTime_reduce_trans :
    ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).transitions)
      encRatRMDP (encList (encList (encList (encPair encUnary encIntBin)))) := by
  open Papers.arxiv_2312_13912 in
  change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦
    (List.range M.nStates).map (fun s ↦
      (List.range M.nActions).map fun a ↦ [(M.nStates + s * M.nActions + a, (1 : ℤ))]) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (M.vertsAt s a).map fun w ↦
          (List.range M.nStates).map fun s' ↦ (s', w.getD s' 0))
    encRatRMDP (encList (encList (encList (encPair encUnary encIntBin))))
  apply listAppend'
  · apply mapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by fun_prop)
    have hidx : ComputableInPolyTime (fun p : (RatPolytopicRMDP × ℕ) × ℕ ↦
        p.1.1.nStates + p.1.2 * p.1.1.nActions + p.2)
        (encPair (encPair encRatRMDP encUnary) encUnary) encUnary := by fun_prop
    have h1 : ComputableInPolyTime (fun _ : (RatPolytopicRMDP × ℕ) × ℕ ↦ (1 : ℤ))
        (encPair (encPair encRatRMDP encUnary) encUnary) encIntBin := const (1 : ℤ)
    have hnil : ComputableInPolyTime (fun _ : (RatPolytopicRMDP × ℕ) × ℕ ↦ ([] : List (ℕ × ℤ)))
        (encPair (encPair encRatRMDP encUnary) encUnary) (encList (encPair encUnary encIntBin)) :=
      const []
    exact cons' (hidx.prod h1) hnil
  · apply flatMapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encList encIntBin)
      (computableInPolyTime_vertsAt (encIn := encPair (encPair encRatRMDP encUnary) encUnary)
        (fM := fun x ↦ x.1.1) (fs := fun x ↦ x.1.2) (fa := fun x ↦ x.2)
        (by fun_prop) (by fun_prop) (by fun_prop))
    have hnS : ComputableInPolyTime (fun x : ((RatPolytopicRMDP × ℕ) × ℕ) × List ℤ ↦
        x.1.1.1.nStates)
        (encPair (encPair (encPair encRatRMDP encUnary) encUnary) (encList encIntBin)) encUnary :=
      encRatRMDP_nStates_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    exact computableInPolyTime_vertToSparse.comp (hnS.prod (snd _ _))

private lemma computableInPolyTime_reduce_rew :
    ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).rewards)
      encRatRMDP (encList (encList (encPair encIntBin encIntBin))) := by
  open Papers.arxiv_2312_13912 in
  change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦
    (List.range M.nStates).map (fun s ↦
      (List.range M.nActions).map fun a ↦
        let p := M.rewardAt s a
        ((2 : ℤ) * p.1, p.2)) ++
    (List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        (M.vertsAt s a).map fun _ ↦ ((0 : ℤ), (1 : ℤ)))
    encRatRMDP (encList (encList (encPair encIntBin encIntBin)))
  apply listAppend'
  · apply mapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by fun_prop)
    have hp := computableInPolyTime_rewardAt
      (encIn := encPair (encPair encRatRMDP encUnary) encUnary)
      (fM := fun x : (RatPolytopicRMDP × ℕ) × ℕ ↦ x.1.1)
      (fs := fun x ↦ x.1.2) (fa := fun x ↦ x.2) (by fun_prop) (by fun_prop) (by fun_prop)
    refine ComputableInPolyTime.prod ?_ ((snd encIntBin encIntBin).comp hp)
    exact intBin_mul' (const (2 : ℤ)) ((fst encIntBin encIntBin).comp hp)
  · apply flatMapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encUnary) (by fun_prop)
    apply mapWithInput (encA := encList encIntBin)
      (computableInPolyTime_vertsAt (encIn := encPair (encPair encRatRMDP encUnary) encUnary)
        (by fun_prop) (by fun_prop) (by fun_prop))
    exact const ((0 : ℤ), (1 : ℤ))

/-- **Theorem 3 (Polynomial-Time Computability)** (`arXiv:2312.13912`, Section 3.2,
`main.tex:319-321`): `reduceRatRMDP` is computable in polynomial time on a
multi-tape Turing machine with respect to `encRatRMDP` and `encRatTBSG`. -/
@[fun_prop]
theorem computableInPolyTime_reduceRatRMDP :
    ComputableInPolyTime reduceRatRMDP encRatRMDP encRatTBSG := by
  open Papers.arxiv_2312_13912 in
  have h_isMax : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦
      List.replicate M.nStates true ++ List.replicate (M.nStates * M.nActions) false)
      encRatRMDP encBits := by
    have h1 : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ List.replicate M.nStates true)
        encRatRMDP encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (encRatRMDP_nStates_polyTime id') (const true))
    have h2 : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦
        List.replicate (M.nStates * M.nActions) false) encRatRMDP encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by fun_prop) (const false))
    exact bitsAppend h1 h2
  have h_nStates : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).nStates)
      encRatRMDP encUnary := by
    change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ M.nStates + M.nStates * M.nActions)
      encRatRMDP encUnary
    fun_prop
  have h_nActions : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).nActions)
      encRatRMDP encUnary := by
    change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ M.nActions + M.totalVerts)
      encRatRMDP encUnary
    exact unary_add' (by fun_prop) computableInPolyTime_totalVerts
  have h_init : ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ (reduceRatRMDP M).init)
      encRatRMDP encUnary := by
    change ComputableInPolyTime (fun M : RatPolytopicRMDP ↦ M.init) encRatRMDP encUnary
    fun_prop
  exact encRatTBSG_mk_polyTime h_nStates h_isMax h_nActions
    computableInPolyTime_reduce_avail computableInPolyTime_reduce_trans
    computableInPolyTime_reduce_rew h_init

/-- **Semantic Preservation of `reduceRatRMDP`**: every Max/Min ownership bit, initial state,
reward, and transition distribution of `reduceRatRMDP M` matches
`inducedTBSG (M.toPolytopicRMDP hM)` under the canonical indexing
`inl s ↦ s` and `inr (s, a) ↦ n + s * m + a`. -/
theorem reduceRatRMDP_semantic_match (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let G := reduceRatRMDP M
    let Msem := M.toPolytopicRMDP hM
    let Gsem := inducedTBSG Msem
    G.isMax.length = G.nStates ∧
    (∀ s : Fin M.nStates,
      G.isMax.getD s.1 false = Gsem.isMax (Sum.inl s) ∧
      ∀ a : Fin M.nActions,
        let p := (G.rewards.getD s.1 []).getD a.1 (0, 1)
        ((p.1 : ℝ) / (p.2 : ℝ) = Gsem.reward (Sum.inl s) (Sum.inl a)) ∧
        (G.transitions.getD s.1 []).getD a.1 [] = [(M.nStates + s.1 * M.nActions + a.1, 1)]) ∧
    (∀ (s : Fin M.nStates) (a : Fin M.nActions),
      G.isMax.getD (M.nStates + s.1 * M.nActions + a.1) true = Gsem.isMax (Sum.inr (s, a))) ∧
    G.init = Msem.init.1 := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [reduceRatRMDP]
  · intro s
    have hlt1 : s.1 < (List.replicate M.nStates true).length := by simp [s.2]
    have hlt_map : s.1 < ((List.range M.nStates).map fun s' ↦
        (List.range M.nActions).map fun a ↦
          let p := M.rewardAt s' a; ((2 : ℤ) * p.1, p.2)).length := by simp [s.2]
    have hlt_tr : s.1 < ((List.range M.nStates).map fun s' ↦
        (List.range M.nActions).map fun a ↦
          [(M.nStates + s' * M.nActions + a, (1 : ℤ))]).length := by simp [s.2]
    refine ⟨?_, fun a ↦ ⟨?_, ?_⟩⟩
    · simp only [reduceRatRMDP, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
        List.getElem?_replicate, s.2, ↓reduceIte, Option.getD_some, inducedTBSG_isMax_inl]
    · simp only [reduceRatRMDP, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_map,
        List.getElem?_map, List.getElem?_range s.2, Option.map_some, Option.getD_some,
        List.getElem?_range a.2, inducedTBSG_reward_inl, RatPolytopicRMDP.reward_toPolytopicRMDP]
      push_cast; ring
    · simp only [reduceRatRMDP, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_tr,
        List.getElem?_map, List.getElem?_range s.2, Option.map_some, Option.getD_some,
        List.getElem?_range a.2]
  · intro s a
    have hge : (List.replicate M.nStates true).length ≤ M.nStates + s.1 * M.nActions + a.1 := by
      simp; omega
    have hlt2 : M.nStates + s.1 * M.nActions + a.1 - M.nStates < M.nStates * M.nActions := by
      have h1 : s.1 * M.nActions + a.1 < (s.1 + 1) * M.nActions := by
        rw [Nat.add_mul, one_mul]; omega
      have h2 : (s.1 + 1) * M.nActions ≤ M.nStates * M.nActions :=
        Nat.mul_le_mul_right M.nActions (by omega)
      omega
    simp only [reduceRatRMDP, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
      List.length_replicate, List.getElem?_replicate, hlt2, ↓reduceIte, Option.getD_some,
      inducedTBSG_isMax_inr]

end Theorem3LinearReduction

section RMDPBellmanLP

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

private lemma inducedDiscTBSG_isMax_inl (M : PolytopicRMDP S A) (s : S) :
    (inducedDiscTBSG M).isMax (Sum.inl s) = true := by
  rw [inducedDiscTBSG_isMax]; exact inducedTBSG_isMax_inl M s

private lemma inducedDiscTBSG_isMax_inr (M : PolytopicRMDP S A) (sa : S × A) :
    (inducedDiscTBSG M).isMax (Sum.inr sa) = false := by
  rw [inducedDiscTBSG_isMax]; exact inducedTBSG_isMax_inr M sa

private lemma inducedDiscTBSG_avail_inl (M : PolytopicRMDP S A) (s : S) :
    (inducedDiscTBSG M).avail (Sum.inl s) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  rw [inducedDiscTBSG_avail]; exact inducedTBSG_avail_inl M s

private lemma inducedDiscTBSG_avail_inr (M : PolytopicRMDP S A) (sa : S × A)
    (x : InducedAction M) :
    x ∈ (inducedDiscTBSG M).avail (Sum.inr sa) ↔
      ∃ v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}, x = Sum.inr ⟨sa, v⟩ := by
  rw [inducedDiscTBSG_avail]; exact inducedTBSG_avail_inr M sa x

private lemma inducedDiscTBSG_trans_inl (M : PolytopicRMDP S A) (s : S) (a : A) :
    (inducedDiscTBSG M).trans (Sum.inl s) (Sum.inl a) = PMF.pure (Sum.inr (s, a)) := by
  rw [inducedDiscTBSG_trans]; exact inducedTBSG_trans_inl M s a

private lemma inducedDiscTBSG_trans_inr (M : PolytopicRMDP S A) (sa p : S × A)
    (v : {v : PMF S // v ∈ M.vertices p.1 p.2}) :
    (inducedDiscTBSG M).trans (Sum.inr sa) (Sum.inr ⟨p, v⟩) = PMF.map Sum.inl v.1 := by
  rw [inducedDiscTBSG_trans]; exact inducedTBSG_trans_inr M sa p v

omit [Nonempty A] in
private lemma sum_dirac_inr (sa : S × A) (f : InducedState S A → ℝ) :
    ∑ x : InducedState S A, pmfToReal (PMF.pure (Sum.inr sa)) x * f x = f (Sum.inr sa) := by
  rw [Finset.sum_eq_single (Sum.inr sa)]
  · simp [pmfToReal_eq, PMF.pure_apply]
  · intro x _ hne; simp [pmfToReal_eq, PMF.pure_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Nonempty A] in
private lemma sum_map_inl (w : PMF S) (f : InducedState S A → ℝ) :
    ∑ x : InducedState S A, pmfToReal (PMF.map Sum.inl w) x * f x =
      ∑ s' : S, pmfToReal w s' * f (Sum.inl s') := by
  rw [Fintype.sum_sum_type]
  have h2 : ∑ sa : S × A, pmfToReal (PMF.map Sum.inl w) (Sum.inr sa) * f (Sum.inr sa) = 0 := by
    refine Finset.sum_eq_zero fun sa _ ↦ ?_
    have h0 : (PMF.map (Sum.inl : S → InducedState S A) w) (Sum.inr sa) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro s'; simp
    simp [pmfToReal_eq, h0]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have h1 : (PMF.map (Sum.inl : S → InducedState S A) w) (Sum.inl s') = w s' := by
    rw [PMF.map_apply, tsum_eq_single s']
    · simp
    · intro s'' hs''; simp [hs''.symm]
  rw [pmfToReal_eq, h1, ← pmfToReal_eq]

/-- **Multichain RMDP Bellman LP Characterization (`≥ v`)**:
`v ≤ rmdpOptValLimAvg M` if and only if there exist a pure positional agent policy `σ : S → A` and
gain/bias vectors `g, h : S → ℝ` with `v ≤ g M.init` satisfying the multichain Bellman lower
inequalities for every state `s` and every vertex `w ∈ M.vertices s (σ s)`. -/
theorem rmdpOptValLimAvg_ge_iff_exists_bellman (M : PolytopicRMDP S A) (v : ℝ) :
    v ≤ rmdpOptValLimAvg M ↔
      ∃ (σ : S → A) (g h : S → ℝ),
        v ≤ g M.init ∧
        ∀ (s : S) (w : PMF S), w ∈ M.vertices s (σ s) →
          g s ≤ (∑ s' : S, pmfToReal w s' * g s') ∧
          g s + h s ≤ M.reward s (σ s) + ∑ s' : S, pmfToReal w s' * h s' := by
  classical
  rw [rmdp_optValLimAvg_eq_inducedTBSG, tbsgOptValLimAvg_ge_iff_exists_bellman]
  constructor
  · rintro ⟨σG, gG, hG, hv, hmax, hmin⟩
    have hv' : v ≤ gG (Sum.inl M.init) := by rwa [inducedTBSG_init M] at hv
    have hex : ∀ s : S, ∃ a : A, σG.act (Sum.inl s) (inducedTBSG_isMax_inl M s) = Sum.inl a := by
      intro s
      have hmem := σG.mem_avail (Sum.inl s) (inducedTBSG_isMax_inl M s)
      rw [inducedTBSG_avail_inl, Finset.mem_map] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact ⟨a, ha.symm⟩
    let σ : S → A := fun s ↦ (hex s).choose
    refine ⟨σ, fun s ↦ gG (Sum.inl s), fun s ↦ hG (Sum.inl s) / 2, hv', fun s w hw ↦ ?_⟩
    have hσG : σG.act (Sum.inl s) (inducedTBSG_isMax_inl M s) = Sum.inl (σ s) :=
      (hex s).choose_spec
    have hm := hmax (Sum.inl s) (inducedTBSG_isMax_inl M s)
    rw [hσG, inducedTBSG_trans_inl, inducedTBSG_reward_inl,
      sum_dirac_inr, sum_dirac_inr] at hm
    have hb_mem : (Sum.inr ⟨(s, σ s), ⟨w, hw⟩⟩ : InducedAction M) ∈
        (inducedTBSG M).avail (Sum.inr (s, σ s)) :=
      (inducedTBSG_avail_inr M (s, σ s) _).mpr ⟨⟨w, hw⟩, rfl⟩
    have hn := hmin (Sum.inr (s, σ s)) (Sum.inr ⟨(s, σ s), ⟨w, hw⟩⟩)
      (inducedTBSG_isMax_inr M (s, σ s)) hb_mem
    rw [inducedTBSG_trans_inr, inducedTBSG_reward_inr, zero_add,
      sum_map_inl, sum_map_inl] at hn
    constructor
    · exact hm.1.trans hn.1
    · have hsum_div : ∑ s' : S, pmfToReal w s' * (hG (Sum.inl s') / 2) =
          (∑ s' : S, pmfToReal w s' * hG (Sum.inl s')) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hsum_div]
      linarith [hm.1, hm.2, hn.2]
  · rintro ⟨σ, g, h, hv, hbell⟩
    let σG : PurePosMaxPolicy (inducedTBSG M) :=
      { act := fun x hx ↦
          match x, hx with
          | Sum.inl s, _ => Sum.inl (σ s)
          | Sum.inr sa, hx => False.elim (by rw [inducedTBSG_isMax_inr] at hx; cases hx)
        mem_avail := fun x hx ↦ by
          cases x with
          | inl s =>
            rw [inducedTBSG_avail_inl, Finset.mem_map]
            exact ⟨σ s, Finset.mem_univ _, rfl⟩
          | inr sa => rw [inducedTBSG_isMax_inr] at hx; cases hx }
    let gG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => g s
      | Sum.inr (s, a) =>
        if a = σ s then g s
        else (M.vertices s a).inf' (M.vertices_nonempty s a)
          (fun w ↦ ∑ s' : S, pmfToReal w s' * g s')
    let hG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => 2 * h s
      | Sum.inr (s, a) =>
        if a = σ s then g s + 2 * h s - 2 * M.reward s a
        else -gG (Sum.inr (s, a)) +
          (M.vertices s a).inf' (M.vertices_nonempty s a)
            (fun w ↦ ∑ s' : S, pmfToReal w s' * (2 * h s'))
    refine ⟨σG, gG, hG, by rw [inducedTBSG_init M]; exact hv, ?_, ?_⟩
    · intro x hx
      cases x with
      | inr sa => rw [inducedTBSG_isMax_inr] at hx; cases hx
      | inl s =>
        have hact : σG.act (Sum.inl s) hx = Sum.inl (σ s) := rfl
        rw [hact, inducedTBSG_trans_inl, inducedTBSG_reward_inl, sum_dirac_inr, sum_dirac_inr]
        simp only [gG, hG, ↓reduceIte]
        constructor <;> linarith
    · intro x b hx hb
      cases x with
      | inl s => rw [inducedTBSG_isMax_inl] at hx; cases hx
      | inr sa =>
        rw [inducedTBSG_avail_inr] at hb
        obtain ⟨w, rfl⟩ := hb
        rw [inducedTBSG_trans_inr, inducedTBSG_reward_inr, zero_add, sum_map_inl, sum_map_inl]
        by_cases ha : sa.2 = σ sa.1
        · obtain ⟨hg, hh⟩ := hbell sa.1 w.1 (ha ▸ w.2)
          simp only [gG, hG, ha, ↓reduceIte]
          have h2h : ∑ s' : S, pmfToReal w.1 s' * (2 * h s') =
              2 * ∑ s' : S, pmfToReal w.1 s' * h s' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
          rw [h2h]
          constructor
          · exact hg
          · have hrew : M.reward sa.1 sa.2 = M.reward sa.1 (σ sa.1) := congrArg (M.reward sa.1) ha
            linarith
        · simp only [gG, hG, ha, ↓reduceIte]
          constructor
          · exact Finset.inf'_le _ w.2
          · linarith [Finset.inf'_le (f := fun v ↦ ∑ s' : S, pmfToReal v s' * (2 * h s')) w.2]

/-- **Multichain RMDP Bellman LP Characterization (`< v`, homogenized)**:
`rmdpOptValLimAvg M < v` if and only if there exist a vertex-selecting stationary policy
`π : ∀ s a, {w // w ∈ M.vertices s a}` and real numbers `(G, H, t)` with `1 ≤ t` and
`G M.init + 1 ≤ t * v` satisfying the closed homogenized upper Bellman inequalities. -/
theorem rmdpOptValLimAvg_lt_iff_exists_bellman (M : PolytopicRMDP S A) (v : ℝ) :
    rmdpOptValLimAvg M < v ↔
      ∃ (π : ∀ s a, {w : PMF S // w ∈ M.vertices s a}) (G H : S → ℝ) (t : ℝ),
        1 ≤ t ∧
        G M.init + 1 ≤ t * v ∧
        ∀ (s : S) (a : A),
          (∑ s' : S, pmfToReal (π s a).1 s' * G s') ≤ G s ∧
          t * M.reward s a + (∑ s' : S, pmfToReal (π s a).1 s' * H s') ≤ G s + H s := by
  classical
  rw [rmdp_optValLimAvg_eq_inducedTBSG, tbsgOptValLimAvg_lt_iff_exists_bellman]
  constructor
  · rintro ⟨πG, gG, hG, hlt, hmax, hmin⟩
    rw [inducedTBSG_init M] at hlt
    have hδ : 0 < v - gG (Sum.inl M.init) := sub_pos.mpr hlt
    let t : ℝ := max 1 ((v - gG (Sum.inl M.init))⁻¹)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htδ : 1 ≤ t * (v - gG (Sum.inl M.init)) := by
      calc (1 : ℝ) = (v - gG (Sum.inl M.init))⁻¹ * (v - gG (Sum.inl M.init)) :=
            (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ t * (v - gG (Sum.inl M.init)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
    have hex : ∀ s a, ∃ w : {w : PMF S // w ∈ M.vertices s a},
        πG.act (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a)) = Sum.inr ⟨(s, a), w⟩ := by
      intro s a
      have hmem := πG.mem_avail (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a))
      rw [inducedTBSG_avail_inr] at hmem
      exact hmem
    let π : ∀ s a, {w : PMF S // w ∈ M.vertices s a} := fun s a ↦ (hex s a).choose
    refine ⟨π, fun s ↦ t * gG (Sum.inl s), fun s ↦ t * (hG (Sum.inl s) / 2), t, ht1,
      by linarith, fun s a ↦ ?_⟩
    have hπG_eq : πG.act (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a)) =
        Sum.inr ⟨(s, a), π s a⟩ := (hex s a).choose_spec
    have ha_mem : (Sum.inl a : InducedAction M) ∈ (inducedTBSG M).avail (Sum.inl s) := by
      rw [inducedTBSG_avail_inl, Finset.mem_map]; exact ⟨a, Finset.mem_univ _, rfl⟩
    have hm := hmax (Sum.inl s) (Sum.inl a) (inducedTBSG_isMax_inl M s) ha_mem
    rw [inducedTBSG_trans_inl, inducedTBSG_reward_inl, sum_dirac_inr, sum_dirac_inr] at hm
    have hn := hmin (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a))
    rw [hπG_eq, inducedTBSG_trans_inr, inducedTBSG_reward_inr, zero_add,
      sum_map_inl, sum_map_inl] at hn
    have h1 : ∑ s' : S, pmfToReal (π s a).1 s' * (t * gG (Sum.inl s')) =
        t * ∑ s' : S, pmfToReal (π s a).1 s' * gG (Sum.inl s') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
    have h2 : ∑ s' : S, pmfToReal (π s a).1 s' * (t * (hG (Sum.inl s') / 2)) =
        t * ((∑ s' : S, pmfToReal (π s a).1 s' * hG (Sum.inl s')) / 2) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [h1, h2]
    constructor
    · exact mul_le_mul_of_nonneg_left (hn.1.trans hm.1) ht0.le
    · have hcomb : M.reward s a + (∑ s' : S, pmfToReal (π s a).1 s' * hG (Sum.inl s')) / 2 ≤
          gG (Sum.inl s) + hG (Sum.inl s) / 2 := by linarith [hm.1, hm.2, hn.2]
      have hmul := mul_le_mul_of_nonneg_left hcomb ht0.le
      linarith
  · rintro ⟨π, G, H, t, ht1, hlt_hom, hbell⟩
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    let g : S → ℝ := fun s ↦ G s / t
    let h : S → ℝ := fun s ↦ H s / t
    let πG : PurePosMinPolicy (inducedTBSG M) :=
      { act := fun x hx ↦
          match x, hx with
          | Sum.inl s, hx => False.elim (by rw [inducedTBSG_isMax_inl] at hx; cases hx)
          | Sum.inr sa, _ => Sum.inr ⟨sa, π sa.1 sa.2⟩
        mem_avail := fun x hx ↦ by
          cases x with
          | inl s => rw [inducedTBSG_isMax_inl] at hx; cases hx
          | inr sa =>
            exact (inducedTBSG_avail_inr M sa _).mpr ⟨π sa.1 sa.2, rfl⟩ }
    let gG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => g s
      | Sum.inr (s, _) => g s
    let hG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => 2 * h s
      | Sum.inr (s, a) => g s + 2 * h s - 2 * M.reward s a
    refine ⟨πG, gG, hG, ?_, ?_, ?_⟩
    · rw [inducedTBSG_init M]
      change g M.init < v
      exact (div_lt_iff₀ ht0).mpr (by linarith)
    · intro x act hx ha
      cases x with
      | inr sa => rw [inducedTBSG_isMax_inr] at hx; cases hx
      | inl s =>
        rw [inducedTBSG_avail_inl, Finset.mem_map] at ha
        obtain ⟨a, _, ha'⟩ := ha
        dsimp only [Function.Embedding.coeFn_mk] at ha'
        subst ha'
        rw [inducedTBSG_trans_inl, inducedTBSG_reward_inl, sum_dirac_inr, sum_dirac_inr]
        simp only [gG, hG]
        constructor <;> linarith
    · intro x hx
      cases x with
      | inl s => rw [inducedTBSG_isMax_inl] at hx; cases hx
      | inr sa =>
        have hact : πG.act (Sum.inr sa) hx = Sum.inr ⟨sa, π sa.1 sa.2⟩ := rfl
        rw [hact, inducedTBSG_trans_inr, inducedTBSG_reward_inr, zero_add,
          sum_map_inl, sum_map_inl]
        obtain ⟨hg, hh⟩ := hbell sa.1 sa.2
        simp only [gG, hG, g, h]
        have h1 : ∑ s' : S, pmfToReal (π sa.1 sa.2).1 s' * (G s' / t) =
            (∑ s' : S, pmfToReal (π sa.1 sa.2).1 s' * G s') / t := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
        have h2 : ∑ s' : S, pmfToReal (π sa.1 sa.2).1 s' * (2 * (H s' / t)) =
            2 * ((∑ s' : S, pmfToReal (π sa.1 sa.2).1 s' * H s') / t) := by
          rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [h1, h2]
        constructor
        · exact div_le_div_of_nonneg_right hg ht0.le
        · have hdiv : M.reward sa.1 sa.2 + (∑ s' : S, pmfToReal (π sa.1 sa.2).1 s' * H s') / t ≤
              G sa.1 / t + H sa.1 / t := by
            have := div_le_div_of_nonneg_right hh ht0.le
            rw [add_div, mul_div_cancel_left₀ _ ht0.ne', add_div] at this
            exact this
          linarith

/-- **Two-Level Discounted RMDP Bellman LP Characterization (`≥ v`)** (Remark 1 & Appendix C,
`main.tex:373-376, 818-823`): avoiding irrational `√γ`, `v ≤ rmdpOptValDisc M γ` holds iff there
exist `σ : S → A` and `u : S → ℝ` with `v ≤ u M.init` and `u s ≤ r(s, σ s) + γ * ∑ w(s') u(s')`
for every `s` and vertex `w ∈ M.vertices s (σ s)`. -/
theorem rmdpOptValDisc_ge_iff_exists_bellman (M : PolytopicRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℝ) :
    v ≤ rmdpOptValDisc M γ ↔
      ∃ (σ : S → A) (u : S → ℝ),
        v ≤ u M.init ∧
        ∀ (s : S) (w : PMF S), w ∈ M.vertices s (σ s) →
          u s ≤ M.reward s (σ s) + γ * ∑ s' : S, pmfToReal w s' * u s' := by
  classical
  have hsq0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsq1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨hopt, _, _, _, _, _, _⟩ := rmdp_disc_soundness_and_determinacy M hγ0 hγ1
  obtain ⟨_, πGD, _, hπGD, hoptD, _, _, _⟩ :=
    tbsg_disc_pure_positional_determinacy (inducedDiscTBSG M) hsq0 hsq1
  let vStar := tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1
  have hinit_val : rmdpOptValDisc M γ = vStar (Sum.inl M.init) := by
    rw [hopt, hoptD, inducedDiscTBSG_init M]
  constructor
  · intro hv
    let σGD := greedyMaxPolicy (inducedDiscTBSG M) (Real.sqrt γ) vStar
    have hex : ∀ s : S, ∃ a : A,
        σGD.act (Sum.inl s) (inducedDiscTBSG_isMax_inl M s) = Sum.inl a := by
      intro s
      have hmem := σGD.mem_avail (Sum.inl s) (inducedDiscTBSG_isMax_inl M s)
      rw [inducedDiscTBSG_avail_inl, Finset.mem_map] at hmem
      obtain ⟨a, _, ha⟩ := hmem
      exact ⟨a, ha.symm⟩
    let σ : S → A := fun s ↦ (hex s).choose
    have hfix := shapleyOp_tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1
    refine ⟨σ, fun s ↦ vStar (Sum.inl s), ?_, fun s w hw ↦ ?_⟩
    · dsimp only; rw [← hinit_val]; exact hv
    have hact : σGD.act (Sum.inl s) (inducedDiscTBSG_isMax_inl M s) = Sum.inl (σ s) :=
      (hex s).choose_spec
    have hmax_s : vStar (Sum.inl s) =
        M.reward s (σ s) + Real.sqrt γ * vStar (Sum.inr (s, σ s)) := by
      have h1 := bellmanStep_greedyMaxPolicy (inducedDiscTBSG M) (Real.sqrt γ) vStar
        (Sum.inl s) (inducedDiscTBSG_isMax_inl M s)
      rw [congrFun hfix (Sum.inl s), hact, bellmanStep_eq, inducedDiscTBSG_reward_inl,
        inducedDiscTBSG_trans_inl, sum_dirac_inr] at h1
      exact h1.symm
    have hmin_s : vStar (Sum.inr (s, σ s)) ≤
        Real.sqrt γ * ∑ s' : S, pmfToReal w s' * vStar (Sum.inl s') := by
      have h1 := congrFun hfix (Sum.inr (s, σ s))
      rw [shapleyOp_of_isMin (inducedDiscTBSG M) (Real.sqrt γ) vStar (Sum.inr (s, σ s))
        (inducedDiscTBSG_isMax_inr M (s, σ s))] at h1
      have hmem : (Sum.inr ⟨(s, σ s), ⟨w, hw⟩⟩ : InducedAction M) ∈
          (inducedDiscTBSG M).avail (Sum.inr (s, σ s)) :=
        (inducedDiscTBSG_avail_inr M (s, σ s) _).mpr ⟨⟨w, hw⟩, rfl⟩
      have hle := h1.symm.trans_le (Finset.inf'_le
        (bellmanStep (inducedDiscTBSG M) (Real.sqrt γ) vStar (Sum.inr (s, σ s))) hmem)
      rw [bellmanStep_eq, inducedDiscTBSG_reward_inr, inducedDiscTBSG_trans_inr, zero_add,
        sum_map_inl] at hle
      exact hle
    calc vStar (Sum.inl s)
      _ = M.reward s (σ s) + Real.sqrt γ * vStar (Sum.inr (s, σ s)) := hmax_s
      _ ≤ M.reward s (σ s) +
          Real.sqrt γ * (Real.sqrt γ * ∑ s' : S, pmfToReal w s' * vStar (Sum.inl s')) := by
          gcongr
      _ = M.reward s (σ s) + γ * ∑ s' : S, pmfToReal w s' * vStar (Sum.inl s') := by
          rw [← mul_assoc, Real.mul_self_sqrt hγ0]
  · rintro ⟨σ, u, hv, hbell⟩
    let uG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => u s
      | Sum.inr (s, a) =>
        Real.sqrt γ * (M.vertices s a).inf' (M.vertices_nonempty s a)
          (fun w ↦ ∑ s' : S, pmfToReal w s' * u s')
    let σG : PurePosMaxPolicy (inducedDiscTBSG M) :=
      { act := fun x hx ↦
          match x, hx with
          | Sum.inl s, _ => Sum.inl (σ s)
          | Sum.inr sa, hx => False.elim (by rw [inducedDiscTBSG_isMax_inr] at hx; cases hx)
        mem_avail := fun x hx ↦ by
          cases x with
          | inl s =>
            rw [inducedDiscTBSG_avail_inl, Finset.mem_map]
            exact ⟨σ s, Finset.mem_univ _, rfl⟩
          | inr sa => rw [inducedDiscTBSG_isMax_inr] at hx; cases hx }
    have hge : ∀ (π' : MinPolicy (inducedDiscTBSG M)),
        uG (Sum.inl M.init) ≤
          tbsgValDiscFrom (inducedDiscTBSG M) (Real.sqrt γ) (Sum.inl M.init) σG.toMaxPolicy π' := by
      intro π'
      refine tbsgValDiscFrom_ge_of_bellman (inducedDiscTBSG M) hsq0 hsq1 (Sum.inl M.init)
        σG.toMaxPolicy π' uG fun hist x act hact ↦ ?_
      cases x with
      | inl s =>
        rw [tbsgActionDist_of_isMax (inducedDiscTBSG M) σG.toMaxPolicy π' hist (Sum.inl s)
          (inducedDiscTBSG_isMax_inl M s), PurePosMaxPolicy.toMaxPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at hact
        rw [hact]
        have hact_eq : σG.act (Sum.inl s) (inducedDiscTBSG_isMax_inl M s) = Sum.inl (σ s) := rfl
        rw [hact_eq, bellmanStep_eq, inducedDiscTBSG_reward_inl, inducedDiscTBSG_trans_inl,
          sum_dirac_inr]
        simp only [uG]
        rw [← mul_assoc, Real.mul_self_sqrt hγ0]
        obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf' (M.vertices_nonempty s (σ s))
          (fun w ↦ ∑ s' : S, pmfToReal w s' * u s')
        rw [hw_eq]
        exact hbell s w hw_mem
      | inr sa =>
        rw [tbsgActionDist_of_isMin (inducedDiscTBSG M) σG.toMaxPolicy π' hist (Sum.inr sa)
          (inducedDiscTBSG_isMax_inr M sa)] at hact
        have hmem := π'.support_subset hist (Sum.inr sa) (inducedDiscTBSG_isMax_inr M sa) hact
        rw [Finset.mem_coe, inducedDiscTBSG_avail_inr] at hmem
        obtain ⟨w, rfl⟩ := hmem
        rw [bellmanStep_eq, inducedDiscTBSG_reward_inr, inducedDiscTBSG_trans_inr, zero_add,
          sum_map_inl]
        simp only [uG]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ w.2) hsq0
    have h1 := (hge πGD.toMinPolicy).trans (hπGD (Sum.inl M.init) σG.toMaxPolicy)
    rw [hinit_val]
    exact hv.trans h1

/-- **Two-Level Discounted RMDP Bellman LP Characterization (`< v`, homogenized)** (Remark 1 &
Appendix C, `main.tex:373-376, 818-823`): avoiding irrational `√γ`, `rmdpOptValDisc M γ < v` holds
iff there exist a vertex-selecting stationary policy `π` and `(U, t)` with `1 ≤ t`,
`U M.init + 1 ≤ t * v`, and `t * r(s, a) + γ * ∑ (π s a)(s') U(s') ≤ U s`. -/
theorem rmdpOptValDisc_lt_iff_exists_bellman (M : PolytopicRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℝ) :
    rmdpOptValDisc M γ < v ↔
      ∃ (π : ∀ s a, {w : PMF S // w ∈ M.vertices s a}) (U : S → ℝ) (t : ℝ),
        1 ≤ t ∧
        U M.init + 1 ≤ t * v ∧
        ∀ (s : S) (a : A),
          t * M.reward s a + γ * ∑ s' : S, pmfToReal (π s a).1 s' * U s' ≤ U s := by
  classical
  have hsq0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsq1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨hopt, _, _, _, _, _, _⟩ := rmdp_disc_soundness_and_determinacy M hγ0 hγ1
  obtain ⟨σGD, _, hσGD, _, hoptD, _, _, _⟩ :=
    tbsg_disc_pure_positional_determinacy (inducedDiscTBSG M) hsq0 hsq1
  let vStar := tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1
  have hinit_val : rmdpOptValDisc M γ = vStar (Sum.inl M.init) := by
    rw [hopt, hoptD, inducedDiscTBSG_init M]
  constructor
  · intro hlt
    rw [hinit_val] at hlt
    have hδ : 0 < v - vStar (Sum.inl M.init) := sub_pos.mpr hlt
    let t : ℝ := max 1 ((v - vStar (Sum.inl M.init))⁻¹)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htδ : 1 ≤ t * (v - vStar (Sum.inl M.init)) := by
      calc (1 : ℝ) = (v - vStar (Sum.inl M.init))⁻¹ * (v - vStar (Sum.inl M.init)) :=
            (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ t * (v - vStar (Sum.inl M.init)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
    let πGD := greedyMinPolicy (inducedDiscTBSG M) (Real.sqrt γ) vStar
    have hex : ∀ s a, ∃ w : {w : PMF S // w ∈ M.vertices s a},
        πGD.act (Sum.inr (s, a)) (inducedDiscTBSG_isMax_inr M (s, a)) = Sum.inr ⟨(s, a), w⟩ := by
      intro s a
      have hmem := πGD.mem_avail (Sum.inr (s, a)) (inducedDiscTBSG_isMax_inr M (s, a))
      rw [inducedDiscTBSG_avail_inr] at hmem
      exact hmem
    let π : ∀ s a, {w : PMF S // w ∈ M.vertices s a} := fun s a ↦ (hex s a).choose
    have hfix := shapleyOp_tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1
    refine ⟨π, fun s ↦ t * vStar (Sum.inl s), t, ht1, by linarith, fun s a ↦ ?_⟩
    have hπG_eq : πGD.act (Sum.inr (s, a)) (inducedDiscTBSG_isMax_inr M (s, a)) =
        Sum.inr ⟨(s, a), π s a⟩ := (hex s a).choose_spec
    have hmin_s : vStar (Sum.inr (s, a)) =
        Real.sqrt γ * ∑ s' : S, pmfToReal (π s a).1 s' * vStar (Sum.inl s') := by
      have h1 := bellmanStep_greedyMinPolicy (inducedDiscTBSG M) (Real.sqrt γ) vStar
        (Sum.inr (s, a)) (inducedDiscTBSG_isMax_inr M (s, a))
      rw [congrFun hfix (Sum.inr (s, a)), hπG_eq, bellmanStep_eq, inducedDiscTBSG_reward_inr,
        inducedDiscTBSG_trans_inr, zero_add, sum_map_inl] at h1
      exact h1.symm
    have hmax_s : M.reward s a + Real.sqrt γ * vStar (Sum.inr (s, a)) ≤ vStar (Sum.inl s) := by
      have h1 := congrFun hfix (Sum.inl s)
      rw [shapleyOp_of_isMax (inducedDiscTBSG M) (Real.sqrt γ) vStar (Sum.inl s)
        (inducedDiscTBSG_isMax_inl M s)] at h1
      have hmem : (Sum.inl a : InducedAction M) ∈ (inducedDiscTBSG M).avail (Sum.inl s) := by
        rw [inducedDiscTBSG_avail_inl, Finset.mem_map]; exact ⟨a, Finset.mem_univ _, rfl⟩
      have hle := (Finset.le_sup' (bellmanStep (inducedDiscTBSG M) (Real.sqrt γ) vStar
        (Sum.inl s)) hmem).trans_eq h1
      rw [bellmanStep_eq, inducedDiscTBSG_reward_inl, inducedDiscTBSG_trans_inl,
        sum_dirac_inr] at hle
      exact hle
    have hcomb : M.reward s a + γ * ∑ s' : S, pmfToReal (π s a).1 s' * vStar (Sum.inl s') ≤
        vStar (Sum.inl s) := by
      rw [hmin_s, ← mul_assoc, Real.mul_self_sqrt hγ0] at hmax_s
      exact hmax_s
    have hmul := mul_le_mul_of_nonneg_left hcomb ht0.le
    have hsum_t : ∑ s' : S, pmfToReal (π s a).1 s' * (t * vStar (Sum.inl s')) =
        t * ∑ s' : S, pmfToReal (π s a).1 s' * vStar (Sum.inl s') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsum_t]
    linarith
  · rintro ⟨π, U, t, ht1, hlt_hom, hbell⟩
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    let u : S → ℝ := fun s ↦ U s / t
    let uG : InducedState S A → ℝ := fun x ↦
      match x with
      | Sum.inl s => u s
      | Sum.inr (s, a) => Real.sqrt γ * ∑ s' : S, pmfToReal (π s a).1 s' * u s'
    let πG : PurePosMinPolicy (inducedDiscTBSG M) :=
      { act := fun x hx ↦
          match x, hx with
          | Sum.inl s, hx => False.elim (by rw [inducedDiscTBSG_isMax_inl] at hx; cases hx)
          | Sum.inr sa, _ => Sum.inr ⟨sa, π sa.1 sa.2⟩
        mem_avail := fun x hx ↦ by
          cases x with
          | inl s => rw [inducedDiscTBSG_isMax_inl] at hx; cases hx
          | inr sa =>
            exact (inducedDiscTBSG_avail_inr M sa _).mpr ⟨π sa.1 sa.2, rfl⟩ }
    have hle : tbsgValDiscFrom (inducedDiscTBSG M) (Real.sqrt γ) (Sum.inl M.init)
        σGD.toMaxPolicy πG.toMinPolicy ≤ uG (Sum.inl M.init) := by
      refine tbsgValDiscFrom_le_of_bellman (inducedDiscTBSG M) hsq0 hsq1 (Sum.inl M.init)
        σGD.toMaxPolicy πG.toMinPolicy uG fun hist x act hact ↦ ?_
      cases x with
      | inl s =>
        rw [tbsgActionDist_of_isMax (inducedDiscTBSG M) σGD.toMaxPolicy πG.toMinPolicy hist
          (Sum.inl s) (inducedDiscTBSG_isMax_inl M s)] at hact
        have hmem := σGD.toMaxPolicy.support_subset hist (Sum.inl s)
          (inducedDiscTBSG_isMax_inl M s) hact
        rw [Finset.mem_coe, inducedDiscTBSG_avail_inl, Finset.mem_map] at hmem
        obtain ⟨a, _, ha'⟩ := hmem
        dsimp only [Function.Embedding.coeFn_mk] at ha'
        subst ha'
        rw [bellmanStep_eq, inducedDiscTBSG_reward_inl, inducedDiscTBSG_trans_inl, sum_dirac_inr]
        simp only [uG, u]
        rw [← mul_assoc, Real.mul_self_sqrt hγ0]
        have hsum_div : ∑ s' : S, pmfToReal (π s a).1 s' * (U s' / t) =
            (∑ s' : S, pmfToReal (π s a).1 s' * U s') / t := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [hsum_div]
        have hdiv := div_le_div_of_nonneg_right (hbell s a) ht0.le
        rw [add_div, mul_div_cancel_left₀ _ ht0.ne', mul_div_assoc] at hdiv
        exact hdiv
      | inr sa =>
        rw [tbsgActionDist_of_isMin (inducedDiscTBSG M) σGD.toMaxPolicy πG.toMinPolicy hist
          (Sum.inr sa) (inducedDiscTBSG_isMax_inr M sa), PurePosMinPolicy.toMinPolicy_choose,
          PMF.support_pure, Set.mem_singleton_iff] at hact
        rw [hact]
        have hact_eq : πG.act (Sum.inr sa) (inducedDiscTBSG_isMax_inr M sa) =
            Sum.inr ⟨sa, π sa.1 sa.2⟩ := rfl
        rw [hact_eq, bellmanStep_eq, inducedDiscTBSG_reward_inr, inducedDiscTBSG_trans_inr,
          zero_add, sum_map_inl]
    have hv_le := (hσGD (Sum.inl M.init) πG.toMinPolicy).trans hle
    have hu_lt : u M.init < v := (div_lt_iff₀ ht0).mpr (by linarith)
    rw [hinit_val]
    exact hv_le.trans_lt hu_lt

end RMDPBellmanLP

end Papers.arxiv_2312_13912
