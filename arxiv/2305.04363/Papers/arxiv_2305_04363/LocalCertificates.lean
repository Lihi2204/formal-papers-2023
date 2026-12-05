module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2305_04363.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Certificates for Error-Correcting Codes and Majority

Formalizes Section 4 and Appendix A of *"Sampling and Certifying Symmetric Functions"*
(`arXiv:2305.04363`) under standard Lean axioms:

* `Papers.arxiv_2305_04363.good_code_locality_lower_bound`: Proposition 4.1 (`sec:ECC`,
  `random.tex:972`), showing a good code requires locality `d ≥ α * β * n`.
* `Papers.arxiv_2305_04363.majority_locality_upper_bound`: Proposition 4.2 (`sec:majority`,
  `random.tex:987`), constructing an `O(log² n)`-local proof system for `Maj_n⁻¹(1)`.
* `Papers.arxiv_2305_04363.majority_input_output_locality_impossible`: Proposition 4.3
  (`prop:input-output-locality`, `random.tex:1002`).
* `Papers.arxiv_2305_04363.exists_influential_assignment_fixing`: Lemma 4.5
  (`lem:S-is-small`, `random.tex:1025`).
* `Papers.arxiv_2305_04363.exists_hitting_output_set`: Lemma 4.6
  (`lem:S-construction`, `random.tex:1065`).
* `Papers.arxiv_2305_04363.majority_locality_sqrt_log_lower_bound`: Theorem 4.4
  (`random.tex:1014`), the `Ω(√(log n))` locality lower bound for `Maj_n⁻¹(1)`.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Finset

/-! ### Section 4.1: Error-Correcting Codes -/

/-- **Proposition 4.1 (`sec:ECC`, `random.tex:972`)**: If `C ⊆ {0, 1}^n` has `|C| ≥ 2^(α n)` and
minimum Hamming distance at least `β n` (with `β ≥ 0`, in particular `α, β ∈ (0, 1)`), then any
`d`-local function `f : {0, 1}^m → {0, 1}^n` with image `C` satisfies `d ≥ α * β * n`. -/
theorem good_code_locality_lower_bound {m n d : ℕ} {α β : ℝ}
    (hβ0 : 0 ≤ β) {C : Finset (BitString n)}
    (hcard : (2 : ℝ) ^ (α * (n : ℝ)) ≤ (C.card : ℝ))
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → β * (n : ℝ) ≤ (hammingDist x y : ℝ))
    {f : BitString m → BitString n} (hloc : IsLocal d f)
    (himg : Set.range f = (C : Set (BitString n))) :
    α * β * (n : ℝ) ≤ (d : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let active : Finset (Fin m) := Finset.univ.filter fun i => (affectedOutputs f i).Nonempty
  have hmemC : ∀ x : BitString m, f x ∈ C := fun x => by
    rw [← Finset.mem_coe, ← himg]
    exact ⟨x, rfl⟩
  -- Every input bit in `active` affects at least `β * n` output bits.
  have hdeg : ∀ i ∈ active, β * (n : ℝ) ≤ ((affectedOutputs f i).card : ℝ) := by
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectedOutputs f i j).1 hj)
    let x' : BitString m := Function.update x i (!x i)
    have hne : f x' ≠ f x := fun heq => hx (congrFun heq j)
    have hd_ge := hdist (f x') (hmemC x') (f x) (hmemC x) hne
    have hsub : (Finset.univ.filter fun j' : Fin n => f x' j' ≠ f x j') ⊆ affectedOutputs f i := by
      intro j' hj'
      rw [mem_affectedOutputs]
      exact affects_iff.2 ⟨x, (Finset.mem_filter.1 hj').2⟩
    have hcard_le : hammingDist (f x') (f x) ≤ (affectedOutputs f i).card := by
      rw [hammingDist]
      exact Finset.card_le_card hsub
    exact hd_ge.trans (Nat.cast_le.2 hcard_le)
  -- `|C| ≤ 2 ^ active.card`, since `f x` depends only on the coordinates of `x` in `active`.
  have hC_le_pow : C.card ≤ 2 ^ active.card := by
    have hfactor : ∀ x y : BitString m, (∀ i ∈ active, x i = y i) → f x = f y := by
      intro x y hxy
      funext j
      refine eval_eq_of_eq_on_affectingInputs f j fun i hi => hxy i ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, (mem_affectedOutputs f i j).2
        ((mem_affectingInputs f i j).1 hi)⟩⟩
    let ext : (active → Bool) → BitString m := fun g i =>
      if hi : i ∈ active then g ⟨i, hi⟩ else false
    have hsub : C ⊆ Finset.univ.image (fun g : active → Bool => f (ext g)) := by
      intro y hy
      have hy' : y ∈ Set.range f := himg ▸ Finset.mem_coe.2 hy
      obtain ⟨x, rfl⟩ := hy'
      refine Finset.mem_image.2 ⟨fun i => x i.1, Finset.mem_univ _, ?_⟩
      exact hfactor _ _ fun i hi => by simp [ext, hi]
    calc C.card ≤ (Finset.univ.image (fun g : active → Bool => f (ext g))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (active → Bool)).card := Finset.card_image_le
      _ = 2 ^ active.card := by simp [Fintype.card_bool]
  have hactive_ge : α * (n : ℝ) ≤ (active.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (α * (n : ℝ)) ≤ (2 : ℝ) ^ (active.card : ℝ) := by
      calc (2 : ℝ) ^ (α * (n : ℝ)) ≤ (C.card : ℝ) := hcard
        _ ≤ ((2 ^ active.card : ℕ) : ℝ) := by exact_mod_cast hC_le_pow
        _ = (2 : ℝ) ^ (active.card : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hpow
  -- Double counting dependency pairs.
  have hsum_ge : α * β * (n : ℝ) * (n : ℝ) ≤
      ∑ i : Fin m, ((affectedOutputs f i).card : ℝ) := by
    calc α * β * (n : ℝ) * (n : ℝ)
        = (α * (n : ℝ)) * (β * (n : ℝ)) := by ring
      _ ≤ (active.card : ℝ) * (β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hactive_ge (by positivity)
      _ = ∑ _i ∈ active, (β * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ active, ((affectedOutputs f i).card : ℝ) := Finset.sum_le_sum hdeg
      _ ≤ ∑ i : Fin m, ((affectedOutputs f i).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.cast_nonneg _)
  have hsum_le : ∑ i : Fin m, ((affectedOutputs f i).card : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
    exact_mod_cast sum_card_affectedOutputs_le_of_isLocal hloc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  nlinarith

/-! ### Section 4.2: `O(log² n)`-Local Proof System for Majority (Proposition 4.2) -/

private inductive ITree : Type
  | leaf (pos : ℕ)
  | branch (l r : ℕ) (left right : ITree)

private def ITree.lo : ITree → ℕ
  | .leaf p => p
  | .branch l _ _ _ => l

private def ITree.hi : ITree → ℕ
  | .leaf p => p
  | .branch _ r _ _ => r

private def ITree.depth : ITree → ℕ
  | .leaf _ => 0
  | .branch _ _ L R => max L.depth R.depth + 1

private def ITree.nodes : ITree → ℕ
  | .leaf _ => 1
  | .branch _ _ L R => 1 + L.nodes + R.nodes

private theorem ITree.nodes_pos : ∀ t : ITree, 0 < t.nodes
  | .leaf _ => by simp [ITree.nodes]
  | .branch _ _ _ _ => by simp [ITree.nodes]

private def ITree.Valid : ITree → Prop
  | .leaf _ => True
  | .branch l r L R =>
      l < r ∧
      L.lo = l ∧ L.hi = (l + r) / 2 ∧
      R.lo = (l + r) / 2 + 1 ∧ R.hi = r ∧
      L.Valid ∧ R.Valid

private theorem ITree.lo_le_hi : ∀ {t : ITree}, t.Valid → t.lo ≤ t.hi
  | .leaf _, _ => le_rfl
  | .branch _ _ _ _, h => le_of_lt h.1

private def ITree.build (l r : ℕ) (_h : l ≤ r) : ITree :=
  if hlt : l < r then
    let c := (l + r) / 2
    .branch l r (ITree.build l c (by omega)) (ITree.build (c + 1) r (by omega))
  else
    .leaf l
termination_by r - l

private theorem ITree.build_lo (l r : ℕ) (h : l ≤ r) : (ITree.build l r h).lo = l := by
  unfold ITree.build
  split_ifs <;> rfl

private theorem ITree.build_hi (l r : ℕ) (h : l ≤ r) : (ITree.build l r h).hi = r := by
  unfold ITree.build
  split_ifs with hlt
  · rfl
  · simp [ITree.hi]; omega

private theorem ITree.build_valid (l r : ℕ) (h : l ≤ r) : (ITree.build l r h).Valid := by
  unfold ITree.build
  split_ifs with hlt
  · refine ⟨hlt, ITree.build_lo _ _ _, ITree.build_hi _ _ _, ITree.build_lo _ _ _,
      ITree.build_hi _ _ _, ITree.build_valid _ _ _, ITree.build_valid _ _ _⟩
  · trivial
termination_by r - l

private theorem ITree.build_depth_le (l r : ℕ) (h : l ≤ r) :
    (ITree.build l r h).depth ≤ Nat.clog 2 (r - l + 1) := by
  unfold ITree.build
  split_ifs with hlt
  · simp only [ITree.depth]
    set c := (l + r) / 2
    have hL := ITree.build_depth_le l c (by omega)
    have hR := ITree.build_depth_le (c + 1) r (by omega)
    have h1 : 1 < r - l + 1 := by omega
    have hclog := Nat.clog_of_one_lt (by omega : 1 < 2) h1
    rw [hclog]
    have hL_le : c - l + 1 ≤ (r - l + 1 + 2 - 1) / 2 := by omega
    have hR_le : r - (c + 1) + 1 ≤ (r - l + 1 + 2 - 1) / 2 := by omega
    have hL' := hL.trans (Nat.clog_mono_right 2 hL_le)
    have hR' := hR.trans (Nat.clog_mono_right 2 hR_le)
    exact Nat.add_le_add_right (max_le hL' hR') 1
  · simp [ITree.depth]
termination_by r - l

/-- Root index `0 : Fin t.nodes` of an interval tree `t`. -/
private def ITree.rootIdx (t : ITree) : Fin t.nodes :=
  ⟨0, t.nodes_pos⟩

/-- Embed a left-child node index into the parent branch's node indices. -/
private def ITree.inlIdx {l r : ℕ} {L R : ITree} (v : Fin L.nodes) :
    Fin (ITree.branch l r L R).nodes :=
  ⟨1 + v.val, by simp [ITree.nodes]; omega⟩

/-- Embed a right-child node index into the parent branch's node indices. -/
private def ITree.inrIdx {l r : ℕ} {L R : ITree} (v : Fin R.nodes) :
    Fin (ITree.branch l r L R).nodes :=
  ⟨1 + L.nodes + v.val, by simp [ITree.nodes]⟩

/-- The clamped weight stored at node `v` (in `[0, hi - lo + 1]`). -/
private def ITree.nodeWeight : ∀ (t : ITree), (Fin t.nodes → ℕ) → ℕ
  | .leaf _, w => min (w ⟨0, by simp [ITree.nodes]⟩) 1
  | .branch l r L R, w => min (w ⟨0, by simp [ITree.nodes]⟩) (r - l + 1)

/-- Evaluate the subtree at position `i : ℕ`, returning `true` if any ancestor on the path to `i`
is inconsistent, and the leaf weight otherwise. -/
private def ITree.evalSub : ∀ (t : ITree), (Fin t.nodes → ℕ) → ℕ → Bool
  | .leaf p, w, _ => decide (ITree.nodeWeight (.leaf p) w = 1)
  | .branch l r L R, w, i =>
      let wL : Fin L.nodes → ℕ := fun v => w (ITree.inlIdx v)
      let wR : Fin R.nodes → ℕ := fun v => w (ITree.inrIdx v)
      if ITree.nodeWeight (.branch l r L R) w = ITree.nodeWeight L wL + ITree.nodeWeight R wR then
        if i ≤ (l + r) / 2 then ITree.evalSub L wL i else ITree.evalSub R wR i
      else
        true

/-- Set of tree node indices read when evaluating `ITree.evalSub t w i`. -/
private def ITree.readNodes : ∀ (t : ITree), ℕ → Finset (Fin t.nodes)
  | .leaf _, _ => {⟨0, by simp [ITree.nodes]⟩}
  | .branch l r L R, i =>
      insert ⟨0, by simp [ITree.nodes]⟩
        (insert (ITree.inlIdx L.rootIdx)
          (insert (ITree.inrIdx R.rootIdx)
            (if i ≤ (l + r) / 2 then
              (ITree.readNodes L i).image ITree.inlIdx
            else
              (ITree.readNodes R i).image ITree.inrIdx)))

private theorem ITree.rootIdx_mem_readNodes : ∀ (t : ITree) (i : ℕ), t.rootIdx ∈ t.readNodes i
  | .leaf _, _ => by simp [ITree.rootIdx, ITree.readNodes]
  | .branch _ _ _ _, _ => by simp [ITree.rootIdx, ITree.readNodes]

private theorem ITree.card_readNodes_le : ∀ (t : ITree) (i : ℕ),
    (t.readNodes i).card ≤ 2 * t.depth + 1
  | .leaf _, _ => by simp [ITree.readNodes, ITree.depth]
  | .branch l r L R, i => by
    simp only [ITree.readNodes, ITree.depth]
    split_ifs with hi
    · have hL := ITree.card_readNodes_le L i
      let embL : Fin L.nodes → Fin (ITree.branch l r L R).nodes := ITree.inlIdx
      let embR : Fin R.nodes → Fin (ITree.branch l r L R).nodes := ITree.inrIdx
      have hroot : embL L.rootIdx ∈ (L.readNodes i).image embL :=
        Finset.mem_image.2 ⟨L.rootIdx, ITree.rootIdx_mem_readNodes L i, rfl⟩
      have hins : insert (embL L.rootIdx)
          (insert (embR R.rootIdx) ((L.readNodes i).image embL)) =
          insert (embR R.rootIdx) ((L.readNodes i).image embL) := by
        rw [Finset.insert_comm, Finset.insert_eq_of_mem hroot]
      change (insert (⟨0, by simp [ITree.nodes]⟩ : Fin (ITree.branch l r L R).nodes)
          (insert (embL L.rootIdx)
            (insert (embR R.rootIdx) ((L.readNodes i).image embL)))).card ≤ _
      rw [hins]
      have h1 : (insert (⟨0, by simp [ITree.nodes]⟩ : Fin (ITree.branch l r L R).nodes)
          (insert (embR R.rootIdx) ((L.readNodes i).image embL))).card ≤
          ((L.readNodes i).image embL).card + 2 := by
        calc _ ≤ (insert (embR R.rootIdx) ((L.readNodes i).image embL)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ((L.readNodes i).image embL).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = _ := by omega
      have h2 : ((L.readNodes i).image embL).card ≤ (L.readNodes i).card :=
        Finset.card_image_le
      have hmax : L.depth ≤ max L.depth R.depth := le_max_left _ _
      omega
    · have hR := ITree.card_readNodes_le R i
      let embL : Fin L.nodes → Fin (ITree.branch l r L R).nodes := ITree.inlIdx
      let embR : Fin R.nodes → Fin (ITree.branch l r L R).nodes := ITree.inrIdx
      have hroot : embR R.rootIdx ∈ (R.readNodes i).image embR :=
        Finset.mem_image.2 ⟨R.rootIdx, ITree.rootIdx_mem_readNodes R i, rfl⟩
      have hins : insert (embR R.rootIdx) ((R.readNodes i).image embR) =
          (R.readNodes i).image embR :=
        Finset.insert_eq_of_mem hroot
      change (insert (⟨0, by simp [ITree.nodes]⟩ : Fin (ITree.branch l r L R).nodes)
          (insert (embL L.rootIdx)
            (insert (embR R.rootIdx) ((R.readNodes i).image embR)))).card ≤ _
      rw [hins]
      have h1 : (insert (⟨0, by simp [ITree.nodes]⟩ : Fin (ITree.branch l r L R).nodes)
          (insert (embL L.rootIdx) ((R.readNodes i).image embR))).card ≤
          ((R.readNodes i).image embR).card + 2 := by
        calc _ ≤ (insert (embL L.rootIdx) ((R.readNodes i).image embR)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ((R.readNodes i).image embR).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = _ := by omega
      have h2 : ((R.readNodes i).image embR).card ≤ (R.readNodes i).card :=
        Finset.card_image_le
      have hmax : R.depth ≤ max L.depth R.depth := le_max_right _ _
      omega

private theorem ITree.nodeWeight_eq_of_root_eq : ∀ (t : ITree) (w₁ w₂ : Fin t.nodes → ℕ),
    w₁ t.rootIdx = w₂ t.rootIdx → ITree.nodeWeight t w₁ = ITree.nodeWeight t w₂
  | .leaf _, w₁, w₂, h => by simp only [ITree.nodeWeight, ITree.rootIdx] at h ⊢; rw [h]
  | .branch _ _ _ _, w₁, w₂, h => by simp only [ITree.nodeWeight, ITree.rootIdx] at h ⊢; rw [h]

private theorem ITree.evalSub_eq_of_eq_on_readNodes : ∀ (t : ITree) (w₁ w₂ : Fin t.nodes → ℕ)
    (i : ℕ), (∀ v ∈ t.readNodes i, w₁ v = w₂ v) → ITree.evalSub t w₁ i = ITree.evalSub t w₂ i
  | .leaf p, w₁, w₂, _, h => by
    have h0 : w₁ (ITree.leaf p).rootIdx = w₂ (ITree.leaf p).rootIdx :=
      h _ (by simp [ITree.rootIdx, ITree.readNodes])
    have hnw := ITree.nodeWeight_eq_of_root_eq (.leaf p) w₁ w₂ h0
    simp only [ITree.evalSub, hnw]
  | .branch l r L R, w₁, w₂, i, h => by
    simp only [ITree.evalSub]
    have h0 : w₁ ⟨0, by simp [ITree.nodes]⟩ = w₂ ⟨0, by simp [ITree.nodes]⟩ :=
      h _ (by simp [ITree.readNodes])
    have hL0 : w₁ (ITree.inlIdx L.rootIdx) = w₂ (ITree.inlIdx L.rootIdx) :=
      h _ (by simp [ITree.readNodes])
    have hR0 : w₁ (ITree.inrIdx R.rootIdx) = w₂ (ITree.inrIdx R.rootIdx) :=
      h _ (by simp [ITree.readNodes])
    have hwP : ITree.nodeWeight (.branch l r L R) w₁ = ITree.nodeWeight (.branch l r L R) w₂ :=
      ITree.nodeWeight_eq_of_root_eq _ _ _ h0
    have hwL : ITree.nodeWeight L (fun v => w₁ (ITree.inlIdx v)) =
        ITree.nodeWeight L (fun v => w₂ (ITree.inlIdx v)) :=
      ITree.nodeWeight_eq_of_root_eq L _ _ hL0
    have hwR : ITree.nodeWeight R (fun v => w₁ (ITree.inrIdx v)) =
        ITree.nodeWeight R (fun v => w₂ (ITree.inrIdx v)) :=
      ITree.nodeWeight_eq_of_root_eq R _ _ hR0
    rw [hwP, hwL, hwR]
    split_ifs with hcons hi
    · exact ITree.evalSub_eq_of_eq_on_readNodes L _ _ i fun v hv =>
        h (ITree.inlIdx v) (by
          simp only [ITree.readNodes, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
          exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)))
    · exact ITree.evalSub_eq_of_eq_on_readNodes R _ _ i fun v hv =>
        h (ITree.inrIdx v) (by
          simp only [ITree.readNodes, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
          exact Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)))
    · rfl

private theorem ITree.sum_evalSub_ge : ∀ (t : ITree) (_ht : t.Valid) (w : Fin t.nodes → ℕ),
    ITree.nodeWeight t w ≤ ∑ i ∈ Finset.Icc t.lo t.hi, (ITree.evalSub t w i).toNat
  | .leaf p, _, w => by
    simp only [ITree.lo, ITree.hi, Finset.Icc_self, Finset.sum_singleton, ITree.evalSub]
    have hle : ITree.nodeWeight (.leaf p) w ≤ 1 := Nat.min_le_right _ _
    by_cases h : ITree.nodeWeight (.leaf p) w = 1
    · simp [h]
    · simp [h]; omega
  | .branch l r L R, ht, w => by
    obtain ⟨hlt, hLlo, hLhi, hRlo, hRhi, hLv, hRv⟩ := ht
    simp only [ITree.lo, ITree.hi, ITree.evalSub]
    set wL : Fin L.nodes → ℕ := fun v => w (ITree.inlIdx v)
    set wR : Fin R.nodes → ℕ := fun v => w (ITree.inrIdx v)
    by_cases hcons : ITree.nodeWeight (.branch l r L R) w =
        ITree.nodeWeight L wL + ITree.nodeWeight R wR
    · have hpart : Finset.Icc l r =
          Finset.Icc l ((l + r) / 2) ∪ Finset.Icc ((l + r) / 2 + 1) r := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc l ((l + r) / 2)) (Finset.Icc ((l + r) / 2 + 1) r) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hsumL : ∑ i ∈ Finset.Icc l ((l + r) / 2),
          (if ITree.nodeWeight (.branch l r L R) w = ITree.nodeWeight L wL + ITree.nodeWeight R wR
            then if i ≤ (l + r) / 2 then ITree.evalSub L wL i else ITree.evalSub R wR i
            else true).toNat =
          ∑ i ∈ Finset.Icc L.lo L.hi, (ITree.evalSub L wL i).toNat := by
        rw [hLlo, hLhi]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hile : i ≤ (l + r) / 2 := (Finset.mem_Icc.1 hi).2
        simp [hcons, hile]
      have hsumR : ∑ i ∈ Finset.Icc ((l + r) / 2 + 1) r,
          (if ITree.nodeWeight (.branch l r L R) w = ITree.nodeWeight L wL + ITree.nodeWeight R wR
            then if i ≤ (l + r) / 2 then ITree.evalSub L wL i else ITree.evalSub R wR i
            else true).toNat =
          ∑ i ∈ Finset.Icc R.lo R.hi, (ITree.evalSub R wR i).toNat := by
        rw [hRlo, hRhi]
        refine Finset.sum_congr rfl fun i hi => ?_
        have higt : ¬i ≤ (l + r) / 2 := by have := (Finset.mem_Icc.1 hi).1; omega
        simp [hcons, higt]
      rw [hsumL, hsumR, hcons]
      exact Nat.add_le_add (ITree.sum_evalSub_ge L hLv wL) (ITree.sum_evalSub_ge R hRv wR)
    · simp only [hcons, ↓reduceIte, Bool.toNat_true, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        mul_one]
      have hle : ITree.nodeWeight (.branch l r L R) w ≤ r - l + 1 := Nat.min_le_right _ _
      omega

/-- Construct the canonical witness weights on `t` from a Boolean vector `y : ℕ → Bool`. -/
private def ITree.witnessWeights : ∀ (t : ITree), (ℕ → Bool) → (Fin t.nodes → ℕ)
  | .leaf p, y => fun _ => (y p).toNat
  | .branch l r L R, y => fun v =>
      if h0 : v.val = 0 then
        ∑ i ∈ Finset.Icc l r, (y i).toNat
      else if hL : v.val < 1 + L.nodes then
        ITree.witnessWeights L y ⟨v.val - 1, by omega⟩
      else
        ITree.witnessWeights R y ⟨v.val - (1 + L.nodes), by
          have hv := v.isLt; simp [ITree.nodes] at hv; omega⟩

private theorem ITree.witnessWeights_le : ∀ (t : ITree) (_ht : t.Valid) (y : ℕ → Bool)
    (v : Fin t.nodes), ITree.witnessWeights t y v ≤ t.hi - t.lo + 1
  | .leaf p, _, y, _ => by
    simp only [ITree.witnessWeights, ITree.lo, ITree.hi]
    cases y p <;> simp
  | .branch l r L R, ht, y, v => by
    obtain ⟨hlt, hLlo, hLhi, hRlo, hRhi, hLv, hRv⟩ := ht
    simp only [ITree.witnessWeights, ITree.lo, ITree.hi]
    split_ifs with h0 hL
    · calc ∑ i ∈ Finset.Icc l r, (y i).toNat
          ≤ ∑ _i ∈ Finset.Icc l r, 1 := Finset.sum_le_sum fun i _ => by cases y i <;> simp
        _ = r - l + 1 := by simp [Nat.card_Icc]; omega
    · have h := ITree.witnessWeights_le L hLv y ⟨v.val - 1, by omega⟩
      rw [hLlo, hLhi] at h; omega
    · have h := ITree.witnessWeights_le R hRv y ⟨v.val - (1 + L.nodes), by
        have hv := v.isLt; simp [ITree.nodes] at hv; omega⟩
      rw [hRlo, hRhi] at h; omega

private theorem ITree.nodeWeight_witnessWeights : ∀ (t : ITree) (_ht : t.Valid) (y : ℕ → Bool),
    ITree.nodeWeight t (ITree.witnessWeights t y) = ∑ i ∈ Finset.Icc t.lo t.hi, (y i).toNat
  | .leaf p, _, y => by
    simp only [ITree.nodeWeight, ITree.witnessWeights, ITree.lo, ITree.hi, Finset.Icc_self,
      Finset.sum_singleton]
    cases y p <;> simp
  | .branch l r L R, ht, y => by
    obtain ⟨hlt, _, _, _, _, _, _⟩ := ht
    simp only [ITree.nodeWeight, ITree.witnessWeights, ↓reduceDIte, ITree.lo, ITree.hi]
    refine Nat.min_eq_left ?_
    calc ∑ i ∈ Finset.Icc l r, (y i).toNat
        ≤ ∑ _i ∈ Finset.Icc l r, 1 := Finset.sum_le_sum fun i _ => by cases y i <;> simp
      _ = r - l + 1 := by simp [Nat.card_Icc]; omega

private theorem ITree.evalSub_witnessWeights : ∀ (t : ITree) (_ht : t.Valid) (y : ℕ → Bool)
    {i : ℕ} (_hi : i ∈ Finset.Icc t.lo t.hi),
    ITree.evalSub t (ITree.witnessWeights t y) i = y i
  | .leaf p, _, y, i, hi => by
    simp only [ITree.lo, ITree.hi, Finset.Icc_self, Finset.mem_singleton] at hi
    subst hi
    have hnw : ITree.nodeWeight (.leaf i) (ITree.witnessWeights (.leaf i) y) = (y i).toNat := by
      simpa [ITree.lo, ITree.hi] using ITree.nodeWeight_witnessWeights (.leaf i) trivial y
    simp only [ITree.evalSub, hnw]
    cases y i <;> rfl
  | .branch l r L R, ht, y, i, hi => by
    obtain ⟨hlt, hLlo, hLhi, hRlo, hRhi, hLv, hRv⟩ := ht
    have hLfun :
        (fun v : Fin L.nodes => ITree.witnessWeights (.branch l r L R) y (ITree.inlIdx v)) =
        ITree.witnessWeights L y := by
      funext v; simp [ITree.witnessWeights, ITree.inlIdx]
    have hRfun :
        (fun v : Fin R.nodes => ITree.witnessWeights (.branch l r L R) y (ITree.inrIdx v)) =
        ITree.witnessWeights R y := by
      funext v
      have hge : ¬(1 + L.nodes + v.val < 1 + L.nodes) := by omega
      simp [ITree.witnessWeights, ITree.inrIdx, hge]
    have hcons : ITree.nodeWeight (.branch l r L R) (ITree.witnessWeights (.branch l r L R) y) =
        ITree.nodeWeight L (ITree.witnessWeights L y) +
        ITree.nodeWeight R (ITree.witnessWeights R y) := by
      rw [ITree.nodeWeight_witnessWeights (.branch l r L R)
        ⟨hlt, hLlo, hLhi, hRlo, hRhi, hLv, hRv⟩ y,
        ITree.nodeWeight_witnessWeights L hLv y,
        ITree.nodeWeight_witnessWeights R hRv y,
        ITree.lo, ITree.hi, hLlo, hLhi, hRlo, hRhi]
      have hpart :
          Finset.Icc l r = Finset.Icc l ((l + r) / 2) ∪ Finset.Icc ((l + r) / 2 + 1) r := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc l ((l + r) / 2)) (Finset.Icc ((l + r) / 2 + 1) r) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
    simp only [ITree.evalSub, hLfun, hRfun, hcons, ↓reduceIte]
    simp only [ITree.lo, ITree.hi, Finset.mem_Icc] at hi
    split_ifs with hle
    · exact ITree.evalSub_witnessWeights L hLv y
        (by rw [hLlo, hLhi]; exact Finset.mem_Icc.2 ⟨hi.1, hle⟩)
    · exact ITree.evalSub_witnessWeights R hRv y
        (by rw [hRlo, hRhi]; exact Finset.mem_Icc.2 ⟨by omega, hi.2⟩)

/-- Binary decoding of `b` bits into a natural number in `[0, 2^b)`. -/
private def decodeBits {b : ℕ} (bits : Fin b → Bool) : ℕ :=
  ∑ k : Fin b, (bits k).toNat * 2 ^ k.val

/-- Binary encoding of a natural number into `b` bits. -/
private def encodeBits (b : ℕ) (x : ℕ) : Fin b → Bool :=
  fun k => x.testBit k.val

private theorem decodeBits_encodeBits {b x : ℕ} (hx : x < 2 ^ b) :
    decodeBits (encodeBits b x) = x := by
  induction b generalizing x with
  | zero => simp at hx; simp [decodeBits, hx]
  | succ b ih =>
    rw [decodeBits, Fin.sum_univ_succ]
    simp only [encodeBits, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hdiv : x / 2 < 2 ^ b := by rw [pow_succ'] at hx; omega
    have htest : ∀ k : Fin b, (x.testBit (k.val + 1)) = (x / 2).testBit k.val := fun k => by
      rw [Nat.testBit_div_two]
    have hsum : ∑ k : Fin b, (x.testBit (k.val + 1)).toNat * 2 ^ k.val = x / 2 := by
      simpa [htest, decodeBits, encodeBits] using ih hdiv
    have h2 : ∑ k : Fin b, (x.testBit (k.val + 1)).toNat * (2 * 2 ^ k.val) =
        2 * ∑ k : Fin b, (x.testBit (k.val + 1)).toNat * 2 ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h0 : (x.testBit 0).toNat = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h2, hsum, h0]
    omega

/-- **Proposition 4.2 (`sec:majority`, `random.tex:987`)**: There exists a universal constant
`C > 0` such that for every `n ≥ 2`, there is a `d`-local function `f : {0, 1}^m → {0, 1}^n` with
`d ≤ C * (log n)^2` whose image is `Maj_n⁻¹(1) = {x ∈ {0, 1}^n | weight x ≥ (n + 1) / 2}`. -/
theorem majority_locality_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (m d : ℕ) (f : BitString m → BitString n),
        IsLocal d f ∧
        (d : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 ∧
        Set.range f = {x : BitString n | majority n x = true} := by
  classical
  refine ⟨100, by norm_num, fun n hn => ?_⟩
  let t : ITree := ITree.build 0 (n - 1) (Nat.zero_le _)
  have ht_valid : t.Valid := ITree.build_valid 0 (n - 1) (Nat.zero_le _)
  have ht_lo : t.lo = 0 := ITree.build_lo 0 (n - 1) (Nat.zero_le _)
  have ht_hi : t.hi = n - 1 := ITree.build_hi 0 (n - 1) (Nat.zero_le _)
  have ht_depth : t.depth ≤ Nat.clog 2 n := by
    have h := ITree.build_depth_le 0 (n - 1) (Nat.zero_le _)
    rwa [show n - 1 - 0 + 1 = n by omega] at h
  let b : ℕ := Nat.clog 2 (n + 1) + 1
  have hnb : n < 2 ^ b := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega
  let e : Fin t.nodes × Fin b ≃ Fin (t.nodes * b) := finProdFinEquiv
  let decodeW (x : BitString (t.nodes * b)) : Fin t.nodes → ℕ :=
    fun v => decodeBits (fun k : Fin b => x (e (v, k)))
  let f : BitString (t.nodes * b) → BitString n := fun x j =>
    if (n + 1) / 2 ≤ ITree.nodeWeight t (decodeW x) then
      ITree.evalSub t (decodeW x) j.val
    else
      true
  let d : ℕ := (2 * t.depth + 1) * b
  refine ⟨t.nodes * b, d, f, ?_, ?_, ?_⟩
  · -- Locality bound: output bit `j` depends only on the `b` bits of each node in
    -- `t.readNodes j.val`.
    rw [isLocal_iff]
    intro j
    let deps : Finset (Fin (t.nodes * b)) :=
      ((t.readNodes j.val) ×ˢ (Finset.univ : Finset (Fin b))).image e
    have hsub : affectingInputs f j ⊆ deps := by
      intro idx hidx
      by_contra hnot
      obtain ⟨x, hx⟩ := affects_iff.1 ((mem_affectingInputs f idx j).1 hidx)
      apply hx
      have heqW : ∀ v ∈ t.readNodes j.val,
          decodeW (Function.update x idx (!x idx)) v = decodeW x v := by
        intro v hv
        dsimp [decodeW, decodeBits]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : e (v, k) ≠ idx := fun he => hnot
          (Finset.mem_image.2 ⟨(v, k), Finset.mem_product.2 ⟨hv, Finset.mem_univ k⟩, he⟩)
        rw [Function.update_of_ne hne]
      have hroot : decodeW (Function.update x idx (!x idx)) t.rootIdx = decodeW x t.rootIdx :=
        heqW t.rootIdx (ITree.rootIdx_mem_readNodes t j.val)
      have hnw := ITree.nodeWeight_eq_of_root_eq t _ _ hroot
      have hev := ITree.evalSub_eq_of_eq_on_readNodes t _ _ j.val heqW
      simp [f, hnw, hev]
    calc (affectingInputs f j).card ≤ deps.card := Finset.card_le_card hsub
      _ ≤ ((t.readNodes j.val) ×ˢ (Finset.univ : Finset (Fin b))).card := Finset.card_image_le
      _ = (t.readNodes j.val).card * b := by simp
      _ ≤ (2 * t.depth + 1) * b := Nat.mul_le_mul_right b (ITree.card_readNodes_le t j.val)
  · -- Real bound `d ≤ 100 * (Real.log n)^2` for `n ≥ 2`.
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        rw [abs_le] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) this
    have hlogn_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hclog_le : ∀ k : ℕ, 2 ≤ k → (Nat.clog 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) + 1 := by
      intro k hk
      have hlt : 2 ^ (Nat.clog 2 k - 1) < k :=
        Nat.pow_pred_clog_lt_self (b := 2) (x := k) (by omega)
      have hltR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) < (k : ℝ) := by exact_mod_cast hlt
      have hlog := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow] at hlog
      have hpos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
      have hsub : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      rw [hsub] at hlog
      nlinarith
    have hclog_n := hclog_le n hn
    have hclog_n1 := hclog_le (n + 1) (by omega)
    have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hle : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        push_cast
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      calc Real.log ((n + 1 : ℕ) : ℝ)
          ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hd_le : (d : ℝ) ≤ (2 * (2 * Real.log (n : ℝ) + 1) + 1) *
        (2 * (2 * Real.log (n : ℝ)) + 2) := by
      have htR : (t.depth : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 :=
        (Nat.cast_le.2 ht_depth).trans hclog_n
      have hbR : (b : ℝ) ≤ 2 * (2 * Real.log (n : ℝ)) + 2 := by
        dsimp [b]; push_cast; linarith
      dsimp [d]; push_cast
      exact mul_le_mul (by linarith) hbR (by positivity) (by positivity)
    nlinarith
  · -- Image equals `{x : BitString n | majority n x = true}`.
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq, majority_eq_true_iff]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hroot : (n + 1) / 2 ≤ ITree.nodeWeight t (decodeW x)
      · have hsum := ITree.sum_evalSub_ge t ht_valid (decodeW x)
        rw [ht_lo, ht_hi] at hsum
        have hwt :
            weight (f x) = ∑ i ∈ Finset.Icc 0 (n - 1), (ITree.evalSub t (decodeW x) i).toNat := by
          rw [weight_eq_sum_toNat]
          refine Finset.sum_nbij' (fun j : Fin n => j.val)
            (fun i => ⟨min i (n - 1), by omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
          · intro _ _; exact Finset.mem_univ _
          · intro j _; ext; simp [Nat.min_eq_left (by omega : j.val ≤ n - 1)]
          · intro i hi; simp [Nat.min_eq_left (Finset.mem_Icc.1 hi).2]
          · intro j _; simp [f, hroot]
        rw [hwt]
        exact hroot.trans hsum
      · have hall : f x = fun _ => true := funext fun j => by simp [f, hroot]
        rw [hall, weight_eq_sum_toNat]
        simp only [Bool.toNat_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
    · intro hy
      let yExt : ℕ → Bool := fun i => if hi : i < n then y ⟨i, hi⟩ else false
      let w : Fin t.nodes → ℕ := ITree.witnessWeights t yExt
      let x : BitString (t.nodes * b) := fun idx =>
        let vk := e.symm idx
        encodeBits b (w vk.1) vk.2
      have hdec : decodeW x = w := by
        funext v
        have hlt : w v < 2 ^ b := by
          have hle := ITree.witnessWeights_le t ht_valid yExt v
          rw [ht_lo, ht_hi] at hle
          dsimp only [w]
          omega
        have hbits : (fun k : Fin b => x (e (v, k))) = encodeBits b (w v) := by
          funext k; simp [x]
        dsimp [decodeW]
        rw [hbits, decodeBits_encodeBits hlt]
      have hroot_wt : ITree.nodeWeight t w = weight y := by
        rw [ITree.nodeWeight_witnessWeights t ht_valid yExt, ht_lo, ht_hi, weight_eq_sum_toNat]
        refine Finset.sum_nbij' (fun i => ⟨min i (n - 1), by omega⟩) (fun j : Fin n => j.val)
          ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j _; exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
        · intro i hi; simp [Nat.min_eq_left (Finset.mem_Icc.1 hi).2]
        · intro j _; ext; simp [Nat.min_eq_left (by omega : j.val ≤ n - 1)]
        · intro i hi
          have hlt : i < n := by have := (Finset.mem_Icc.1 hi).2; omega
          simp [yExt, hlt, Nat.min_eq_left (Finset.mem_Icc.1 hi).2]
      refine ⟨x, funext fun j => ?_⟩
      simp only [f, hdec, hroot_wt, hy, ↓reduceIte]
      have hmem : j.val ∈ Finset.Icc t.lo t.hi := by
        rw [ht_lo, ht_hi]; exact Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩
      rw [ITree.evalSub_witnessWeights t ht_valid yExt hmem]
      simp [yExt, j.isLt]

/-! ### Section 4.2: Input-Output Locality Impossibility (Proposition 4.3) -/

/-- Helper: given any subset `A ⊆ Fin n` of size `|A| ≤ k ≤ n`, there exists a bit string of
weight exactly `k` that is `true` on all of `A`. -/
private theorem exists_bitString_weight_eq_and_ones {n k : ℕ} (hk : k ≤ n)
    {A : Finset (Fin n)} (hA : A.card ≤ k) :
    ∃ y : BitString n, weight y = k ∧ ∀ i ∈ A, y i = true := by
  classical
  have hcomp : k - A.card ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp
  have hdisj : Disjoint A B := Finset.subset_compl_iff_disjoint_left.1 hBsub
  refine ⟨fun i => decide (i ∈ A ∪ B), ?_, fun i hi => by simp [hi]⟩
  rw [weight]
  have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ A ∪ B) = true) = A ∪ B := by
    ext i; simp
  rw [hfilt, Finset.card_union_of_disjoint hdisj, hBcard]
  omega

/-- **Proposition 4.3 (`prop:input-output-locality`, `random.tex:1002`)**: If `n ≥ 2` and
`f : {0, 1}^m → {0, 1}^n` has output locality `c`, input locality `d`, and `c * d ≤ (n + 1) / 2`,
then `f({0, 1}^m) ≠ Maj_n⁻¹(1)`. -/
theorem majority_input_output_locality_impossible {m n c d : ℕ} (hn : 2 ≤ n)
    {f : BitString m → BitString n} (hc : IsLocal c f) (hd : IsInputLocal d f)
    (hcd : c * d ≤ (n + 1) / 2) :
    Set.range f ≠ {x : BitString n | majority n x = true} := by
  classical
  intro himg
  let i₀ : Fin n := ⟨0, by omega⟩
  -- Pick `z ∈ Maj_n⁻¹(1)` with `z i₀ = false` (possible since `n ≥ 2`).
  have hex0 : ∃ x₀ : BitString m, f x₀ i₀ = false := by
    have hcomp_card : (n + 1) / 2 ≤ ({i₀}ᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcomp_card
    let z : BitString n := fun j => decide (j ∈ S)
    have hzmaj : majority n z = true := by
      rw [majority_eq_true_iff, weight]
      have hf : (Finset.univ.filter fun j : Fin n => z j = true) = S := by ext j; simp [z]
      rw [hf, hScard]
    have hzmem : z ∈ Set.range f := himg ▸ hzmaj
    obtain ⟨x₀, hx₀⟩ := hzmem
    refine ⟨x₀, ?_⟩
    rw [hx₀]
    have hi₀notS : i₀ ∉ S := fun h => by
      have := hSsub h
      simp at this
    simp [z, hi₀notS]
  obtain ⟨x₀, hx₀⟩ := hex0
  -- Neighborhood `N` of `i₀`: output bits sharing an affecting input bit with `i₀`.
  let N : Finset (Fin n) := (affectingInputs f i₀).biUnion (affectedOutputs f)
  have hN_card : N.card ≤ (n + 1) / 2 := by
    calc N.card ≤ ∑ u ∈ affectingInputs f i₀, (affectedOutputs f u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ affectingInputs f i₀, d := Finset.sum_le_sum fun u _ => isInputLocal_iff.1 hd u
      _ = (affectingInputs f i₀).card * d := by simp
      _ ≤ c * d := Nat.mul_le_mul_right d (isLocal_iff.1 hc i₀)
      _ ≤ (n + 1) / 2 := hcd
  -- Ensure `i₀ ∈ N`: if `affectingInputs f i₀ = ∅`, then `f` is constant on `i₀`,
  -- contradicting `Maj`.
  have hi₀_mem : i₀ ∈ N := by
    by_contra hnot
    have hemp : affectingInputs f i₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hnot (Finset.mem_biUnion.2 ⟨u, hu, (mem_affectedOutputs f u i₀).2
        ((mem_affectingInputs f u i₀).1 hu)⟩)
    -- Every `x` has `f x i₀ = f x₀ i₀ = false`, contradicting `1^n ∈ Maj_n⁻¹(1)`.
    have hall : (fun _ : Fin n => true) ∈ Set.range f := by
      rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, weight_eq_sum_toNat]
      simp; omega
    obtain ⟨x₁, hx₁⟩ := hall
    have hfalse : f x₁ i₀ = false := by
      rw [← hx₀]
      exact eval_eq_of_eq_on_affectingInputs f i₀ fun u hu =>
        (hemp ▸ hu |> Finset.notMem_empty u).elim
    have htrue : f x₁ i₀ = true := congrFun hx₁ i₀
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  -- Pick `y ∈ Maj_n⁻¹(1)` of weight `(n + 1) / 2` with `y_N = 1^N`.
  obtain ⟨y, hy_wt, hy_ones⟩ :=
    exists_bitString_weight_eq_and_ones (by omega : (n + 1) / 2 ≤ n) hN_card
  have hymem : y ∈ Set.range f := by
    rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, hy_wt]
  obtain ⟨x, hx⟩ := hymem
  -- Overwrite `x` on `affectingInputs f i₀` with `x₀` to get `x'`.
  let x' : BitString m := fun u => if u ∈ affectingInputs f i₀ then x₀ u else x u
  have hfx'_i₀ : f x' i₀ = false := by
    rw [← hx₀]
    exact eval_eq_of_eq_on_affectingInputs f i₀ fun u hu => by simp only [x', hu, ↓reduceIte]
  have hfx'_le : ∀ j : Fin n, f x' j ≤ f x j := by
    intro j
    by_cases hjN : j ∈ N
    · rw [hx, hy_ones j hjN]; exact Bool.le_true _
    · have heq : f x' j = f x j := by
        refine eval_eq_of_eq_on_affectingInputs f j fun u hu => ?_
        have hunot : u ∉ affectingInputs f i₀ := fun hu0 =>
          hjN (Finset.mem_biUnion.2 ⟨u, hu0, (mem_affectedOutputs f u j).2
            ((mem_affectingInputs f u j).1 hu)⟩)
        simp only [x', hunot, ↓reduceIte]
      rw [heq]
  have hlt : weight (f x') < weight (f x) := by
    rw [weight, weight]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun heq => ?_⟩)
    · have hj1 : f x' j = true := (Finset.mem_filter.1 hj).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        le_antisymm (Bool.le_true _) (hj1 ▸ hfx'_le j)⟩
    · have hi₀_in : i₀ ∈ Finset.univ.filter fun j : Fin n => f x j = true :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx ▸ hy_ones i₀ hi₀_mem⟩
      rw [← heq, Finset.mem_filter] at hi₀_in
      exact Bool.false_ne_true (hfx'_i₀.symm.trans hi₀_in.2)
  have hfx'_maj : (n + 1) / 2 ≤ weight (f x') := by
    have hmem : f x' ∈ {z : BitString n | majority n z = true} := himg ▸ ⟨x', rfl⟩
    exact majority_eq_true_iff.1 hmem
  rw [hx, hy_wt] at hlt
  omega

/-! ### Section 4.2: Lemmas 4.5, 4.6 and Theorem 4.4 (`Ω(√(log n))` Lower Bound) -/

/-- The set of `k`-influential input bits of `f` (those affecting at least `k` output bits). -/
noncomputable def influentialInputs {m n : ℕ} (f : BitString m → BitString n) (k : ℕ) :
    Finset (Fin m) :=
  by classical exact Finset.univ.filter fun i => k ≤ (affectedOutputs f i).card

/-- Output bits fixed to `true` by a partial assignment `ρ : I → Bool`. -/
def FixedToOne {m n : ℕ} (f : BitString m → BitString n) (I : Finset (Fin m))
    (ρ : I → Bool) (j : Fin n) : Prop :=
  ∀ x : BitString m, (∀ i : I, x i.1 = ρ i) → f x j = true

/-- Characterization of `FixedToOne`. -/
theorem fixedToOne_iff {m n : ℕ} {f : BitString m → BitString n} {I : Finset (Fin m)}
    {ρ : I → Bool} {j : Fin n} :
    FixedToOne f I ρ j ↔ ∀ x : BitString m, (∀ i : I, x i.1 = ρ i) → f x j = true :=
  Iff.rfl

/-- The set of output coordinates fixed to `1` by partial assignment `ρ : I → Bool`. -/
noncomputable def fixedToOneOutputs {m n : ℕ} (f : BitString m → BitString n)
    (I : Finset (Fin m)) (ρ : I → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n => FixedToOne f I ρ j

/-- Membership in `fixedToOneOutputs`. -/
@[simp]
theorem mem_fixedToOneOutputs {m n : ℕ} {f : BitString m → BitString n}
    {I : Finset (Fin m)} {ρ : I → Bool} {j : Fin n} :
    j ∈ fixedToOneOutputs f I ρ ↔ FixedToOne f I ρ j := by
  classical
  simp [fixedToOneOutputs]

/-- **Lemma 4.5 (`lem:S-is-small`, `random.tex:1025`)**: Let `I` be the set of `k`-influential
input bits of a `d`-local function `f` with image `Maj_n⁻¹(1)`. For every set `S` of output bits
with `4 * k * d * |S| ≤ n` (`k ≥ 1`, `d ≥ 1`), there exists an assignment `ρ` to `I` that fixes
every bit in `S` to `1`, and fixes at most `(n + 1) / 2` output bits in total to `1`. -/
theorem exists_influential_assignment_fixing {m n d k : ℕ}
    {f : BitString m → BitString n} (hloc : IsLocal d f)
    (himg : Set.range f = {x : BitString n | majority n x = true})
    (hk : 1 ≤ k) (hd : 1 ≤ d) {S : Finset (Fin n)} (hS : 4 * k * d * S.card ≤ n) :
    ∃ ρ : influentialInputs f k → Bool,
      (∀ j ∈ S, FixedToOne f (influentialInputs f k) ρ j) ∧
      (fixedToOneOutputs f (influentialInputs f k) ρ).card ≤ (n + 1) / 2 := by
  classical
  let I := influentialInputs f k
  let T : Finset (Fin m) := S.biUnion (affectingInputs f)
  let N : Finset (Fin n) := (T \ I).biUnion (affectedOutputs f)
  let N' : Finset (Fin n) := N ∪ S
  have hT_card : T.card ≤ d * S.card := by
    calc T.card ≤ ∑ j ∈ S, (affectingInputs f j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ S, d := Finset.sum_le_sum fun j _ => isLocal_iff.1 hloc j
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hN_card : N.card ≤ k * d * S.card := by
    calc N.card ≤ ∑ u ∈ T \ I, (affectedOutputs f u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T \ I, k := Finset.sum_le_sum fun u hu => by
          have hnotI : u ∉ I := (Finset.mem_sdiff.1 hu).2
          have hlt : (affectedOutputs f u).card < k := by
            simpa [I, influentialInputs] using hnotI
          omega
      _ = (T \ I).card * k := by simp
      _ ≤ T.card * k := Nat.mul_le_mul_right k (Finset.card_le_card Finset.sdiff_subset)
      _ ≤ (d * S.card) * k := Nat.mul_le_mul_right k hT_card
      _ = k * d * S.card := by ring
  have hS_le_kdS : S.card ≤ k * d * S.card := by
    calc S.card = 1 * 1 * S.card := by ring
      _ ≤ k * d * S.card := Nat.mul_le_mul_right S.card (Nat.mul_le_mul hk hd)
  have hN'_card : N'.card ≤ (n + 1) / 2 := by
    have h4 : 4 * (k * d * S.card) ≤ n := by
      have : 4 * (k * d * S.card) = 4 * k * d * S.card := by ring
      omega
    calc N'.card ≤ N.card + S.card := Finset.card_union_le N S
      _ ≤ k * d * S.card + k * d * S.card := Nat.add_le_add hN_card hS_le_kdS
      _ ≤ (n + 1) / 2 := by omega
  -- Pick `y ∈ Maj_n⁻¹(1)` of weight `(n + 1) / 2` with `y_{N'} = 1^{N'}`.
  obtain ⟨y, hy_wt, hy_ones⟩ :=
    exists_bitString_weight_eq_and_ones (by omega : (n + 1) / 2 ≤ n) hN'_card
  have hymem : y ∈ Set.range f := by
    rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, hy_wt]
  obtain ⟨ρ', hρ'⟩ := hymem
  let ρ : I → Bool := fun i => ρ' i.1
  refine ⟨ρ, ?_, ?_⟩
  · -- Show every `j ∈ S` is fixed to `1` by `ρ`.
    intro j hj
    by_contra hnot
    unfold FixedToOne at hnot
    push Not at hnot
    obtain ⟨ρ₁, hρ₁_ext, hρ₁_ne⟩ := hnot
    have hρ₁_f : f ρ₁ j = false := Bool.eq_false_iff.2 hρ₁_ne
    let J := affectingInputs f j
    let ρ'' : BitString m := fun u => if u ∈ J \ I then ρ₁ u else ρ' u
    have hρ''_j : f ρ'' j = false := by
      rw [← hρ₁_f]
      refine eval_eq_of_eq_on_affectingInputs f j fun u hu => ?_
      by_cases huI : u ∈ I
      · have hnotJI : u ∉ J \ I := fun h => (Finset.mem_sdiff.1 h).2 huI
        simp only [ρ'', hnotJI, ↓reduceIte]
        exact (hρ₁_ext ⟨u, huI⟩).symm
      · have huJI : u ∈ J \ I := Finset.mem_sdiff.2 ⟨hu, huI⟩
        simp only [ρ'', huJI, ↓reduceIte]
    have hρ''_le : ∀ r : Fin n, f ρ'' r ≤ f ρ' r := by
      intro r
      by_cases hrN : r ∈ N
      · rw [hρ', hy_ones r (Finset.mem_union_left S hrN)]; exact Bool.le_true _
      · have heq : f ρ'' r = f ρ' r := by
          refine eval_eq_of_eq_on_affectingInputs f r fun u hu => ?_
          have hunot : u ∉ J \ I := fun huJI => by
            have huT : u ∈ T := Finset.mem_biUnion.2 ⟨j, hj, (Finset.mem_sdiff.1 huJI).1⟩
            have huTI : u ∈ T \ I := Finset.mem_sdiff.2 ⟨huT, (Finset.mem_sdiff.1 huJI).2⟩
            exact hrN (Finset.mem_biUnion.2 ⟨u, huTI, (mem_affectedOutputs f u r).2
              ((mem_affectingInputs f u r).1 hu)⟩)
          simp only [ρ'', hunot, ↓reduceIte]
        rw [heq]
    have hlt : weight (f ρ'') < weight (f ρ') := by
      rw [weight, weight]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun r hr => ?_, fun heq => ?_⟩)
      · have hr1 : f ρ'' r = true := (Finset.mem_filter.1 hr).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          le_antisymm (Bool.le_true _) (hr1 ▸ hρ''_le r)⟩
      · have hj_in : j ∈ Finset.univ.filter fun r : Fin n => f ρ' r = true :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hρ' ▸ hy_ones j (Finset.mem_union_right N hj)⟩
        rw [← heq, Finset.mem_filter] at hj_in
        exact Bool.false_ne_true (hρ''_j.symm.trans hj_in.2)
    have hmaj : (n + 1) / 2 ≤ weight (f ρ'') := by
      have hmem : f ρ'' ∈ {z : BitString n | majority n z = true} := himg ▸ ⟨ρ'', rfl⟩
      exact majority_eq_true_iff.1 hmem
    rw [hρ', hy_wt] at hlt
    omega
  · -- At most `(n + 1) / 2` output bits are fixed to `1` by `ρ`, since `ρ'` extends `ρ`.
    have hsub : fixedToOneOutputs f I ρ ⊆
        Finset.univ.filter fun j : Fin n => f ρ' j = true := by
      intro j hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_fixedToOneOutputs.1 hj) ρ' fun _ => rfl⟩
    calc (fixedToOneOutputs f I ρ).card
        ≤ (Finset.univ.filter fun j : Fin n => f ρ' j = true).card := Finset.card_le_card hsub
      _ = weight (f ρ') := rfl
      _ = (n + 1) / 2 := by rw [hρ', hy_wt]

/-- **Lemma 4.6 (`lem:S-construction`, `random.tex:1065`)**: Let `n ≥ 3` be odd and `I ⊆ Fin m`
satisfy `20 * |I| ≤ n`. Then there exists a set `S ⊆ Fin n` of size `|S| ≤ 2 * |I| + 1` (hence
`|S| ≤ 3 * |I|` whenever `I` is nonempty) such that for every assignment `ρ : I → Bool` fixing at
most `(n + 1) / 2` output bits to `1`, there exists `j ∈ S` not fixed to `1` by `ρ`. -/
theorem exists_hitting_output_set {m n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    (f : BitString m → BitString n) {I : Finset (Fin m)} (hI : 20 * I.card ≤ n) :
    ∃ S : Finset (Fin n), S.card ≤ 2 * I.card + 1 ∧
      ∀ ρ : I → Bool,
        (fixedToOneOutputs f I ρ).card ≤ (n + 1) / 2 →
        ∃ j ∈ S, ¬FixedToOne f I ρ j := by
  classical
  let validRho : Finset (I → Bool) := Finset.univ.filter fun ρ =>
    (fixedToOneOutputs f I ρ).card ≤ (n + 1) / 2
  have hstep : ∀ (t : ℕ), (∀ s < t, 6 * s + 3 ≤ n) →
      ∃ (S : Finset (Fin n)) (T : Finset (I → Bool)),
        S.card ≤ t ∧
        T ⊆ validRho ∧
        (∀ ρ ∈ validRho, ρ ∉ T → ∃ j ∈ S, ¬FixedToOne f I ρ j) ∧
        (T.card : ℝ) ≤ (2 / 3 : ℝ) ^ t * (validRho.card : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, validRho, le_rfl, Finset.Subset.refl _, fun _ h1 h2 => absurd h1 h2, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨S, T, hScard, hTsub, hhit, hTcard⟩ := ih (fun s hs => ht s (Nat.lt_succ_of_lt hs))
      have ht_bound : 6 * t + 3 ≤ n := ht t (Nat.lt_succ_self t)
      by_cases hTe : T = ∅
      · refine ⟨S, ∅, by omega, Finset.empty_subset _, fun ρ hρ _ => hhit ρ hρ (by simp [hTe]), ?_⟩
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
        let U (ρ : I → Bool) : Finset (Fin n) :=
          (Finset.univ \ S).filter fun j => ¬FixedToOne f I ρ j
        have hU_ge : ∀ ρ ∈ T, (n : ℝ) / 3 ≤ ((U ρ).card : ℝ) := by
          intro ρ hρ
          have hρ_valid : (fixedToOneOutputs f I ρ).card ≤ (n + 1) / 2 :=
            (Finset.mem_filter.1 (hTsub hρ)).2
          let F := fixedToOneOutputs f I ρ
          have hsub : Finset.univ ⊆ U ρ ∪ (S ∪ F) := by
            intro j _
            by_cases hjS : j ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hjS)
            · by_cases hjF : FixedToOne f I ρ j
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (mem_fixedToOneOutputs.2 hjF))
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjS⟩, hjF⟩)
          have hcard_le : n ≤ (U ρ).card + (S.card + F.card) := by
            calc n = (Finset.univ : Finset (Fin n)).card := by simp
              _ ≤ (U ρ ∪ (S ∪ F)).card := Finset.card_le_card hsub
              _ ≤ (U ρ).card + (S ∪ F).card := Finset.card_union_le _ _
              _ ≤ (U ρ).card + (S.card + F.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          obtain ⟨r, hr⟩ := hodd
          have hF_le : F.card ≤ (n + 1) / 2 := hρ_valid
          have h3 : n ≤ 3 * (U ρ).card := by omega
          have h3R : (n : ℝ) ≤ 3 * ((U ρ).card : ℝ) := by exact_mod_cast h3
          linarith
        have hRem_ne : (Finset.univ \ S : Finset (Fin n)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hcard : (Finset.univ \ S : Finset (Fin n)).card = 0 := by simp [h]
          have h1 : (Finset.univ : Finset (Fin n)).card - S.card ≤
              (Finset.univ \ S : Finset (Fin n)).card := Finset.le_card_sdiff _ _
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          omega
        let deg (j : Fin n) : ℕ := (T.filter fun ρ => ¬FixedToOne f I ρ j).card
        obtain ⟨j₀, hj₀mem, hj₀max⟩ := (Finset.univ \ S).exists_max_image deg hRem_ne
        have hsum_eq : ∑ j ∈ Finset.univ \ S, deg j = ∑ ρ ∈ T, (U ρ).card := by
          simp only [deg, U, Finset.card_filter]
          exact Finset.sum_comm
        have hdeg_ge : (T.card : ℝ) / 3 ≤ (deg j₀ : ℝ) := by
          have hsum_ge : (T.card : ℝ) * ((n : ℝ) / 3) ≤ ∑ ρ ∈ T, ((U ρ).card : ℝ) := by
            calc (T.card : ℝ) * ((n : ℝ) / 3)
                = ∑ _ρ ∈ T, ((n : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ ρ ∈ T, ((U ρ).card : ℝ) := Finset.sum_le_sum hU_ge
          have hsum_le : ∑ j ∈ Finset.univ \ S, (deg j : ℝ) ≤ (n : ℝ) * (deg j₀ : ℝ) := by
            calc ∑ j ∈ Finset.univ \ S, (deg j : ℝ)
                ≤ ∑ _j ∈ Finset.univ \ S, (deg j₀ : ℝ) :=
                  Finset.sum_le_sum fun j hj => Nat.cast_le.2 (hj₀max j hj)
              _ = ((Finset.univ \ S : Finset (Fin n)).card : ℝ) * (deg j₀ : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (n : ℝ) * (deg j₀ : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                  have hle : (Finset.univ \ S : Finset (Fin n)).card ≤ n :=
                    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
                  exact_mod_cast hle
          have hcast_eq : (∑ j ∈ Finset.univ \ S, (deg j : ℝ)) =
              ∑ ρ ∈ T, ((U ρ).card : ℝ) := by exact_mod_cast hsum_eq
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
          nlinarith
        let T' : Finset (I → Bool) := T.filter fun ρ => FixedToOne f I ρ j₀
        have hT'_card : T'.card + deg j₀ = T.card := by
          dsimp [T', deg]
          exact Finset.card_filter_add_card_filter_not (fun ρ => FixedToOne f I ρ j₀)
        refine ⟨insert j₀ S, T', (Finset.card_insert_le _ _).trans (by omega),
          (Finset.filter_subset _ _).trans hTsub, ?_, ?_⟩
        · intro ρ hρ hρnotT'
          by_cases hρT : ρ ∈ T
          · have hnf : ¬FixedToOne f I ρ j₀ := fun hf =>
              hρnotT' (Finset.mem_filter.2 ⟨hρT, hf⟩)
            exact ⟨j₀, Finset.mem_insert_self _ _, hnf⟩
          · obtain ⟨j, hjS, hnf⟩ := hhit ρ hρ hρT
            exact ⟨j, Finset.mem_insert_of_mem hjS, hnf⟩
        · have hT'R : (T'.card : ℝ) + (deg j₀ : ℝ) = (T.card : ℝ) := by exact_mod_cast hT'_card
          have hT'_le : (T'.card : ℝ) ≤ (2 / 3 : ℝ) * (T.card : ℝ) := by linarith
          calc (T'.card : ℝ) ≤ (2 / 3 : ℝ) * (T.card : ℝ) := hT'_le
            _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ t * (validRho.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hTcard (by norm_num)
            _ = (2 / 3 : ℝ) ^ (t + 1) * (validRho.card : ℝ) := by rw [pow_succ]; ring
  obtain ⟨S, T, hScard, _, hhit, hTcard⟩ := hstep (2 * I.card + 1) (fun s hs => by omega)
  have hvalid_le : (validRho.card : ℝ) ≤ (2 : ℝ) ^ I.card := by
    have h1 : validRho.card ≤ 2 ^ I.card := by
      calc validRho.card ≤ (Finset.univ : Finset (I → Bool)).card := Finset.card_le_univ _
        _ = 2 ^ I.card := by simp [Fintype.card_bool]
    exact_mod_cast h1
  have hT_lt1 : (T.card : ℝ) < 1 := by
    have hpow : (2 / 3 : ℝ) ^ (2 * I.card + 1) * (2 : ℝ) ^ I.card =
        (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ I.card := by
      rw [pow_succ', mul_assoc]
      congr 1
      rw [pow_mul, ← mul_pow]
      norm_num
    have h89 : (8 / 9 : ℝ) ^ I.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (T.card : ℝ) ≤ (2 / 3 : ℝ) ^ (2 * I.card + 1) * (validRho.card : ℝ) := hTcard
      _ ≤ (2 / 3 : ℝ) ^ (2 * I.card + 1) * (2 : ℝ) ^ I.card :=
          mul_le_mul_of_nonneg_left hvalid_le (by positivity)
      _ = (2 / 3 : ℝ) * (8 / 9 : ℝ) ^ I.card := hpow
      _ ≤ (2 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left h89 (by norm_num)
      _ < 1 := by norm_num
  have hTe : T = ∅ := by
    have h0 : T.card = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    exact Finset.card_eq_zero.1 h0
  refine ⟨S, hScard, fun ρ hρ => hhit ρ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hρ⟩)
    (by simp [hTe])⟩

private theorem log_le_harmonic_sum (K : ℕ) :
    Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : Real.log ((K + 2 : ℕ) : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      calc Real.log (((K + 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))
          ≤ ((K + 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        _ = (1 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hpos1.ne']; ring
    linarith

/-- **Theorem 4.4 (`random.tex:1014`)**: For every odd `n ≥ 3`, any `d`-local function
`f : {0, 1}^m → {0, 1}^n` with image `Maj_n⁻¹(1)` satisfies `(1 / 8) * √(log n) ≤ d` (hence
`d = Ω(√(log n))`). -/
theorem majority_locality_sqrt_log_lower_bound {m n d : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    {f : BitString m → BitString n} (hloc : IsLocal d f)
    (himg : Set.range f = {x : BitString n | majority n x = true}) :
    (1 / 8 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (d : ℝ) := by
  classical
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hdeq : d = 0 := by omega
    subst hdeq
    have hzero : ∀ j : Fin n, affectingInputs f j = ∅ := fun j =>
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (isLocal_iff.1 hloc j))
    have hconst : ∀ x y : BitString m, f x = f y := fun x y =>
      funext fun j => eval_eq_of_eq_on_affectingInputs f j fun u hu => by
        rw [hzero j] at hu; exact (Finset.notMem_empty u hu).elim
    obtain ⟨y₁, hy₁_wt, _⟩ := exists_bitString_weight_eq_and_ones (n := n) (k := (n + 1) / 2)
      (by omega) (A := ∅) (by simp)
    have h1 : y₁ ∈ Set.range f := by
      rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, hy₁_wt]
    have h2 : (fun _ : Fin n => true) ∈ Set.range f := by
      rw [himg, Set.mem_ofPred_eq, majority_eq_true_iff, weight_eq_sum_toNat]
      simp; omega
    obtain ⟨x₁, hx₁⟩ := h1
    obtain ⟨x₂, hx₂⟩ := h2
    have heq : y₁ = fun _ : Fin n => true := hx₁.symm.trans ((hconst x₁ x₂).trans hx₂)
    have hwt : weight y₁ = n := by
      rw [heq, weight_eq_sum_toNat]
      simp
    omega
  -- For every `k` with `1 ≤ k` and `8 * k * d ≤ n`, `|I_k| ≥ n / (48 * k * d)`.
  have hIk_ge : ∀ k : ℕ, 1 ≤ k → 8 * k * d ≤ n →
      (n : ℝ) / (48 * (k : ℝ) * (d : ℝ)) ≤ ((influentialInputs f k).card : ℝ) := by
    intro k hk hkd
    have hnot_small : ¬(24 * k * d * (influentialInputs f k).card + 4 * k * d ≤ n) := by
      intro hsmall
      have hI : 20 * (influentialInputs f k).card ≤ n := by
        have h1 : 20 ≤ 24 * k * d := by nlinarith
        nlinarith
      obtain ⟨S, hScard, hhit⟩ := exists_hitting_output_set hn3 hodd f hI
      have hSbound : 4 * k * d * S.card ≤ n := by
        have h824 : 8 * k * d * (influentialInputs f k).card ≤
            24 * k * d * (influentialInputs f k).card := by
          have : 8 * (k * d * (influentialInputs f k).card) ≤
              24 * (k * d * (influentialInputs f k).card) := by omega
          have h1 : 8 * k * d * (influentialInputs f k).card =
              8 * (k * d * (influentialInputs f k).card) := by ring
          have h2 : 24 * k * d * (influentialInputs f k).card =
              24 * (k * d * (influentialInputs f k).card) := by ring
          omega
        calc 4 * k * d * S.card ≤ 4 * k * d * (2 * (influentialInputs f k).card + 1) :=
              Nat.mul_le_mul_left _ hScard
          _ = 8 * k * d * (influentialInputs f k).card + 4 * k * d := by ring
          _ ≤ 24 * k * d * (influentialInputs f k).card + 4 * k * d := Nat.add_le_add_right h824 _
          _ ≤ n := hsmall
      obtain ⟨ρ, hfixS, hfix_card⟩ :=
        exists_influential_assignment_fixing hloc himg hk hd1 hSbound
      obtain ⟨j, hjS, hnf⟩ := hhit ρ hfix_card
      exact hnf (hfixS j hjS)
    have hgt : n < 24 * k * d * (influentialInputs f k).card + 4 * k * d :=
      Nat.lt_of_not_ge hnot_small
    have hge : n ≤ 48 * k * d * (influentialInputs f k).card := by
      have h1 : 2 * (24 * k * d * (influentialInputs f k).card) =
          48 * k * d * (influentialInputs f k).card := by ring
      have h2 : 2 * (4 * k * d) = 8 * k * d := by ring
      omega
    have hgeR : (n : ℝ) ≤ 48 * (k : ℝ) * (d : ℝ) * ((influentialInputs f k).card : ℝ) := by
      exact_mod_cast hge
    have hden : (0 : ℝ) < 48 * (k : ℝ) * (d : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    linarith
  let K : ℕ := n / (8 * d)
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, (influentialInputs f k).card ≤ n * d := by
    have hswap : ∑ k ∈ Finset.Icc 1 K, (influentialInputs f k).card =
        ∑ i : Fin m, (Finset.Icc 1 K |>.filter fun k => k ≤ (affectedOutputs f i).card).card := by
      simp only [influentialInputs, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ i : Fin m, (Finset.Icc 1 K |>.filter fun k => k ≤ (affectedOutputs f i).card).card
        ≤ ∑ i : Fin m, (affectedOutputs f i).card := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : ((Finset.Icc 1 K).filter fun k => k ≤ (affectedOutputs f i).card) ⊆
              Finset.Icc 1 (affectedOutputs f i).card := fun k hk =>
            Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1,
              (Finset.mem_filter.1 hk).2⟩
          calc _ ≤ (Finset.Icc 1 (affectedOutputs f i).card).card := Finset.card_le_card hsub
            _ = (affectedOutputs f i).card := by simp
      _ ≤ n * d := sum_card_affectedOutputs_le_of_isLocal hloc
  have hsum_ge :
      ((n : ℝ) / (48 * (d : ℝ))) * Real.log ((K + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, ((influentialInputs f k).card : ℝ) := by
    calc ((n : ℝ) / (48 * (d : ℝ))) * Real.log ((K + 1 : ℕ) : ℝ)
        ≤ ((n : ℝ) / (48 * (d : ℝ))) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left (log_le_harmonic_sum K) (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 K, (n : ℝ) / (48 * (k : ℝ) * (d : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ((influentialInputs f k).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk => hIk_ge k (Finset.mem_Icc.1 hk).1 ?_
          have hleK : k ≤ n / (8 * d) := (Finset.mem_Icc.1 hk).2
          have hmul : k * (8 * d) ≤ n :=
            (Nat.mul_le_mul_right (8 * d) hleK).trans (Nat.div_mul_le_self n (8 * d))
          linarith
  have hsum_leR :
      (∑ k ∈ Finset.Icc 1 K, ((influentialInputs f k).card : ℝ)) ≤ (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hsum_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h48d2 : Real.log ((K + 1 : ℕ) : ℝ) ≤ 48 * (d : ℝ) ^ 2 := by
    have h1 : ((n : ℝ) / (48 * (d : ℝ))) * Real.log ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (d : ℝ) :=
      hsum_ge.trans hsum_leR
    have h2 : (n : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (48 * (d : ℝ) ^ 2) := by
      have hpos48 : (0 : ℝ) < 48 * (d : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 hpos48.le
      have hl : 48 * (d : ℝ) * ((n : ℝ) / (48 * (d : ℝ)) * Real.log ((K + 1 : ℕ) : ℝ)) =
          (n : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) := by field_simp [hpos48.ne']
      rw [hl] at hm
      linarith
    nlinarith
  have hK1_gt : (n : ℝ) / (8 * (d : ℝ)) ≤ ((K + 1 : ℕ) : ℝ) := by
    have hnat : n < (K + 1) * (8 * d) := by
      dsimp [K]
      exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    have hR : (n : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) := by exact_mod_cast hnat.le
    exact (div_le_iff₀ (by positivity)).2 hR
  have hlog_n : Real.log (n : ℝ) ≤ 64 * (d : ℝ) ^ 2 := by
    have hlog_div : Real.log (n : ℝ) - Real.log (8 * (d : ℝ)) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hn_pos.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hK1_gt
    have hlog_8d : Real.log (8 * (d : ℝ)) ≤ 8 * (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 8 * (d : ℝ))
      linarith
    have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h8d_le : 8 * (d : ℝ) ≤ 16 * (d : ℝ) ^ 2 := by nlinarith
    linarith
  have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ 8 * (d : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  linarith

end Papers.arxiv_2305_04363
