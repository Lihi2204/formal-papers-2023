module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_10861.EditOps
public import Papers.arxiv_2308_10861.ForestMapping
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic and Balanced Random Walks on Unordered Trees and Escape Rate (`arXiv:2308.10861`,
Sections 2.3 and 4.2)

Formalizes the Markov chains on the CUTED distance-1 neighbor graph (`ss:isorw`,
`main.tex:204-253`) and the theoretical escape-rate analysis of the balanced random walk
(`ss:sharpesc`, `main.tex:626-645`).

## Main definitions

* `isotropicRandomWalk`: simple random walk choosing uniformly from the finite CUTED distance-1
  neighborhood `N(T)` (`main.tex:209-226`).
* `balancedRandomWalk`: balanced random walk `(T_h)_{h ≥ 0}` selecting an adding operation
  uniformly from `O_AL ∪ O_AIN` with probability `1/2` or a deleting operation uniformly from
  `O_DL ∪ O_DIN` with probability `1/2` (and reflecting deterministically from the 1-node tree
  to the 2-node tree; `eq:def:Q`, `main.tex:240-253, 634-638`).
* `srwInt`, `reflectedSRW`: simple random walk on `ℤ` and simple random walk `(W_h)_{h ≥ 0}`
  on `ℕ` reflected at `0` (`main.tex:634-638`).
* `expectedAbsSRW`, `expectedReflectedSRW`, `expectedSize`, `expectedEndToEndDist`, `rho`:
  exact finite-support expectations and theoretical escape-rate function
  `ρ(x, h) = √(2h/π) + x² / √(2πh)` (`eq:esc:srw`, `main.tex:640`).

## Main results

* `isotropicRandomWalk_apply_of_mem`, `isotropicRandomWalk_apply_of_notMem`,
  `mem_support_isotropicRandomWalk_iff`: uniform transition kernel and nearest-neighbor support
  characterization on `N(T)`.
* `balancedRandomWalk_apply_of_add`, `balancedRandomWalk_apply_of_del`,
  `mem_support_balancedRandomWalk_iff`: exact pushforward transition probabilities (accounting
  for operation-to-isomorphism-class multiplicities) and support characterization `N(T)`.
* `star3_multiplicity_counterexample`: concrete 3-node cherry witness documenting the missing
  operation-to-class multiplicity factor in displayed equation `eq:def:Q` (`main.tex:241-250`).
* `balancedRandomWalk_pow_map_size_sub_one`: Markov lumping `(#T_h - 1) ~ W_h` (`main.tex:634-642`).
* `expectedAbsSRW_zero_even`, `expectedAbsSRW_zero_odd`: exact central-binomial formulas for
  `𝔼[|S_h|]`.
* `expectedReflectedSRW_isEquivalent_rho`: `𝔼[W_h | W_0 = x] ~ ρ(x, h)` (`eq:esc:srw`,
  `main.tex:638-641`).
* `expectedEndToEndDist_isEquivalent_rho`: `𝔼[δ(T_0, T_h) | #T_0 = x] ~ ρ(#T_0, h)`
  (`eq:escrate`, `main.tex:643-645`).
-/

public section

namespace Papers.arxiv_2308_10861

open OTree
open scoped ENNReal Asymptotics

/-! ### 1. General Finite-Support PMF & Markov-Chain Lumping Helpers -/

private theorem eq_leaf_of_size_eq_one {T : OTree} (h : T.size = 1) : T = OTree.leaf := by
  cases T with
  | node cs =>
    cases cs with
    | nil => rfl
    | cons S rest =>
      have hpos := S.size_pos
      simp [size_node] at h
      omega

private theorem pmf_map_eq_pure_of_const_on_support {α β : Type*} (p : PMF α) (f : α → β)
    (c : β) (hc : ∀ a ∈ p.support, f a = c) : p.map f = PMF.pure c := by
  classical
  have h1 : p.map f = p.map (Function.const α c) := by
    ext b
    simp only [PMF.map_apply, Function.const_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : p a = 0
    · simp [ha]
    · have hmem : a ∈ p.support := (PMF.mem_support_iff p a).mpr ha
      by_cases hb : b = c <;> simp [hc a hmem, hb]
  rw [h1, PMF.map_const]

private theorem uniformOfFinset_map_equiv_congr {α β γ : Type*} (e : α ≃ β)
    {s₁ : Finset α} {s₂ : Finset β} (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty)
    (hmem : ∀ a, a ∈ s₁ ↔ e a ∈ s₂) {g₁ : α → γ} {g₂ : β → γ}
    (hg : ∀ a ∈ s₁, g₂ (e a) = g₁ a) :
    (Cslib.Probability.PMF.uniformOfFinset s₁ hs₁).map g₁ =
      (Cslib.Probability.PMF.uniformOfFinset s₂ hs₂).map g₂ := by
  classical
  have hcard : s₁.card = s₂.card := by
    refine Finset.card_bij (fun a _ => e a) (fun a ha => (hmem a).mp ha)
      (fun _ _ _ _ h => e.injective h) (fun b hb => ⟨e.symm b, ?_, e.apply_symm_apply b⟩)
    rw [hmem, e.apply_symm_apply]
    exact hb
  ext y
  simp only [PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply, hcard]
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s₁
  · have ha2 : e a ∈ s₂ := (hmem a).mp ha
    simp only [ha, ha2, ↓reduceIte, hg a ha]
  · have ha2 : e a ∉ s₂ := mt (hmem a).mpr ha
    simp only [ha, ha2, ↓reduceIte, ite_self]

private theorem uniformOfFinset_map_apply {α β : Type*}
    (s : Finset α) (hs : s.Nonempty) (g : α → β) (y : β) :
    ((Cslib.Probability.PMF.uniformOfFinset s hs).map g) y =
      ((@Finset.filter α (fun a => g a = y) (fun _ => Classical.propDecidable _) s).card :
        ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply]
  have htsum : (∑' a, if y = g a then Cslib.Probability.PMF.uniformOfFinset s hs a else 0) =
      ∑ a ∈ s, if y = g a then (s.card : ℝ≥0∞)⁻¹ else 0 := by
    rw [tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      by_cases h : y = g a <;>
        simp [h, Cslib.Probability.PMF.uniformOfFinset_apply, ha]
    · intro a ha
      by_cases h : y = g a <;>
        simp [h, Cslib.Probability.PMF.uniformOfFinset_apply, ha]
  rw [htsum]
  have hfilt : (∑ a ∈ s, if y = g a then (s.card : ℝ≥0∞)⁻¹ else 0) =
      ∑ _ ∈ (@Finset.filter α (fun a => g a = y) (fun _ => Classical.propDecidable _) s),
        (s.card : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : g a = y
    · simp [h]
    · have h' : y ≠ g a := Ne.symm h
      simp [h, h']
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- General Markov-chain lumping lemma: if a state map `φ : α → β` intertwines one-step kernels,
then it intertwines all `h`-step transition kernels `P ^ h` and `Q ^ h`. -/
theorem markovChain_pow_map_of_lumping {α β : Type*}
    (P : Cslib.Probability.MarkovChain α) (Q : Cslib.Probability.MarkovChain β)
    (φ : α → β) (hlump : ∀ x, (P x).map φ = Q (φ x)) (h : ℕ) (x : α) :
    ((P ^ h) x).map φ = (Q ^ h) (φ x) := by
  induction h with
  | zero =>
    simp only [pow_zero, Cslib.Probability.MarkovChain.one_apply, PMF.pure_map]
  | succ h ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply,
      Cslib.Probability.MarkovChain.pow_succ_apply, PMF.map_bind]
    have hcongr : (fun y => (P y).map φ) = (fun z => Q z) ∘ φ := funext hlump
    rw [hcongr, ← PMF.bind_map, ih]

private theorem tsum_map_toReal_mul {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    (φ : α → β) (g : β → ℝ) :
    (∑' y : β, ((p.map φ y).toReal) * g y) = ∑' x : α, ((p x).toReal) * g (φ x) := by
  classical
  let s : Finset α := hp.toFinset
  let t : Finset β := s.image φ
  have hs_zero : ∀ x ∉ s, p x = 0 := fun x hx => by
    by_contra hne
    exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
  have ht_zero : ∀ y ∉ t, (p.map φ) y = 0 := fun y hy => by
    by_contra hne
    have hmem : y ∈ (p.map φ).support := (PMF.mem_support_iff _ y).mpr hne
    rw [PMF.support_map] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    exact hy (Finset.mem_image_of_mem φ (hp.mem_toFinset.mpr hx))
  rw [tsum_eq_sum (s := t) (fun y hy => by simp [ht_zero y hy]),
    tsum_eq_sum (s := s) (fun x hx => by simp [hs_zero x hx])]
  have hval : ∀ y ∈ t, ((p.map φ y).toReal) =
      ∑ x ∈ s, if y = φ x then (p x).toReal else 0 := fun y _ => by
    rw [PMF.map_apply, tsum_eq_sum (s := s) (fun x hx => by simp [hs_zero x hx])]
    rw [ENNReal.toReal_sum (fun x _ => by
      split_ifs
      · exact p.apply_ne_top x
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  calc ∑ y ∈ t, ((p.map φ y).toReal) * g y
      = ∑ y ∈ t, (∑ x ∈ s, if y = φ x then (p x).toReal else 0) * g y :=
        Finset.sum_congr rfl fun y hy => by rw [hval y hy]
    _ = ∑ y ∈ t, ∑ x ∈ s, if y = φ x then (p x).toReal * g y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ x ∈ s, ∑ y ∈ t, if y = φ x then (p x).toReal * g y else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, (p x).toReal * g (φ x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmem : φ x ∈ t := Finset.mem_image_of_mem φ hx
        rw [Finset.sum_ite_eq' t (φ x) (fun y => (p x).toReal * g y)]
        simp only [hmem, ↓reduceIte]

private theorem tsum_bind_toReal_mul {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    {K : α → PMF β} (hK : ∀ x ∈ p.support, (K x).support.Finite) (g : β → ℝ) :
    (∑' y : β, ((p.bind K y).toReal) * g y) =
      ∑' x : α, ((p x).toReal) * (∑' y : β, ((K x y).toReal) * g y) := by
  classical
  let s : Finset α := hp.toFinset
  let t : Finset β := s.biUnion fun x =>
    if hx : x ∈ p.support then (hK x hx).toFinset else ∅
  have hs_zero : ∀ x ∉ s, p x = 0 := fun x hx => by
    by_contra hne
    exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
  have hK_zero : ∀ x ∈ s, ∀ y ∉ t, K x y = 0 := fun x hx y hy => by
    have hxs : x ∈ p.support := hp.mem_toFinset.mp hx
    by_contra hne
    have hys : y ∈ (K x).support := (PMF.mem_support_iff _ y).mpr hne
    apply hy
    rw [Finset.mem_biUnion]
    refine ⟨x, hx, ?_⟩
    simp only [hxs, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hys
  have ht_zero : ∀ y ∉ t, (p.bind K) y = 0 := fun y hy => by
    rw [PMF.bind_apply, tsum_eq_sum (s := s) (fun x hx => by simp [hs_zero x hx])]
    exact Finset.sum_eq_zero fun x hx => by simp [hK_zero x hx y hy]
  rw [tsum_eq_sum (s := t) (fun y hy => by simp [ht_zero y hy]),
    tsum_eq_sum (s := s) (fun x hx => by simp [hs_zero x hx])]
  calc ∑ y ∈ t, ((p.bind K y).toReal) * g y
      = ∑ y ∈ t, (∑ x ∈ s, (p x).toReal * (K x y).toReal) * g y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Cslib.Probability.PMF.bind_apply_toReal_tsum,
          tsum_eq_sum (s := s) (fun x hx => by simp [hs_zero x hx])]
    _ = ∑ y ∈ t, ∑ x ∈ s, (p x).toReal * ((K x y).toReal * g y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x ∈ s, ∑ y ∈ t, (p x).toReal * ((K x y).toReal * g y) := Finset.sum_comm
    _ = ∑ x ∈ s, (p x).toReal * (∑ y ∈ t, (K x y).toReal * g y) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum t _ _).symm
    _ = ∑ x ∈ s, (p x).toReal * (∑' y, (K x y).toReal * g y) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        congr 1
        exact (tsum_eq_sum (s := t) (fun y hy => by simp [hK_zero x hx y hy])).symm

private theorem tsum_toReal_eq_sum_of_finite {α : Type*} {p : PMF α} (hp : p.support.Finite)
    (f : α → ℝ) :
    (∑' x : α, (p x).toReal * f x) = ∑ x ∈ hp.toFinset, (p x).toReal * f x :=
  tsum_eq_sum fun x hx => by
    have h0 : p x = 0 := by
      by_contra hne
      exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
    simp [h0]

private theorem sum_toReal_eq_one_of_finite {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  have h1 := Cslib.Probability.PMF.tsum_toReal p
  rw [tsum_eq_sum (s := hp.toFinset)] at h1
  · exact h1
  · intro x hx
    have h0 : p x = 0 := by
      by_contra hne
      exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr hne))
    simp [h0]

private theorem abs_tsum_sub_le_of_finite {α : Type*} {p : PMF α} (hp : p.support.Finite)
    {f g : α → ℝ} {C : ℝ} (hC : ∀ x ∈ p.support, |f x - g x| ≤ C) :
    |(∑' x, (p x).toReal * f x) - (∑' x, (p x).toReal * g x)| ≤ C := by
  rw [tsum_toReal_eq_sum_of_finite hp f, tsum_toReal_eq_sum_of_finite hp g,
    ← Finset.sum_sub_distrib]
  have h1 : |∑ x ∈ hp.toFinset, ((p x).toReal * f x - (p x).toReal * g x)| ≤
      ∑ x ∈ hp.toFinset, |(p x).toReal * f x - (p x).toReal * g x| :=
    Finset.abs_sum_le_sum_abs _ _
  refine h1.trans ?_
  calc ∑ x ∈ hp.toFinset, |(p x).toReal * f x - (p x).toReal * g x|
      = ∑ x ∈ hp.toFinset, (p x).toReal * |f x - g x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x ∈ hp.toFinset, (p x).toReal * C := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact mul_le_mul_of_nonneg_left (hC x (hp.mem_toFinset.mp hx)) ENNReal.toReal_nonneg
    _ = (∑ x ∈ hp.toFinset, (p x).toReal) * C := (Finset.sum_mul _ _ _).symm
    _ = C := by rw [sum_toReal_eq_one_of_finite hp, one_mul]

/-! ### 2. Isotropic and Balanced Random Walks on Unordered Trees (`main.tex:204-253`) -/

/-- The isotropic (simple) random walk on the CUTED distance-1 neighbor graph
(`ss:isorw`, `main.tex:209-226`), jumping uniformly to a neighbor in `N(T)`. -/
noncomputable def isotropicRandomWalk : Cslib.Probability.MarkovChain UnorderedTree where
  step T :=
    Cslib.Probability.PMF.uniformOfFinset (finite_neighbors T).toFinset
      ((Set.Finite.toFinset_nonempty (finite_neighbors T)).mpr (nonempty_neighbors T))

/-- Exact transition probability of the isotropic random walk to a neighbor (`main.tex:213`). -/
theorem isotropicRandomWalk_apply_of_mem {T T' : UnorderedTree} (h : T' ∈ neighbors T) :
    isotropicRandomWalk T T' = ((finite_neighbors T).toFinset.card : ℝ≥0∞)⁻¹ := by
  unfold isotropicRandomWalk
  dsimp only [Cslib.Probability.MarkovChain.step]
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  have hmem : T' ∈ (finite_neighbors T).toFinset := (Set.Finite.mem_toFinset _).mpr h
  simp only [hmem, ↓reduceIte]

/-- Exact transition probability of the isotropic random walk to a non-neighbor (`main.tex:214`).
-/
theorem isotropicRandomWalk_apply_of_notMem {T T' : UnorderedTree} (h : T' ∉ neighbors T) :
    isotropicRandomWalk T T' = 0 := by
  unfold isotropicRandomWalk
  dsimp only [Cslib.Probability.MarkovChain.step]
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  have hmem : T' ∉ (finite_neighbors T).toFinset := mt (Set.Finite.mem_toFinset _).mp h
  simp only [hmem, ↓reduceIte]

/-- The isotropic random walk is of nearest-neighbor type on the CUTED graph (`main.tex:207, 224`).
-/
theorem mem_support_isotropicRandomWalk_iff (T T' : UnorderedTree) :
    T' ∈ (isotropicRandomWalk T).support ↔ cutedDist T T' = 1 := by
  unfold isotropicRandomWalk
  dsimp only [Cslib.Probability.MarkovChain.step]
  rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, Set.Finite.mem_toFinset]
  rfl

/-- Finite set `O_AL ∪ O_AIN` of adding edit operations on `T` (`main.tex:228-236`). -/
@[expose] def addOps (T : OTree) : Finset (EditOp T) :=
  Finset.univ.filter fun o : EditOp T => o.isAdd = true

/-- Finite set `O_DL ∪ O_DIN` of deleting edit operations on `T` (`main.tex:228-236`). -/
@[expose] def delOps (T : OTree) : Finset (EditOp T) :=
  Finset.univ.filter fun o : EditOp T => o.isAdd = false

theorem addOps_nonempty (T : OTree) : (addOps T).Nonempty := EditOp.addOps_nonempty T

theorem delOps_nonempty {T : OTree} (h : 2 ≤ T.size) : (delOps T).Nonempty :=
  EditOp.delOps_nonempty h

/-- Number of adding edit operations on `T` producing the unordered tree class `T'`. -/
noncomputable def addFiberCard (T : OTree) (T' : UnorderedTree) : ℕ := by
  classical
  exact ((addOps T).filter fun o : EditOp T => o.apply.toUnordered = T').card

/-- Number of deleting edit operations on `T` producing the unordered tree class `T'`. -/
noncomputable def delFiberCard (T : OTree) (T' : UnorderedTree) : ℕ := by
  classical
  exact ((delOps T).filter fun o : EditOp T => o.apply.toUnordered = T').card

/-- One-step transition law of the balanced random walk on a concrete tree representative `T`
(`main.tex:240-252, 634-638`):
* when `#T = 1`, deterministically transitions to the 2-node tree
  (`ℙ(#T_{h+1} = 2 | #T_h = 1) = 1`);
* when `#T ≥ 2`, with probability `1/2` chooses uniformly from `O_AL ∪ O_AIN` and with
  probability `1/2` chooses uniformly from `O_DL ∪ O_DIN`, pushing forward to `UnorderedTree`. -/
noncomputable def balancedStepOTree (T : OTree) : PMF UnorderedTree :=
  if h : 2 ≤ T.size then
    (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
      if b then
        (Cslib.Probability.PMF.uniformOfFinset (addOps T) (addOps_nonempty T)).map
          fun o => o.apply.toUnordered
      else
        (Cslib.Probability.PMF.uniformOfFinset (delOps T) (delOps_nonempty h)).map
          fun o => o.apply.toUnordered
  else
    PMF.pure twoNodeOTree.toUnordered

private theorem balancedStepOTree_iso_congr {T₁ T₂ : OTree} (hiso : T₁.Iso T₂) :
    balancedStepOTree T₁ = balancedStepOTree T₂ := by
  have hsize : T₁.size = T₂.size := OTree.Iso.size_eq hiso
  unfold balancedStepOTree
  by_cases h1 : 2 ≤ T₁.size
  · have h2 : 2 ≤ T₂.size := hsize ▸ h1
    simp only [h1, h2, ↓reduceDIte]
    obtain ⟨d⟩ := (OTree.iso_iff_nonempty_isoData T₁ T₂).mp hiso
    congr 1
    funext b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine uniformOfFinset_map_equiv_congr d.mapEditOp
        (delOps_nonempty h1) (delOps_nonempty h2) ?_ ?_
      · intro o
        simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and, d.mapEditOp_isAdd]
      · intro o _
        exact (Quotient.sound (d.iso_apply_mapEditOp o)).symm
    · simp only [↓reduceIte]
      refine uniformOfFinset_map_equiv_congr d.mapEditOp
        (addOps_nonempty T₁) (addOps_nonempty T₂) ?_ ?_
      · intro o
        simp only [addOps, Finset.mem_filter, Finset.mem_univ, true_and, d.mapEditOp_isAdd]
      · intro o _
        exact (Quotient.sound (d.iso_apply_mapEditOp o)).symm
  · have h2 : ¬ 2 ≤ T₂.size := hsize ▸ h1
    simp only [h1, h2, ↓reduceDIte]

/-- The balanced random walk `(T_h)_{h ≥ 0}` on unordered trees (`eq:def:Q`,
`main.tex:240-253, 634-638`). -/
noncomputable def balancedRandomWalk : Cslib.Probability.MarkovChain UnorderedTree where
  step := Quotient.lift balancedStepOTree fun _ _ h => balancedStepOTree_iso_congr h

/-- At the single-node tree (`#T = 1`), `balancedRandomWalk` moves deterministically to the 2-node
tree (`main.tex:638`). -/
theorem balancedRandomWalk_leaf :
    balancedRandomWalk UnorderedTree.leaf = PMF.pure twoNodeOTree.toUnordered := by
  change balancedStepOTree OTree.leaf = PMF.pure twoNodeOTree.toUnordered
  unfold balancedStepOTree
  have h : ¬ 2 ≤ OTree.leaf.size := by simp
  simp only [h, ↓reduceDIte]

private theorem balancedStepOTree_apply_of_two_le {T : OTree} (h : 2 ≤ T.size)
    (T' : UnorderedTree) :
    balancedStepOTree T T' =
      (2 : ℝ≥0∞)⁻¹ *
        ((Cslib.Probability.PMF.uniformOfFinset (addOps T) (addOps_nonempty T)).map
          (fun o => o.apply.toUnordered) T') +
      (2 : ℝ≥0∞)⁻¹ *
        ((Cslib.Probability.PMF.uniformOfFinset (delOps T) (delOps_nonempty h)).map
          (fun o => o.apply.toUnordered) T') := by
  unfold balancedStepOTree
  simp only [h, ↓reduceDIte]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ↓reduceIte, Bool.false_eq_true]

/-- Exact pushforward transition probability of `balancedRandomWalk` to a larger tree `T'`
(`#T' = #T + 1`, `#T ≥ 2`), including the fiber multiplicity `addFiberCard T T'`
(`main.tex:240-250`). -/
theorem balancedRandomWalk_apply_of_add {T : OTree} (h : 2 ≤ T.size) {T' : UnorderedTree}
    (hsize : T'.size = T.size + 1) :
    balancedRandomWalk T.toUnordered T' =
      (2 : ℝ≥0∞)⁻¹ * (addFiberCard T T' : ℝ≥0∞) * ((addOps T).card : ℝ≥0∞)⁻¹ := by
  classical
  change balancedStepOTree T T' = _
  rw [balancedStepOTree_apply_of_two_le h T', uniformOfFinset_map_apply, uniformOfFinset_map_apply]
  have hdel0 : ((delOps T).filter fun o : EditOp T => o.apply.toUnordered = T') = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro o ho heq
    simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    have hs1 : o.apply.size + 1 = T.size := EditOp.size_apply_of_not_isAdd ho
    have hs2 : o.apply.size = T'.size := by rw [← size_toUnordered, heq]
    omega
  rw [hdel0, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_assoc]
  rfl

/-- Exact pushforward transition probability of `balancedRandomWalk` to a smaller tree `T'`
(`#T' + 1 = #T`, `#T ≥ 2`), including the fiber multiplicity `delFiberCard T T'`
(`main.tex:240-250`). -/
theorem balancedRandomWalk_apply_of_del {T : OTree} (h : 2 ≤ T.size) {T' : UnorderedTree}
    (hsize : T'.size + 1 = T.size) :
    balancedRandomWalk T.toUnordered T' =
      (2 : ℝ≥0∞)⁻¹ * (delFiberCard T T' : ℝ≥0∞) * ((delOps T).card : ℝ≥0∞)⁻¹ := by
  classical
  change balancedStepOTree T T' = _
  rw [balancedStepOTree_apply_of_two_le h T', uniformOfFinset_map_apply, uniformOfFinset_map_apply]
  have hadd0 : ((addOps T).filter fun o : EditOp T => o.apply.toUnordered = T') = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro o ho heq
    simp only [addOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    have hs1 : o.apply.size = T.size + 1 := EditOp.size_apply_of_isAdd ho
    have hs2 : o.apply.size = T'.size := by rw [← size_toUnordered, heq]
    omega
  rw [hadd0, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, zero_add, mul_assoc]
  rfl

/-- The balanced random walk is of nearest-neighbor type on the CUTED graph:
`Q(T, T') > 0 ↔ δ(T, T') = 1` (`main.tex:207, 224`). -/
theorem mem_support_balancedRandomWalk_iff (T T' : UnorderedTree) :
    T' ∈ (balancedRandomWalk T).support ↔ cutedDist T T' = 1 := by
  induction T using Quotient.ind with
  | _ T =>
    change T' ∈ (balancedStepOTree T).support ↔ cutedDist T.toUnordered T' = 1
    by_cases h : 2 ≤ T.size
    · rw [cutedDist_eq_one_iff]
      constructor
      · intro hmem
        unfold balancedStepOTree at hmem
        simp only [h, ↓reduceDIte] at hmem
        rw [PMF.mem_support_bind_iff] at hmem
        obtain ⟨b, _, hb⟩ := hmem
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hb
          obtain ⟨o, _, rfl⟩ := hb
          exact ⟨T, o, rfl, rfl⟩
        · simp only [↓reduceIte, PMF.mem_support_map_iff] at hb
          obtain ⟨o, _, rfl⟩ := hb
          exact ⟨T, o, rfl, rfl⟩
      · rintro ⟨S, o, hST, rfl⟩
        have hiso : S.Iso T := Quotient.exact hST
        obtain ⟨d⟩ := (OTree.iso_iff_nonempty_isoData S T).mp hiso
        let o' : EditOp T := d.mapEditOp o
        have heq : o'.apply.toUnordered = o.apply.toUnordered :=
          (Quotient.sound (d.iso_apply_mapEditOp o)).symm
        unfold balancedStepOTree
        simp only [h, ↓reduceDIte]
        change o.apply.toUnordered ∈
          ((Cslib.Probability.PMF.uniformOfFintype Bool).bind _).support
        rw [PMF.mem_support_bind_iff]
        refine ⟨o'.isAdd, ?_, ?_⟩
        · rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
          simp
        · cases hadd : o'.isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
            refine ⟨o', ?_, heq⟩
            rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd⟩
          · simp only [↓reduceIte, PMF.mem_support_map_iff]
            refine ⟨o', ?_, heq⟩
            rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd⟩
    · have h1 : T.size = 1 := by have := T.size_pos; omega
      have hTleaf : T = OTree.leaf := eq_leaf_of_size_eq_one h1
      subst hTleaf
      change T' ∈ (balancedRandomWalk UnorderedTree.leaf).support ↔
        T' ∈ neighbors UnorderedTree.leaf
      rw [balancedRandomWalk_leaf, PMF.support_pure, neighbors_leaf_eq_singleton]
      rfl

/-! ### 3. Concrete Multiplicity Witness for Displayed Equation `eq:def:Q` (`main.tex:241-250`) -/

/-- The 4-node 3-star tree (root with 3 leaf children). -/
@[expose] def star4OTree : OTree := .node [.leaf, .leaf, .leaf]

/-- The 4-node broom tree (root with one 2-node child and one leaf child). -/
@[expose] def broom4OTree : OTree := .node [.node [.leaf], .leaf]

/-- The 4-node fork tree (root with one 3-node cherry child). -/
@[expose] def fork4OTree : OTree := .node [.node [.leaf, .leaf]]

private theorem iso_children_length_eq {T₁ T₂ : OTree} (h : T₁.Iso T₂) :
    T₁.children.length = T₂.children.length := by
  cases h with
  | node e _ => simpa using Fintype.card_congr e

/-- **Compiling witness for `eq:def:Q` (`main.tex:241-250`)**:
For the 3-node cherry tree `star3OTree` (`#T = 3`, `#L(T) = 2`):
1. `|O_AL ∪ O_AIN| = 4` and `|O_DL ∪ O_DIN| = 2`;
2. the 4 adding operations produce only 3 distinct unordered neighbors (`star4`, `broom4`, `fork4`)
   with multiplicities `1, 2, 1`, giving pushforward transition probabilities `1/8, 1/4, 1/8`
   (summing to `1/2`);
3. the 2 deleting operations both produce the single unordered neighbor `twoNodeOTree` with
   multiplicity `2`, giving pushforward transition probability `1/2`;
4. consequently, the unweighted formula displayed in `eq:def:Q` assigns `1/8` to each of the 3
   adding neighbors and `1/4` to the unique deleting neighbor, summing to `5/8 ≠ 1` (and on the
   1-node tree `OTree.leaf`, `|O_DL ∪ O_DIN| = 0`). -/
theorem star3_multiplicity_counterexample :
    (addOps star3OTree).card = 4 ∧
    (delOps star3OTree).card = 2 ∧
    (delOps OTree.leaf).card = 0 ∧
    star4OTree.toUnordered ≠ broom4OTree.toUnordered ∧
    star4OTree.toUnordered ≠ fork4OTree.toUnordered ∧
    broom4OTree.toUnordered ≠ fork4OTree.toUnordered ∧
    balancedRandomWalk star3OTree.toUnordered star4OTree.toUnordered = (8 : ℝ≥0∞)⁻¹ ∧
    balancedRandomWalk star3OTree.toUnordered broom4OTree.toUnordered = (4 : ℝ≥0∞)⁻¹ ∧
    balancedRandomWalk star3OTree.toUnordered fork4OTree.toUnordered = (8 : ℝ≥0∞)⁻¹ ∧
    balancedRandomWalk star3OTree.toUnordered twoNodeOTree.toUnordered = (2 : ℝ≥0∞)⁻¹ ∧
    (3 : ℝ) * (1 / (2 * ((addOps star3OTree).card : ℝ))) +
      (1 : ℝ) * (1 / (2 * ((delOps star3OTree).card : ℝ))) = 5 / 8 := by
  have hsz3 : star3OTree.size = 3 := star3OTree_size
  have hlc3 : star3OTree.leafCount = 2 := star3OTree_leafCount
  have h2 : 2 ≤ star3OTree.size := by omega
  have hadd_card : (addOps star3OTree).card = 4 := by
    change (Finset.univ.filter fun o : EditOp star3OTree => o.isAdd = true).card = 4
    rw [EditOp.card_addOps, hsz3, hlc3]
  have hdel_card : (delOps star3OTree).card = 2 := by
    have hle := EditOp.card_delOps_le h2
    have hdl : (Finset.univ.filter fun o : EditOp star3OTree => o.isDelLeaf = true).card = 2 := by
      rw [EditOp.card_delLeafOp h2, hlc3]
    have hsub : (Finset.univ.filter fun o : EditOp star3OTree => o.isDelLeaf = true) ⊆
        delOps star3OTree := by
      intro o ho
      simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
      cases o with
      | delLeaf _ _ _ => rfl
      | addLeaf _ => exact absurd ho Bool.false_ne_true
      | addInternal _ _ => exact absurd ho Bool.false_ne_true
      | delInternal _ _ _ => exact absurd ho Bool.false_ne_true
    have hge : 2 ≤ (delOps star3OTree).card := hdl ▸ Finset.card_le_card hsub
    change (Finset.univ.filter fun o : EditOp star3OTree => o.isAdd = false).card = 2
    change (Finset.univ.filter fun o : EditOp star3OTree => o.isAdd = false).card ≥ 2 at hge
    omega
  have hleaf_del : (delOps OTree.leaf).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro o ho
    simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    cases o with
    | addLeaf _ => exact absurd ho Bool.false_ne_true.symm
    | addInternal _ _ => exact absurd ho Bool.false_ne_true.symm
    | delLeaf k _ hne =>
      cases k with
      | root => exact hne rfl
      | child i _ => exact Fin.elim0 i
    | delInternal k _ hu =>
      cases k with
      | root => exact hu
      | child i _ => exact Fin.elim0 i
  have hne12 : star4OTree.toUnordered ≠ broom4OTree.toUnordered := fun h => by
    have := iso_children_length_eq (Quotient.exact h)
    simp [star4OTree, broom4OTree] at this
  have hne13 : star4OTree.toUnordered ≠ fork4OTree.toUnordered := fun h => by
    have := iso_children_length_eq (Quotient.exact h)
    simp [star4OTree, fork4OTree] at this
  have hne23 : broom4OTree.toUnordered ≠ fork4OTree.toUnordered := fun h => by
    have := iso_children_length_eq (Quotient.exact h)
    simp [broom4OTree, fork4OTree] at this
  -- Name the 4 distinct adding operations on `star3OTree`
  let oRoot : EditOp star3OTree := .addLeaf .root
  let oC0 : EditOp star3OTree :=
    .addLeaf (.child ⟨0, by rw [star3OTree_children_length]; omega⟩ .root)
  let oC1 : EditOp star3OTree :=
    .addLeaf (.child ⟨1, by rw [star3OTree_children_length]; omega⟩ .root)
  let oInt : EditOp star3OTree := .addInternal .root not_isLeaf_star3OTree_root
  have hneRC0 : oRoot ≠ oC0 := fun h => by dsimp only [oRoot, oC0] at h; cases h
  have hneRC1 : oRoot ≠ oC1 := fun h => by dsimp only [oRoot, oC1] at h; cases h
  have hneRInt : oRoot ≠ oInt := fun h => by dsimp only [oRoot, oInt] at h; cases h
  have hneC0Int : oC0 ≠ oInt := fun h => by dsimp only [oC0, oInt] at h; cases h
  have hneC1Int : oC1 ≠ oInt := fun h => by dsimp only [oC1, oInt] at h; cases h
  have hneC01 : oC0 ≠ oC1 := fun h => by
    have hpos : Pos.child (T := star3OTree)
          ⟨0, by rw [star3OTree_children_length]; omega⟩ .root =
        Pos.child (T := star3OTree)
          ⟨1, by rw [star3OTree_children_length]; omega⟩ .root := by
      injection h
    have hi : (⟨0, by rw [star3OTree_children_length]; omega⟩ : Fin star3OTree.children.length) =
        ⟨1, by rw [star3OTree_children_length]; omega⟩ := by
      injection hpos
    exact absurd (congrArg Fin.val hi) (by decide)
  have hadd_eq : addOps star3OTree = {oRoot, oC0, oC1, oInt} := by
    have hsub : ({oRoot, oC0, oC1, oInt} : Finset (EditOp star3OTree)) ⊆ addOps star3OTree := by
      intro o ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcard4 : ({oRoot, oC0, oC1, oInt} : Finset (EditOp star3OTree)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hneC1Int]
      · simp [hneC01, hneC0Int]
      · simp [hneRC0, hneRC1, hneRInt]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hoRoot : oRoot.apply.toUnordered = star4OTree.toUnordered := rfl
  have hoC0 : oC0.apply.toUnordered = broom4OTree.toUnordered := rfl
  have hoC1 : oC1.apply.toUnordered = broom4OTree.toUnordered := by
    apply Quotient.sound
    change (OTree.node [.leaf, .node [.leaf]]).Iso (OTree.node [.node [.leaf], .leaf])
    exact OTree.iso_of_perm (List.Perm.swap _ _ [])
  have hoInt : oInt.apply.toUnordered = fork4OTree.toUnordered := rfl
  have hf_star4 : addFiberCard star3OTree star4OTree.toUnordered = 1 := by
    classical
    unfold addFiberCard
    rw [hadd_eq]
    have hset : ({oRoot, oC0, oC1, oInt} : Finset (EditOp star3OTree)).filter
        (fun o : EditOp star3OTree => o.apply.toUnordered = star4OTree.toUnordered) = {oRoot} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
        · rfl
        · exact absurd (hoC0.symm.trans heq).symm hne12
        · exact absurd (hoC1.symm.trans heq).symm hne12
        · exact absurd (hoInt.symm.trans heq).symm hne13
      · rintro rfl; exact ⟨Or.inl rfl, hoRoot⟩
    rw [hset, Finset.card_singleton]
  have hf_broom4 : addFiberCard star3OTree broom4OTree.toUnordered = 2 := by
    classical
    unfold addFiberCard
    rw [hadd_eq]
    have hset : ({oRoot, oC0, oC1, oInt} : Finset (EditOp star3OTree)).filter
        (fun o : EditOp star3OTree => o.apply.toUnordered = broom4OTree.toUnordered) =
        {oC0, oC1} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
        · exact absurd (hoRoot.symm.trans heq) hne12
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (hoInt.symm.trans heq).symm hne23
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hoC0⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hoC1⟩
    rw [hset, Finset.card_pair hneC01]
  have hf_fork4 : addFiberCard star3OTree fork4OTree.toUnordered = 1 := by
    classical
    unfold addFiberCard
    rw [hadd_eq]
    have hset : ({oRoot, oC0, oC1, oInt} : Finset (EditOp star3OTree)).filter
        (fun o : EditOp star3OTree => o.apply.toUnordered = fork4OTree.toUnordered) = {oInt} := by
      ext o
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
        · exact absurd (hoRoot.symm.trans heq) hne13
        · exact absurd (hoC0.symm.trans heq) hne23
        · exact absurd (hoC1.symm.trans heq) hne23
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hoInt⟩
    rw [hset, Finset.card_singleton]
  have hf_two : delFiberCard star3OTree twoNodeOTree.toUnordered = 2 := by
    classical
    unfold delFiberCard
    have hall : ((delOps star3OTree).filter fun o : EditOp star3OTree =>
        o.apply.toUnordered = twoNodeOTree.toUnordered) = delOps star3OTree := by
      rw [Finset.filter_eq_self]
      intro o ho
      simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
      have hs : o.apply.size = 2 := by
        have := EditOp.size_apply_of_not_isAdd ho
        omega
      cases hT : o.apply with
      | node cs =>
        rw [hT, size_node] at hs
        cases cs with
        | nil => simp at hs
        | cons S rest =>
          cases rest with
          | nil =>
            have hS : S.size = 1 := by simp at hs; omega
            have hSl : S = OTree.leaf := eq_leaf_of_size_eq_one hS
            subst hSl; rfl
          | cons S2 rest2 =>
            have h1 := S.size_pos; have h2' := S2.size_pos
            simp at hs; omega
    rw [hall, hdel_card]
  have hsz_star4 : star4OTree.toUnordered.size = star3OTree.size + 1 := by
    rw [size_toUnordered, hsz3]; simp [star4OTree]
  have hsz_broom4 : broom4OTree.toUnordered.size = star3OTree.size + 1 := by
    rw [size_toUnordered, hsz3]; simp [broom4OTree]
  have hsz_fork4 : fork4OTree.toUnordered.size = star3OTree.size + 1 := by
    rw [size_toUnordered, hsz3]; simp [fork4OTree]
  have hsz_two : twoNodeOTree.toUnordered.size + 1 = star3OTree.size := by
    rw [size_toUnordered, hsz3, twoNodeOTree_size]
  have hp_star4 : balancedRandomWalk star3OTree.toUnordered star4OTree.toUnordered =
      (8 : ℝ≥0∞)⁻¹ := by
    rw [balancedRandomWalk_apply_of_add h2 hsz_star4, hf_star4, hadd_card]
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hp_broom4 : balancedRandomWalk star3OTree.toUnordered broom4OTree.toUnordered =
      (4 : ℝ≥0∞)⁻¹ := by
    rw [balancedRandomWalk_apply_of_add h2 hsz_broom4, hf_broom4, hadd_card]
    simp only [Nat.cast_ofNat]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hp_fork4 : balancedRandomWalk star3OTree.toUnordered fork4OTree.toUnordered =
      (8 : ℝ≥0∞)⁻¹ := by
    rw [balancedRandomWalk_apply_of_add h2 hsz_fork4, hf_fork4, hadd_card]
    simp only [Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hp_two : balancedRandomWalk star3OTree.toUnordered twoNodeOTree.toUnordered =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [balancedRandomWalk_apply_of_del h2 hsz_two, hf_two, hdel_card]
    simp only [Nat.cast_ofNat]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨hadd_card, hdel_card, hleaf_del, hne12, hne13, hne23, hp_star4, hp_broom4, hp_fork4,
    hp_two, ?_⟩
  rw [hadd_card, hdel_card]
  norm_num

/-! ### 4. Reflected Simple Random Walk and Exact Size Lumping (`main.tex:634-638`) -/

/-- Simple random walk on `ℤ` jumping to `z + 1` or `z - 1` with probability `1/2` each. -/
noncomputable def srwInt : Cslib.Probability.MarkovChain ℤ where
  step z := (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then z + 1 else z - 1

/-- Reflected simple random walk `(W_h)_{h ≥ 0}` on `ℕ` reflected at `0` (`main.tex:638`):
from `0` it moves deterministically to `1`; from `n + 1` it jumps to `n + 2` or `n` with
probability `1/2` each. -/
noncomputable def reflectedSRW : Cslib.Probability.MarkovChain ℕ where
  step
    | 0 => PMF.pure 1
    | n + 1 => (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then n + 2 else n

/-- One-step Markov lumping of `balancedRandomWalk` via `T ↦ #T - 1` onto `reflectedSRW`
(`main.tex:634-638`). -/
theorem balancedRandomWalk_map_size_sub_one (T : UnorderedTree) :
    (balancedRandomWalk T).map (fun T' => T'.size - 1) = reflectedSRW (T.size - 1) := by
  induction T using Quotient.ind with
  | _ T =>
    change (balancedStepOTree T).map (fun T' => T'.size - 1) = reflectedSRW (T.toUnordered.size - 1)
    rw [size_toUnordered]
    by_cases h : 2 ≤ T.size
    · unfold balancedStepOTree
      simp only [h, ↓reduceDIte]
      rw [PMF.map_bind]
      obtain ⟨n, hn⟩ : ∃ n, T.size - 1 = n + 1 := ⟨T.size - 2, by omega⟩
      rw [hn]
      change ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
          (if b then
            (Cslib.Probability.PMF.uniformOfFinset (addOps T) (addOps_nonempty T)).map
              fun o => o.apply.toUnordered
          else
            (Cslib.Probability.PMF.uniformOfFinset (delOps T) (delOps_nonempty h)).map
              fun o => o.apply.toUnordered).map fun T' => T'.size - 1) =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then n + 2 else n
      conv_rhs => rw [PMF.map]
      congr 1
      funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, PMF.map_comp]
        refine pmf_map_eq_pure_of_const_on_support _ _ n fun o ho => ?_
        rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at ho
        simp only [delOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        have hs := EditOp.size_apply_of_not_isAdd ho
        simp only [Function.comp_apply, size_toUnordered]
        omega
      · simp only [↓reduceIte, Function.comp_apply, PMF.map_comp]
        refine pmf_map_eq_pure_of_const_on_support _ _ (n + 2) fun o ho => ?_
        rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at ho
        simp only [addOps, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        simp only [Function.comp_apply, size_toUnordered, EditOp.size_apply_of_isAdd ho]
        omega
    · have h1 : T.size = 1 := by have := T.size_pos; omega
      simp [balancedStepOTree, h1, reflectedSRW, twoNodeOTree_size]

/-- Multi-step Markov lumping (`main.tex:634-642`): the shifted size process `(#T_h - 1)_{h ≥ 0}`
has the exact law of the reflected simple random walk `(W_h)_{h ≥ 0}` starting from `#T_0 - 1`. -/
theorem balancedRandomWalk_pow_map_size_sub_one (h : ℕ) (T₀ : UnorderedTree) :
    ((balancedRandomWalk ^ h) T₀).map (fun T => T.size - 1) = (reflectedSRW ^ h) (T₀.size - 1) :=
  markovChain_pow_map_of_lumping balancedRandomWalk reflectedSRW (fun T => T.size - 1)
    balancedRandomWalk_map_size_sub_one h T₀

/-- Explicit one-step size transition probabilities (`main.tex:636-638`):
when `#T ≥ 2`, `ℙ(#T_{h+1} = #T + 1 | T_h = T) = ℙ(#T_{h+1} = #T - 1 | T_h = T) = 1/2`. -/
theorem balancedRandomWalk_size_transition_of_two_le {T : UnorderedTree} (h : 2 ≤ T.size) :
    ((balancedRandomWalk T).map UnorderedTree.size) (T.size + 1) = (2 : ℝ≥0∞)⁻¹ ∧
    ((balancedRandomWalk T).map UnorderedTree.size) (T.size - 1) = (2 : ℝ≥0∞)⁻¹ := by
  have hcomp : (balancedRandomWalk T).map UnorderedTree.size =
      ((balancedRandomWalk T).map (fun T' => T'.size - 1)).map (· + 1) := by
    rw [PMF.map_comp]
    congr 1
    funext T'
    have := T'.size_pos
    simp only [Function.comp_apply]
    omega
  rw [hcomp, balancedRandomWalk_map_size_sub_one]
  obtain ⟨n, hn⟩ : ∃ n, T.size - 1 = n + 1 := ⟨T.size - 2, by omega⟩
  have hT : T.size = n + 2 := by omega
  rw [hn]
  dsimp only [reflectedSRW, Cslib.Probability.MarkovChain.step]
  rw [PMF.map_comp, hT]
  constructor
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Explicit boundary size transition (`main.tex:638`): `ℙ(#T_{h+1} = 2 | #T_h = 1) = 1`. -/
theorem balancedRandomWalk_size_transition_of_eq_one {T : UnorderedTree} (h : T.size = 1) :
    ((balancedRandomWalk T).map UnorderedTree.size) 2 = 1 := by
  induction T using Quotient.ind with
  | _ T =>
    have hsz : T.size = 1 := by simpa [size_toUnordered] using h
    have hTl : T = OTree.leaf := eq_leaf_of_size_eq_one hsz
    subst hTl
    change ((balancedRandomWalk UnorderedTree.leaf).map UnorderedTree.size) 2 = 1
    rw [balancedRandomWalk_leaf, PMF.pure_map]
    simp [twoNodeOTree_size]

/-- One-step lumping of `srwInt` via `Int.natAbs` onto `reflectedSRW`. -/
theorem srwInt_map_natAbs (z : ℤ) : (srwInt z).map Int.natAbs = reflectedSRW z.natAbs := by
  change ((Cslib.Probability.PMF.uniformOfFintype Bool).map
    fun b => if b then z + 1 else z - 1).map Int.natAbs = _
  rw [PMF.map_comp]
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = -((n + 1 : ℕ) : ℤ) := by
      refine ⟨z.natAbs - 1, ?_⟩
      have h1 : 1 ≤ z.natAbs := Int.natAbs_pos.mpr (ne_of_lt hneg)
      omega
    rw [hn]
    have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    rw [habs]
    change (Cslib.Probability.PMF.uniformOfFintype Bool).map
        (fun b => (if b then -((n + 1 : ℕ) : ℤ) + 1 else -((n + 1 : ℕ) : ℤ) - 1).natAbs) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then n + 2 else n
    let eNot : Bool ≃ Bool :=
      { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
    have hinv : Cslib.Probability.PMF.uniformOfFintype Bool =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map Bool.not :=
      (Cslib.Probability.PMF.uniformOfFintype_map_equiv eNot).symm
    conv_lhs => rw [hinv, PMF.map_comp]
    congr 1
    funext b
    cases b with
    | false => simp
    | true => simp; omega
  · simp only [Int.natAbs_zero, reflectedSRW]
    refine pmf_map_eq_pure_of_const_on_support _ _ 1 fun b _ => ?_
    cases b <;> simp
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = (n + 1 : ℕ) := ⟨z.natAbs - 1, by omega⟩
    rw [hn]
    have habs : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
    rw [habs]
    change (Cslib.Probability.PMF.uniformOfFintype Bool).map
        (fun b => (if b then ((n + 1 : ℕ) : ℤ) + 1 else ((n + 1 : ℕ) : ℤ) - 1).natAbs) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then n + 2 else n
    congr 1
    funext b
    cases b with
    | false => simp
    | true => simp; omega

/-- Multi-step coupling `|S_h^z| ~ W_h^{|z|}` between `srwInt` and `reflectedSRW`. -/
theorem srwInt_pow_map_natAbs (h : ℕ) (z : ℤ) :
    ((srwInt ^ h) z).map Int.natAbs = (reflectedSRW ^ h) z.natAbs :=
  markovChain_pow_map_of_lumping srwInt reflectedSRW Int.natAbs srwInt_map_natAbs h z

/-- Spatial translation invariance of `srwInt`. -/
theorem srwInt_pow_map_add (h : ℕ) (z c : ℤ) :
    ((srwInt ^ h) z).map (· + c) = (srwInt ^ h) (z + c) := by
  refine markovChain_pow_map_of_lumping srwInt srwInt (· + c) (fun u => ?_) h z
  change ((Cslib.Probability.PMF.uniformOfFintype Bool).map
    fun b => if b then u + 1 else u - 1).map (· + c) =
    (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b => if b then u + c + 1 else u + c - 1
  rw [PMF.map_comp]
  congr 1
  funext b
  cases b <;> simp <;> omega

/-! ### 5. Finite Supports and Real Expectations -/

theorem finite_support_srwInt_pow (h : ℕ) (z : ℤ) : ((srwInt ^ h) z).support.Finite := by
  induction h with
  | zero => simp [Cslib.Probability.MarkovChain.one_apply]
  | succ h ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply, PMF.support_bind]
    refine ih.biUnion fun u _ => ?_
    change ((Cslib.Probability.PMF.uniformOfFintype Bool).map _).support.Finite
    rw [PMF.support_map]
    exact Set.toFinite _

theorem finite_support_reflectedSRW_pow (h : ℕ) (x : ℕ) :
    ((reflectedSRW ^ h) x).support.Finite := by
  have h1 := srwInt_pow_map_natAbs h (x : ℤ)
  rw [Int.natAbs_natCast] at h1
  rw [← h1, PMF.support_map]
  exact (finite_support_srwInt_pow h (x : ℤ)).image _

theorem finite_support_balancedRandomWalk_pow (h : ℕ) (T₀ : UnorderedTree) :
    ((balancedRandomWalk ^ h) T₀).support.Finite := by
  induction h with
  | zero => simp [Cslib.Probability.MarkovChain.one_apply]
  | succ h ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply, PMF.support_bind]
    refine ih.biUnion fun T _ => ?_
    refine (finite_neighbors T).subset fun T' hT' => ?_
    exact (mem_support_balancedRandomWalk_iff T T').mp hT'

/-- Expected absolute position `𝔼[|S_h| | S_0 = z]` of the integer simple random walk. -/
noncomputable def expectedAbsSRW (z : ℤ) (h : ℕ) : ℝ :=
  ∑' y : ℤ, (((srwInt ^ h) z y).toReal) * (y.natAbs : ℝ)

/-- Expected position `𝔼[W_h | W_0 = x]` of the reflected simple random walk on `ℕ`. -/
noncomputable def expectedReflectedSRW (x : ℕ) (h : ℕ) : ℝ :=
  ∑' n : ℕ, (((reflectedSRW ^ h) x n).toReal) * (n : ℝ)

/-- Expected tree size `𝔼[#T_h | T_0]` of the balanced random walk on unordered trees. -/
noncomputable def expectedSize (T₀ : UnorderedTree) (h : ℕ) : ℝ :=
  ∑' T : UnorderedTree, (((balancedRandomWalk ^ h) T₀ T).toReal) * (T.size : ℝ)

/-- Expected CUTED end-to-end distance `𝔼[δ(T_0, T_h) | T_0]` of the balanced random walk
(`eq:escrate`, `main.tex:644`). -/
noncomputable def expectedEndToEndDist (T₀ : UnorderedTree) (h : ℕ) : ℝ :=
  ∑' T : UnorderedTree, (((balancedRandomWalk ^ h) T₀ T).toReal) * (cutedDist T₀ T : ℝ)

/-- Theoretical escape-rate function `ρ(x, h) = √(2h/π) + x² / √(2πh)`
(`eq:esc:srw`, `main.tex:640`). -/
noncomputable def rho (x : ℕ) (h : ℕ) : ℝ :=
  Real.sqrt (2 * (h : ℝ) / Real.pi) + (x : ℝ) ^ 2 / Real.sqrt (2 * Real.pi * (h : ℝ))

theorem expectedReflectedSRW_eq_expectedAbsSRW (x h : ℕ) :
    expectedReflectedSRW x h = expectedAbsSRW (x : ℤ) h := by
  unfold expectedReflectedSRW expectedAbsSRW
  have h1 := srwInt_pow_map_natAbs h (x : ℤ)
  rw [Int.natAbs_natCast] at h1
  rw [← h1]
  exact tsum_map_toReal_mul (finite_support_srwInt_pow h (x : ℤ)) Int.natAbs (fun n => (n : ℝ))

theorem expectedSize_eq_expectedReflectedSRW_add_one (T₀ : UnorderedTree) (h : ℕ) :
    expectedSize T₀ h = expectedReflectedSRW (T₀.size - 1) h + 1 := by
  unfold expectedSize expectedReflectedSRW
  rw [← balancedRandomWalk_pow_map_size_sub_one h T₀,
    tsum_map_toReal_mul (finite_support_balancedRandomWalk_pow h T₀)]
  have hfin := finite_support_balancedRandomWalk_pow h T₀
  rw [tsum_toReal_eq_sum_of_finite hfin, tsum_toReal_eq_sum_of_finite hfin,
    ← sum_toReal_eq_one_of_finite hfin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hpos : 1 ≤ T.size := T.size_pos
  have hcast : ((T.size - 1 : ℕ) : ℝ) + 1 = (T.size : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hpos
  rw [← hcast]
  ring

/-! ### 6. Exact Binomial Formula and Closed Form for `𝔼[|S_h| | S_0 = 0]` -/

private theorem srwInt_apply_toReal (u y : ℤ) :
    ((srwInt u y).toReal) =
      (if y = u + 1 then (1 / 2 : ℝ) else 0) + (if y = u - 1 then (1 / 2 : ℝ) else 0) := by
  change (((Cslib.Probability.PMF.uniformOfFintype Bool).map
    fun b => if b then u + 1 else u - 1) y).toReal = _
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ↓reduceIte, Bool.false_eq_true]
  rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]; norm_num
  split_ifs <;> simp [hhalf]

/-- Exact one-step recurrence for `𝔼[|S_h|]`:
`𝔼[|S_{h+1}| | S_0 = z] = 𝔼[|S_h| | S_0 = z] + ℙ(S_h = 0 | S_0 = z)`. -/
theorem expectedAbsSRW_succ (z : ℤ) (h : ℕ) :
    expectedAbsSRW z (h + 1) = expectedAbsSRW z h + (((srwInt ^ h) z 0).toReal) := by
  unfold expectedAbsSRW
  rw [Cslib.Probability.MarkovChain.pow_succ_apply]
  have hfin := finite_support_srwInt_pow h z
  have hK : ∀ u ∈ ((srwInt ^ h) z).support, (srwInt u).support.Finite := fun u _ => by
    change ((Cslib.Probability.PMF.uniformOfFintype Bool).map _).support.Finite
    rw [PMF.support_map]; exact Set.toFinite _
  rw [tsum_bind_toReal_mul hfin hK]
  have hstep : ∀ u : ℤ,
      (∑' y : ℤ, ((srwInt u y).toReal) * (y.natAbs : ℝ)) =
        (u.natAbs : ℝ) + (if u = 0 then (1 : ℝ) else 0) := fun u => by
    have hsup : ∀ y ∉ ({u + 1, u - 1} : Finset ℤ), (srwInt u y).toReal = 0 := fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [srwInt_apply_toReal]
      simp only [hy.1, hy.2, ↓reduceIte, add_zero]
    rw [tsum_eq_sum (s := {u + 1, u - 1}) (fun y hy => by simp [hsup y hy])]
    have hne : u + 1 ≠ u - 1 := by omega
    rw [Finset.sum_pair hne, srwInt_apply_toReal, srwInt_apply_toReal]
    have hne' : u - 1 ≠ u + 1 := hne.symm
    simp only [↓reduceIte, hne, hne', add_zero, zero_add]
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have hu0 : u ≠ 0 := ne_of_lt hneg
      have h1 : ((u + 1).natAbs : ℝ) + ((u - 1).natAbs : ℝ) = 2 * (u.natAbs : ℝ) := by
        exact_mod_cast (show (u + 1).natAbs + (u - 1).natAbs = 2 * u.natAbs by omega)
      simp only [hu0, ↓reduceIte, add_zero]
      linarith
    · norm_num
    · have hu0 : u ≠ 0 := ne_of_gt hpos
      have h1 : ((u + 1).natAbs : ℝ) + ((u - 1).natAbs : ℝ) = 2 * (u.natAbs : ℝ) := by
        exact_mod_cast (show (u + 1).natAbs + (u - 1).natAbs = 2 * u.natAbs by omega)
      simp only [hu0, ↓reduceIte, add_zero]
      linarith
  simp_rw [hstep]
  rw [tsum_toReal_eq_sum_of_finite hfin, tsum_toReal_eq_sum_of_finite hfin]
  have hsplit : (∑ x ∈ hfin.toFinset, ((srwInt ^ h) z x).toReal *
        ((x.natAbs : ℝ) + if x = 0 then 1 else 0)) =
      (∑ x ∈ hfin.toFinset, ((srwInt ^ h) z x).toReal * (x.natAbs : ℝ)) +
      (∑ x ∈ hfin.toFinset, if x = 0 then ((srwInt ^ h) z x).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  by_cases h0 : (0 : ℤ) ∈ hfin.toFinset
  · rw [Finset.sum_ite_eq' hfin.toFinset 0 (fun x => ((srwInt ^ h) z x).toReal)]
    simp only [h0, ↓reduceIte]
  · rw [Finset.sum_ite_eq' hfin.toFinset 0 (fun x => ((srwInt ^ h) z x).toReal)]
    simp only [h0, ↓reduceIte]
    have hz0 : (srwInt ^ h) z 0 = 0 := by
      by_contra hne
      exact h0 (hfin.mem_toFinset.mpr ((PMF.mem_support_iff _ 0).mpr hne))
    simp [hz0]

private theorem srwInt_pow_succ_apply_toReal (h : ℕ) (z y : ℤ) :
    (((srwInt ^ (h + 1)) z y).toReal) =
      (1 / 2 : ℝ) * (((srwInt ^ h) z (y - 1)).toReal) +
      (1 / 2 : ℝ) * (((srwInt ^ h) z (y + 1)).toReal) := by
  rw [Cslib.Probability.MarkovChain.pow_succ_apply,
    Cslib.Probability.PMF.bind_apply_toReal_tsum]
  have hsup : ∀ u ∉ ({y - 1, y + 1} : Finset ℤ), (srwInt u y).toReal = 0 := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have h1 : y ≠ u + 1 := by omega
    have h2 : y ≠ u - 1 := by omega
    rw [srwInt_apply_toReal]
    simp only [h1, h2, ↓reduceIte, add_zero]
  rw [tsum_eq_sum (s := {y - 1, y + 1}) (fun u hu => by simp [hsup u hu])]
  have hne : y - 1 ≠ y + 1 := by omega
  rw [Finset.sum_pair hne, srwInt_apply_toReal, srwInt_apply_toReal]
  split_ifs <;> first | omega | linarith

private noncomputable def srwBinomProb (h : ℕ) (y : ℤ) : ℝ :=
  if (y + (h : ℤ)) % 2 = 0 ∧ -(h : ℤ) ≤ y ∧ y ≤ (h : ℤ) then
    ((h.choose ((y + (h : ℤ)).toNat / 2) : ℝ) / (2 : ℝ) ^ h)
  else 0

private theorem srwInt_pow_zero_apply_toReal (h : ℕ) (y : ℤ) :
    (((srwInt ^ h) 0 y).toReal) = srwBinomProb h y := by
  induction h generalizing y with
  | zero =>
    simp only [pow_zero, Cslib.Probability.MarkovChain.one_apply, PMF.pure_apply, srwBinomProb,
      Nat.cast_zero, add_zero, neg_zero, div_one]
    by_cases hy : y = 0
    · subst hy; simp
    · split_ifs <;> first | omega | simp
  | succ h ih =>
    rw [srwInt_pow_succ_apply_toReal, ih (y - 1), ih (y + 1)]
    unfold srwBinomProb
    split_ifs with hL hR hC hC hC hC
    · set k : ℕ := (y + ((h + 1 : ℕ) : ℤ)).toNat / 2
      have hkL : (y - 1 + (h : ℤ)).toNat / 2 = k - 1 := by omega
      have hkR : (y + 1 + (h : ℤ)).toNat / 2 = k := by omega
      obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hkL, hkR, hm, Nat.add_sub_cancel, Nat.choose_succ_succ]
      push_cast [pow_succ]; ring
    · omega
    · set k : ℕ := (y + ((h + 1 : ℕ) : ℤ)).toNat / 2
      have hkh : k = h + 1 := by omega
      have hkL : (y - 1 + (h : ℤ)).toNat / 2 = h := by omega
      rw [hkh, hkL, Nat.choose_self, Nat.choose_self]; push_cast [pow_succ]; ring
    · omega
    · set k : ℕ := (y + ((h + 1 : ℕ) : ℤ)).toNat / 2
      have hk0 : k = 0 := by omega
      have hkR : (y + 1 + (h : ℤ)).toNat / 2 = 0 := by omega
      rw [hk0, hkR, Nat.choose_zero_right, Nat.choose_zero_right]; push_cast [pow_succ]; ring
    · omega
    · omega
    · ring

theorem srwInt_pow_zero_zero_even (m : ℕ) :
    (((srwInt ^ (2 * m)) 0 0).toReal) = (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  rw [srwInt_pow_zero_apply_toReal]
  unfold srwBinomProb
  split_ifs with hcond
  · have hk : ((0 : ℤ) + ((2 * m : ℕ) : ℤ)).toNat / 2 = m := by omega
    rw [hk, ← Nat.centralBinom_eq_two_mul_choose]
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    rw [h4]
  · exfalso; apply hcond; omega

theorem srwInt_pow_zero_zero_odd (m : ℕ) :
    (((srwInt ^ (2 * m + 1)) 0 0).toReal) = 0 := by
  rw [srwInt_pow_zero_apply_toReal]
  unfold srwBinomProb
  split_ifs with hcond
  · omega
  · rfl

/-- Exact central-binomial formula for `𝔼[|S_{2m}| | S_0 = 0]`. -/
theorem expectedAbsSRW_zero_even (m : ℕ) :
    expectedAbsSRW 0 (2 * m) = (2 * m : ℝ) * (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero =>
    unfold expectedAbsSRW
    rw [tsum_eq_single (0 : ℤ)]
    · simp [Cslib.Probability.MarkovChain.one_apply]
    · intro y hy
      simp [Cslib.Probability.MarkovChain.one_apply, PMF.pure_apply, hy]
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, expectedAbsSRW_succ, srwInt_pow_zero_zero_odd, add_zero,
      expectedAbsSRW_succ, srwInt_pow_zero_zero_even, ih]
    have hcb : ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hcb' : (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) / ((m : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]
      rw [hcast] at hcb
      linarith
    rw [hcb']
    push_cast [pow_succ]
    field_simp
    ring

/-- Exact central-binomial formula for `𝔼[|S_{2m+1}| | S_0 = 0]`. -/
theorem expectedAbsSRW_zero_odd (m : ℕ) :
    expectedAbsSRW 0 (2 * m + 1) = (2 * m + 1 : ℝ) * (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m := by
  rw [expectedAbsSRW_succ, expectedAbsSRW_zero_even, srwInt_pow_zero_zero_even]
  ring

/-! ### 7. Stirling Asymptotics and Escape-Rate Equivalences (`eq:esc:srw`, `eq:escrate`) -/

private theorem centralBinom_div_four_pow_mul_sqrt_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * Real.sqrt m =
      Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcb_nat : (2 * m).choose m * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m zero_lt_two)
    simpa [Nat.two_mul] using h
  have hcb_real : (Nat.centralBinom m : ℝ) * (Nat.factorial m : ℝ) ^ 2 =
      (Nat.factorial (2 * m) : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hcast : ((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) =
        (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast hcb_nat
    linarith
  have hm_fac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcb_div : (Nat.centralBinom m : ℝ) =
      (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hm_fac)]
    exact hcb_real
  rw [hcb_div, Stirling.stirlingSeq, Stirling.stirlingSeq]
  have hsqrt4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    have h4m : 2 * ((2 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
    rw [h4m, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt2sq : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    have h2 : ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) := by
      push_cast; ring
    rw [h2, mul_pow, pow_mul (2 : ℝ) 2 m, show (2 : ℝ) ^ 2 = 4 by norm_num,
      pow_mul ((m : ℝ) / Real.exp 1) 2 m, ← pow_mul, mul_comm 2 m, pow_mul]
  have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  rw [hsqrt4, hpow2m, div_pow (Nat.factorial m : ℝ), mul_pow, hsqrt2sq]
  have hne1 : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  have hne2 : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 ≠ 0 := by positivity
  have hne3 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp
  nlinarith [hsq]

private theorem tendsto_centralBinom_div_four_pow_mul_sqrt :
    Filter.Tendsto (fun m : ℕ => ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * Real.sqrt m)
      Filter.atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have hev : (fun m : ℕ => Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2) =ᶠ[
      Filter.atTop]
      (fun m : ℕ => ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * Real.sqrt m) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (centralBinom_div_four_pow_mul_sqrt_eq_stirling hm).symm
  refine Filter.Tendsto.congr' hev ?_
  have hnum : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m))
      Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  have hden : Filter.Tendsto (fun m : ℕ => (Stirling.stirlingSeq m) ^ 2)
      Filter.atTop (nhds ((Real.sqrt Real.pi) ^ 2)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlim : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
    have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
    field_simp
  rw [← hlim]
  exact hnum.div hden (pow_ne_zero 2 (Real.sqrt_ne_zero'.mpr hpi_pos))

private theorem tendsto_expectedAbsSRW_zero_div_sqrt :
    Filter.Tendsto (fun h : ℕ => expectedAbsSRW 0 h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
  have hbase : Filter.Tendsto
      (fun m : ℕ => ((Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m) * Real.sqrt m * Real.sqrt Real.pi)
      Filter.atTop (nhds 1) := by
    have h1 := tendsto_centralBinom_div_four_pow_mul_sqrt.mul_const (Real.sqrt Real.pi)
    have hpi : 1 / Real.sqrt Real.pi * Real.sqrt Real.pi = 1 := by
      have hne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      field_simp
    rwa [hpi] at h1
  have heven : Filter.Tendsto
      (fun m : ℕ => expectedAbsSRW 0 (2 * m) / Real.sqrt (2 * ((2 * m : ℕ) : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [expectedAbsSRW_zero_even]
    have hdenom : Real.sqrt (2 * ((2 * m : ℕ) : ℝ) / Real.pi) =
        2 * Real.sqrt (m : ℝ) / Real.sqrt Real.pi := by
      have h1 : 2 * ((2 * m : ℕ) : ℝ) / Real.pi = 4 * (m : ℝ) / Real.pi := by push_cast; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hdenom]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hne1 : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    have hne2 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hne3 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    nlinarith [hsq]
  have hodd_fac : Filter.Tendsto (fun m : ℕ => Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
    have hfrac : Filter.Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ)))
        Filter.atTop (nhds 1) := by
      have hrew : (fun m : ℕ => (1 : ℝ) + (1 / 2 : ℝ) * ((m : ℝ)⁻¹)) =ᶠ[Filter.atTop]
          (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * (m : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Filter.Tendsto.congr' hrew ?_
      have h0 : Filter.Tendsto (fun m : ℕ => (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add (h0.const_mul (1 / 2 : ℝ))
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hfrac
  have hodd : Filter.Tendsto
      (fun m : ℕ => expectedAbsSRW 0 (2 * m + 1) /
        Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    have hprod := hbase.mul hodd_fac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [expectedAbsSRW_zero_odd]
    have h1 : Real.sqrt (2 * ((2 * m + 1 : ℕ) : ℝ) / Real.pi) =
        Real.sqrt (2 * (2 * (m : ℝ) + 1)) / Real.sqrt Real.pi := by
      rw [Real.sqrt_div (by positivity)]; push_cast; rfl
    have h2 : Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) =
        Real.sqrt (2 * (m : ℝ) + 1) / Real.sqrt (2 * (m : ℝ)) :=
      Real.sqrt_div (by positivity) _
    have h3 : Real.sqrt (2 * (2 * (m : ℝ) + 1)) =
        Real.sqrt 2 * Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
    have h4 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    rw [h1, h2, h3, h4]
    have hsq1 : Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) = 2 * (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hne1 : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
    have hne2 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hne3 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hne4 : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hne5 : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
    nlinarith [hsq1]
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨max (2 * N₁) (2 * N₂ + 1), fun h hh => ?_⟩
  rcases Nat.even_or_odd h with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : N₁ ≤ m := by omega
    have h2m : m + m = 2 * m := by omega
    rw [h2m]
    exact hN₁ m hm
  · have hm : N₂ ≤ m := by omega
    exact hN₂ m hm

theorem abs_expectedReflectedSRW_sub_zero_le (x h : ℕ) :
    |expectedReflectedSRW x h - expectedReflectedSRW 0 h| ≤ (x : ℝ) := by
  rw [expectedReflectedSRW_eq_expectedAbsSRW, expectedReflectedSRW_eq_expectedAbsSRW]
  unfold expectedAbsSRW
  have htrans : ((srwInt ^ h) (x : ℤ)) = ((srwInt ^ h) 0).map (· + (x : ℤ)) := by
    simpa using (srwInt_pow_map_add h 0 (x : ℤ)).symm
  rw [htrans, tsum_map_toReal_mul (finite_support_srwInt_pow h 0)]
  refine abs_tsum_sub_le_of_finite (finite_support_srwInt_pow h 0) fun y _ => ?_
  have h1 : ((y + (x : ℤ)).natAbs : ℤ) ≤ (y.natAbs : ℤ) + (x : ℤ) := by omega
  have h2 : (y.natAbs : ℤ) ≤ ((y + (x : ℤ)).natAbs : ℤ) + (x : ℤ) := by omega
  have h1R : ((y + (x : ℤ)).natAbs : ℝ) ≤ (y.natAbs : ℝ) + (x : ℝ) := by exact_mod_cast h1
  have h2R : (y.natAbs : ℝ) ≤ ((y + (x : ℤ)).natAbs : ℝ) + (x : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem abs_expectedEndToEndDist_sub_expectedReflectedSRW_le (T₀ : UnorderedTree) (h : ℕ) :
    |expectedEndToEndDist T₀ h - expectedReflectedSRW (T₀.size - 1) h| ≤ (T₀.size : ℝ) + 1 := by
  unfold expectedEndToEndDist expectedReflectedSRW
  rw [← balancedRandomWalk_pow_map_size_sub_one h T₀,
    tsum_map_toReal_mul (finite_support_balancedRandomWalk_pow h T₀)]
  refine abs_tsum_sub_le_of_finite (finite_support_balancedRandomWalk_pow h T₀) fun T _ => ?_
  obtain ⟨hlo, hhi⟩ := size_dist_bounds T₀ T
  have hpos : 1 ≤ T.size := T.size_pos
  have hlo' : (T.size : ℤ) - (T₀.size : ℤ) ≤ (cutedDist T₀ T : ℤ) := (le_abs_self _).trans hlo
  have hloR : (T.size : ℝ) - (T₀.size : ℝ) ≤ (cutedDist T₀ T : ℝ) := by exact_mod_cast hlo'
  have hhiR : (cutedDist T₀ T : ℝ) ≤ (T.size : ℝ) + (T₀.size : ℝ) := by exact_mod_cast hhi
  have hsubR : ((T.size - 1 : ℕ) : ℝ) = (T.size : ℝ) - 1 := by
    have : ((T.size - 1 : ℕ) : ℝ) + 1 = (T.size : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    linarith
  rw [hsubR, abs_le]
  constructor <;> linarith

private theorem tendsto_div_sqrt_of_abs_sub_le {f g : ℕ → ℝ} {C : ℝ}
    (hdiff : ∀ h, |f h - g h| ≤ C)
    (hg : Filter.Tendsto (fun h : ℕ => g h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun h : ℕ => f h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
  have hs_atTop : Filter.Tendsto (fun h : ℕ => Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun h : ℕ => (2 / Real.pi) * (h : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have heq : ∀ h : ℕ, 2 * (h : ℝ) / Real.pi = (2 / Real.pi) * (h : ℝ) := fun h => by ring
    simp_rw [heq]
    exact Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hlin (max b 0 ^ 2)
      refine ⟨N, fun h hh => ?_⟩
      have h1 : max b 0 ^ 2 ≤ 2 / Real.pi * (h : ℝ) := hN h hh
      have h2 : max b 0 ≤ Real.sqrt (2 / Real.pi * (h : ℝ)) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]
        exact Real.sqrt_le_sqrt h1
      exact (le_max_left b 0).trans h2
  have hC_zero : Filter.Tendsto (fun h : ℕ => |C| / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hs_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul |C|
  have hneg_zero : Filter.Tendsto (fun h : ℕ => -(|C| / Real.sqrt (2 * (h : ℝ) / Real.pi)))
      Filter.atTop (nhds 0) := by
    simpa using hC_zero.neg
  have herr_zero : Filter.Tendsto
      (fun h : ℕ => (f h - g h) / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_zero hC_zero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with h hh
      have hspos : 0 < Real.sqrt (2 * (h : ℝ) / Real.pi) :=
        Real.sqrt_pos.mpr (by have : (0 : ℝ) < h := Nat.cast_pos.mpr hh; positivity)
      have hb : -|C| ≤ f h - g h := by
        have := (abs_le.mp (hdiff h)).1
        have := neg_le_neg (le_abs_self C)
        linarith
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hb hspos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with h hh
      have hspos : 0 < Real.sqrt (2 * (h : ℝ) / Real.pi) :=
        Real.sqrt_pos.mpr (by have : (0 : ℝ) < h := Nat.cast_pos.mpr hh; positivity)
      have hb : f h - g h ≤ |C| := ((abs_le.mp (hdiff h)).2).trans (le_abs_self C)
      exact div_le_div_of_nonneg_right hb hspos.le
  have hsum := hg.add herr_zero
  rw [add_zero] at hsum
  refine hsum.congr fun h => ?_
  ring

/-- The theoretical escape-rate curve `ρ(x, h)` is asymptotically equivalent to `√(2h/π)`. -/
theorem rho_isEquivalent_sqrt (x : ℕ) :
    (fun h : ℕ => rho x h) ~[Filter.atTop] (fun h : ℕ => Real.sqrt (2 * (h : ℝ) / Real.pi)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hrew : (fun h : ℕ => (1 : ℝ) + ((x : ℝ) ^ 2 / 2) * (h : ℝ)⁻¹) =ᶠ[Filter.atTop]
      (fun h : ℕ => rho x h / Real.sqrt (2 * (h : ℝ) / Real.pi)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    unfold rho
    have hprod : Real.sqrt (2 * Real.pi * (h : ℝ)) * Real.sqrt (2 * (h : ℝ) / Real.pi) =
        2 * (h : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : 2 * Real.pi * (h : ℝ) * (2 * (h : ℝ) / Real.pi) = (2 * (h : ℝ)) ^ 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      rw [h1, Real.sqrt_sq (by positivity)]
    have hs1 : Real.sqrt (2 * (h : ℝ) / Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hs2 : Real.sqrt (2 * Real.pi * (h : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    rw [add_div, div_self hs1, div_div, hprod]
    field_simp
  refine Filter.Tendsto.congr' hrew ?_
  have h0 : Filter.Tendsto (fun h : ℕ => (h : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (h0.const_mul ((x : ℝ) ^ 2 / 2))

/-- **Equation `eq:esc:srw` (`main.tex:638-641`)**: the reflected simple random walk `(W_h)_{h ≥ 0}`
satisfies `𝔼[W_h | W_0 = x] ~ ρ(x, h)` as `h → ∞`. -/
theorem expectedReflectedSRW_isEquivalent_rho (x : ℕ) :
    (fun h : ℕ => expectedReflectedSRW x h) ~[Filter.atTop] (fun h : ℕ => rho x h) := by
  have h0 : Filter.Tendsto
      (fun h : ℕ => expectedReflectedSRW 0 h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    have hfun : ∀ h : ℕ, expectedReflectedSRW 0 h = expectedAbsSRW 0 h := fun h => by
      simpa using expectedReflectedSRW_eq_expectedAbsSRW 0 h
    simp_rw [hfun]
    exact tendsto_expectedAbsSRW_zero_div_sqrt
  have hx : (fun h : ℕ => expectedReflectedSRW x h) ~[Filter.atTop]
      (fun h : ℕ => Real.sqrt (2 * (h : ℝ) / Real.pi)) :=
    Asymptotics.isEquivalent_of_tendsto_one
      (tendsto_div_sqrt_of_abs_sub_le (abs_expectedReflectedSRW_sub_zero_le x) h0)
  exact hx.trans (rho_isEquivalent_sqrt x).symm

/-- Asymptotic escape rate of the average tree size process (`main.tex:642, 658`):
`𝔼[#T_h | T_0] ~ ρ(#T_0, h)` as `h → ∞`. -/
theorem expectedSize_isEquivalent_rho (T₀ : UnorderedTree) :
    (fun h : ℕ => expectedSize T₀ h) ~[Filter.atTop] (fun h : ℕ => rho T₀.size h) := by
  have href : Filter.Tendsto
      (fun h : ℕ => expectedReflectedSRW (T₀.size - 1) h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    have heq := (expectedReflectedSRW_isEquivalent_rho (T₀.size - 1)).trans
      (rho_isEquivalent_sqrt (T₀.size - 1))
    have hne : ∀ᶠ h : ℕ in Filter.atTop, Real.sqrt (2 * (h : ℝ) / Real.pi) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with h hh
      exact Real.sqrt_ne_zero'.mpr (by have : (0 : ℝ) < h := Nat.cast_pos.mpr hh; positivity)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hdiff : ∀ h : ℕ, |expectedSize T₀ h - expectedReflectedSRW (T₀.size - 1) h| ≤ 1 :=
    fun h => by
      rw [expectedSize_eq_expectedReflectedSRW_add_one]
      norm_num
  have hsqrt : (fun h : ℕ => expectedSize T₀ h) ~[Filter.atTop]
      (fun h : ℕ => Real.sqrt (2 * (h : ℝ) / Real.pi)) :=
    Asymptotics.isEquivalent_of_tendsto_one (tendsto_div_sqrt_of_abs_sub_le hdiff href)
  exact hsqrt.trans (rho_isEquivalent_sqrt T₀.size).symm

/-- **Equation `eq:escrate` (`main.tex:643-645`)**: the average CUTED end-to-end distance of the
balanced random walk satisfies `𝔼[δ(T_0, T_h) | T_0] ~ ρ(#T_0, h)` as `h → ∞`. -/
theorem expectedEndToEndDist_isEquivalent_rho (T₀ : UnorderedTree) :
    (fun h : ℕ => expectedEndToEndDist T₀ h) ~[Filter.atTop] (fun h : ℕ => rho T₀.size h) := by
  have href : Filter.Tendsto
      (fun h : ℕ => expectedReflectedSRW (T₀.size - 1) h / Real.sqrt (2 * (h : ℝ) / Real.pi))
      Filter.atTop (nhds 1) := by
    have heq := (expectedReflectedSRW_isEquivalent_rho (T₀.size - 1)).trans
      (rho_isEquivalent_sqrt (T₀.size - 1))
    have hne : ∀ᶠ h : ℕ in Filter.atTop, Real.sqrt (2 * (h : ℝ) / Real.pi) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with h hh
      exact Real.sqrt_ne_zero'.mpr (by have : (0 : ℝ) < h := Nat.cast_pos.mpr hh; positivity)
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hsqrt : (fun h : ℕ => expectedEndToEndDist T₀ h) ~[Filter.atTop]
      (fun h : ℕ => Real.sqrt (2 * (h : ℝ) / Real.pi)) :=
    Asymptotics.isEquivalent_of_tendsto_one
      (tendsto_div_sqrt_of_abs_sub_le (abs_expectedEndToEndDist_sub_expectedReflectedSRW_le T₀)
        href)
  exact hsqrt.trans (rho_isEquivalent_sqrt T₀.size).symm

end Papers.arxiv_2308_10861
