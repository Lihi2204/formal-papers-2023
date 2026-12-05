module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Liu, Peng Luo, Yan Ke, Dang Qian, Zhang
   Minqing, Mu Dejun, "Hiding Functions within Functions: Steganography by Implicit Neural
   Representations", arXiv:2312.04743, https://arxiv.org/abs/2312.04743. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Append
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cardan-Grille Keys, Function Expansion, Secret Recovery, and Capacity

This module formalizes the StegaINR function-expansion construction, Cardan-grille secret key,
parameter hiding and recovery operations, structure recovery, and expansion-rate capacity bounds
from Sections IV-A, V-A, V-B, V-D, and VI-B-4 of Liu–Luo–Ke–Dang–Zhang–Mu (`arXiv:2312.04743`),
using `TauCeti.Neuromanifold.MLPSpec`, `MLPSpec.ParameterIndex`, and `MLPSpec.append`.

## Main definitions

* `Papers.arxiv_2312_04743.CardanKey`: binary Cardan-grille key `k = {k_1, …, k_{L_c}}`
  embedding a secret `MLPSpec K Ls` into a stego `MLPSpec K Lc` (Section V-B, `main.tex:257`).
* `Papers.arxiv_2312_04743.CardanKey.IsHorizontal` and `CardanKey.IsVertical`: characterizations
  of Horizontal Expansion and Vertical Expansion as special cases of Mixed Expansion
  (Section V-B(1)–(3), `main.tex:216-253`).
* `Papers.arxiv_2312_04743.CardanKey.paramEmb`: injective embedding of secret parameter
  coordinates into stego parameter coordinates.
* `Papers.arxiv_2312_04743.CardanKey.isSecretParam` and `CardanKey.maskVec`: binary mask
  vector `v^k` computed from `k` (Eq. (14), `main.tex:265-271`).
* `Papers.arxiv_2312_04743.CardanKey.hideParams`: hiding `θ` inside `φ₀` via key `k`
  (`Hide`, Eq. (5), `main.tex:165`).
* `Papers.arxiv_2312_04743.CardanKey.recoverParams`: lossless recovery of weights and biases
  from `φ` via key `k` (`Recover`, Eq. (7) and bias-complete Eq. (16), `main.tex:177, 295`).
* `Papers.arxiv_2312_04743.CardanKey.rawRecoveredStructure` and `CardanKey.recoveredStructure`:
  literal and nonzero-filtered layer-count structure recovery (Eq. (17), `main.tex:301`).
* `Papers.arxiv_2312_04743.expansionRate`: parameter expansion rate `e = N_stego / N_secret`
  (Section VI-B-4, `main.tex:409`).

## Main results

* `Papers.arxiv_2312_04743.CardanKey.isSecretParam_eq_true_iff_mem_range`: exact recovery of
  the secret parameter mask `v^k` from the neuron bitmask `k` (`main.tex:271`).
* `Papers.arxiv_2312_04743.CardanKey.recoverParams_hideParams`: exact left-inverse recovery
  `Recover(Hide(θ, k), k) = θ`.
* `Papers.arxiv_2312_04743.CardanKey.rawRecoveredStructure_eq_of_isVertical` and
  `CardanKey.recoveredStructure_eq_specStructure`: structure recovery for vertical and general
  mixed expansion (Eq. (17)).
* `Papers.arxiv_2312_04743.one_le_expansionRate` and `expansionRate_eq_one_iff`: `e ≥ 1` with
  equality iff no expanded parameters are added (`main.tex:411`).
* `Papers.arxiv_2312_04743.realize_horizontalAppendHide`: functional composition theorem for
  horizontal expansion via `TauCeti.Neuromanifold.MLPSpec.append`.
* `Papers.arxiv_2312_04743.realize_vertical_decoupled`: additive residual decomposition for
  vertical expansion when expanded-to-secret hidden cross-weights vanish.
-/

public section

open Matrix Finset TauCeti.Neuromanifold

namespace Papers.arxiv_2312_04743

/-- A Cardan-grille key `k = {k_0, …, k_{L_c}}` embedding a secret MLP specification `A` of depth
`Ls` into a stego MLP specification `S` of depth `Lc` (Section V-B, `main.tex:257`). Each bit
`mask l j = true` marks a secret neuron (`1`) and `false` marks an expanded/masked neuron (`0`);
the active layers form the contiguous block `[layerOffset, layerOffset + Ls]`. -/
@[ext]
structure CardanKey {K : Type*} {Ls Lc : ℕ}
    (A : MLPSpec K Ls) (S : MLPSpec K Lc) where
  /-- Index of the stego layer corresponding to the secret network's input layer. -/
  layerOffset : ℕ
  /-- The secret network fits within the depth of the stego network. -/
  layerOffset_add_le : layerOffset + Ls ≤ Lc
  /-- Per-layer binary neuron mask: `true` for secret neurons (`1`), `false` for masked ones. -/
  mask : (l : Fin (Lc + 1)) → Fin (S.width l) → Bool
  /-- Layers strictly before `layerOffset` contain no secret neurons. -/
  mask_eq_false_of_lt : ∀ l : Fin (Lc + 1), l.val < layerOffset → ∀ j, mask l j = false
  /-- Layers strictly after `layerOffset + Ls` contain no secret neurons. -/
  mask_eq_false_of_gt : ∀ l : Fin (Lc + 1), layerOffset + Ls < l.val → ∀ j, mask l j = false
  /-- Active layer `layerOffset + r` has exactly `A.width r` secret neurons. -/
  card_secretNeurons :
    ∀ r : Fin (Ls + 1),
      (Finset.univ.filter (fun j ↦ mask ⟨layerOffset + r.val, by omega⟩ j = true)).card =
        A.width r
  /-- Hidden activations of `S` on the active secret hidden layers agree with those of `A`. -/
  activation_eq :
    ∀ j : Fin (Ls - 1), S.activation ⟨layerOffset + j.val, by omega⟩ = A.activation j

namespace CardanKey

section Basic

variable {K : Type*} {Ls Lc : ℕ} {A : MLPSpec K Ls} {S : MLPSpec K Lc}

/-- The stego node-layer index hosting secret layer `r : Fin (Ls + 1)`. Exposed so that
`(k.stegoLayer i).castSucc` and `(k.stegoLayer i).succ` agree definitionally with
`k.stegoNode i.castSucc` and `k.stegoNode i.succ` in dependent width types. -/
@[expose]
def stegoNode (k : CardanKey A S) (r : Fin (Ls + 1)) : Fin (Lc + 1) :=
  ⟨k.layerOffset + r.val, by have := k.layerOffset_add_le; omega⟩

/-- The stego transition-layer index hosting secret transition `i : Fin Ls`. Exposed for
definitional agreement with `stegoNode` on transition endpoints. -/
@[expose]
def stegoLayer (k : CardanKey A S) (i : Fin Ls) : Fin Lc :=
  ⟨k.layerOffset + i.val, by have := k.layerOffset_add_le; omega⟩

/-- The numeric index of `k.stegoLayer i` is `k.layerOffset + i`. -/
@[simp]
theorem val_stegoLayer (k : CardanKey A S) (i : Fin Ls) :
    (k.stegoLayer i).val = k.layerOffset + i.val := by
  rfl

/-- The stego node-layer index map is injective. -/
theorem stegoNode_injective (k : CardanKey A S) : Function.Injective k.stegoNode := by
  intro r₁ r₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [stegoNode] at hv
  omega

/-- The stego transition-layer index map is injective. -/
theorem stegoLayer_injective (k : CardanKey A S) : Function.Injective k.stegoLayer := by
  intro i₁ i₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [stegoLayer] at hv
  omega

/-- The finite set of secret neuron indices in stego layer `l`. -/
def secretNeurons (k : CardanKey A S) (l : Fin (Lc + 1)) : Finset (Fin (S.width l)) :=
  Finset.univ.filter (fun j ↦ k.mask l j = true)

/-- The number of secret neurons (`count_nonzero(k_l)`) in stego layer `l`. -/
def secretWidth (k : CardanKey A S) (l : Fin (Lc + 1)) : ℕ :=
  (k.secretNeurons l).card

/-- Membership in `secretNeurons l` is equivalent to `mask l j = true`. -/
@[simp]
theorem mem_secretNeurons (k : CardanKey A S) (l : Fin (Lc + 1)) (j : Fin (S.width l)) :
    j ∈ k.secretNeurons l ↔ k.mask l j = true := by
  simp [secretNeurons]

/-- On an active layer `k.stegoNode r`, `secretWidth` equals `A.width r`. -/
@[simp]
theorem secretWidth_stegoNode (k : CardanKey A S) (r : Fin (Ls + 1)) :
    k.secretWidth (k.stegoNode r) = A.width r :=
  k.card_secretNeurons r

/-- Cardinality of `secretNeurons` at an active layer equals `A.width r`. -/
theorem card_secretNeurons_stegoNode (k : CardanKey A S) (r : Fin (Ls + 1)) :
    (k.secretNeurons (k.stegoNode r)).card = A.width r :=
  k.card_secretNeurons r

/-- Layers before `k.layerOffset` have zero secret neurons. -/
theorem secretWidth_eq_zero_of_lt (k : CardanKey A S) (l : Fin (Lc + 1))
    (hl : l.val < k.layerOffset) : k.secretWidth l = 0 := by
  unfold secretWidth secretNeurons
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp [k.mask_eq_false_of_lt l hl j]

/-- Layers after `k.layerOffset + Ls` have zero secret neurons. -/
theorem secretWidth_eq_zero_of_gt (k : CardanKey A S) (l : Fin (Lc + 1))
    (hl : k.layerOffset + Ls < l.val) : k.secretWidth l = 0 := by
  unfold secretWidth secretNeurons
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp [k.mask_eq_false_of_gt l hl j]

/-- Every active stego layer is at least as wide as the corresponding secret layer. -/
theorem width_le_stegoWidth (k : CardanKey A S) (r : Fin (Ls + 1)) :
    A.width r ≤ S.width (k.stegoNode r) := by
  rw [← k.secretWidth_stegoNode r]
  unfold secretWidth secretNeurons
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (S.width (k.stegoNode r))))
    (fun j ↦ k.mask (k.stegoNode r) j = true)

/-- The canonical order-preserving embedding of secret neurons of layer `r` into stego layer
`k.stegoNode r`. -/
def neuronEmb (k : CardanKey A S) (r : Fin (Ls + 1)) :
    Fin (A.width r) ↪o Fin (S.width (k.stegoNode r)) :=
  (k.secretNeurons (k.stegoNode r)).orderEmbOfFin (k.card_secretNeurons_stegoNode r)

/-- Every embedded secret neuron has mask bit `true`. -/
@[simp]
theorem mask_neuronEmb (k : CardanKey A S) (r : Fin (Ls + 1)) (u : Fin (A.width r)) :
    k.mask (k.stegoNode r) (k.neuronEmb r u) = true := by
  have hmem := Finset.orderEmbOfFin_mem (k.secretNeurons (k.stegoNode r))
    (k.card_secretNeurons_stegoNode r) u
  exact (k.mem_secretNeurons (k.stegoNode r) _).mp hmem

/-- A stego neuron in active layer `k.stegoNode r` lies in the range of `neuronEmb r` iff its
Cardan-grille bit is `true`. -/
theorem mem_range_neuronEmb_iff (k : CardanKey A S) (r : Fin (Ls + 1))
    (j : Fin (S.width (k.stegoNode r))) :
    j ∈ Set.range (k.neuronEmb r) ↔ k.mask (k.stegoNode r) j = true := by
  unfold neuronEmb
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_secretNeurons]

/-- Injective embedding of secret affine parameter coordinates `A.ParameterIndex` into stego
affine parameter coordinates `S.ParameterIndex`. -/
def paramEmb (k : CardanKey A S) : A.ParameterIndex ↪ S.ParameterIndex where
  toFun p :=
    match p with
    | ⟨i, Sum.inl (o, j)⟩ =>
      ⟨k.stegoLayer i, Sum.inl (k.neuronEmb i.succ o, k.neuronEmb i.castSucc j)⟩
    | ⟨i, Sum.inr o⟩ =>
      ⟨k.stegoLayer i, Sum.inr (k.neuronEmb i.succ o)⟩
  inj' := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    have hi : i₁ = i₂ := by
      apply k.stegoLayer_injective
      cases x₁ <;> cases x₂ <;> exact congrArg Sigma.fst h
    subst hi
    cases x₁ with
    | inl p₁ =>
      cases x₂ with
      | inl p₂ =>
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        have hp := Sum.inl.inj h2
        have ho := (k.neuronEmb i₁.succ).injective (congrArg Prod.fst hp)
        have hj := (k.neuronEmb i₁.castSucc).injective (congrArg Prod.snd hp)
        cases p₁; cases p₂
        simp only at ho hj
        subst ho; subst hj; rfl
      | inr o₂ =>
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact absurd h2 (by simp)
    | inr o₁ =>
      cases x₂ with
      | inl p₂ =>
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        exact absurd h2 (by simp)
      | inr o₂ =>
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        have ho := (k.neuronEmb i₁.succ).injective (Sum.inr.inj h2)
        subst ho; rfl

/-- Evaluation of `paramEmb` on a weight coordinate. -/
@[simp]
theorem paramEmb_inl (k : CardanKey A S) (i : Fin Ls)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    k.paramEmb ⟨i, Sum.inl (o, j)⟩ =
      ⟨k.stegoLayer i, Sum.inl (k.neuronEmb i.succ o, k.neuronEmb i.castSucc j)⟩ := by
  rfl

/-- Evaluation of `paramEmb` on a bias coordinate. -/
@[simp]
theorem paramEmb_inr (k : CardanKey A S) (i : Fin Ls) (o : Fin (A.width i.succ)) :
    k.paramEmb ⟨i, Sum.inr o⟩ = ⟨k.stegoLayer i, Sum.inr (k.neuronEmb i.succ o)⟩ := by
  rfl

/-- Injective embedding of secret weight coordinates `A.WeightIndex` into stego weight
coordinates `S.WeightIndex`. -/
def weightEmb (k : CardanKey A S) : A.WeightIndex ↪ S.WeightIndex where
  toFun p := ⟨k.stegoLayer p.1, (k.neuronEmb p.1.succ p.2.1, k.neuronEmb p.1.castSucc p.2.2)⟩
  inj' := by
    rintro ⟨i₁, o₁, j₁⟩ ⟨i₂, o₂, j₂⟩ h
    have hi : i₁ = i₂ := k.stegoLayer_injective (congrArg Sigma.fst h)
    subst hi
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    have ho := (k.neuronEmb i₁.succ).injective (congrArg Prod.fst h2)
    have hj := (k.neuronEmb i₁.castSucc).injective (congrArg Prod.snd h2)
    subst ho; subst hj; rfl

/-- Decidable secret-parameter membership predicate computed directly from the Cardan-grille
neuron bitmask `k.mask` (Section V-C `main.tex:271` and Section V-D `main.tex:292`). A weight
`w_{o,j}^l` is secret iff both endpoint neurons have bit `1`; a bias `b_o^l` is secret iff its
neuron has bit `1` and layer `l` contains at least one secret neuron. -/
def isSecretParam (k : CardanKey A S) (p : S.ParameterIndex) : Bool :=
  match p with
  | ⟨l, Sum.inl (o, j)⟩ => k.mask l.succ o && k.mask l.castSucc j
  | ⟨l, Sum.inr o⟩ => k.mask l.succ o && decide (0 < k.secretWidth l.castSucc)

/-- Binary gradient mask vector `v^k` from Eq. (14) (`main.tex:265-270`): `0` on secret
parameters `θ` and `1` on expanded parameters `φ_e`. -/
def maskVec (k : CardanKey A S) (p : S.ParameterIndex) : ℝ :=
  if k.isSecretParam p then 0 else 1

/-- Every stego layer `l` with at least one secret neuron at `l.castSucc` and at least one at
`l.succ` lies in the active secret transition range `[k.layerOffset, k.layerOffset + Ls)`. -/
private theorem exists_stegoLayer_of_active (k : CardanKey A S) (l : Fin Lc)
    (h0 : 0 < k.secretWidth l.castSucc) (h1 : 0 < k.secretWidth l.succ) :
    ∃ i : Fin Ls, k.stegoLayer i = l := by
  have hge : k.layerOffset ≤ l.val := by
    by_contra hlt
    push Not at hlt
    have hz := k.secretWidth_eq_zero_of_lt l.castSucc hlt
    omega
  have hle : l.val + 1 ≤ k.layerOffset + Ls := by
    by_contra hgt
    push Not at hgt
    have hz := k.secretWidth_eq_zero_of_gt l.succ hgt
    omega
  refine ⟨⟨l.val - k.layerOffset, by omega⟩, ?_⟩
  ext
  simp [stegoLayer]
  omega

/-- When all input/hidden layers of `A` have positive width, the computable predicate
`k.isSecretParam p` characterizes exact membership in `Set.range k.paramEmb` (`main.tex:271`). -/
theorem isSecretParam_eq_true_iff_mem_range (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (p : S.ParameterIndex) :
    k.isSecretParam p = true ↔ p ∈ Set.range k.paramEmb := by
  rcases p with ⟨l, x⟩
  cases x with
  | inl oj =>
    rcases oj with ⟨o, j⟩
    simp only [isSecretParam, Bool.and_eq_true]
    constructor
    · rintro ⟨ho, hj⟩
      have h0 : 0 < k.secretWidth l.castSucc :=
        Finset.card_pos.mpr ⟨j, (k.mem_secretNeurons _ _).mpr hj⟩
      have h1 : 0 < k.secretWidth l.succ :=
        Finset.card_pos.mpr ⟨o, (k.mem_secretNeurons _ _).mpr ho⟩
      obtain ⟨i, rfl⟩ := k.exists_stegoLayer_of_active l h0 h1
      obtain ⟨o', ho'⟩ := (k.mem_range_neuronEmb_iff i.succ o).mpr ho
      obtain ⟨j', hj'⟩ := (k.mem_range_neuronEmb_iff i.castSucc j).mpr hj
      refine ⟨⟨i, Sum.inl (o', j')⟩, ?_⟩
      simp only [paramEmb_inl, ho', hj']
    · rintro ⟨⟨i, y⟩, hy⟩
      cases y with
      | inl oj' =>
        have hl : k.stegoLayer i = l := congrArg Sigma.fst hy
        subst hl
        have h2 := Sum.inl.inj (eq_of_heq (Sigma.mk.inj hy).2)
        have ho : k.neuronEmb i.succ oj'.1 = o := congrArg Prod.fst h2
        have hj : k.neuronEmb i.castSucc oj'.2 = j := congrArg Prod.snd h2
        rw [← ho, ← hj]
        exact ⟨k.mask_neuronEmb i.succ oj'.1, k.mask_neuronEmb i.castSucc oj'.2⟩
      | inr o' =>
        have hl : k.stegoLayer i = l := congrArg Sigma.fst hy
        subst hl
        exact absurd (eq_of_heq (Sigma.mk.inj hy).2) (by simp)
  | inr o =>
    simp only [isSecretParam, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ho, h0⟩
      have h1 : 0 < k.secretWidth l.succ :=
        Finset.card_pos.mpr ⟨o, (k.mem_secretNeurons _ _).mpr ho⟩
      obtain ⟨i, rfl⟩ := k.exists_stegoLayer_of_active l h0 h1
      obtain ⟨o', ho'⟩ := (k.mem_range_neuronEmb_iff i.succ o).mpr ho
      refine ⟨⟨i, Sum.inr o'⟩, ?_⟩
      simp only [paramEmb_inr, ho']
    · rintro ⟨⟨i, y⟩, hy⟩
      cases y with
      | inl oj' =>
        have hl : k.stegoLayer i = l := congrArg Sigma.fst hy
        subst hl
        exact absurd (eq_of_heq (Sigma.mk.inj hy).2) (by simp)
      | inr o' =>
        have hl : k.stegoLayer i = l := congrArg Sigma.fst hy
        subst hl
        have ho : k.neuronEmb i.succ o' = o := Sum.inr.inj (eq_of_heq (Sigma.mk.inj hy).2)
        rw [← ho]
        refine ⟨k.mask_neuronEmb i.succ o', ?_⟩
        change 0 < k.secretWidth (k.stegoNode i.castSucc)
        rw [k.secretWidth_stegoNode i.castSucc]
        exact hpos i

/-- On every secret parameter coordinate `k.paramEmb q`, the binary mask `v^k` equals `0`
(Eq. (14), `main.tex:268`). -/
theorem maskVec_paramEmb (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc) (q : A.ParameterIndex) :
    k.maskVec (k.paramEmb q) = 0 := by
  unfold maskVec
  have h : k.isSecretParam (k.paramEmb q) = true :=
    (k.isSecretParam_eq_true_iff_mem_range hpos _).mpr ⟨q, rfl⟩
  simp [h]

/-- Because `v^k[p] ∈ {0, 1}`, the binary mask is idempotent: `v^k[p] * v^k[p] = v^k[p]`. -/
theorem maskVec_mul_self (k : CardanKey A S) (p : S.ParameterIndex) :
    k.maskVec p * k.maskVec p = k.maskVec p := by
  unfold maskVec
  split_ifs <;> simp

/-- On every expanded parameter coordinate `p ∉ Set.range k.paramEmb`, the binary mask `v^k`
equals `1` (Eq. (14), `main.tex:267`). -/
theorem maskVec_of_not_mem_range (k : CardanKey A S)
    (hpos : ∀ i : Fin Ls, 0 < A.width i.castSucc)
    {p : S.ParameterIndex} (hp : p ∉ Set.range k.paramEmb) :
    k.maskVec p = 1 := by
  unfold maskVec
  have h : k.isSecretParam p = false := by
    cases hb : k.isSecretParam p
    · rfl
    · exact absurd ((k.isSecretParam_eq_true_iff_mem_range hpos p).mp hb) hp
  simp [h]

/-! ### Hiding (`Hide`, Eq. (5)) and Recovery (`Recover`, Eqs. (7), (16), (17)) -/

/-- Hide secret parameters `θ : A.Parameters` inside a stego parameter initialization
`φ₀ : S.Parameters` using the Cardan-grille key `k` (`Hide`, Eq. (5), `main.tex:165`). -/
noncomputable def hideParams (k : CardanKey A S) (θ : A.Parameters) (φ₀ : S.Parameters) :
    S.Parameters :=
  S.parameterEquiv
    (Function.extend k.paramEmb (A.parameterEquiv.symm θ) (S.parameterEquiv.symm φ₀))

/-- Recover the affine secret parameters (both weights and biases) from stego parameters `φ`
using the Cardan-grille key `k` (`Recover`, Eq. (7) and bias-complete Eq. (16),
`main.tex:177, 295`). -/
def recoverParams (k : CardanKey A S) (φ : S.Parameters) : A.Parameters :=
  A.parameterEquiv (S.parameterEquiv.symm φ ∘ k.paramEmb)

/-- Recovered weight entries are the exact submatrix entries selected by `k` (Eq. (16),
`main.tex:292-295`). -/
@[simp]
theorem recoverParams_apply_fst (k : CardanKey A S) (φ : S.Parameters) (i : Fin Ls)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    ((k.recoverParams φ) i).1 o j =
      (φ (k.stegoLayer i)).1 (k.neuronEmb i.succ o) (k.neuronEmb i.castSucc j) := by
  unfold recoverParams
  rw [A.parameterEquiv_apply_fst, Function.comp_apply, k.paramEmb_inl]
  exact S.parameterEquiv_symm_apply_inl φ (k.stegoLayer i)
    (k.neuronEmb i.succ o) (k.neuronEmb i.castSucc j)

/-- Recovered bias entries are the exact bias coordinates selected by `k` at active secret
neurons. -/
@[simp]
theorem recoverParams_apply_snd (k : CardanKey A S) (φ : S.Parameters) (i : Fin Ls)
    (o : Fin (A.width i.succ)) :
    ((k.recoverParams φ) i).2 o = (φ (k.stegoLayer i)).2 (k.neuronEmb i.succ o) := by
  unfold recoverParams
  rw [A.parameterEquiv_apply_snd, Function.comp_apply, k.paramEmb_inr]
  exact S.parameterEquiv_symm_apply_inr φ (k.stegoLayer i) (k.neuronEmb i.succ o)

/-- Exact lossless recovery of hidden parameters: `Recover(Hide(θ, φ₀, k), k) = θ`
(Eqs. (5), (7), `main.tex:165, 177, 284`). -/
@[simp]
theorem recoverParams_hideParams (k : CardanKey A S) (θ : A.Parameters) (φ₀ : S.Parameters) :
    k.recoverParams (k.hideParams θ φ₀) = θ := by
  unfold recoverParams hideParams
  rw [Equiv.symm_apply_apply]
  have hcomp : Function.extend k.paramEmb (A.parameterEquiv.symm θ) (S.parameterEquiv.symm φ₀) ∘
      k.paramEmb = A.parameterEquiv.symm θ := by
    funext q
    exact k.paramEmb.injective.extend_apply _ _ q
  rw [hcomp, Equiv.apply_symm_apply]

/-- Coordinatewise characterization of `k.recoverParams φ = θ`. -/
theorem recoverParams_eq_iff (k : CardanKey A S) (φ : S.Parameters) (θ : A.Parameters) :
    k.recoverParams φ = θ ↔
      ∀ q : A.ParameterIndex,
        S.parameterEquiv.symm φ (k.paramEmb q) = A.parameterEquiv.symm θ q := by
  unfold recoverParams
  constructor
  · intro h q
    have hfun := congrArg A.parameterEquiv.symm h
    rw [Equiv.symm_apply_apply] at hfun
    exact congrFun hfun q
  · intro h
    have hfun : S.parameterEquiv.symm φ ∘ k.paramEmb = A.parameterEquiv.symm θ := funext h
    rw [hfun, Equiv.apply_symm_apply]

/-- Hiding `θ` preserves every secret coordinate entrywise. -/
theorem hideParams_param_of_mem (k : CardanKey A S) (θ : A.Parameters) (φ₀ : S.Parameters)
    (q : A.ParameterIndex) :
    S.parameterEquiv.symm (k.hideParams θ φ₀) (k.paramEmb q) = A.parameterEquiv.symm θ q := by
  unfold hideParams
  rw [Equiv.symm_apply_apply]
  exact k.paramEmb.injective.extend_apply _ _ q

/-- Hiding `θ` leaves every expanded parameter coordinate equal to the initialization `φ₀`. -/
theorem hideParams_param_of_not_mem (k : CardanKey A S) (θ : A.Parameters) (φ₀ : S.Parameters)
    {p : S.ParameterIndex} (hp : p ∉ Set.range k.paramEmb) :
    S.parameterEquiv.symm (k.hideParams θ φ₀) p = S.parameterEquiv.symm φ₀ p := by
  unfold hideParams
  rw [Equiv.symm_apply_apply]
  exact Function.extend_apply' _ _ _ hp

/-- Weight-only extraction strictly matching literal Eq. (16) (`main.tex:295`), which extracts
only weight submatrices `W_l^θ` and omits biases. -/
def recoverWeights (k : CardanKey A S) (φ : S.Parameters) : A.Weights :=
  A.weightEquiv (fun idx ↦
    (φ (k.stegoLayer idx.1)).1 (k.neuronEmb idx.1.succ idx.2.1)
      (k.neuronEmb idx.1.castSucc idx.2.2))

/-- Affine parameters reconstructed from weight-only recovery (literal Eq. (16) with zero
biases). -/
def weightOnlyRecoverParams [Zero K] (k : CardanKey A S) (φ : S.Parameters) : A.Parameters :=
  A.zeroBias (k.recoverWeights φ)

/-- Weight-only recovery (literal Eq. (16)) discards all biases, setting every bias vector
to `0`. -/
@[simp]
theorem weightOnlyRecoverParams_apply_snd [Zero K] (k : CardanKey A S) (φ : S.Parameters)
    (i : Fin Ls) : (k.weightOnlyRecoverParams φ i).2 = 0 := by
  unfold weightOnlyRecoverParams
  rw [A.zeroBias_apply]

/-- For bias-free secret networks, literal weight-only recovery (Eq. (16)) recovers the exact
parameters. -/
theorem weightOnlyRecoverParams_hideParams_zeroBias [Zero K] (k : CardanKey A S)
    (w : A.Weights) (φ₀ : S.Parameters) :
    k.weightOnlyRecoverParams (k.hideParams (A.zeroBias w) φ₀) = A.zeroBias w := by
  funext i
  refine Prod.ext ?_ ?_
  · ext o j
    have h := k.recoverParams_hideParams (A.zeroBias w) φ₀
    have hw := congrArg (fun p : A.Parameters ↦ (p i).1 o j) h
    rw [k.recoverParams_apply_fst] at hw
    simpa [weightOnlyRecoverParams, recoverWeights] using hw
  · simp [weightOnlyRecoverParams]

/-! ### Structure Recovery (Eq. (17), `main.tex:301`) -/

/-- Layer-width structure list `[d_0, d_1, …, d_L]` of an MLP specification `A`. -/
def specStructure {L : ℕ} (M : MLPSpec K L) : List ℕ :=
  (List.finRange (L + 1)).map M.width

/-- Raw Eq. (17) structure recovery `{count_nonzero(k_i)}_{i=1:L_c}` (`main.tex:301`). -/
def rawRecoveredStructure (k : CardanKey A S) : List ℕ :=
  (List.finRange (Lc + 1)).map k.secretWidth

/-- Length of `rawRecoveredStructure` is `Lc + 1`. -/
@[simp]
theorem length_rawRecoveredStructure (k : CardanKey A S) :
    k.rawRecoveredStructure.length = Lc + 1 := by
  simp [rawRecoveredStructure]

/-- Length of `specStructure` is `L + 1`. -/
@[simp]
theorem length_specStructure {L : ℕ} (M : MLPSpec K L) :
    (specStructure M).length = L + 1 := by
  simp [specStructure]

/-- The `i`-th entry of `rawRecoveredStructure` is `k.secretWidth i`. -/
theorem getElem_rawRecoveredStructure (k : CardanKey A S) (i : ℕ) (hi : i < Lc + 1) :
    k.rawRecoveredStructure[i]'(by simpa using hi) = k.secretWidth ⟨i, hi⟩ := by
  simp [rawRecoveredStructure]

/-- The `i`-th entry of `specStructure M` is `M.width i`. -/
theorem getElem_specStructure {L : ℕ} (M : MLPSpec K L) (i : ℕ) (hi : i < L + 1) :
    (specStructure M)[i]'(by simpa using hi) = M.width ⟨i, hi⟩ := by
  simp [specStructure]

/-- Nonzero-filtered Eq. (17) structure recovery, dropping inactive all-zero layers introduced
by horizontal or mixed expansion. -/
def recoveredStructure (k : CardanKey A S) : List ℕ :=
  (k.rawRecoveredStructure).filter (fun n ↦ decide (n ≠ 0))

private theorem list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact absurd (lt_trans (h₁.1 b hb_as) (h₂.1 a ha_bs)) (lt_irrefl a)
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        rcases hx.mp (Or.inr hxa) with rfl | hxb
        · exact absurd (h₁.1 x hxa) (lt_irrefl x)
        · exact hxb
      · intro hxb
        rcases hx.mpr (Or.inr hxb) with rfl | hxa
        · exact absurd (h₂.1 x hxb) (lt_irrefl x)
        · exact hxa

/-- Under general mixed or horizontal expansion, filtering out zero-count layers from Eq. (17)
recovers the exact secret network structure `S_θ` whenever all secret layers have positive
width. -/
theorem recoveredStructure_eq_specStructure (k : CardanKey A S)
    (hpos : ∀ r : Fin (Ls + 1), 0 < A.width r) :
    k.recoveredStructure = specStructure A := by
  unfold recoveredStructure rawRecoveredStructure specStructure
  rw [List.filter_map]
  have hcomp : ((fun n ↦ decide (n ≠ 0)) ∘ k.secretWidth) =
      fun l ↦ decide (k.secretWidth l ≠ 0) := rfl
  rw [hcomp]
  have hfilt_eq :
      (List.finRange (Lc + 1)).filter (fun l ↦ decide (k.secretWidth l ≠ 0)) =
        (List.finRange (Lc + 1)).filter
          (fun l ↦ decide (k.layerOffset ≤ l.val ∧ l.val ≤ k.layerOffset + Ls)) := by
    refine List.filter_congr fun l _ ↦ ?_
    simp only [decide_eq_decide]
    constructor
    · intro hne
      constructor
      · by_contra hlt
        push Not at hlt
        exact hne (k.secretWidth_eq_zero_of_lt l hlt)
      · by_contra hgt
        push Not at hgt
        exact hne (k.secretWidth_eq_zero_of_gt l hgt)
    · rintro ⟨hge, hle⟩
      let r : Fin (Ls + 1) := ⟨l.val - k.layerOffset, by omega⟩
      have hnode : k.stegoNode r = l := by
        ext
        simp [stegoNode, r]
        omega
      rw [← hnode, k.secretWidth_stegoNode r]
      exact (hpos r).ne'
  have hnodup₁ :
      ((List.finRange (Lc + 1)).filter
        (fun l ↦ decide (k.layerOffset ≤ l.val ∧ l.val ≤ k.layerOffset + Ls))).Pairwise
        (· < ·) :=
    (List.pairwise_lt_finRange (Lc + 1)).filter _
  have hnodup₂ : ((List.finRange (Ls + 1)).map k.stegoNode).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange (Ls + 1)).imp fun {a b} hab ↦ by
      change k.layerOffset + a.val < k.layerOffset + b.val
      exact Nat.add_lt_add_left hab k.layerOffset
  have hset :
      ∀ x : Fin (Lc + 1),
        x ∈ (List.finRange (Lc + 1)).filter
            (fun l ↦ decide (k.layerOffset ≤ l.val ∧ l.val ≤ k.layerOffset + Ls)) ↔
          x ∈ (List.finRange (Ls + 1)).map k.stegoNode := by
    intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨hge, hle⟩
      refine ⟨⟨x.val - k.layerOffset, by omega⟩, ?_⟩
      ext
      simp [stegoNode]
      omega
    · rintro ⟨r, rfl⟩
      simp only [stegoNode]
      omega
  have hfilter :
      (List.finRange (Lc + 1)).filter (fun l ↦ decide (k.secretWidth l ≠ 0)) =
        (List.finRange (Ls + 1)).map k.stegoNode :=
    hfilt_eq.trans (list_eq_of_pairwise_lt_of_mem_iff hnodup₁ hnodup₂ hset)
  rw [hfilter, List.map_map]
  refine List.map_congr_left fun r _ ↦ ?_
  exact k.secretWidth_stegoNode r

/-! ### Three Function-Expansion Strategies as Special Cases of Mixed Expansion (Section V-B) -/

/-- Horizontal Expansion predicate (Section V-B(1), `main.tex:216-217`): the secret network
occupies layers `0, …, Ls` with all neurons active (`mask = true`), and any additional layers
`Ls + 1, …, Lc` are all-zero expanded layers. -/
def IsHorizontal (k : CardanKey A S) : Prop :=
  k.layerOffset = 0 ∧ ∀ r : Fin (Ls + 1), ∀ j : Fin (S.width (k.stegoNode r)),
    k.mask (k.stegoNode r) j = true

/-- Vertical Expansion predicate (Section V-B(2), `main.tex:228-229`): same depth (`Lc = Ls`),
zero layer offset, and unexpanded input and output layers (`mask = true` at layers `0` and
`Fin.last L`). -/
def IsVertical {L : ℕ} {A S : MLPSpec K L} (k : CardanKey A S) : Prop :=
  k.layerOffset = 0 ∧
    (∀ j : Fin (S.width 0), k.mask 0 j = true) ∧
    (∀ j : Fin (S.width (Fin.last L)), k.mask (Fin.last L) j = true)

/-- Under Vertical Expansion, `k.stegoNode r = r` for every layer `r`. -/
theorem stegoNode_eq_of_isVertical {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) (r : Fin (L + 1)) :
    k.stegoNode r = r := by
  ext
  simp [stegoNode, hv.1]

/-- Under Vertical Expansion, `k.stegoLayer i = i` for every transition `i`. -/
theorem stegoLayer_eq_of_isVertical {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) (i : Fin L) :
    k.stegoLayer i = i := by
  ext
  simp [stegoLayer, hv.1]

/-- Canonical order-preserving neuron embedding `Fin (A.width r) ↪o Fin (S.width r)` for a
Vertical Expansion key, transporting along `k.stegoNode r = r`. -/
def verticalNeuronEmb {L : ℕ} {A S : MLPSpec K L} (k : CardanKey A S) (hv : k.IsVertical)
    (r : Fin (L + 1)) : Fin (A.width r) ↪o Fin (S.width r) :=
  (k.neuronEmb r).trans
    (Fin.castOrderIso (congrArg S.width (k.stegoNode_eq_of_isVertical hv r))).toOrderEmbedding

/-- Every neuron selected by `verticalNeuronEmb` has mask bit `true`. -/
@[simp]
theorem mask_verticalNeuronEmb {L : ℕ} {A S : MLPSpec K L} (k : CardanKey A S)
    (hv : k.IsVertical) (r : Fin (L + 1)) (u : Fin (A.width r)) :
    k.mask r (k.verticalNeuronEmb hv r u) = true := by
  have haux : ∀ (s : Fin (L + 1)) (hs : s = r) (v : Fin (S.width s)),
      k.mask s v = true → k.mask r (Fin.cast (congrArg S.width hs) v) = true := by
    rintro _ rfl v h
    exact h
  exact haux (k.stegoNode r) (k.stegoNode_eq_of_isVertical hv r) (k.neuronEmb r u)
    (k.mask_neuronEmb r u)

/-- A neuron `j` in layer `r` lies in the range of `verticalNeuronEmb` iff `k.mask r j = true`. -/
theorem mem_range_verticalNeuronEmb_iff {L : ℕ} {A S : MLPSpec K L} (k : CardanKey A S)
    (hv : k.IsVertical) (r : Fin (L + 1)) (j : Fin (S.width r)) :
    j ∈ Set.range (k.verticalNeuronEmb hv r) ↔ k.mask r j = true := by
  have haux : ∀ (s : Fin (L + 1)) (hs : s = r) (f : Fin (A.width r) ↪o Fin (S.width s)),
      (∀ v, v ∈ Set.range f ↔ k.mask s v = true) →
      (j ∈ Set.range (f.trans (Fin.castOrderIso (congrArg S.width hs)).toOrderEmbedding) ↔
        k.mask r j = true) := by
    rintro _ rfl f hf
    simpa using hf j
  exact haux (k.stegoNode r) (k.stegoNode_eq_of_isVertical hv r) (k.neuronEmb r)
    (k.mem_range_neuronEmb_iff r)

/-- Under Vertical Expansion, literal Eq. (17) (`rawRecoveredStructure`) recovers `specStructure A`
verbatim without filtering. -/
theorem rawRecoveredStructure_eq_of_isVertical {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) :
    k.rawRecoveredStructure = specStructure A := by
  unfold rawRecoveredStructure specStructure
  refine List.map_congr_left fun r _ ↦ ?_
  simpa [k.stegoNode_eq_of_isVertical hv r] using k.secretWidth_stegoNode r

/-- Under Horizontal Expansion, every secret layer `r ≤ Ls` has identical width in `A` and `S`. -/
theorem width_eq_of_isHorizontal (k : CardanKey A S) (hh : k.IsHorizontal) (r : Fin (Ls + 1)) :
    S.width (k.stegoNode r) = A.width r := by
  rw [← k.secretWidth_stegoNode r]
  unfold secretWidth secretNeurons
  have hfilt : Finset.univ.filter (fun j ↦ k.mask (k.stegoNode r) j = true) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro j _
    exact hh.2 r j
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Under Vertical Expansion, input and output widths are preserved (`main.tex:229`). -/
theorem io_widths_eq_of_isVertical {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) :
    S.width 0 = A.width 0 ∧ S.width (Fin.last L) = A.width (Fin.last L) := by
  constructor
  · rw [← k.secretWidth_stegoNode 0, k.stegoNode_eq_of_isVertical hv 0]
    unfold secretWidth secretNeurons
    have hf : Finset.univ.filter (fun j ↦ k.mask 0 j = true) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ hv.2.1 j
    rw [hf, Finset.card_univ, Fintype.card_fin]
  · rw [← k.secretWidth_stegoNode (Fin.last L), k.stegoNode_eq_of_isVertical hv (Fin.last L)]
    unfold secretWidth secretNeurons
    have hf : Finset.univ.filter (fun j ↦ k.mask (Fin.last L) j = true) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ hv.2.2 j
    rw [hf, Finset.card_univ, Fintype.card_fin]

/-- Construct the canonical Horizontal Expansion `CardanKey` embedding `A` into the concatenated
specification `A.append B σ` (`TauCeti.Neuromanifold.MLPSpec.append`, Section V-B(1),
`main.tex:216-217`). -/
def horizontalAppendKey {L M : ℕ} (A : MLPSpec K (L + 1)) (B : MLPSpec K (M + 1))
    (σ : K → K) (hw : A.width (Fin.last (L + 1)) = B.width 0) :
    CardanKey A (A.append B σ) where
  layerOffset := 0
  layerOffset_add_le := by omega
  mask l _ := decide (l.val ≤ L + 1)
  mask_eq_false_of_lt l hl := by omega
  mask_eq_false_of_gt l hl _ := by simp only [decide_eq_false_iff_not]; omega
  card_secretNeurons r := by
    have hle : r.val ≤ L + 1 := Nat.le_of_lt_succ r.isLt
    have hf : Finset.univ.filter
        (fun _ : Fin ((A.append B σ).width ⟨0 + r.val, by omega⟩) ↦
          decide ((0 + r.val) ≤ L + 1) = true) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro _ _
      simp [hle]
    rw [hf, Finset.card_univ, Fintype.card_fin]
    by_cases hlt : r.val < L + 1
    · have hcast : (⟨0 + r.val, by omega⟩ : Fin (L + 1 + (M + 1) + 1)) =
          Fin.castAdd (M + 2) ⟨r.val, hlt⟩ := by ext; simp
      rw [hcast, A.append_width_castAdd B σ ⟨r.val, hlt⟩]
      congr 1
    · have heq : r = Fin.last (L + 1) := by ext; simp only [Fin.val_last]; omega
      subst heq
      have hcast : (⟨0 + (Fin.last (L + 1)).val, by omega⟩ : Fin (L + 1 + (M + 1) + 1)) =
          Fin.natAdd (L + 1) (0 : Fin (M + 2)) := by ext; simp
      rw [hcast, A.append_width_natAdd B σ 0, hw]
  activation_eq j := by
    have hcast : (⟨0 + j.val, by omega⟩ : Fin (L + 1 + (M + 1) - 1)) =
        Fin.castAdd M (⟨j.val, by omega⟩ : Fin (L + 1)) := by ext; simp
    have hj : (⟨j.val, by omega⟩ : Fin (L + 1)) =
        (⟨j.val, by omega⟩ : Fin L).castSucc := by ext; simp
    rw [hcast, hj, A.append_activation_castAdd_castSucc B σ ⟨j.val, by omega⟩]
    rfl

/-- `horizontalAppendKey` satisfies `IsHorizontal`, confirming that horizontal expansion is a
special case of mixed expansion (`main.tex:253`). -/
theorem horizontalAppendKey_isHorizontal {L M : ℕ} (A : MLPSpec K (L + 1))
    (B : MLPSpec K (M + 1)) (σ : K → K) (hw : A.width (Fin.last (L + 1)) = B.width 0) :
    (horizontalAppendKey A B σ hw).IsHorizontal := by
  refine ⟨rfl, fun r _ ↦ ?_⟩
  simp only [horizontalAppendKey, stegoNode, Nat.zero_add, decide_eq_true_eq]
  exact Nat.le_of_lt_succ r.isLt

/-- Construct a Vertical Expansion `CardanKey` embedding `A` into a wider same-depth
specification `S` by selecting arbitrary per-layer bitmasks `mask` that are all-`true` on input
and output layers and have `A.width r` active neurons in each hidden layer (Section V-B(2),
`main.tex:228-229`). -/
def verticalKey {L : ℕ} (A S : MLPSpec K L)
    (mask : (l : Fin (L + 1)) → Fin (S.width l) → Bool)
    (hcard : ∀ r : Fin (L + 1),
      (Finset.univ.filter (fun j ↦ mask r j = true)).card = A.width r)
    (hact : ∀ j : Fin (L - 1), S.activation j = A.activation j) :
    CardanKey A S where
  layerOffset := 0
  layerOffset_add_le := by omega
  mask := mask
  mask_eq_false_of_lt l hl := by omega
  mask_eq_false_of_gt l hl := by omega
  card_secretNeurons r := by
    have haux : ∀ s : Fin (L + 1), s = r →
        (Finset.univ.filter (fun j : Fin (S.width s) ↦ mask s j = true)).card = A.width r := by
      rintro s rfl
      exact hcard s
    exact haux ⟨0 + r.val, by omega⟩ (Fin.ext (Nat.zero_add r.val))
  activation_eq j := by simpa using hact j

/-- `verticalKey` has zero layer offset. -/
@[simp]
theorem verticalKey_layerOffset {L : ℕ} (A S : MLPSpec K L)
    (mask : (l : Fin (L + 1)) → Fin (S.width l) → Bool)
    (hcard : ∀ r : Fin (L + 1),
      (Finset.univ.filter (fun j ↦ mask r j = true)).card = A.width r)
    (hact : ∀ j : Fin (L - 1), S.activation j = A.activation j) :
    (verticalKey A S mask hcard hact).layerOffset = 0 := by
  rfl

/-- `verticalKey` preserves the supplied per-layer bitmask. -/
@[simp]
theorem verticalKey_mask {L : ℕ} (A S : MLPSpec K L)
    (mask : (l : Fin (L + 1)) → Fin (S.width l) → Bool)
    (hcard : ∀ r : Fin (L + 1),
      (Finset.univ.filter (fun j ↦ mask r j = true)).card = A.width r)
    (hact : ∀ j : Fin (L - 1), S.activation j = A.activation j)
    (l : Fin (L + 1)) (j : Fin (S.width l)) :
    (verticalKey A S mask hcard hact).mask l j = mask l j := by
  rfl

/-- When `mask` is all-`true` on input and output layers, `verticalKey` satisfies `IsVertical`,
confirming that vertical expansion is a special case of mixed expansion (`main.tex:253`). -/
theorem verticalKey_isVertical {L : ℕ} (A S : MLPSpec K L)
    (mask : (l : Fin (L + 1)) → Fin (S.width l) → Bool)
    (hcard : ∀ r : Fin (L + 1),
      (Finset.univ.filter (fun j ↦ mask r j = true)).card = A.width r)
    (hact : ∀ j : Fin (L - 1), S.activation j = A.activation j)
    (h0 : ∀ j : Fin (S.width 0), mask 0 j = true)
    (hlast : ∀ j : Fin (S.width (Fin.last L)), mask (Fin.last L) j = true) :
    (verticalKey A S mask hcard hact).IsVertical :=
  ⟨rfl, h0, hlast⟩

end Basic

end CardanKey

/-! ### Capacity and Parameter Expansion Rate (Section VI-B-4, `main.tex:409-411`) -/

section Capacity

variable {K : Type*} {Ls Lc : ℕ}

/-- Total number of affine parameters `N` of an MLP specification `A` (`Fintype.card
A.ParameterIndex`, Section VI-B-4, `main.tex:409`). -/
def paramCount {L : ℕ} (A : MLPSpec K L) : ℕ :=
  Fintype.card A.ParameterIndex

/-- Explicit formula `N = ∑_{l=0}^{L-1} (d_{l+1} * d_l + d_{l+1})` from
`TauCeti.Neuromanifold.MLPSpec.card_parameterIndex`. -/
theorem paramCount_eq_sum {L : ℕ} (A : MLPSpec K L) :
    paramCount A = ∑ i : Fin L, (A.width i.succ * A.width i.castSucc + A.width i.succ) :=
  A.card_parameterIndex

/-- Total number of weight parameters (excluding biases) of an MLP specification `A`. -/
def weightCount {L : ℕ} (A : MLPSpec K L) : ℕ :=
  Fintype.card A.WeightIndex

/-- Explicit weight-count formula `∑_{l=0}^{L-1} d_{l+1} * d_l`. -/
theorem weightCount_eq_sum {L : ℕ} (A : MLPSpec K L) :
    weightCount A = ∑ i : Fin L, A.width i.succ * A.width i.castSucc :=
  A.card_weightIndex

/-- Any valid Cardan-grille embedding satisfies `N_secret ≤ N_stego`. -/
theorem paramCount_le_of_cardanKey {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) : paramCount A ≤ paramCount S :=
  Fintype.card_le_of_injective k.paramEmb k.paramEmb.injective

/-- Any valid Cardan-grille embedding satisfies `N_W(secret) ≤ N_W(stego)`. -/
theorem weightCount_le_of_cardanKey {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) : weightCount A ≤ weightCount S :=
  Fintype.card_le_of_injective k.weightEmb k.weightEmb.injective

/-- Exact parameter partition `N_stego = N_secret + N_expanded` (Section V-C, `main.tex:262`). -/
theorem paramCount_stego_eq_add {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) :
    paramCount S =
      paramCount A + Fintype.card { p : S.ParameterIndex // p ∉ Set.range k.paramEmb } := by
  classical
  unfold paramCount
  have hcomp :=
    Fintype.card_subtype_compl (fun p : S.ParameterIndex ↦ p ∈ Set.range k.paramEmb)
  have hle := Fintype.card_subtype_le (fun p : S.ParameterIndex ↦ p ∈ Set.range k.paramEmb)
  have hrange : Fintype.card { p : S.ParameterIndex // p ∈ Set.range k.paramEmb } =
      Fintype.card A.ParameterIndex :=
    Fintype.card_of_bijective (Equiv.ofInjective k.paramEmb k.paramEmb.injective).symm.bijective
  omega

/-- Parameter expansion rate `e = N_stego / N_secret` (Section VI-B-4, `main.tex:409`). -/
noncomputable def expansionRate (A : MLPSpec K Ls) (S : MLPSpec K Lc) : ℝ :=
  (paramCount S : ℝ) / (paramCount A : ℝ)

/-- Ratio formula `e = N_stego / N_secret` for `expansionRate`. -/
theorem expansionRate_eq_div (A : MLPSpec K Ls) (S : MLPSpec K Lc) :
    expansionRate A S = (paramCount S : ℝ) / (paramCount A : ℝ) := by
  rfl

/-- Every valid Cardan-grille expansion of a non-empty secret network (`0 < N_secret`) satisfies
`e ≥ 1` (`main.tex:411`). -/
theorem one_le_expansionRate {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) (hpos : 0 < paramCount A) :
    1 ≤ expansionRate A S := by
  unfold expansionRate
  have hposR : (0 : ℝ) < paramCount A := Nat.cast_pos.mpr hpos
  rw [one_le_div hposR]
  exact_mod_cast paramCount_le_of_cardanKey k

/-- The expansion rate equals `1` iff the embedding `k.paramEmb` is bijective (i.e. zero
expanded parameters). -/
theorem expansionRate_eq_one_iff {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) (hpos : 0 < paramCount A) :
    expansionRate A S = 1 ↔ Function.Bijective k.paramEmb := by
  unfold expansionRate
  have hposR : (0 : ℝ) < paramCount A := Nat.cast_pos.mpr hpos
  rw [div_eq_one_iff_eq hposR.ne', Nat.cast_inj]
  constructor
  · intro hcard
    exact (Fintype.bijective_iff_injective_and_card k.paramEmb).mpr
      ⟨k.paramEmb.injective, hcard.symm⟩
  · intro hbij
    exact (Fintype.card_of_bijective hbij).symm

/-- Whenever at least one expanded parameter exists, the expansion rate is strictly greater
than `1`. -/
theorem one_lt_expansionRate_of_exists_expanded {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) (hpos : 0 < paramCount A)
    (hexp : ∃ p : S.ParameterIndex, p ∉ Set.range k.paramEmb) :
    1 < expansionRate A S := by
  have hle := one_le_expansionRate k hpos
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hbij := (expansionRate_eq_one_iff k hpos).mp heq.symm
  obtain ⟨p, hp⟩ := hexp
  obtain ⟨q, hq⟩ := hbij.2 p
  exact hp ⟨q, hq⟩

/-- Secret parameter fraction `N_secret / N_stego` inside the stego model (`main.tex:390`). -/
noncomputable def secretParamFraction (A : MLPSpec K Ls) (S : MLPSpec K Lc) : ℝ :=
  (paramCount A : ℝ) / (paramCount S : ℝ)

/-- The secret parameter fraction is the reciprocal of the expansion rate. -/
theorem secretParamFraction_eq_inv_expansionRate (A : MLPSpec K Ls) (S : MLPSpec K Lc) :
    secretParamFraction A S = (expansionRate A S)⁻¹ := by
  unfold secretParamFraction expansionRate
  rw [inv_div]

/-- As the total number of stego parameters increases (`N_{stego,1} ≤ N_{stego,2}`), the
proportion of secret parameters decreases (`main.tex:390`). -/
theorem secretParamFraction_anti {Lc₁ Lc₂ : ℕ}
    (A : MLPSpec K Ls) (S₁ : MLPSpec K Lc₁) (S₂ : MLPSpec K Lc₂)
    (hpos₁ : 0 < paramCount S₁) (hle : paramCount S₁ ≤ paramCount S₂) :
    secretParamFraction A S₂ ≤ secretParamFraction A S₁ := by
  unfold secretParamFraction
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpos₁)
    (by exact_mod_cast hle)

end Capacity

/-! ### Functional Behavior Under Horizontal and Vertical Expansion -/

section FunctionalDecomposition

variable {K : Type*} [NonUnitalNonAssocSemiring K]

omit [NonUnitalNonAssocSemiring K] in
private theorem neuronEmb_val_of_all_true {Ls Lc : ℕ} {A : MLPSpec K Ls} {S : MLPSpec K Lc}
    (k : CardanKey A S) (r : Fin (Ls + 1)) (hw : S.width (k.stegoNode r) = A.width r)
    (hall : ∀ j : Fin (S.width (k.stegoNode r)), k.mask (k.stegoNode r) j = true)
    (u : Fin (A.width r)) :
    (k.neuronEmb r u).val = u.val := by
  have hsub : k.secretNeurons (k.stegoNode r) = Finset.univ := by
    ext v
    simp [hall v]
  unfold CardanKey.neuronEmb
  have hord : (Fin.castOrderIso hw.symm).toOrderEmbedding =
      (k.secretNeurons (k.stegoNode r)).orderEmbOfFin (k.card_secretNeurons_stegoNode r) :=
    Finset.orderEmbOfFin_unique' (k.card_secretNeurons_stegoNode r) fun a ↦ by simp [hsub]
  rw [← hord]
  rfl

omit [NonUnitalNonAssocSemiring K] in
/-- For a trivial all-ones key embedding `A` into itself with zero layer offset, parameter
recovery is the identity map. -/
theorem recoverParams_eq_self_of_all_true {L : ℕ} {A : MLPSpec K L}
    (k : CardanKey A A) (h0 : k.layerOffset = 0)
    (hall : ∀ (l : Fin (L + 1)) (j : Fin (A.width l)), k.mask l j = true)
    (φ : A.Parameters) : k.recoverParams φ = φ := by
  have hv : k.IsVertical := ⟨h0, hall 0, hall (Fin.last L)⟩
  have hval : ∀ (r : Fin (L + 1)) (u : Fin (A.width r)),
      (k.verticalNeuronEmb hv r u).val = u.val := by
    intro r u
    have hnode := k.stegoNode_eq_of_isVertical hv r
    have hw : A.width (k.stegoNode r) = A.width r := congrArg A.width hnode
    have hall' : ∀ j : Fin (A.width (k.stegoNode r)), k.mask (k.stegoNode r) j = true :=
      fun j ↦ hall (k.stegoNode r) j
    exact neuronEmb_val_of_all_true k r hw hall' u
  funext i
  refine Prod.ext ?_ ?_
  · ext o j
    have h1 := k.recoverParams_apply_fst φ i o j
    have hlayer := k.stegoLayer_eq_of_isVertical hv i
    have haux : ∀ (l : Fin L), l = i → ∀ (u : Fin (A.width l.succ))
        (v : Fin (A.width l.castSucc)),
        u.val = o.val → v.val = j.val → (φ l).1 u v = (φ i).1 o j := by
      rintro _ rfl u v hu hv'
      rw [Fin.ext hu, Fin.ext hv']
    rw [h1]
    exact haux (k.stegoLayer i) hlayer (k.neuronEmb i.succ o) (k.neuronEmb i.castSucc j)
      (hval i.succ o) (hval i.castSucc j)
  · ext o
    have h2 := k.recoverParams_apply_snd φ i o
    have hlayer := k.stegoLayer_eq_of_isVertical hv i
    have haux : ∀ (l : Fin L), l = i → ∀ (u : Fin (A.width l.succ)),
        u.val = o.val → (φ l).2 u = (φ i).2 o := by
      rintro _ rfl u hu
      rw [Fin.ext hu]
    rw [h2]
    exact haux (k.stegoLayer i) hlayer (k.neuronEmb i.succ o) (hval i.succ o)

omit [NonUnitalNonAssocSemiring K] in
private theorem cast_parameters_fst {L : ℕ} {C₁ C₂ : MLPSpec K L} (h : C₁ = C₂)
    (θ : C₁.Parameters) (i : Fin L) (o : Fin (C₂.width i.succ)) (j : Fin (C₂.width i.castSucc)) :
    (cast (congrArg MLPSpec.Parameters h) θ i).1 o j =
      (θ i).1 (Fin.cast (congrArg (fun M ↦ M.width i.succ) h).symm o)
        (Fin.cast (congrArg (fun M ↦ M.width i.castSucc) h).symm j) := by
  subst h
  rfl

omit [NonUnitalNonAssocSemiring K] in
private theorem cast_parameters_snd {L : ℕ} {C₁ C₂ : MLPSpec K L} (h : C₁ = C₂)
    (θ : C₁.Parameters) (i : Fin L) (o : Fin (C₂.width i.succ)) :
    (cast (congrArg MLPSpec.Parameters h) θ i).2 o =
      (θ i).2 (Fin.cast (congrArg (fun M ↦ M.width i.succ) h).symm o) := by
  subst h
  rfl

omit [NonUnitalNonAssocSemiring K] in
/-- Under Horizontal Expansion via `A.append B σ`, hiding `θ` inside a stego initialization
whose appended part has parameters `η` produces the exact joined parameters
`(A.appendParameterEquiv B σ hw).symm (θ, η)`. -/
theorem horizontalAppendHide_eq_appendParameterEquiv_symm {L M : ℕ}
    (A : MLPSpec K (L + 1)) (B : MLPSpec K (M + 1)) (σ : K → K)
    (hw : A.width (Fin.last (L + 1)) = B.width 0)
    (θ θ₀ : A.Parameters) (η : B.Parameters) :
    (CardanKey.horizontalAppendKey A B σ hw).hideParams θ
        ((A.appendParameterEquiv B σ hw).symm (θ₀, η)) =
      (A.appendParameterEquiv B σ hw).symm (θ, η) := by
  set k := CardanKey.horizontalAppendKey A B σ hw
  set φ_init := (A.appendParameterEquiv B σ hw).symm (θ₀, η)
  set φ_tgt := (A.appendParameterEquiv B σ hw).symm (θ, η)
  have hh := CardanKey.horizontalAppendKey_isHorizontal A B σ hw
  funext l
  refine Fin.addCases (m := L + 1) (n := M + 1) (fun i ↦ ?_) (fun m ↦ ?_) l
  · have hlayer : k.stegoLayer i = Fin.castAdd (M + 1) i := by
      ext; simp [k, CardanKey.horizontalAppendKey, CardanKey.stegoLayer]
    have hws := k.width_eq_of_isHorizontal hh i.succ
    have hwc := k.width_eq_of_isHorizontal hh i.castSucc
    have hns : ∀ u : Fin (A.width i.succ), (k.neuronEmb i.succ u).val = u.val :=
      neuronEmb_val_of_all_true k i.succ hws (hh.2 i.succ)
    have hnc : ∀ u : Fin (A.width i.castSucc), (k.neuronEmb i.castSucc u).val = u.val :=
      neuronEmb_val_of_all_true k i.castSucc hwc (hh.2 i.castSucc)
    have htgt : φ_tgt (Fin.castAdd (M + 1) i) =
        cast (congrArg MLPSpec.Parameters (A.lowerLayers_append B σ hw).symm) θ i := by
      simp only [φ_tgt, MLPSpec.appendParameterEquiv_symm_apply,
        MLPSpec.splitParameters_symm_apply_castAdd]
      rfl
    have hEq := (A.lowerLayers_append B σ hw).symm
    have haux_fst : ∀ (l' : Fin (L + 1 + (M + 1))), k.stegoLayer i = l' →
        ∀ (o : Fin ((A.append B σ).width l'.succ))
          (j : Fin ((A.append B σ).width l'.castSucc))
          (o' : Fin (A.width i.succ)) (j' : Fin (A.width i.castSucc)),
          o'.val = o.val → j'.val = j.val →
          ((k.hideParams θ φ_init) l').1 o j = (θ i).1 o' j' := by
      rintro _ rfl o j o' j' ho hj
      have hparam := k.hideParams_param_of_mem θ φ_init ⟨i, Sum.inl (o', j')⟩
      rw [MLPSpec.parameterEquiv_symm_apply_inl, CardanKey.paramEmb_inl] at hparam
      have hpe := (A.append B σ).parameterEquiv_symm_apply_inl (k.hideParams θ φ_init)
        (k.stegoLayer i) (k.neuronEmb i.succ o') (k.neuronEmb i.castSucc j')
      rw [hpe] at hparam
      have ho_eq : k.neuronEmb i.succ o' = o := Fin.ext ((hns o').trans ho)
      have hj_eq : k.neuronEmb i.castSucc j' = j := Fin.ext ((hnc j').trans hj)
      rw [← ho_eq, ← hj_eq]
      exact hparam
    have haux_snd : ∀ (l' : Fin (L + 1 + (M + 1))), k.stegoLayer i = l' →
        ∀ (o : Fin ((A.append B σ).width l'.succ)) (o' : Fin (A.width i.succ)),
          o'.val = o.val → ((k.hideParams θ φ_init) l').2 o = (θ i).2 o' := by
      rintro _ rfl o o' ho
      have hparam := k.hideParams_param_of_mem θ φ_init ⟨i, Sum.inr o'⟩
      rw [MLPSpec.parameterEquiv_symm_apply_inr, CardanKey.paramEmb_inr] at hparam
      have hpe := (A.append B σ).parameterEquiv_symm_apply_inr (k.hideParams θ φ_init)
        (k.stegoLayer i) (k.neuronEmb i.succ o')
      rw [hpe] at hparam
      have ho_eq : k.neuronEmb i.succ o' = o := Fin.ext ((hns o').trans ho)
      rw [← ho_eq]
      exact hparam
    refine Prod.ext ?_ ?_
    · ext o j
      rw [htgt]
      have hcast := cast_parameters_fst hEq θ i o j
      rw [hcast]
      exact haux_fst (Fin.castAdd (M + 1) i) hlayer o j _ _ rfl rfl
    · ext o
      rw [htgt]
      have hcast := cast_parameters_snd hEq θ i o
      rw [hcast]
      exact haux_snd (Fin.castAdd (M + 1) i) hlayer o _ rfl
  · have hnot : ∀ x,
        (⟨Fin.natAdd (L + 1) m, x⟩ : (A.append B σ).ParameterIndex) ∉ Set.range k.paramEmb := by
      rintro x ⟨⟨i, y⟩, hy⟩
      have hfst : k.stegoLayer i = Fin.natAdd (L + 1) m := by
        cases y <;> exact congrArg Sigma.fst hy
      have hv := congrArg Fin.val hfst
      simp only [k, CardanKey.horizontalAppendKey, CardanKey.stegoLayer, Nat.zero_add,
        Fin.val_natAdd] at hv
      omega
    have hsame : φ_init (Fin.natAdd (L + 1) m) = φ_tgt (Fin.natAdd (L + 1) m) := by
      simp only [φ_init, φ_tgt, MLPSpec.appendParameterEquiv_symm_apply,
        MLPSpec.splitParameters_symm_apply_natAdd]
      rfl
    refine Prod.ext ?_ ?_
    · ext o j
      have hp := k.hideParams_param_of_not_mem θ φ_init (hnot (Sum.inl (o, j)))
      simp only [MLPSpec.parameterEquiv_symm_apply_inl] at hp
      rw [hp, hsame]
    · ext o
      have hp := k.hideParams_param_of_not_mem θ φ_init (hnot (Sum.inr o))
      simp only [MLPSpec.parameterEquiv_symm_apply_inr] at hp
      rw [hp, hsame]

/-- Under Horizontal Expansion via `A.append B σ`, the stego network realizes the composition
`B_η ∘ σ ∘ A_θ` (`TauCeti.Neuromanifold.MLPSpec.realize_appendParameterEquiv_symm`). -/
theorem realize_horizontalAppendHide {L M : ℕ}
    (A : MLPSpec K (L + 1)) (B : MLPSpec K (M + 1)) (σ : K → K)
    (hw : A.width (Fin.last (L + 1)) = B.width 0)
    (θ θ₀ : A.Parameters) (η : B.Parameters)
    (x : Fin ((A.append B σ).width 0) → K)
    (j : Fin ((A.append B σ).width (Fin.last (L + 1 + (M + 1))))) :
    (A.append B σ).realize
        ((CardanKey.horizontalAppendKey A B σ hw).hideParams θ
          ((A.appendParameterEquiv B σ hw).symm (θ₀, η))) x j =
      B.realize η
        (fun i ↦ σ (A.realize θ (x ∘ Fin.cast (A.append_width_zero B σ).symm)
          (Fin.cast hw.symm i)))
        (Fin.cast (A.append_width_last B σ) j) := by
  rw [horizontalAppendHide_eq_appendParameterEquiv_symm]
  exact A.realize_appendParameterEquiv_symm B σ hw θ η x j

omit [NonUnitalNonAssocSemiring K] in
private theorem recoverParams_vertical_fst {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) (φ : S.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    ((k.recoverParams φ) i).1 o j =
      (φ i).1 (k.verticalNeuronEmb hv i.succ o) (k.verticalNeuronEmb hv i.castSucc j) := by
  rw [k.recoverParams_apply_fst]
  have haux : ∀ (l : Fin L) (hl : l = i) (u : Fin (S.width l.succ))
      (v : Fin (S.width l.castSucc)),
      (φ l).1 u v = (φ i).1 (Fin.cast (congrArg S.width (congrArg Fin.succ hl)) u)
        (Fin.cast (congrArg S.width (congrArg Fin.castSucc hl)) v) := by
    rintro _ rfl u v
    rfl
  exact haux (k.stegoLayer i) (k.stegoLayer_eq_of_isVertical hv i)
    (k.neuronEmb i.succ o) (k.neuronEmb i.castSucc j)

omit [NonUnitalNonAssocSemiring K] in
private theorem recoverParams_vertical_snd {L : ℕ} {A S : MLPSpec K L}
    (k : CardanKey A S) (hv : k.IsVertical) (φ : S.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) :
    ((k.recoverParams φ) i).2 o = (φ i).2 (k.verticalNeuronEmb hv i.succ o) := by
  rw [k.recoverParams_apply_snd]
  have haux : ∀ (l : Fin L) (hl : l = i) (u : Fin (S.width l.succ)),
      (φ l).2 u = (φ i).2 (Fin.cast (congrArg S.width (congrArg Fin.succ hl)) u) := by
    rintro _ rfl u
    rfl
  exact haux (k.stegoLayer i) (k.stegoLayer_eq_of_isVertical hv i) (k.neuronEmb i.succ o)

/-- Under Vertical Expansion, if the expanded-to-secret cross-weights into secret hidden neurons
vanish (all of which belong to the free expanded parameters `φ_e`), then at every layer
`r ≤ L` the secret neurons compute the exact secret prefix `A.evalPrefix θ x r`. -/
theorem evalPrefix_vertical_decoupled {L : ℕ} {A S : MLPSpec K (L + 1)}
    (k : CardanKey A S) (hv : k.IsVertical) {θ : A.Parameters} {φ : S.Parameters}
    (hrec : k.recoverParams φ = θ)
    (hdecouple : ∀ (i : Fin L) (o : Fin (A.width i.castSucc.succ))
      (j : Fin (S.width i.castSucc.castSucc)),
      k.mask i.castSucc.castSucc j = false →
      (φ i.castSucc).1 (k.verticalNeuronEmb hv i.castSucc.succ o) j = 0)
    (x : Fin (A.width 0) → K) (r : Fin (L + 1)) (u : Fin (A.width r.castSucc)) :
    S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1) r.castSucc
        (k.verticalNeuronEmb hv r.castSucc u) =
      A.evalPrefix θ x r.castSucc u := by
  induction r using Fin.induction with
  | zero =>
    simp only [Fin.castSucc_zero]
    rw [S.evalPrefix_zero, A.evalPrefix_zero]
    have h0_val : (k.verticalNeuronEmb hv 0 u).val = u.val := by
      have hw0 : S.width (k.stegoNode 0) = A.width 0 := by
        rw [k.stegoNode_eq_of_isVertical hv 0]
        exact (k.io_widths_eq_of_isVertical hv).1
      have hall : ∀ j : Fin (S.width (k.stegoNode 0)), k.mask (k.stegoNode 0) j = true := by
        intro j
        have hEq := k.stegoNode_eq_of_isVertical hv 0
        revert j
        rw [hEq]
        exact hv.2.1
      have hne := neuronEmb_val_of_all_true k 0 hw0 hall u
      exact hne
    change x (Fin.cast (k.io_widths_eq_of_isVertical hv).1 (k.verticalNeuronEmb hv 0 u)) = x u
    congr 1
    exact Fin.ext h0_val
  | succ r ih =>
    change S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1) r.castSucc.succ
        (k.verticalNeuronEmb hv r.castSucc.succ u) =
      A.evalPrefix θ x r.castSucc.succ u
    rw [S.evalPrefix_succ, A.evalPrefix_succ]
    dsimp only
    have hact : S.layerActivation r.castSucc = A.layerActivation r.castSucc := by
      rw [S.layerActivation_castSucc, A.layerActivation_castSucc]
      simpa [hv.1] using k.activation_eq r
    rw [hact]
    congr 1
    have hbias : (φ r.castSucc).2 (k.verticalNeuronEmb hv r.castSucc.succ u) =
        (θ r.castSucc).2 u := by
      rw [← hrec]
      exact (recoverParams_vertical_snd k hv φ r.castSucc u).symm
    rw [hbias]
    congr 1
    simp only [mulVec, dotProduct]
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (S.width r.castSucc.castSucc))))
      (p := fun j ↦ k.mask r.castSucc.castSucc j = true)
      (f := fun j ↦
        (φ r.castSucc).1 (k.verticalNeuronEmb hv r.castSucc.succ u) j *
          S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
            r.castSucc.castSucc j)
    rw [← hsplit]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ k.mask r.castSucc.castSucc j = true),
          (φ r.castSucc).1 (k.verticalNeuronEmb hv r.castSucc.succ u) j *
            S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
              r.castSucc.castSucc j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hfalse : k.mask r.castSucc.castSucc j = false := by
        have hnot := (Finset.mem_filter.mp hj).2
        cases h : k.mask r.castSucc.castSucc j
        · rfl
        · exact absurd h hnot
      rw [hdecouple r u j hfalse, zero_mul]
    rw [hzero, add_zero]
    have hsec :
        Finset.univ.filter (fun j ↦ k.mask r.castSucc.castSucc j = true) =
          Finset.univ.map (k.verticalNeuronEmb hv r.castSucc.castSucc).toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      exact (k.mem_range_verticalNeuronEmb_iff hv r.castSucc.castSucc j).symm
    rw [hsec, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [RelEmbedding.coe_toEmbedding]
    have hw : (φ r.castSucc).1 (k.verticalNeuronEmb hv r.castSucc.succ u)
        (k.verticalNeuronEmb hv r.castSucc.castSucc v) = (θ r.castSucc).1 u v := by
      rw [← hrec]
      exact (recoverParams_vertical_fst k hv φ r.castSucc u v).symm
    rw [hw, ih v]

/-- Under Vertical Expansion with vanishing expanded-to-secret hidden cross-weights, the stego
network's output decomposes additively into the secret network's realization plus the linear
contribution of the expanded neurons in the final hidden layer. -/
theorem realize_vertical_decoupled {L : ℕ} {A S : MLPSpec K (L + 1)}
    (k : CardanKey A S) (hv : k.IsVertical) {θ : A.Parameters} {φ : S.Parameters}
    (hrec : k.recoverParams φ = θ)
    (hdecouple : ∀ (i : Fin L) (o : Fin (A.width i.castSucc.succ))
      (j : Fin (S.width i.castSucc.castSucc)),
      k.mask i.castSucc.castSucc j = false →
      (φ i.castSucc).1 (k.verticalNeuronEmb hv i.castSucc.succ o) j = 0)
    (x : Fin (A.width 0) → K) (o : Fin (A.width (Fin.last (L + 1)))) :
    S.realize φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
        (k.verticalNeuronEmb hv (Fin.last (L + 1)) o) =
      A.realize θ x o +
        ∑ j ∈ Finset.univ.filter (fun j ↦ k.mask (Fin.last L).castSucc j = false),
          (φ (Fin.last L)).1 (k.verticalNeuronEmb hv (Fin.last (L + 1)) o) j *
            S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
              (Fin.last L).castSucc j := by
  rw [S.realize_succ, A.realize_succ, Pi.add_apply, Pi.add_apply]
  have hbias : (φ (Fin.last L)).2 (k.verticalNeuronEmb hv (Fin.last (L + 1)) o) =
      (θ (Fin.last L)).2 o := by
    rw [← hrec]
    exact (recoverParams_vertical_snd k hv φ (Fin.last L) o).symm
  rw [hbias]
  simp only [mulVec, dotProduct]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (S.width (Fin.last L).castSucc))))
    (p := fun j ↦ k.mask (Fin.last L).castSucc j = true)
    (f := fun j ↦
      (φ (Fin.last L)).1 (k.verticalNeuronEmb hv (Fin.last (L + 1)) o) j *
        S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
          (Fin.last L).castSucc j)
  rw [← hsplit]
  have hnot_eq :
      Finset.univ.filter (fun j ↦ ¬ k.mask (Fin.last L).castSucc j = true) =
        Finset.univ.filter (fun j ↦ k.mask (Fin.last L).castSucc j = false) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases k.mask (Fin.last L).castSucc j <;> simp
  rw [hnot_eq]
  have hsec :
      Finset.univ.filter (fun j ↦ k.mask (Fin.last L).castSucc j = true) =
        Finset.univ.map (k.verticalNeuronEmb hv (Fin.last L).castSucc).toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding]
    exact (k.mem_range_verticalNeuronEmb_iff hv (Fin.last L).castSucc j).symm
  rw [hsec, Finset.sum_map]
  simp only [RelEmbedding.coe_toEmbedding]
  have hsum_sec :
      ∑ v : Fin (A.width (Fin.last L).castSucc),
          (φ (Fin.last L)).1 (k.verticalNeuronEmb hv (Fin.last (L + 1)) o)
            (k.verticalNeuronEmb hv (Fin.last L).castSucc v) *
          S.evalPrefix φ (x ∘ Fin.cast (k.io_widths_eq_of_isVertical hv).1)
            (Fin.last L).castSucc (k.verticalNeuronEmb hv (Fin.last L).castSucc v) =
        ∑ v : Fin (A.width (Fin.last L).castSucc),
          (θ (Fin.last L)).1 o v * A.evalPrefix θ x (Fin.last L).castSucc v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hw : (φ (Fin.last L)).1 (k.verticalNeuronEmb hv (Fin.last (L + 1)) o)
        (k.verticalNeuronEmb hv (Fin.last L).castSucc v) = (θ (Fin.last L)).1 o v := by
      rw [← hrec]
      exact (recoverParams_vertical_fst k hv φ (Fin.last L) o v).symm
    rw [hw, evalPrefix_vertical_decoupled k hv hrec hdecouple x (Fin.last L) v]
  rw [hsum_sec, add_right_comm]

end FunctionalDecomposition

end Papers.arxiv_2312_04743
