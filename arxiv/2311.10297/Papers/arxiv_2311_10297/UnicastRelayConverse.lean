module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10297.ConditionalShearerHan
public import Papers.arxiv_2311_10297.SystematicMDS

import Mathlib.Tactic.FinCases

/-!
# Operational Unicast Relay Network Model and Information-Theoretic Converses

Operational $c$-layer unicast relay network coding model (passive and adaptive+active attacks, with
and without intermediate randomness) and converse proofs for Theorem 2 (`\Label{TT3}`,
`\Label{Cap-1}`, `\Label{Cap-2}`) in Section 10 of Masahito Hayashi, *"Secure network coding with
adaptive and active attack"* (`arXiv:2311.10297v1`, lines 798–946), proved under standard Lean
axioms using Lemma 4 (`\Label{LH10}`) from `ConditionalShearerHan.lean`.

## Formalization Notes
None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2311_10297

/-! ### 1. Unicast relay network parameters and closed-form capacity formulas -/

/-- A $c$-layer unicast relay network with per-edge alphabet size $q \ge 2$, positive layer edge
counts $k_j$, and wiretapped edge counts $r_j \le k_j$. -/
structure UnicastRelayNetwork (c : ℕ) where
  /-- Per-edge alphabet cardinality $q \ge 2$. -/ q : ℕ
  hq : 2 ≤ q
  /-- Parallel edge count $k_j$ at layer $j$. -/ k : Fin c → ℕ
  /-- Wiretapped edge count $r_j$ at layer $j$. -/ r : Fin c → ℕ
  r_le_k : ∀ j : Fin c, r j ≤ k j
  k_pos : ∀ j : Fin c, 0 < k j

namespace UnicastRelayNetwork

variable {c : ℕ} (N : UnicastRelayNetwork c)

theorem log2_q_pos : 0 < Real.log (N.q : ℝ) / Real.log 2 :=
  div_pos (Real.log_pos (by exact_mod_cast (by have := N.hq; omega : 1 < N.q)))
    (Real.log_pos (by norm_num))
/-- Layer-$j$ secrecy rate bound $\log_2 q \cdot (k_j - r_j)$ with intermediate randomness. -/
def layerRate1 (j : Fin c) : ℝ := (Real.log (N.q : ℝ) / Real.log 2) * ((N.k j - N.r j : ℕ) : ℝ)
lemma layerRate1_def (j : Fin c) :
    N.layerRate1 j = (Real.log (N.q : ℝ) / Real.log 2) * ((N.k j - N.r j : ℕ) : ℝ) := by rfl
/-- Downstream survival factor $\frac{k_m - r_m}{k_m} \in [0, 1]$ at layer $m$. -/
def layerFactor (m : Fin c) : ℝ := ((N.k m - N.r m : ℕ) : ℝ) / (N.k m : ℝ)
lemma layerFactor_def (m : Fin c) :
    N.layerFactor m = ((N.k m - N.r m : ℕ) : ℝ) / (N.k m : ℝ) := by rfl
theorem layerFactor_nonneg (m) : 0 ≤ N.layerFactor m := by rw [layerFactor_def]; positivity
theorem layerFactor_le_one (m : Fin c) : N.layerFactor m ≤ 1 := by
  rw [layerFactor_def, div_le_one (Nat.cast_pos.mpr (N.k_pos m))]
  exact_mod_cast Nat.sub_le (N.k m) (N.r m)
/-- Layer-$j$ rate bound $\log_2 q \cdot (k_j - r_j) \prod_{m > j} \frac{k_m - r_m}{k_m}$. -/
def layerRate2 (j : Fin c) : ℝ :=
  N.layerRate1 j * ∏ m ∈ Finset.univ.filter (fun m : Fin c ↦ j < m), N.layerFactor m
lemma layerRate2_def (j : Fin c) : N.layerRate2 j =
    N.layerRate1 j * ∏ m ∈ Finset.univ.filter (fun m : Fin c ↦ j < m), N.layerFactor m := by rfl
/-- Closed-form capacity formula $C_1 = \min_j \log_2 q \cdot (k_j - r_j)$. -/
def capacityFormula1 [NeZero c] : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty N.layerRate1
lemma capacityFormula1_def [NeZero c] :
    N.capacityFormula1 = Finset.inf' Finset.univ Finset.univ_nonempty N.layerRate1 := by rfl
/-- Closed-form capacity formula $C_2 = \min_j \log_2 q \cdot (k_j - r_j)
\prod_{m > j} \frac{k_m - r_m}{k_m}$. -/
def capacityFormula2 [NeZero c] : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty N.layerRate2
lemma capacityFormula2_def [NeZero c] :
    N.capacityFormula2 = Finset.inf' Finset.univ Finset.univ_nonempty N.layerRate2 := by rfl
theorem layerRate1_nonneg (j) : 0 ≤ N.layerRate1 j :=
  mul_nonneg N.log2_q_pos.le (Nat.cast_nonneg _)
theorem layerRate2_nonneg (j) : 0 ≤ N.layerRate2 j :=
  mul_nonneg (N.layerRate1_nonneg j) (Finset.prod_nonneg fun m _ ↦ N.layerFactor_nonneg m)
theorem capacityFormula1_le_layerRate1 [NeZero c] (j) : N.capacityFormula1 ≤ N.layerRate1 j :=
  Finset.inf'_le N.layerRate1 (Finset.mem_univ j)
theorem capacityFormula2_le_layerRate2 [NeZero c] (j) : N.capacityFormula2 ≤ N.layerRate2 j :=
  Finset.inf'_le N.layerRate2 (Finset.mem_univ j)
theorem capacityFormula1_nonneg [NeZero c] : 0 ≤ N.capacityFormula1 :=
  (Finset.le_inf'_iff _ _).mpr fun j _ ↦ N.layerRate1_nonneg j
theorem capacityFormula2_nonneg [NeZero c] : 0 ≤ N.capacityFormula2 :=
  (Finset.le_inf'_iff _ _).mpr fun j _ ↦ N.layerRate2_nonneg j
theorem layerRate2_le_layerRate1 (j) : N.layerRate2 j ≤ N.layerRate1 j :=
  mul_le_of_le_one_right (N.layerRate1_nonneg j)
    (Finset.prod_le_one₀ (fun m _ ↦ N.layerFactor_nonneg m) (fun m _ ↦ N.layerFactor_le_one m))
theorem capacityFormula2_le_capacityFormula1 [NeZero c] :
    N.capacityFormula2 ≤ N.capacityFormula1 :=
  (Finset.le_inf'_iff _ _).mpr fun j _ ↦
    (N.capacityFormula2_le_layerRate2 j).trans (N.layerRate2_le_layerRate1 j)
theorem capacityFormula2_eq_capacityFormula1_of_downstream_zero [NeZero c]
    (hr0 : ∀ m : Fin c, 0 < m.val → N.r m = 0) : N.capacityFormula2 = N.capacityFormula1 := by
  suffices h : N.layerRate2 = N.layerRate1 by rw [capacityFormula2_def, capacityFormula1_def, h]
  funext j; rw [layerRate2_def, Finset.prod_eq_one fun m hm ↦ ?_, mul_one]
  have hm_pos : 0 < m.val := lt_of_le_of_lt (Nat.zero_le j.val) (Finset.mem_filter.mp hm).2
  rw [layerFactor_def, hr0 m hm_pos, Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr (N.k_pos m).ne')]
theorem capacityFormula2_eq_capacityFormula1_of_one (N : UnicastRelayNetwork 1) :
    N.capacityFormula2 = N.capacityFormula1 :=
  N.capacityFormula2_eq_capacityFormula1_of_downstream_zero fun m hm ↦ by omega
/-- Strict capacity separation witness ($C_2 = 1/2 < 1 = C_1$) on a two-layer network. -/
theorem exists_unicastRelayNetwork_capacityFormula2_lt_capacityFormula1 :
    ∃ N : UnicastRelayNetwork 2,
      N.capacityFormula2 = 1 / 2 ∧ N.capacityFormula1 = 1 ∧
        N.capacityFormula2 < N.capacityFormula1 := by
  let N : UnicastRelayNetwork 2 :=
    ⟨2, le_rfl, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ by decide, fun _ ↦ by decide⟩
  have hr1 : ∀ j : Fin 2, N.layerRate1 j = 1 := fun j ↦ by
    rw [layerRate1_def]; dsimp only [N]
    rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']; norm_num
  have hr20 : N.layerRate2 0 = 1 / 2 := by
    rw [layerRate2_def, hr1 0, one_mul,
      show Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} by decide,
      Finset.prod_singleton, layerFactor_def]; norm_num [N]
  have hC1 : N.capacityFormula1 = 1 := le_antisymm
    (by linarith [N.capacityFormula1_le_layerRate1 0, hr1 0])
    ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by rw [hr1 j])
  have hC2 : N.capacityFormula2 = 1 / 2 := le_antisymm
    (by linarith [N.capacityFormula2_le_layerRate2 0, hr20])
    ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by
      fin_cases j; · exact hr20 ▸ le_rfl
      · change 1 / 2 ≤ N.layerRate2 1; rw [layerRate2_def, hr1 1,
          show Finset.univ.filter (fun m : Fin 2 ↦ (1 : Fin 2) < m) = ∅ by decide,
          Finset.prod_empty, mul_one]; norm_num)
  exact ⟨N, hC2, hC1, by linarith⟩

end UnicastRelayNetwork

/-! ### 2. Operational unicast relay codes and adaptive+active attacks -/

/-- Operational $n$-shot network code over `N` and alphabet `A`. -/
structure UnicastRelayCode {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) (A : Type) (n : ℕ) where
  /-- Message alphabet. -/ Msg : Type
  /-- Finiteness of `Msg`. -/ fintypeMsg : Fintype Msg
  nonemptyMsg : Nonempty Msg
  /-- Local randomness alphabet at node `j`. -/ NodeRand : Fin c → Type
  /-- Finiteness of `NodeRand j`. -/ fintypeNodeRand : ∀ j : Fin c, Fintype (NodeRand j)
  nonemptyNodeRand : ∀ j : Fin c, Nonempty (NodeRand j)
  /-- Message PMF. -/ msgPMF : PMF Msg
  /-- Independent local randomness PMF at node `j`. -/ randPMF : ∀ j : Fin c, PMF (NodeRand j)
  /-- Source encoder. -/ srcEnc : Msg → NodeRand 0 → (Fin (N.k 0) → Fin n → A)
  /-- Intermediate encoder at node `j`. -/ relayEnc : (j : Fin c) → (0 < j.val) →
    (Fin (N.k ⟨j.val - 1, by omega⟩) → Fin n → A) → NodeRand j → (Fin (N.k j) → Fin n → A)
  /-- Terminal decoder. -/
  dec : (Fin (N.k ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) → Fin n → A) → Msg
/-- Adaptive and active eavesdropper attack on `N` over alphabet `A` and blocklength `n`. -/
structure UnicastAdaptiveActiveAttack {c : ℕ} (N : UnicastRelayNetwork c) (A : Type) (n : ℕ) where
  /-- Causal wiretapped edge selection at layer `j`. -/ select (j : Fin c) :
    ((i : Fin c) → i < j → (Fin (N.r i) → Fin n → A)) → (Fin (N.r j) → Fin (N.k j))
  select_inj : ∀ j h, Function.Injective (select j h)
  /-- Causal active modification at layer `j`. -/ modify (j : Fin c) :
    ((i : Fin c) → i < j → (Fin (N.r i) → Fin n → A)) →
      (Fin (N.r j) → Fin n → A) → (Fin (N.r j) → Fin n → A)

private lemma sum_pmf_eq_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  simpa [tsum_fintype] using PMF.tsum_coe p
private lemma dmeas {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {f : α → β} : Measurable f := Measurable.of_discrete
private lemma daem {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {f : α → β} : AEMeasurable f P := dmeas.aemeasurable

namespace UnicastRelayCode
variable {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {A : Type} {n : ℕ}
variable (C : UnicastRelayCode N A n)

/-- Joint sample space $\mathcal{M} \times \prod_{j=0}^{c-1} \mathcal{R}_j$. -/
abbrev SampleSpace : Type := C.Msg × (∀ j : Fin c, C.NodeRand j)
/-- Message random variable on `C.SampleSpace`. -/
def msgRV (ω : C.SampleSpace) : C.Msg := ω.1
lemma msgRV_def : C.msgRV = Prod.fst := by rfl
@[simp] lemma msgRV_apply (ω : C.SampleSpace) : C.msgRV ω = ω.1 := by rfl
/-- Product PMF of independent message and node randomness variables. -/
def jointPMF : PMF C.SampleSpace :=
  let _ := C.fintypeMsg; let _ := C.fintypeNodeRand
  PMF.ofFintype (fun ω : C.SampleSpace ↦ C.msgPMF ω.1 * ∏ j : Fin c, C.randPMF j (ω.2 j)) <| by
    rw [Fintype.sum_prod_type]
    have hr : ∑ r : ∀ j : Fin c, C.NodeRand j, ∏ j : Fin c, C.randPMF j (r j) = 1 := by
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ ↦ sum_pmf_eq_one (C.randPMF j)
    simp_rw [← Finset.mul_sum, hr, mul_one]; exact sum_pmf_eq_one C.msgPMF
@[simp] lemma jointPMF_apply (ω : C.SampleSpace) :
    C.jointPMF ω = C.msgPMF ω.1 * ∏ j : Fin c, C.randPMF j (ω.2 j) := by
  let _ := C.fintypeMsg; let _ := C.fintypeNodeRand; exact PMF.ofFintype_apply _ ω
/-- Probability measure induced by `C.jointPMF` on `C.SampleSpace` with discrete σ-algebra `⊤`. -/
def measure : @Measure C.SampleSpace ⊤ :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; C.jointPMF.toMeasure
lemma measure_def : C.measure = @PMF.toMeasure C.SampleSpace ⊤ C.jointPMF := by rfl
theorem isProbabilityMeasure_measure : @IsProbabilityMeasure C.SampleSpace ⊤ C.measure :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; PMF.toMeasure.isProbabilityMeasure C.jointPMF

private def layerSignalAux (m : C.Msg) (r : ∀ j, C.NodeRand j) :
    (k : ℕ) → (hk : k < c) → (Fin (N.k ⟨k, hk⟩) → Fin n → A)
  | 0, hk => C.srcEnc m (r ⟨0, hk⟩)
  | k + 1, hk => C.relayEnc ⟨k + 1, hk⟩ (Nat.succ_pos k)
      (layerSignalAux m r k (Nat.lt_of_succ_lt hk)) (r ⟨k + 1, hk⟩)
/-- Passive execution signal $Y_j$ on layer $j \in \mathrm{Fin}\,c$. -/
def layerSignal (m : C.Msg) (r : ∀ j, C.NodeRand j) (j : Fin c) : Fin (N.k j) → Fin n → A :=
  C.layerSignalAux m r j.val j.isLt
@[simp] lemma layerSignal_zero (m : C.Msg) (r : ∀ j, C.NodeRand j) :
    C.layerSignal m r 0 = C.srcEnc m (r 0) := by rfl
lemma layerSignal_succ (m : C.Msg) (r : ∀ j, C.NodeRand j) {k : ℕ} (hk : k + 1 < c) :
    C.layerSignal m r ⟨k + 1, hk⟩ = C.relayEnc ⟨k + 1, hk⟩ (Nat.succ_pos k)
      (C.layerSignal m r ⟨k, Nat.lt_of_succ_lt hk⟩) (r ⟨k + 1, hk⟩) := by rfl
lemma layerSignal_of_pos (m : C.Msg) (r : ∀ j, C.NodeRand j) (j : Fin c) (hj : 0 < j.val) :
    C.layerSignal m r j = C.relayEnc j hj (C.layerSignal m r ⟨j.val - 1, by omega⟩) (r j) := by
  rcases j with ⟨_ | k, hk⟩ <;> [exact absurd hj (Nat.not_lt_zero 0); rfl]
theorem layerSignal_eq_of_le (m : C.Msg) {r₁ r₂ : ∀ j, C.NodeRand j} (j : Fin c)
    (h : ∀ i : Fin c, i ≤ j → r₁ i = r₂ i) : C.layerSignal m r₁ j = C.layerSignal m r₂ j := by
  rcases j with ⟨k, hk⟩; induction k with
  | zero => change C.srcEnc m (r₁ 0) = C.srcEnc m (r₂ 0); rw [h 0 le_rfl]
  | succ k ih => rw [C.layerSignal_succ, C.layerSignal_succ,
      ih (Nat.lt_of_succ_lt hk) fun i hi ↦ h i (le_trans hi (Nat.le_succ k)), h ⟨k + 1, hk⟩ le_rfl]

private def attackPair (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg)
    (r : ∀ j, C.NodeRand j) (j : Fin c) :
    (Fin (N.r j) → Fin n → A) × (Fin (N.k j) → Fin n → A) :=
  let raw : Fin (N.k j) → Fin n → A :=
    if hj : 0 < j.val then C.relayEnc j hj (attackPair atk m r ⟨j.val - 1, by omega⟩).2 (r j)
    else (Fin.ext (by simp [Nat.eq_zero_of_not_pos hj]) : j = 0) ▸ C.srcEnc m (r 0)
  let prevObs : (i : Fin c) → i < j → (Fin (N.r i) → Fin n → A) :=
    fun i _ ↦ (attackPair atk m r i).1
  let s := atk.select j prevObs
  let obs : Fin (N.r j) → Fin n → A := fun u ↦ raw (s u)
  (obs, fun e ↦ if h : ∃ u, s u = e then atk.modify j prevObs obs h.choose else raw e)
termination_by j.val
/-- Eve's observed symbols at layer `j` under an adaptive+active attack `atk`. -/
def attackObs (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg) (r : ∀ j, C.NodeRand j)
    (j : Fin c) : Fin (N.r j) → Fin n → A := (C.attackPair atk m r j).1
/-- Delivered edge symbols entering node `j + 1` after Eve's active modification at layer `j`. -/
def attackDelivered (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg) (r : ∀ j, C.NodeRand j)
    (j : Fin c) : Fin (N.k j) → Fin n → A := (C.attackPair atk m r j).2
lemma attackObs_zero (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg)
    (r : ∀ j, C.NodeRand j) : C.attackObs atk m r 0 =
      fun u ↦ C.srcEnc m (r 0) (atk.select 0 (fun i _ ↦ C.attackObs atk m r i) u) := by
  dsimp only [attackObs]; rw [attackPair]; simp
lemma attackObs_succ (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg)
    (r : ∀ j, C.NodeRand j) {k : ℕ} (hk : k + 1 < c) : C.attackObs atk m r ⟨k + 1, hk⟩ =
      fun u ↦ C.relayEnc ⟨k + 1, hk⟩ (Nat.succ_pos k)
        (C.attackDelivered atk m r ⟨k, Nat.lt_of_succ_lt hk⟩) (r ⟨k + 1, hk⟩)
        (atk.select ⟨k + 1, hk⟩ (fun i _ ↦ C.attackObs atk m r i) u) := by
  dsimp only [attackObs]; rw [attackPair]; simp [attackDelivered]
lemma attackDelivered_zero (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg)
    (r : ∀ j, C.NodeRand j) (e : Fin (N.k 0)) : C.attackDelivered atk m r 0 e =
      let prevObs := fun i (_ : i < (0 : Fin c)) ↦ C.attackObs atk m r i
      if h : ∃ u, atk.select 0 prevObs u = e then
        atk.modify 0 prevObs (C.attackObs atk m r 0) h.choose
      else C.srcEnc m (r 0) e := by
  dsimp only; rw [C.attackObs_zero]; dsimp only [attackDelivered]; rw [attackPair]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]; rfl
lemma attackDelivered_succ (atk : UnicastAdaptiveActiveAttack N A n) (m : C.Msg)
    (r : ∀ j, C.NodeRand j) {k : ℕ} (hk : k + 1 < c) (e : Fin (N.k ⟨k + 1, hk⟩)) :
    C.attackDelivered atk m r ⟨k + 1, hk⟩ e =
      let j : Fin c := ⟨k + 1, hk⟩; let prevObs := fun i (_ : i < j) ↦ C.attackObs atk m r i
      if h : ∃ u, atk.select j prevObs u = e then
        atk.modify j prevObs (C.attackObs atk m r j) h.choose
      else C.relayEnc j (Nat.succ_pos k)
        (C.attackDelivered atk m r ⟨k, Nat.lt_of_succ_lt hk⟩) (r j) e := by
  dsimp only; rw [C.attackObs_succ atk m r hk]; dsimp only [attackDelivered]; rw [attackPair]
  simp only [Nat.succ_pos, ↓reduceDIte]; rfl

/-- Zero-error correctness of a unicast relay code when no active modification occurs. -/
def IsCorrect : Prop :=
  ∀ ω : C.SampleSpace, C.jointPMF ω ≠ 0 →
    C.dec (C.layerSignal ω.1 ω.2 ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) = ω.1
lemma isCorrect_iff : C.IsCorrect ↔ ∀ ω : C.SampleSpace, C.jointPMF ω ≠ 0 →
    C.dec (C.layerSignal ω.1 ω.2 ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) = ω.1 := Iff.rfl
/-- Absence of random number generation at all intermediate nodes (`0 < j.val`). -/
def NoIntermediateRand : Prop := ∀ j : Fin c, 0 < j.val → Subsingleton (C.NodeRand j)
lemma noIntermediateRand_iff :
    C.NoIntermediateRand ↔ ∀ j : Fin c, 0 < j.val → Subsingleton (C.NodeRand j) := Iff.rfl
/-- Perfect secrecy against any static passive eavesdropper tapping `N.r j` edges per layer. -/
def IsPassiveSecret [Fintype A] : Prop :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  ∀ (S : ∀ j : Fin c, Finset (Fin (N.k j))), (∀ j, (S j).card = N.r j) →
    condEntropyRVReal C.msgRV (fun ω j (e : ↥(S j)) ↦ C.layerSignal ω.1 ω.2 j e.1) C.measure =
      shannonEntropyRVReal C.msgRV C.measure
lemma isPassiveSecret_iff [Fintype A] : C.IsPassiveSecret ↔
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
    let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
    ∀ (S : ∀ j : Fin c, Finset (Fin (N.k j))), (∀ j, (S j).card = N.r j) →
      condEntropyRVReal C.msgRV (fun ω j (e : ↥(S j)) ↦ C.layerSignal ω.1 ω.2 j e.1) C.measure =
        shannonEntropyRVReal C.msgRV C.measure := Iff.rfl
/-- Perfect secrecy against every adaptive and active eavesdropper `atk`. -/
def IsAdaptiveActiveSecret [Fintype A] : Prop :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  ∀ atk : UnicastAdaptiveActiveAttack N A n,
    condEntropyRVReal C.msgRV (fun ω j ↦ C.attackObs atk ω.1 ω.2 j) C.measure =
      shannonEntropyRVReal C.msgRV C.measure
lemma isAdaptiveActiveSecret_iff [Fintype A] : C.IsAdaptiveActiveSecret ↔
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
    let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
    ∀ atk : UnicastAdaptiveActiveAttack N A n,
      condEntropyRVReal C.msgRV (fun ω j ↦ C.attackObs atk ω.1 ω.2 j) C.measure =
        shannonEntropyRVReal C.msgRV C.measure := Iff.rfl
/-- Transmission rate (in bits per channel use) of an $n$-shot unicast relay code. -/
def rate : ℝ :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤
  (shannonEntropyRVReal C.msgRV C.measure / Real.log 2) / (n : ℝ)
lemma rate_def : C.rate = let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
    let _ : MeasurableSpace C.Msg := ⊤
    (shannonEntropyRVReal C.msgRV C.measure / Real.log 2) / (n : ℝ) := by rfl

/-- Adaptive+active secrecy implies passive secrecy against every static wiretap pattern. -/
theorem isPassiveSecret_of_isAdaptiveActiveSecret [Fintype A] {C : UnicastRelayCode N A n}
    (hsec : C.IsAdaptiveActiveSecret) : C.IsPassiveSecret := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  intro S hS
  let eqv : ∀ j : Fin c, Fin (N.r j) ≃ ↥(S j) :=
    fun j ↦ (Fintype.equivFinOfCardEq (by simp [hS j])).symm
  let atk : UnicastAdaptiveActiveAttack N A n :=
    { select := fun j _ u ↦ (eqv j u).1, modify := fun _ _ obs ↦ obs
      select_inj := fun j _ ↦ Subtype.val_injective.comp (eqv j).injective }
  have hdeliv : ∀ m r (j : Fin c), C.attackDelivered atk m r j = C.layerSignal m r j := by
    intro m r ⟨k, hk⟩; induction k with
    | zero =>
        ext e t; change C.attackDelivered atk m r 0 e t = C.layerSignal m r 0 e t
        rw [C.attackDelivered_zero atk m r e, C.layerSignal_zero]; dsimp only [atk]
        split_ifs with h
        · rw [C.attackObs_zero]; dsimp only [atk]; rw [h.choose_spec]
        · rfl
    | succ k ih =>
        ext e t; rw [C.attackDelivered_succ atk m r hk e, C.layerSignal_succ]; dsimp only [atk]
        split_ifs with h
        · rw [C.attackObs_succ atk m r hk]; dsimp only [atk]
          rw [ih (Nat.lt_of_succ_lt hk), h.choose_spec]
        · rw [ih (Nat.lt_of_succ_lt hk)]
  have hobs : ∀ m r (j : Fin c) u, C.attackObs atk m r j u = C.layerSignal m r j (eqv j u).1 := by
    rintro m r ⟨_ | k, hk⟩ u
    · change C.attackObs atk m r 0 u = C.layerSignal m r 0 (eqv 0 u).1
      rw [C.attackObs_zero, C.layerSignal_zero]
    · rw [C.attackObs_succ atk m r hk, C.layerSignal_succ, hdeliv]
  let measEqv : (∀ j : Fin c, Fin (N.r j) → Fin n → A) ≃ᵐ (∀ j : Fin c, ↥(S j) → Fin n → A) :=
    { toEquiv := Equiv.piCongrRight fun j ↦ Equiv.arrowCongr (eqv j) (Equiv.refl _)
      measurable_toFun := dmeas, measurable_invFun := dmeas }
  rw [show (fun (ω : C.SampleSpace) j (e : ↥(S j)) ↦ C.layerSignal ω.1 ω.2 j e.1) =
        measEqv ∘ fun (ω : C.SampleSpace) j ↦ C.attackObs atk ω.1 ω.2 j from
      funext fun ω ↦ funext fun j ↦ funext fun e ↦ by
        change C.layerSignal ω.1 ω.2 j e.1 = C.attackObs atk ω.1 ω.2 j ((eqv j).symm e)
        rw [hobs, Equiv.apply_symm_apply],
    condEntropyRVReal_comp_equiv_right measEqv daem daem]; exact hsec atk
end UnicastRelayCode

section OperationalCapacities
variable {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) (A : Type) [Fintype A]
/-- Achievable rates under adaptive+active attacks with intermediate randomness ($C_1$). -/
@[expose] def achievableRates1 : Set ℝ :=
  {R | ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
    C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ R = C.rate}
theorem mem_achievableRates1 {R : ℝ} : R ∈ achievableRates1 N A ↔
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ R = C.rate := Iff.rfl
/-- Achievable rates under passive attacks with intermediate randomness ($C_1^{\mathrm{pas}}$). -/
@[expose] def achievableRates1Passive : Set ℝ :=
  {R | ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
    C.IsCorrect ∧ C.IsPassiveSecret ∧ R = C.rate}
theorem mem_achievableRates1Passive {R : ℝ} : R ∈ achievableRates1Passive N A ↔
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.IsCorrect ∧ C.IsPassiveSecret ∧ R = C.rate := Iff.rfl
/-- Achievable rates under adaptive+active attacks without intermediate randomness ($C_2$). -/
@[expose] def achievableRates2 : Set ℝ :=
  {R | ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
    C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ R = C.rate}
theorem mem_achievableRates2 {R : ℝ} : R ∈ achievableRates2 N A ↔
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ R = C.rate := Iff.rfl
/-- Achievable rates under passive attacks without intermediate randomness. -/
@[expose] def achievableRates2Passive : Set ℝ :=
  {R | ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
    C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsPassiveSecret ∧ R = C.rate}
theorem mem_achievableRates2Passive {R : ℝ} : R ∈ achievableRates2Passive N A ↔
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsPassiveSecret ∧ R = C.rate := Iff.rfl
/-- Operational capacity $C_1$ (with intermediate randomness, adaptive+active attacks). -/
def unicastCapacity1 : ℝ := sSup (achievableRates1 N A)
lemma unicastCapacity1_def : unicastCapacity1 N A = sSup (achievableRates1 N A) := by rfl
/-- Operational passive capacity $C_1^{\mathrm{pas}}$ (with intermediate randomness). -/
def unicastCapacity1Passive : ℝ := sSup (achievableRates1Passive N A)
lemma unicastCapacity1Passive_def :
    unicastCapacity1Passive N A = sSup (achievableRates1Passive N A) := by rfl
/-- Operational capacity $C_2$ (without intermediate randomness, adaptive+active attacks). -/
def unicastCapacity2 : ℝ := sSup (achievableRates2 N A)
lemma unicastCapacity2_def : unicastCapacity2 N A = sSup (achievableRates2 N A) := by rfl
/-- Operational passive capacity $C_2^{\mathrm{pas}}$ (without intermediate randomness). -/
def unicastCapacity2Passive : ℝ := sSup (achievableRates2Passive N A)
lemma unicastCapacity2Passive_def :
    unicastCapacity2Passive N A = sSup (achievableRates2Passive N A) := by rfl
/-- Zero rate is achievable without intermediate randomness under adaptive+active attacks. -/
theorem zero_mem_achievableRates2 [Nonempty A] : (0 : ℝ) ∈ achievableRates2 N A := by
  let a₀ : A := Classical.arbitrary A
  let C : UnicastRelayCode N A 1 :=
    ⟨Unit, inferInstance, inferInstance, fun _ ↦ Unit, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      PMF.pure (), fun _ ↦ PMF.pure (), fun _ _ _ _ ↦ a₀, fun _ _ _ _ _ _ ↦ a₀, fun _ ↦ ()⟩
  have hconst : C.msgRV = fun _ : C.SampleSpace ↦ () := funext fun _ ↦ rfl
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  have _ := C.isProbabilityMeasure_measure
  refine ⟨1, Nat.one_pos, C, fun _ _ ↦ inferInstance, fun _ _ ↦ rfl, fun _ ↦ ?_, ?_⟩
  · rw [hconst, condEntropyRVReal_const_left () daem, shannonEntropyRVReal_const]
  · rw [UnicastRelayCode.rate_def]; dsimp only; rw [hconst, shannonEntropyRVReal_const]; norm_num
theorem achievableRates2_subset_achievableRates2Passive :
    achievableRates2 N A ⊆ achievableRates2Passive N A := fun _ ⟨n, hn, C, hno, hc, hs, hr⟩ ↦
  ⟨n, hn, C, hno, hc, C.isPassiveSecret_of_isAdaptiveActiveSecret hs, hr⟩
theorem achievableRates2_subset_achievableRates1 :
    achievableRates2 N A ⊆ achievableRates1 N A := fun _ ⟨n, hn, C, _, hc, hs, hr⟩ ↦
  ⟨n, hn, C, hc, hs, hr⟩
theorem achievableRates1_subset_achievableRates1Passive :
    achievableRates1 N A ⊆ achievableRates1Passive N A := fun _ ⟨n, hn, C, hc, hs, hr⟩ ↦
  ⟨n, hn, C, hc, C.isPassiveSecret_of_isAdaptiveActiveSecret hs, hr⟩
end OperationalCapacities

/-! ### 3. Genuine operational converses for $C_1$ and $C_2$ -/

private lemma exists_wiretap_family {c : ℕ} (N : UnicastRelayNetwork c) :
    ∃ S : ∀ j : Fin c, Finset (Fin (N.k j)), ∀ j, (S j).card = N.r j :=
  Classical.axiomOfChoice fun j ↦
    let ⟨S, _, hc⟩ := Finset.exists_subset_card_eq
      (show N.r j ≤ (Finset.univ : Finset (Fin (N.k j))).card by simpa using N.r_le_k j)
    ⟨S, hc⟩

section OperationalConverses

variable {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {A : Type} {n : ℕ}

private lemma condEntropyRVReal_congr_ae_left {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    {U U' : Ω → α} {W : Ω → β} {P : Measure Ω} (h : U =ᵐ[P] U') :
    condEntropyRVReal U W P = condEntropyRVReal U' W P := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def]; congr 1
  exact Measure.map_congr (by filter_upwards [h] with ω hω; rw [hω])
private lemma ae_eq_of_jointPMF_ne_zero (C : UnicastRelayCode N A n) {α : Type*}
    {f g : C.SampleSpace → α} (h : ∀ ω, C.jointPMF ω ≠ 0 → f ω = g ω) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; f =ᵐ[C.measure] g := by
  let _ : MeasurableSpace C.SampleSpace := ⊤
  rw [Filter.EventuallyEq, ae_iff, UnicastRelayCode.measure_def,
    PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  exact fun ω hsupp hne ↦ hne (h ω (Function.mem_support.mp hsupp))
private lemma rate_le_of_shannonEntropy_le (hn : 0 < n) (C : UnicastRelayCode N A n) {B : ℝ}
    (h : let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
      let _ : MeasurableSpace C.Msg := ⊤
      shannonEntropyRVReal C.msgRV C.measure ≤ (n : ℝ) * B * Real.log (N.q : ℝ)) :
    C.rate ≤ (Real.log (N.q : ℝ) / Real.log 2) * B := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [UnicastRelayCode.rate_def]; dsimp only at h ⊢
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), div_le_iff₀ hlog2]
  have : (Real.log (N.q : ℝ) / Real.log 2) * B * (n : ℝ) * Real.log 2 =
      (n : ℝ) * B * Real.log (N.q : ℝ) := by field_simp [hlog2.ne']
  linarith

private lemma indepFun_prefix_suffix (C : UnicastRelayCode N A n) (j₀ : Fin c) :
    let _ : MeasurableSpace C.SampleSpace := ⊤
    let _ : MeasurableSpace (C.Msg × (∀ j : {j : Fin c // j ≤ j₀}, C.NodeRand j.1)) := ⊤
    let _ : MeasurableSpace (∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1) := ⊤
    (fun ω : C.SampleSpace ↦ (ω.1, fun j : {j : Fin c // j ≤ j₀} ↦ ω.2 j.1)) ⟂ᵢ[C.measure]
      (fun ω : C.SampleSpace ↦ fun j : {j : Fin c // j₀ < j} ↦ ω.2 j.1) := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeNodeRand
  let L := C.Msg × (∀ j : {j : Fin c // j ≤ j₀}, C.NodeRand j.1)
  let R := ∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1
  let _ : MeasurableSpace L := ⊤; let _ : MeasurableSpace R := ⊤
  have _ := C.isProbabilityMeasure_measure
  let e : C.SampleSpace ≃ L × R :=
    { toFun := fun ω ↦ ((ω.1, fun j ↦ ω.2 j.1), fun j ↦ ω.2 j.1)
      invFun := fun p ↦ (p.1.1, fun j ↦
        if h : j ≤ j₀ then p.1.2 ⟨j, h⟩ else p.2 ⟨j, lt_of_not_ge h⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by dsimp; split_ifs <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext
        (Prod.ext rfl (funext fun ⟨_, hj⟩ ↦ by simp [hj]))
        (funext fun ⟨_, hj⟩ ↦ by simp [not_le.mpr hj]) }
  let pL : PMF L := PMF.ofFintype
    (fun l : L ↦ C.msgPMF l.1 * ∏ j : {j : Fin c // j ≤ j₀}, C.randPMF j.1 (l.2 j)) <| by
      rw [Fintype.sum_prod_type]
      have h1 : ∑ rL : ∀ j : {j : Fin c // j ≤ j₀}, C.NodeRand j.1,
          ∏ j : {j : Fin c // j ≤ j₀}, C.randPMF j.1 (rL j) = 1 := by
        rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ ↦ sum_pmf_eq_one (C.randPMF j.1)
      simp_rw [← Finset.mul_sum, h1, mul_one]; exact sum_pmf_eq_one C.msgPMF
  let pR : PMF R := PMF.ofFintype (fun r : R ↦ ∏ j : {j : Fin c // j₀ < j}, C.randPMF j.1 (r j))
    (by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ ↦ sum_pmf_eq_one (C.randPMF j.1))
  have _ := PMF.toMeasure.isProbabilityMeasure pL; have _ := PMF.toMeasure.isProbabilityMeasure pR
  have hprod : C.measure.map e = pL.toMeasure.prod pR.toMeasure :=
    Measure.ext_of_singleton fun ⟨l, r⟩ ↦ by
      rw [Measure.map_apply dmeas (measurableSet_singleton _),
        show (e : C.SampleSpace → L × R) ⁻¹' {(l, r)} = {e.symm (l, r)} by
          ext ω; simp [e.eq_symm_apply],
        UnicastRelayCode.measure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        UnicastRelayCode.jointPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp only [pL, pR, PMF.ofFintype_apply, mul_assoc]; congr 1
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin c ↦ j ≤ j₀)]; congr 1
      · exact Finset.prod_congr rfl fun ⟨_, hj⟩ _ ↦ by dsimp [e]; simp [hj]
      · exact Finset.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ not_le) (by simp)
          fun ⟨_, hj⟩ _ ↦ by dsimp [e]; simp [hj]; rfl
  rw [indepFun_iff_map_prod_eq_prod_map_map daem daem]
  change C.measure.map e = (C.measure.map (Prod.fst ∘ e)).prod (C.measure.map (Prod.snd ∘ e))
  rw [← Measure.map_map measurable_fst dmeas, ← Measure.map_map measurable_snd dmeas, hprod,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]

private def forwardFrom (C : UnicastRelayCode N A n) (j₀ : Fin c)
    (y : Fin (N.k j₀) → Fin n → A) (rgt : ∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1) :
    (k : ℕ) → (hk : k < c) → (hjk : j₀.val ≤ k) → (Fin (N.k ⟨k, hk⟩) → Fin n → A)
  | 0, hk, hjk => (Fin.ext (by dsimp only; omega) : j₀ = ⟨0, hk⟩) ▸ y
  | k + 1, hk, hjk =>
      if h : j₀.val = k + 1 then (Fin.ext h : j₀ = ⟨k + 1, hk⟩) ▸ y
      else C.relayEnc ⟨k + 1, hk⟩ (Nat.succ_pos k)
        (forwardFrom C j₀ y rgt k (Nat.lt_of_succ_lt hk) (by omega))
        (rgt ⟨⟨k + 1, hk⟩, by change j₀.val < k + 1; omega⟩)
private lemma forwardFrom_layerSignal (C : UnicastRelayCode N A n) (j₀ : Fin c)
    (m : C.Msg) (r : ∀ j, C.NodeRand j) :
    ∀ (k : ℕ) (hk : k < c) (hjk : j₀.val ≤ k),
      forwardFrom C j₀ (C.layerSignal m r j₀) (fun j ↦ r j.1) k hk hjk = C.layerSignal m r ⟨k, hk⟩
  | 0, hk, hjk => by have h0 : j₀ = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega); subst h0; rfl
  | k + 1, hk, hjk => by
      dsimp only [forwardFrom]; split_ifs with h
      · have heq : j₀ = ⟨k + 1, hk⟩ := Fin.ext h; subst heq; rfl
      · rw [forwardFrom_layerSignal C j₀ m r k (Nat.lt_of_succ_lt hk) (by omega),
          C.layerSignal_succ]

/-- Operational converse for $C_1$: every zero-error, passively secret $n$-shot code ($n > 0$)
over an alphabet of size $q$ satisfies `C.rate ≤ N.capacityFormula1`. -/
theorem rate_le_capacityFormula1_of_passiveSecret [Fintype A] (hcardA : Fintype.card A = N.q)
    (hn : 0 < n) (C : UnicastRelayCode N A n) (hcorr : C.IsCorrect) (hsec : C.IsPassiveSecret) :
    C.rate ≤ N.capacityFormula1 := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeNodeRand
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  have _ := C.isProbabilityMeasure_measure
  rw [UnicastRelayNetwork.capacityFormula1_def, Finset.le_inf'_iff]; intro j₀ _
  let _ : MeasurableSpace (C.Msg × (∀ j : {j : Fin c // j ≤ j₀}, C.NodeRand j.1)) := ⊤
  let _ : MeasurableSpace (∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1) := ⊤
  obtain ⟨S, hS⟩ := exists_wiretap_family N
  let Z₀ : C.SampleSpace → (↥(S j₀) → Fin n → A) := fun ω e ↦ C.layerSignal ω.1 ω.2 j₀ e.1
  let Rgt : C.SampleSpace → (∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1) := fun ω j ↦ ω.2 j.1
  have hsec_j₀ : condEntropyRVReal C.msgRV Z₀ C.measure = shannonEntropyRVReal C.msgRV C.measure :=
    le_antisymm (condEntropyRVReal_le_shannonEntropyRVReal (U := C.msgRV) (V := Z₀)
        (P := C.measure) daem daem)
      ((hsec S hS).symm.trans_le <| condEntropyRVReal_le_comp_right (U := C.msgRV)
        (V := fun ω j (e : ↥(S j)) ↦ C.layerSignal ω.1 ω.2 j e.1) (P := C.measure) daem daem
        (h := fun f ↦ f j₀) (measurable_pi_apply j₀))
  have hindep : (fun ω ↦ (C.msgRV ω, Z₀ ω)) ⟂ᵢ[C.measure] Rgt := by
    let extL : C.Msg × (∀ j : {j : Fin c // j ≤ j₀}, C.NodeRand j.1) → ∀ j : Fin c, C.NodeRand j :=
      fun l j ↦ if h : j ≤ j₀ then l.2 ⟨j, h⟩ else Classical.choice (C.nonemptyNodeRand j)
    rw [show (fun ω ↦ (C.msgRV ω, Z₀ ω)) =
        (fun l ↦ (l.1, fun e : ↥(S j₀) ↦ C.layerSignal l.1 (extL l) j₀ e.1)) ∘
          fun ω : C.SampleSpace ↦ (ω.1, fun j : {j : Fin c // j ≤ j₀} ↦ ω.2 j.1) from
      funext fun ω ↦ Prod.ext rfl (funext fun e ↦ congrFun (C.layerSignal_eq_of_le ω.1 j₀
        fun i hi ↦ by dsimp [extL]; simp [hi]) e.1)]
    exact (indepFun_prefix_suffix C j₀).comp dmeas measurable_id
  have hle1 : shannonEntropyRVReal C.msgRV C.measure ≤
      condEntropyRVReal (fun ω ↦ (C.layerSignal ω.1 ω.2 j₀, Rgt ω))
        (fun ω ↦ (Z₀ ω, Rgt ω)) C.measure := by
    rw [← condEntropyRVReal_eq_shannonEntropyRVReal_prod_of_indep daem daem daem hindep hsec_j₀,
      condEntropyRVReal_congr_ae_left (ae_eq_of_jointPMF_ne_zero C (g :=
        (fun p : (Fin (N.k j₀) → Fin n → A) × (∀ j : {j : Fin c // j₀ < j}, C.NodeRand j.1) ↦
          C.dec (forwardFrom C j₀ p.1 p.2 (c - 1) (Nat.sub_lt (NeZero.pos c) Nat.one_pos)
            (Nat.le_sub_one_of_lt j₀.isLt))) ∘ fun ω ↦ (C.layerSignal ω.1 ω.2 j₀, Rgt ω))
        fun ω hω ↦ by dsimp only [Function.comp_apply]
                      rw [UnicastRelayCode.msgRV_apply, forwardFrom_layerSignal, hcorr ω hω])]
    exact condEntropyRVReal_comp_le_left daem daem dmeas
  have hle23 : condEntropyRVReal (fun ω ↦ (C.layerSignal ω.1 ω.2 j₀, Rgt ω))
        (fun ω ↦ (Z₀ ω, Rgt ω)) C.measure ≤
      condEntropyRVReal (fun ω ↦ C.layerSignal ω.1 ω.2 j₀) Z₀ C.measure := by
    rw [condEntropyRVReal_prod_left daem daem daem]
    have h0 := condEntropyRVReal_comp_self (g := Prod.snd) (V := fun ω ↦ (Z₀ ω, Rgt ω))
      (P := C.measure) measurable_snd daem
    have hd := condEntropyRVReal_le_comp_right (U := fun ω ↦ C.layerSignal ω.1 ω.2 j₀)
      (V := fun ω ↦ (Rgt ω, (Z₀ ω, Rgt ω))) (P := C.measure) daem daem (h := Prod.fst ∘ Prod.snd)
      (measurable_fst.comp measurable_snd)
    dsimp only [Function.comp_def] at h0 hd; linarith
  have hle4 := condEntropyRVReal_compl_le_mul_log (P := C.measure)
    (Y := fun e ω ↦ C.layerSignal ω.1 ω.2 j₀ e) (fun _ ↦ daem) (S j₀) (hS j₀)
  rw [hcardA] at hle4; rw [UnicastRelayNetwork.layerRate1_def]
  exact rate_le_of_shannonEntropy_le hn C (by linarith)
theorem unicastCapacity1Passive_le_capacityFormula1 (N : UnicastRelayNetwork c) (A : Type)
    [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity1Passive N A ≤ N.capacityFormula1 :=
  Real.sSup_le (fun _ ⟨_, hn, C, hc, hs, hr⟩ ↦
    hr ▸ rate_le_capacityFormula1_of_passiveSecret hcardA hn C hc hs) N.capacityFormula1_nonneg
theorem unicastCapacity1_le_capacityFormula1 (N : UnicastRelayNetwork c) (A : Type) [Fintype A]
    (hcardA : Fintype.card A = N.q) : unicastCapacity1 N A ≤ N.capacityFormula1 :=
  Real.sSup_le (fun _ ⟨_, hn, C, hc, hs, hr⟩ ↦
    hr ▸ rate_le_capacityFormula1_of_passiveSecret hcardA hn C hc
      (C.isPassiveSecret_of_isAdaptiveActiveSecret hs)) N.capacityFormula1_nonneg

/-- Operational Han-inequality inductive converse for $C_2$: every zero-error, passively secret
$n$-shot code ($n > 0$) without intermediate randomness over an alphabet of size $q$ satisfies
`C.rate ≤ N.capacityFormula2`. -/
theorem rate_le_capacityFormula2_of_noIntermediateRand [Fintype A] (hcardA : Fintype.card A = N.q)
    (hn : 0 < n) (C : UnicastRelayCode N A n) (hnoRand : C.NoIntermediateRand)
    (hcorr : C.IsCorrect) (hsec : C.IsPassiveSecret) : C.rate ≤ N.capacityFormula2 := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  have _ := C.isProbabilityMeasure_measure
  rw [UnicastRelayNetwork.capacityFormula2_def, Finset.le_inf'_iff]; intro j₀ _
  let Y : ∀ j : Fin c, C.SampleSpace → Fin (N.k j) → Fin n → A := fun j ω ↦ C.layerSignal ω.1 ω.2 j
  let ZUpTo (S : ∀ i : Fin c, Finset (Fin (N.k i))) (m : ℕ) (ω : C.SampleSpace) :
      (i : {i : Fin c // j₀.val ≤ i.val ∧ i.val ≤ m}) → ↥(S i.1) → Fin n → A :=
    fun i e ↦ Y i.1 ω e.1
  have hind : ∀ (d : ℕ) (hd : j₀.val + d < c),
      ∃ S : ∀ i : Fin c, Finset (Fin (N.k i)), (∀ i, (S i).card = N.r i) ∧
        condEntropyRVReal (Y ⟨j₀.val + d, hd⟩) (ZUpTo S (j₀.val + d)) C.measure ≤
          (n : ℝ) * ((N.k j₀ - N.r j₀ : ℕ) : ℝ) * Real.log (N.q : ℝ) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin c ↦ j₀.val < i.val ∧ i.val ≤ j₀.val + d),
              N.layerFactor i := by
    intro d; induction d with
    | zero =>
        intro hd; obtain ⟨S, hS⟩ := exists_wiretap_family N; refine ⟨S, hS, ?_⟩
        rw [show Finset.univ.filter (fun i : Fin c ↦ j₀.val < i.val ∧ i.val ≤ j₀.val + 0) = ∅ by
              ext i; simp [Finset.mem_filter], Finset.prod_empty, mul_one,
          show (⟨j₀.val + 0, hd⟩ : Fin c) = j₀ from Fin.ext (Nat.add_zero j₀.val)]
        have hle := condEntropyRVReal_le_comp_right (U := Y j₀) (V := ZUpTo S (j₀.val + 0))
          (P := C.measure) daem daem (h := fun g ↦ g ⟨j₀, ⟨le_rfl, Nat.le_add_right _ _⟩⟩)
          (measurable_pi_apply _)
        dsimp only [Function.comp_def, ZUpTo] at hle
        have hcomp := condEntropyRVReal_compl_le_mul_log (P := C.measure)
          (Y := fun e ω ↦ Y j₀ ω e) (fun _ ↦ daem) (S j₀) (hS j₀)
        rw [hcardA] at hcomp; exact hle.trans hcomp
    | succ d ih =>
        intro hd; have hd_lt : j₀.val + d < c := Nat.lt_of_succ_lt hd
        obtain ⟨S, hS, hbound⟩ := ih hd_lt; let j₁ : Fin c := ⟨j₀.val + d + 1, hd⟩
        have _ := hnoRand j₁ (Nat.succ_pos _); let r₁ := Classical.choice (C.nonemptyNodeRand j₁)
        have hstep : condEntropyRVReal (Y j₁) (ZUpTo S (j₀.val + d)) C.measure ≤
            condEntropyRVReal (Y ⟨j₀.val + d, hd_lt⟩) (ZUpTo S (j₀.val + d)) C.measure := by
          rw [show Y j₁ = (fun y ↦ C.relayEnc j₁ (Nat.succ_pos _) y r₁) ∘ Y ⟨j₀.val + d, hd_lt⟩
            from funext fun ω ↦ by dsimp only [Y, Function.comp_apply]
                                   rw [C.layerSignal_succ, Subsingleton.elim (ω.2 j₁) r₁]]
          exact condEntropyRVReal_comp_le_left daem daem dmeas
        obtain ⟨S₁, hS₁, hhan⟩ := exists_subset_residual_subsetCondEntropyRVReal_le (N.k_pos j₁)
          (N.r_le_k j₁) (Y := fun e ω ↦ Y j₁ ω e) (X := ZUpTo S (j₀.val + d)) (P := C.measure)
          (fun _ ↦ daem) daem
        rw [subsetCondEntropyRVReal_sub_subset_eq (fun _ ↦ daem) daem S₁,
          subsetCondEntropyRVReal_univ (fun _ ↦ daem) daem] at hhan
        let S' := Function.update S j₁ S₁
        let projStep : ((i : {i : Fin c // j₀.val ≤ i.val ∧ i.val ≤ j₀.val + d + 1}) →
              ↥(S' i.1) → Fin n → A) → (↥S₁ → Fin n → A) ×
            ((i : {i : Fin c // j₀.val ≤ i.val ∧ i.val ≤ j₀.val + d}) → ↥(S i.1) → Fin n → A) :=
          fun g ↦ (fun e ↦ g ⟨j₁, ⟨by dsimp [j₁]; omega, le_rfl⟩⟩ ⟨e.1, by simp [S', e.2]⟩,
            fun i e ↦ g ⟨i.1, ⟨i.2.1, Nat.le_succ_of_le i.2.2⟩⟩ ⟨e.1, by
              have hne : i.1 ≠ j₁ := fun hv ↦ by
                have := congrArg Fin.val hv; dsimp [j₁] at this; omega
              simp [S', hne, e.2]⟩)
        have hproj := condEntropyRVReal_le_comp_right (U := Y j₁)
          (V := ZUpTo S' (j₀.val + d + 1)) (P := C.measure) daem daem (h := projStep)
          (Measurable.prodMk
            (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _))
            (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
              (measurable_pi_apply _).comp (measurable_pi_apply _)))
        dsimp only [Function.comp_def, projStep, ZUpTo] at hproj
        refine ⟨S', fun i ↦ by rcases eq_or_ne i j₁ with rfl | h; · simp [S', hS₁]
                               · simp [S', h, hS], ?_⟩
        rw [show Finset.univ.filter (fun i : Fin c ↦ j₀.val < i.val ∧ i.val ≤ j₀.val + (d + 1)) =
              insert j₁ (Finset.univ.filter (fun i : Fin c ↦
                j₀.val < i.val ∧ i.val ≤ j₀.val + d)) by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, j₁]; omega,
          Finset.prod_insert (by simp [Finset.mem_filter, j₁])]
        exact (hproj.trans ((hhan : condEntropyRVReal (Y j₁) _ C.measure ≤
          N.layerFactor j₁ * condEntropyRVReal (Y j₁) (ZUpTo S (j₀.val + d)) C.measure).trans
            (mul_le_mul_of_nonneg_left (hstep.trans hbound) (N.layerFactor_nonneg j₁)))).trans_eq
              (by rw [UnicastRelayNetwork.layerFactor_def]; ring)
  let mLast := j₀.val + (c - 1 - j₀.val)
  have hd_last : mLast = c - 1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt j₀.isLt)
  have hmLast : mLast < c := by rw [hd_last]; exact Nat.sub_lt (NeZero.pos c) Nat.one_pos
  obtain ⟨S, hS, hfinal⟩ := hind (c - 1 - j₀.val) hmLast
  rw [show Finset.univ.filter (fun i : Fin c ↦ j₀.val < i.val ∧ i.val ≤ mLast) =
        Finset.univ.filter (fun i : Fin c ↦ j₀ < i) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hd_last]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.le_sub_one_of_lt i.isLt⟩⟩] at hfinal
  have hM_le_Z := (hsec S hS).symm.trans_le <| condEntropyRVReal_le_comp_right (U := C.msgRV)
    (V := fun ω j (e : ↥(S j)) ↦ C.layerSignal ω.1 ω.2 j e.1) (P := C.measure) daem daem
    (h := fun (f : ∀ j : Fin c, ↥(S j) → Fin n → A)
      (i : {i : Fin c // j₀.val ≤ i.val ∧ i.val ≤ mLast}) ↦ f i.1)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hlast_fin : (⟨mLast, hmLast⟩ : Fin c) = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ :=
    Fin.ext hd_last
  have hZ_le_Y : condEntropyRVReal C.msgRV (ZUpTo S mLast) C.measure ≤
      condEntropyRVReal (Y ⟨mLast, hmLast⟩) (ZUpTo S mLast) C.measure := by
    rw [condEntropyRVReal_congr_ae_left (ae_eq_of_jointPMF_ne_zero C
      (g := (fun y ↦ C.dec (hlast_fin ▸ y)) ∘ Y ⟨mLast, hmLast⟩) fun ω hω ↦ by
        dsimp only [Y, Function.comp_apply]; rw [UnicastRelayCode.msgRV_apply]
        have hsig : (hlast_fin ▸ C.layerSignal ω.1 ω.2 ⟨mLast, hmLast⟩) =
            C.layerSignal ω.1 ω.2 ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ :=
          (fun {a b : Fin c} (h : a = b) ↦
            (by subst h; rfl : (h ▸ C.layerSignal ω.1 ω.2 a) = C.layerSignal ω.1 ω.2 b)) hlast_fin
        rw [hsig, hcorr ω hω])]
    exact condEntropyRVReal_comp_le_left daem daem dmeas
  rw [UnicastRelayNetwork.layerRate2_def, UnicastRelayNetwork.layerRate1_def, mul_assoc]
  exact rate_le_of_shannonEntropy_le hn C (by linarith [(hM_le_Z.trans hZ_le_Y).trans hfinal])
theorem unicastCapacity2Passive_le_capacityFormula2 (N : UnicastRelayNetwork c) (A : Type)
    [Fintype A] (hcardA : Fintype.card A = N.q) :
    unicastCapacity2Passive N A ≤ N.capacityFormula2 :=
  Real.sSup_le (fun _ ⟨_, hn, C, hno, hc, hs, hr⟩ ↦
    hr ▸ rate_le_capacityFormula2_of_noIntermediateRand hcardA hn C hno hc hs)
    N.capacityFormula2_nonneg
theorem unicastCapacity2_le_capacityFormula2 (N : UnicastRelayNetwork c) (A : Type) [Fintype A]
    (hcardA : Fintype.card A = N.q) : unicastCapacity2 N A ≤ N.capacityFormula2 :=
  Real.sSup_le (fun _ ⟨_, hn, C, hno, hc, hs, hr⟩ ↦
    hr ▸ rate_le_capacityFormula2_of_noIntermediateRand hcardA hn C hno hc
      (C.isPassiveSecret_of_isAdaptiveActiveSecret hs)) N.capacityFormula2_nonneg
end OperationalConverses
end Papers.arxiv_2311_10297
end
