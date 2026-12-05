module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

/-!
# Barabási–Albert Preferential Attachment Process, Trees, Packets, and Densities

Foundational definitions and structural lemmas for the Barabási–Albert preferential attachment
tree process, its canonical filtration and trajectory measure via the Ionescu–Tulcea theorem,
renormalized and limiting vertex degrees, the unlabeled $\varepsilon$-packet estimator, and the
Beta and generalized Gamma densities used in the analysis of Adam and Eve.

## Main declarations

- **Attachment history & degrees**: `ProbabilityTheory.BAHistory`,
  `ProbabilityTheory.baHistoryValid`, `ProbabilityTheory.baPrefixValid`,
  `ProbabilityTheory.baDegree`, `ProbabilityTheory.baPrefixDegree`,
  `ProbabilityTheory.baDegree_succ`, `ProbabilityTheory.sum_baDegree_eq`,
  `ProbabilityTheory.baDegree_pos`, `ProbabilityTheory.baDegree_le`.
- **Tree realization**: `ProbabilityTheory.baTree`, `ProbabilityTheory.isTree_baTree`,
  `ProbabilityTheory.degree_baTree`.
- **Preferential attachment measure & filtration**: `ProbabilityTheory.baStepKernel`,
  `ProbabilityTheory.baMeasure`, `ProbabilityTheory.baFiltration`,
  `ProbabilityTheory.baShiftFiltration`, `ProbabilityTheory.ae_baHistoryValid`,
  `ProbabilityTheory.ae_isTree_baTree`, `ProbabilityTheory.stronglyMeasurable_baDegree`,
  `ProbabilityTheory.setIntegral_indicator_eval_succ_baMeasure`,
  `ProbabilityTheory.setIntegral_baDegree_succ_baMeasure`,
  `ProbabilityTheory.baMeasure_real_eval_two_eq`.
- **Renormalization, limit degrees & packet**: `ProbabilityTheory.baAlpha`,
  `ProbabilityTheory.baRenormDegree`, `ProbabilityTheory.baLimitDegree`,
  `ProbabilityTheory.baPacket`, `ProbabilityTheory.baTheoremPacket`,
  `ProbabilityTheory.baPacket_map`, `ProbabilityTheory.baTheoremPacket_map`,
  `ProbabilityTheory.mem_baPacket_baTree_iff`.
- **Beta & generalized Gamma density bridges**: `ProbabilityTheory.ggMeasure`,
  `ProbabilityTheory.ggPDFReal`, `ProbabilityTheory.ggPDFReal_of_pos`,
  `ProbabilityTheory.betaPDFReal_eq_gamma_div`.

## Source correspondence

Formalizes the foundational setup from `adam_BA.tex`:
- Introduction & renormalization (`lines 189–213`, `\label{eq:defrenormalizeddegrees}`,
  `\label{eq:degreelimite}`): `ProbabilityTheory.BAHistory`, `ProbabilityTheory.baTree`,
  `ProbabilityTheory.baDegree`, `ProbabilityTheory.baMeasure`, `ProbabilityTheory.baAlpha`,
  `ProbabilityTheory.baRenormDegree`, `ProbabilityTheory.baLimitDegree`.
- Section 1 (`\label{eq:packet}`, `lines 221–227`): `ProbabilityTheory.baPacket`,
  `ProbabilityTheory.baTheoremPacket`, `ProbabilityTheory.baPacket_map`,
  `ProbabilityTheory.baTheoremPacket_map`.
- Section 2.1 (`\label{eq:densities}`, `lines 261–262`): `ProbabilityTheory.ggMeasure`,
  `ProbabilityTheory.ggPDFReal`, `ProbabilityTheory.ggPDFReal_of_pos`,
  `ProbabilityTheory.betaPDFReal_eq_gamma_div`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Attachment trajectory space, history validity, and degrees -/

/-- Infinite attachment trajectory of the Barabási–Albert tree process: for `k ≥ 1`, `ω k` is the
1-indexed parent of vertex `k + 1`, with `ω 0 = 0` and `ω 1 = 1`. -/
abbrev BAHistory := ℕ → ℕ

/-- Validity predicate for an infinite Barabási–Albert attachment history: `ω 0 = 0` and for
every `k ≥ 1`, the parent `ω k` of vertex `k + 1` satisfies `1 ≤ ω k ≤ k`. -/
def baHistoryValid (ω : BAHistory) : Prop :=
  ω 0 = 0 ∧ ∀ k ≥ 1, 1 ≤ ω k ∧ ω k ≤ k

theorem baHistoryValid_def (ω : BAHistory) :
    baHistoryValid ω ↔ ω 0 = 0 ∧ ∀ k ≥ 1, 1 ≤ ω k ∧ ω k ≤ k :=
  Iff.rfl

/-- Under a valid history, coordinate `0` equals `0`. -/
theorem baHistoryValid.zero_eq {ω : BAHistory} (h : baHistoryValid ω) : ω 0 = 0 :=
  h.1

/-- Under a valid history, coordinate `k ≥ 1` is at least `1`. -/
theorem baHistoryValid.pos {ω : BAHistory} (h : baHistoryValid ω) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ω k :=
  (h.2 k hk).1

/-- Under a valid history, coordinate `k ≥ 1` is at most `k`. -/
theorem baHistoryValid.le {ω : BAHistory} (h : baHistoryValid ω) {k : ℕ} (hk : 1 ≤ k) :
    ω k ≤ k :=
  (h.2 k hk).2

/-- Under a valid history, vertex `2` attaches to vertex `1`. -/
theorem baHistoryValid.one_eq {ω : BAHistory} (h : baHistoryValid ω) : ω 1 = 1 :=
  Nat.le_antisymm (h.le le_rfl) (h.pos le_rfl)

/-- Prefix validity up to coordinate `k` for a finite attachment history `x` indexed by
`Finset.Iic k`. Defined with a finite quantifier over `Fin (k + 1)` for decidability. -/
def baPrefixValid (k : ℕ) (x : (i : ↥(Finset.Iic k)) → ℕ) : Prop :=
  x ⟨0, Finset.mem_Iic.2 k.zero_le⟩ = 0 ∧
    ∀ j : Fin (k + 1), 1 ≤ j.1 →
      let v := x ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.isLt)⟩
      1 ≤ v ∧ v ≤ j.1

/-- Decidability of prefix validity `baPrefixValid k`. -/
instance instDecidablePredBaPrefixValid (k : ℕ) : DecidablePred (baPrefixValid k) :=
  fun x ↦ inferInstanceAs <| Decidable (x ⟨0, Finset.mem_Iic.2 k.zero_le⟩ = 0 ∧
    ∀ j : Fin (k + 1), 1 ≤ j.1 →
      let v := x ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.isLt)⟩
      1 ≤ v ∧ v ≤ j.1)

theorem baPrefixValid_def (k : ℕ) (x : (i : ↥(Finset.Iic k)) → ℕ) :
    baPrefixValid k x ↔
      x ⟨0, Finset.mem_Iic.2 k.zero_le⟩ = 0 ∧
        ∀ j : ↥(Finset.Iic k), 1 ≤ j.1 → 1 ≤ x j ∧ x j ≤ j.1 := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj ↦ h ⟨j.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 j.2)⟩ hj⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj ↦ h ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.isLt)⟩ hj⟩

@[simp]
theorem baPrefixValid_zero (x : (i : ↥(Finset.Iic 0)) → ℕ) :
    baPrefixValid 0 x ↔ x ⟨0, Finset.mem_Iic.2 le_rfl⟩ = 0 := by
  rw [baPrefixValid_def]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ ?_⟩⟩
  have := Finset.mem_Iic.1 j.2
  omega

@[simp]
theorem baPrefixValid_frestrictLe_iff (k : ℕ) (ω : BAHistory) :
    baPrefixValid k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) ↔
      ω 0 = 0 ∧ ∀ j, 1 ≤ j → j ≤ k → 1 ≤ ω j ∧ ω j ≤ j := by
  rw [baPrefixValid_def]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj1 hjk ↦ h ⟨j, Finset.mem_Iic.2 hjk⟩ hj1⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj1 ↦ h j.1 hj1 (Finset.mem_Iic.1 j.2)⟩

theorem baHistoryValid.baPrefixValid_frestrictLe {ω : BAHistory} (h : baHistoryValid ω) (k : ℕ) :
    baPrefixValid k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) :=
  (baPrefixValid_frestrictLe_iff k ω).2 ⟨h.zero_eq, fun _ hj _ ↦ ⟨h.pos hj, h.le hj⟩⟩

theorem baPrefixValid_succ_iff {k : ℕ} (x : (i : ↥(Finset.Iic (k + 1))) → ℕ) :
    baPrefixValid (k + 1) x ↔
      baPrefixValid k (Preorder.frestrictLe₂ (π := fun _ ↦ ℕ) k.le_succ x) ∧
        1 ≤ x ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩ ∧ x ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩ ≤ k + 1 := by
  rw [baPrefixValid_def, baPrefixValid_def]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, fun j hj1 ↦
      h ⟨j.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 j.2).trans k.le_succ)⟩ hj1⟩,
      h ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩ (Nat.succ_pos k)⟩
  · rintro ⟨⟨h0, hpre⟩, hlast⟩
    refine ⟨h0, fun j hj1 ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Finset.mem_Iic.1 j.2) with hlt | heq
    · exact hpre ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hlt)⟩ hj1
    · have hj_eq : j = ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext heq
      rw [hj_eq]
      exact hlast

theorem measurableSet_baPrefixValid (k : ℕ) :
    MeasurableSet {x : (i : ↥(Finset.Iic k)) → ℕ | baPrefixValid k x} := by
  have heq : {x : (i : ↥(Finset.Iic k)) → ℕ | baPrefixValid k x} =
      (fun x ↦ x ⟨0, Finset.mem_Iic.2 k.zero_le⟩) ⁻¹' {0} ∩
        ⋂ j : Fin (k + 1), {x | 1 ≤ j.1 →
          let v := x ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.isLt)⟩
          1 ≤ v ∧ v ≤ j.1} := by
    ext x
    simp [baPrefixValid, Set.mem_ofPred_eq]
  rw [heq]
  have hm0 : Measurable fun x : (i : ↥(Finset.Iic k)) → ℕ ↦
      x ⟨0, Finset.mem_Iic.2 k.zero_le⟩ := by fun_prop
  refine (hm0 (measurableSet_singleton 0)).inter (MeasurableSet.iInter fun j ↦ ?_)
  by_cases hj : 1 ≤ j.1
  · simp only [hj, true_implies]
    have hmj : Measurable fun x : (i : ↥(Finset.Iic k)) → ℕ ↦
        x ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 j.isLt)⟩ := by fun_prop
    exact hmj (t := {v : ℕ | 1 ≤ v ∧ v ≤ j.1}) MeasurableSpace.measurableSet_top
  · simp [hj]

/-- Degree of 1-indexed vertex `i` at time `n` in the Barabási–Albert tree determined by `ω`.
Returns `0` when `i < 1` or `n < i`. -/
def baDegree (ω : BAHistory) (i n : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ n then
    (if i = 1 then 0 else 1) + ((Finset.Ico i n).filter fun j ↦ ω j = i).card
  else 0

theorem baDegree_def (ω : BAHistory) (i n : ℕ) :
    baDegree ω i n =
      if 1 ≤ i ∧ i ≤ n then
        (if i = 1 then 0 else 1) + ((Finset.Ico i n).filter fun j ↦ ω j = i).card
      else 0 :=
  rfl

@[simp]
theorem baDegree_of_not_mem (ω : BAHistory) {i n : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ n)) :
    baDegree ω i n = 0 :=
  ite_eq_right h

theorem baDegree_zero_left (ω : BAHistory) (n : ℕ) : baDegree ω 0 n = 0 :=
  baDegree_of_not_mem ω (by omega)

@[simp]
theorem baDegree_zero_right (ω : BAHistory) (i : ℕ) : baDegree ω i 0 = 0 :=
  baDegree_of_not_mem ω (by omega)

theorem baDegree_of_le {ω : BAHistory} {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    baDegree ω i n =
      (if i = 1 then 0 else 1) + ((Finset.Ico i n).filter fun j ↦ ω j = i).card :=
  ite_eq_left ⟨hi1, hin⟩

@[simp]
theorem baDegree_one_one (ω : BAHistory) : baDegree ω 1 1 = 0 := by
  simp [baDegree_def]

/-- At time `2`, vertices `1` and `2` both have degree `1` whenever `ω 1 = 1`. -/
theorem baDegree_two_two {ω : BAHistory} (h1 : ω 1 = 1) :
    baDegree ω 1 2 = 1 ∧ baDegree ω 2 2 = 1 := by
  have hico1 : Finset.Ico 1 2 = {1} := by decide
  have hico2 : Finset.Ico 2 2 = ∅ := by decide
  rw [baDegree_of_le le_rfl (by omega), baDegree_of_le (by omega) le_rfl, hico1, hico2]
  constructor
  · rw [Finset.filter_singleton, ite_eq_left h1]
    simp
  · simp

@[simp]
theorem baDegree_self_of_two_le (ω : BAHistory) {i : ℕ} (hi : 2 ≤ i) :
    baDegree ω i i = 1 := by
  rw [baDegree_of_le (by omega) le_rfl]
  simp [show i ≠ 1 by omega]

/-- One-step recurrence for `baDegree` when `1 ≤ i ≤ n`. -/
theorem baDegree_succ (ω : BAHistory) {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    baDegree ω i (n + 1) = baDegree ω i n + if ω n = i then 1 else 0 := by
  rw [baDegree_of_le hi1 (hin.trans n.le_succ), baDegree_of_le hi1 hin]
  have hico : Finset.Ico i (n + 1) = insert n (Finset.Ico i n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hico, Finset.filter_insert]
  by_cases h : ω n = i
  · simp [h, Finset.card_insert_of_notMem, Nat.add_assoc]
  · simp [h]

/-- Monotonicity of `baDegree ω i n` in `n` for `i ≤ m ≤ n` (`1 ≤ i`). -/
theorem baDegree_mono (ω : BAHistory) {i m n : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hmn : m ≤ n) :
    baDegree ω i m ≤ baDegree ω i n := by
  induction hmn with
  | refl => exact le_rfl
  | step hkm ih =>
    rw [baDegree_succ ω hi1 (him.trans hkm)]
    exact ih.trans (Nat.le_add_right _ _)

/-- Every vertex `1 ≤ i ≤ n` has degree at least `1` at time `n ≥ 2` for a valid history. -/
theorem baDegree_pos {ω : BAHistory} (hvalid : baHistoryValid ω) {i n : ℕ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) : 1 ≤ baDegree ω i n := by
  rw [baDegree_of_le hi1 hin]
  by_cases hi : i = 1
  · subst hi
    simp only [↓reduceIte, zero_add]
    exact Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hn⟩, hvalid.one_eq⟩⟩
  · simp [hi]

/-- Every vertex `1 ≤ i ≤ n` has degree at most `n - 1` at time `n`. -/
theorem baDegree_le (ω : BAHistory) {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    baDegree ω i n ≤ n - 1 := by
  rw [baDegree_of_le hi1 hin]
  have hcard : ((Finset.Ico i n).filter fun j ↦ ω j = i).card ≤ n - i := by
    simpa [Nat.card_Ico] using Finset.card_filter_le (Finset.Ico i n) (fun j ↦ ω j = i)
  split_ifs <;> omega

/-- Handshaking identity for `baDegree`: the sum of degrees over `1 ≤ i ≤ n` equals `2 * (n - 1)`
for any valid attachment history and `n ≥ 1`. -/
theorem sum_baDegree_eq {ω : BAHistory} (hvalid : baHistoryValid ω) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, baDegree ω i n = 2 * (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk2 : 2 ≤ k + 1 := by omega
    rw [baDegree_self_of_two_le ω hk2]
    have hsum : ∑ i ∈ Finset.Icc 1 k, baDegree ω i (k + 1) =
        ∑ i ∈ Finset.Icc 1 k, (baDegree ω i k + if ω k = i then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact baDegree_succ ω hi.1 hi.2
    rw [hsum, Finset.sum_add_distrib, ih]
    simp_rw [eq_comm (a := ω k)]
    rw [Finset.sum_ite_eq']
    have hmem : ω k ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hvalid.pos hk, hvalid.le hk⟩
    simp only [hmem, ↓reduceIte]
    omega

/-- Degree of 1-indexed vertex `i` at time `n` computed from a finite prefix `x` up to step `k`.
Agrees with `baDegree` whenever `n ≤ k + 1`. -/
def baPrefixDegree {k : ℕ} (x : (j : ↥(Finset.Iic k)) → ℕ) (i n : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ n then
    (if i = 1 then 0 else 1) +
      ((Finset.Ico i n).filter fun j ↦
        if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ = i else False).card
  else 0

theorem baPrefixDegree_def {k : ℕ} (x : (j : ↥(Finset.Iic k)) → ℕ) (i n : ℕ) :
    baPrefixDegree x i n =
      if 1 ≤ i ∧ i ≤ n then
        (if i = 1 then 0 else 1) +
          ((Finset.Ico i n).filter fun j ↦
            if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ = i else False).card
      else 0 :=
  rfl

@[simp]
theorem baPrefixDegree_frestrictLe (k : ℕ) (ω : BAHistory) {i n : ℕ} (hn : n ≤ k + 1) :
    baPrefixDegree (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) i n = baDegree ω i n := by
  rw [baPrefixDegree_def, baDegree_def]
  by_cases h : 1 ≤ i ∧ i ≤ n
  · rw [ite_eq_left h, ite_eq_left h]
    congr 2
    refine Finset.filter_congr fun j hj ↦ ?_
    have hj_lt : j < n := (Finset.mem_Ico.1 hj).2
    have hjk : j ≤ k := by omega
    simp [hjk, Preorder.frestrictLe_apply]
  · rw [ite_eq_right h, ite_eq_right h]

theorem measurable_baPrefixDegree (k i n : ℕ) :
    Measurable fun x : (j : ↥(Finset.Iic k)) → ℕ ↦ baPrefixDegree x i n := by
  simp only [baPrefixDegree_def]
  by_cases h : 1 ≤ i ∧ i ≤ n
  · simp only [h]
    refine Measurable.const_add ?_ _
    have hcard : (fun x : (j : ↥(Finset.Iic k)) → ℕ ↦
        ((Finset.Ico i n).filter fun j ↦
          if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ = i else False).card) =
        fun x ↦ ∑ j ∈ Finset.Ico i n,
          if hj : j ≤ k then (if x ⟨j, Finset.mem_Iic.2 hj⟩ = i then 1 else 0) else 0 := by
      ext x
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ≤ k <;> simp [hj]
    rw [hcard]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    by_cases hj : j ≤ k
    · simp only [hj, ↓reduceDIte]
      have hmj : Measurable fun x : (j' : ↥(Finset.Iic k)) → ℕ ↦
          x ⟨j, Finset.mem_Iic.2 hj⟩ := by fun_prop
      exact Measurable.ite (hmj (measurableSet_singleton i)) measurable_const measurable_const
    · simp [hj]
  · simp [h]

private def extendPrefix (k : ℕ) (x : (j : ↥(Finset.Iic k)) → ℕ) : BAHistory :=
  fun j ↦ if hj : j ≤ k then x ⟨j, Finset.mem_Iic.2 hj⟩ else j

private theorem baHistoryValid_extendPrefix {k : ℕ} {x : (j : ↥(Finset.Iic k)) → ℕ}
    (hx : baPrefixValid k x) : baHistoryValid (extendPrefix k x) := by
  rw [baPrefixValid_def] at hx
  refine ⟨by simp [extendPrefix, hx.1], fun j hj1 ↦ ?_⟩
  by_cases hjk : j ≤ k
  · simpa [extendPrefix, hjk] using hx.2 ⟨j, Finset.mem_Iic.2 hjk⟩ hj1
  · simp [extendPrefix, hjk, hj1]

private theorem frestrictLe_extendPrefix (k : ℕ) (x : (j : ↥(Finset.Iic k)) → ℕ) :
    Preorder.frestrictLe (π := fun _ ↦ ℕ) k (extendPrefix k x) = x := by
  ext ⟨j, hj⟩
  have hjk : j ≤ k := Finset.mem_Iic.1 hj
  simp [Preorder.frestrictLe_apply, extendPrefix, hjk]

/-- Handshaking identity for prefix degrees on any valid prefix `x` up to step `k`. -/
theorem sum_baPrefixDegree_eq {k : ℕ} {x : (j : ↥(Finset.Iic k)) → ℕ}
    (hx : baPrefixValid k x) :
    ∑ i ∈ Finset.Icc 1 (k + 1), baPrefixDegree x i (k + 1) = 2 * k := by
  have hω := baHistoryValid_extendPrefix hx
  have hfre := frestrictLe_extendPrefix k x
  calc
    ∑ i ∈ Finset.Icc 1 (k + 1), baPrefixDegree x i (k + 1)
        = ∑ i ∈ Finset.Icc 1 (k + 1),
            baPrefixDegree (Preorder.frestrictLe (π := fun _ ↦ ℕ) k (extendPrefix k x)) i
              (k + 1) := by rw [hfre]
    _ = ∑ i ∈ Finset.Icc 1 (k + 1), baDegree (extendPrefix k x) i (k + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact baPrefixDegree_frestrictLe k (extendPrefix k x) le_rfl
    _ = 2 * (k + 1 - 1) := sum_baDegree_eq hω (Nat.succ_pos k)
    _ = 2 * k := by simp

/-! ### Genuine `SimpleGraph` tree realization -/

/-- Barabási–Albert tree `T(n)` as a `SimpleGraph (Fin n)` where vertex `u : Fin n` corresponds to
1-indexed label `u.1 + 1`. Two distinct vertices are adjacent when the later vertex attaches to
the earlier vertex under `ω`. -/
def baTree (ω : BAHistory) (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 < v.1 ∧ ω v.1 = u.1 + 1) ∨ (v.1 < u.1 ∧ ω u.1 = v.1 + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact Nat.lt_irrefl _ hlt⟩

theorem baTree_def (ω : BAHistory) (n : ℕ) (u v : Fin n) :
    (baTree ω n).Adj u v ↔
      (u.1 < v.1 ∧ ω v.1 = u.1 + 1) ∨ (v.1 < u.1 ∧ ω u.1 = v.1 + 1) :=
  Iff.rfl

@[simp, grind =]
theorem baTree_adj (ω : BAHistory) (n : ℕ) (u v : Fin n) :
    (baTree ω n).Adj u v ↔
      (u.1 < v.1 ∧ ω v.1 = u.1 + 1) ∨ (v.1 < u.1 ∧ ω u.1 = v.1 + 1) :=
  Iff.rfl

/-- Decidability of adjacency in `baTree ω n`. -/
instance instDecidableRelBaTreeAdj (ω : BAHistory) (n : ℕ) : DecidableRel (baTree ω n).Adj :=
  fun u v ↦ inferInstanceAs <|
    Decidable ((u.1 < v.1 ∧ ω v.1 = u.1 + 1) ∨ (v.1 < u.1 ∧ ω u.1 = v.1 + 1))

private theorem baTree_reachable_zero {ω : BAHistory} (hvalid : baHistoryValid ω) {n : ℕ}
    (hn : 1 ≤ n) (u : Fin n) : (baTree ω n).Reachable ⟨0, hn⟩ u := by
  suffices h : ∀ m : ℕ, ∀ v : Fin n, v.1 = m → (baTree ω n).Reachable ⟨0, hn⟩ v from
    h u.1 u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hvm
    subst hvm
    rcases Nat.eq_zero_or_pos v.1 with hv0 | hvpos
    · have hv_eq : v = ⟨0, hn⟩ := Fin.ext hv0
      rw [hv_eq]
    · have hvlt : v.1 < n := v.isLt
      have hp1 : 1 ≤ ω v.1 := hvalid.pos hvpos
      have hple : ω v.1 ≤ v.1 := hvalid.le hvpos
      let p : Fin n := ⟨ω v.1 - 1, by omega⟩
      have hplt : p.1 < v.1 := by dsimp [p]; omega
      have hreach_p : (baTree ω n).Reachable ⟨0, hn⟩ p := ih p.1 hplt p rfl
      have hadj : (baTree ω n).Adj p v := Or.inl ⟨hplt, by dsimp [p]; omega⟩
      exact hreach_p.trans hadj.reachable

private theorem baTree_isAcyclic (ω : BAHistory) (n : ℕ) : (baTree ω n).IsAcyclic := by
  intro v c hc
  classical
  let S : Finset (Fin n) := c.support.toFinset
  have hS : S.Nonempty := ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S (fun x : Fin n ↦ x.1) hS
  have hmsupp : m ∈ c.support := List.mem_toFinset.1 hmS
  let c' := c.rotate m hmsupp
  have hc' : c'.IsCycle := hc.rotate hmsupp
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hadj_snd : (baTree ω n).Adj m c'.snd := c'.adj_snd hc'.not_nil
  have hadj_pen : (baTree ω n).Adj m c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
  have hsnd_supp : c'.snd ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff c m hmsupp]
    exact c'.getVert_mem_support 1
  have hpen_supp : c'.penultimate ∈ c.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff c m hmsupp]
    exact c'.getVert_mem_support (c'.length - 1)
  have hsnd_lt : c'.snd.1 < m.1 := by
    have hle := hmmax c'.snd (List.mem_toFinset.2 hsnd_supp)
    have hne_m := (baTree ω n).ne_of_adj hadj_snd
    exact lt_of_le_of_ne hle (fun h ↦ hne_m (Fin.ext h.symm))
  have hpen_lt : c'.penultimate.1 < m.1 := by
    have hle := hmmax c'.penultimate (List.mem_toFinset.2 hpen_supp)
    have hne_m := (baTree ω n).ne_of_adj hadj_pen
    exact lt_of_le_of_ne hle (fun h ↦ hne_m (Fin.ext h.symm))
  have hsnd_eq : c'.snd.1 + 1 = ω m.1 := by
    rw [baTree_adj] at hadj_snd
    rcases hadj_snd with ⟨hlt, _⟩ | ⟨_, h⟩
    · omega
    · exact h.symm
  have hpen_eq : c'.penultimate.1 + 1 = ω m.1 := by
    rw [baTree_adj] at hadj_pen
    rcases hadj_pen with ⟨hlt, _⟩ | ⟨_, h⟩
    · omega
    · exact h.symm
  exact hne (Fin.ext (by omega))

/-- For any valid history `ω` and `n ≥ 1`, `baTree ω n` is a tree. -/
theorem isTree_baTree {ω : BAHistory} (hvalid : baHistoryValid ω) {n : ℕ} (hn : 1 ≤ n) :
    (baTree ω n).IsTree where
  connected := (SimpleGraph.connected_iff_exists_forall_reachable (baTree ω n)).2
    ⟨⟨0, hn⟩, fun w ↦ baTree_reachable_zero hvalid hn w⟩
  isAcyclic := baTree_isAcyclic ω n

/-- The graph-theoretic degree of vertex `u : Fin n` in `baTree ω n` equals `baDegree ω (u.1 + 1) n`
for any valid attachment history `ω`. -/
theorem degree_baTree {ω : BAHistory} (hvalid : baHistoryValid ω) {n : ℕ} (u : Fin n) :
    (baTree ω n).degree u = baDegree ω (u.1 + 1) n := by
  have hu1 : 1 ≤ u.1 + 1 := Nat.succ_pos _
  have hun : u.1 + 1 ≤ n := u.isLt
  rw [baDegree_of_le hu1 hun, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.1 < u.1 ∧ ω u.1 = v.1 + 1
  let R : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ u.1 < v.1 ∧ ω v.1 = u.1 + 1
  have hpart : (Finset.univ.filter fun v : Fin n ↦ (baTree ω n).Adj u v) = L ∪ R := by
    ext v
    simp [L, R, baTree_adj, or_comm]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hvL
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hvR
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hL : L.card = if u.1 + 1 = 1 then 0 else 1 := by
    by_cases hu0 : u.1 = 0
    · have hLempty : L = ∅ := by
        ext v
        simp [L, hu0]
      simp [hLempty, hu0]
    · have hupos : 1 ≤ u.1 := Nat.pos_of_ne_zero hu0
      have hp1 : 1 ≤ ω u.1 := hvalid.pos hupos
      have hple : ω u.1 ≤ u.1 := hvalid.le hupos
      let p : Fin n := ⟨ω u.1 - 1, by omega⟩
      have hLp : L = {p} := by
        ext v
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, p]
        omega
      rw [hLp, Finset.card_singleton]
      simp [hu0]
  have hR : R.card = ((Finset.Ico (u.1 + 1) n).filter fun j ↦ ω j = u.1 + 1).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hv.1, v.isLt⟩, hv.2⟩
    · intro v₁ _ v₂ _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      refine ⟨⟨j, hj.1.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.1.1, hj.2⟩, rfl⟩
  rw [hL, hR]

/-! ### Ionescu–Tulcea Barabási–Albert transition kernel, measure, and filtration -/

/-- One-step preferential attachment transition kernel `baStepKernel k` from the finite prefix
history up to index `k` to the parent label `ω (k + 1) : ℕ` of vertex `k + 2`. -/
noncomputable def baStepKernel (k : ℕ) : Kernel ((i : ↥(Finset.Iic k)) → ℕ) ℕ :=
  if k = 0 then
    Kernel.deterministic (fun _ ↦ (1 : ℕ)) measurable_const
  else
    { toFun := fun x ↦
        if baPrefixValid k x then
          ∑ i ∈ Finset.Icc 1 (k + 1),
            ((baPrefixDegree x i (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞))) • Measure.dirac i
        else Measure.dirac 1
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        simp_rw [apply_ite (fun μ : Measure ℕ ↦ μ s)]
        refine Measurable.ite (measurableSet_baPrefixValid k) ?_ measurable_const
        have hfun : (fun x : (i : ↥(Finset.Iic k)) → ℕ ↦
            (∑ i ∈ Finset.Icc 1 (k + 1),
              ((baPrefixDegree x i (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞))) • Measure.dirac i) s) =
            fun x ↦ ∑ i ∈ Finset.Icc 1 (k + 1),
              ((baPrefixDegree x i (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞))) *
                (Measure.dirac i) s := by
          ext x
          simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
        rw [hfun]
        refine Finset.measurable_sum _ fun i _ ↦ ?_
        have hm_deg : Measurable fun x : (j : ↥(Finset.Iic k)) → ℕ ↦
            (baPrefixDegree x i (k + 1) : ℝ≥0∞) :=
          measurable_from_top.comp (measurable_baPrefixDegree k i (k + 1))
        exact (hm_deg.div_const _).mul_const _ }

/-- Step `0` of `baStepKernel` deterministically attaches vertex `2` to vertex `1`. -/
theorem baStepKernel_zero :
    baStepKernel 0 = Kernel.deterministic (fun _ ↦ (1 : ℕ)) measurable_const :=
  ite_eq_left rfl

/-- For `k ≥ 1`, `baStepKernel k x` assigns degree-proportional weights on `1, ..., k + 1` for
valid prefixes and `Measure.dirac 1` otherwise. -/
theorem baStepKernel_of_pos {k : ℕ} (hk : 1 ≤ k) (x : (i : ↥(Finset.Iic k)) → ℕ) :
    baStepKernel k x =
      if baPrefixValid k x then
        ∑ i ∈ Finset.Icc 1 (k + 1),
          ((baPrefixDegree x i (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞))) • Measure.dirac i
      else Measure.dirac 1 := by
  have hne : k ≠ 0 := by omega
  simp [baStepKernel, hne]

/-- `baStepKernel k` is a Markov kernel for every `k : ℕ`. -/
instance instIsMarkovKernelBaStepKernel (k : ℕ) : IsMarkovKernel (baStepKernel k) := by
  by_cases hk : k = 0
  · subst hk
    rw [baStepKernel_zero]
    infer_instance
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [baStepKernel_of_pos hk1]
    split_ifs with hx
    · simp only [_root_.sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_baPrefixDegree_eq hx,
        Nat.cast_mul, Nat.cast_ofNat, ← div_eq_mul_inv]
      have h0 : (2 * (k : ℝ≥0∞)) ≠ 0 := by simp [hk]
      have htop : (2 * (k : ℝ≥0∞)) ≠ ⊤ := by finiteness
      exact ENNReal.div_self h0 htop
    · simp

/-- Exact singleton mass of `baStepKernel k x` for `k ≥ 1`, valid prefix `x`,
and `1 ≤ i ≤ k + 1`. -/
theorem baStepKernel_apply_singleton_of_valid {k : ℕ} (hk : 1 ≤ k)
    {x : (j : ↥(Finset.Iic k)) → ℕ} (hx : baPrefixValid k x) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
    baStepKernel k x {i} = (baPrefixDegree x i (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞)) := by
  rw [baStepKernel_of_pos hk, ite_eq_left hx]
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
  have himem : i ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨hi1, hik⟩
  have hconv : ∑ j ∈ Finset.Icc 1 (k + 1),
      ((baPrefixDegree x j (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞))) * ({i} : Set ℕ).indicator 1 j =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        if j = i then (baPrefixDegree x j (k + 1) : ℝ≥0∞) / (2 * (k : ℝ≥0∞)) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hconv, Finset.sum_ite_eq' (Finset.Icc 1 (k + 1)) i, ite_eq_left himem]

/-- Law of the infinite Barabási–Albert preferential attachment trajectory `ω : BAHistory`,
constructed via the Ionescu–Tulcea theorem from `baStepKernel`. -/
noncomputable def baMeasure : Measure BAHistory :=
  Kernel.trajMeasure (Measure.dirac (0 : ℕ)) baStepKernel

theorem baMeasure_def :
    baMeasure = Kernel.trajMeasure (Measure.dirac (0 : ℕ)) baStepKernel :=
  rfl

/-- `baMeasure` is a probability measure on `BAHistory`. -/
instance instIsProbabilityMeasureBaMeasure : IsProbabilityMeasure baMeasure := by
  rw [baMeasure_def]
  infer_instance

/-- Presentation of `baMeasure` as the Ionescu–Tulcea trajectory kernel applied at the initial
state `0`. -/
theorem baMeasure_eq_traj :
    baMeasure = Kernel.traj baStepKernel 0 (fun _ : ↥(Finset.Iic 0) ↦ 0) := by
  rw [baMeasure_def, Kernel.trajMeasure]
  have hdir : (Measure.dirac (0 : ℕ)).map (MeasurableEquiv.piUnique _).symm =
      Measure.dirac (fun _ : ↥(Finset.Iic 0) ↦ 0) := by
    rw [Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]
    congr 1
  rw [hdir]
  exact Measure.dirac_bind (Kernel.measurable _) _

/-- Canonical filtration `baFiltration k` generated by coordinates `0, ..., k` of `BAHistory`. -/
def baFiltration : Filtration ℕ (inferInstance : MeasurableSpace BAHistory) where
  seq k := MeasurableSpace.comap (Preorder.frestrictLe (π := fun _ ↦ ℕ) k) inferInstance
  mono' _ _ hij := by
    dsimp only
    rw [← Preorder.frestrictLe₂_comp_frestrictLe (π := fun _ ↦ ℕ) hij,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Preorder.measurable_frestrictLe₂ _).comap_le
  le' k := (Preorder.measurable_frestrictLe k).comap_le

theorem baFiltration_apply (k : ℕ) :
    baFiltration k =
      MeasurableSpace.comap (Preorder.frestrictLe (π := fun _ ↦ ℕ) k) inferInstance :=
  rfl

theorem baFiltration_eq_piLE (k : ℕ) :
    baFiltration k = MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ) k :=
  (MeasureTheory.Filtration.piLE_eq_comap_frestrictLe k).symm

/-- Shifted filtration `baShiftFiltration n = baFiltration (n + 1)`, so that
`baRenormDegree ω i (n + 2)` is `baShiftFiltration n`-measurable. -/
def baShiftFiltration : Filtration ℕ (inferInstance : MeasurableSpace BAHistory) where
  seq n := baFiltration (n + 1)
  mono' _ _ hij := baFiltration.mono (Nat.add_le_add_right hij 1)
  le' n := baFiltration.le (n + 1)

theorem baShiftFiltration_apply (n : ℕ) :
    baShiftFiltration n = baFiltration (n + 1) :=
  rfl

private theorem ae_baPrefixValid_frestrictLe (k : ℕ) :
    ∀ᵐ ω ∂baMeasure, baPrefixValid k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) := by
  induction k with
  | zero =>
    have hmap : baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) 0) =
        Measure.dirac (fun _ : ↥(Finset.Iic 0) ↦ 0) := by
      rw [baMeasure_eq_traj, Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self,
        Kernel.id_apply]
    have hae : ∀ᵐ x ∂(baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) 0)),
        baPrefixValid 0 x := by
      rw [hmap, ae_dirac_iff (measurableSet_baPrefixValid 0)]
      simp
    exact ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable hae
  | succ k ih =>
    have hjoint : baMeasure.map (fun ω ↦ (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω, ω (k + 1))) =
        (baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) k)) ⊗ₘ baStepKernel k := by
      rw [baMeasure_def]
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    have hae_x : ∀ᵐ x ∂(baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) k)),
        baPrefixValid k x :=
      (ae_map_iff (Preorder.measurable_frestrictLe k).aemeasurable
        (measurableSet_baPrefixValid k)).2 ih
    have hstep : ∀ᵐ x ∂(baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) k)),
        ∀ᵐ y ∂(baStepKernel k x), baPrefixValid k x ∧ 1 ≤ y ∧ y ≤ k + 1 := by
      filter_upwards [hae_x] with x hx
      by_cases hk0 : k = 0
      · subst hk0
        rw [baStepKernel_zero, Kernel.deterministic_apply, ae_dirac_iff (by measurability)]
        exact ⟨hx, le_rfl, le_rfl⟩
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hnull : baStepKernel k x {y | ¬ (1 ≤ y ∧ y ≤ k + 1)} = 0 := by
          rw [baStepKernel_of_pos hk1, ite_eq_left hx]
          simp only [_root_.sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_mem := Finset.mem_Icc.1 hi
          have hnot : i ∉ {y : ℕ | ¬ (1 ≤ y ∧ y ≤ k + 1)} := by simp [hi_mem.1, hi_mem.2]
          rw [Set.indicator_of_notMem hnot]
          simp
        have hae_y : ∀ᵐ y ∂(baStepKernel k x), 1 ≤ y ∧ y ≤ k + 1 :=
          ae_iff.2 (by simpa using hnull)
        filter_upwards [hae_y] with y hy using ⟨hx, hy⟩
    have hm_pair : MeasurableSet
        {p : ((i : ↥(Finset.Iic k)) → ℕ) × ℕ |
          baPrefixValid k p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k + 1} := by
      have heq : {p : ((i : ↥(Finset.Iic k)) → ℕ) × ℕ |
          baPrefixValid k p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k + 1} =
          {x | baPrefixValid k x} ×ˢ {y : ℕ | 1 ≤ y ∧ y ≤ k + 1} := by
        ext ⟨x, y⟩; simp
      rw [heq]
      exact (measurableSet_baPrefixValid k).prod MeasurableSpace.measurableSet_top
    have hae_prod : ∀ᵐ p ∂((baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) k)) ⊗ₘ
        baStepKernel k), baPrefixValid k p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k + 1 :=
      Measure.ae_compProd_of_ae_ae hm_pair hstep
    rw [← hjoint] at hae_prod
    have hae_ω : ∀ᵐ ω ∂baMeasure,
        baPrefixValid k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) ∧
          1 ≤ ω (k + 1) ∧ ω (k + 1) ≤ k + 1 :=
      ae_of_ae_map (by fun_prop) hae_prod
    filter_upwards [hae_ω] with ω hω
    rw [baPrefixValid_succ_iff]
    exact hω

/-- `baMeasure` is concentrated on valid attachment histories. -/
theorem ae_baHistoryValid : ∀ᵐ ω ∂baMeasure, baHistoryValid ω := by
  have hae : ∀ᵐ ω ∂baMeasure,
      ∀ k : ℕ, baPrefixValid k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) :=
    ae_all_iff.2 ae_baPrefixValid_frestrictLe
  filter_upwards [hae] with ω hω
  refine ⟨((baPrefixValid_frestrictLe_iff 0 ω).1 (hω 0)).1, fun k hk ↦ ?_⟩
  exact ((baPrefixValid_frestrictLe_iff k ω).1 (hω k)).2 k hk le_rfl

/-- Almost surely under `baMeasure`, `baTree ω n` is a tree for every `n ≥ 1`. -/
theorem ae_isTree_baTree (n : ℕ) (hn : 1 ≤ n) : ∀ᵐ ω ∂baMeasure, (baTree ω n).IsTree := by
  filter_upwards [ae_baHistoryValid] with ω hvalid using isTree_baTree hvalid hn

/-- `ω ↦ (baDegree ω i n : ℝ)` is `baFiltration (n - 1)`-strongly measurable for `n ≥ 1`. -/
theorem stronglyMeasurable_baDegree (i n : ℕ) (hn : 1 ≤ n) :
    StronglyMeasurable[baFiltration (n - 1)] (fun ω ↦ (baDegree ω i n : ℝ)) := by
  have hle : n ≤ (n - 1) + 1 := (Nat.sub_add_cancel hn).symm.le
  have hfn : (fun ω : BAHistory ↦ (baDegree ω i n : ℝ)) =
      (fun x : (j : ↥(Finset.Iic (n - 1))) → ℕ ↦ (baPrefixDegree x i n : ℝ)) ∘
        Preorder.frestrictLe (π := fun _ ↦ ℕ) (n - 1) := by
    ext ω
    simp [baPrefixDegree_frestrictLe (n - 1) ω hle]
  rw [hfn, baFiltration_apply]
  have hm : Measurable
      (fun x : (j : ↥(Finset.Iic (n - 1))) → ℕ ↦ (baPrefixDegree x i n : ℝ)) :=
    measurable_from_top.comp (measurable_baPrefixDegree (n - 1) i n)
  exact hm.stronglyMeasurable.comp_measurable (comap_measurable _)

/-- `ω ↦ (baDegree ω i n : ℝ)` is `baFiltration k`-strongly measurable at time `n = k + 1`. -/
theorem stronglyMeasurable_baDegree_succ (i k : ℕ) :
    StronglyMeasurable[baFiltration k] (fun ω ↦ (baDegree ω i (k + 1) : ℝ)) :=
  stronglyMeasurable_baDegree i (k + 1) (Nat.succ_pos k)

/-- Integrability of `ω ↦ (baDegree ω i n : ℝ)` under `baMeasure`. -/
theorem integrable_baDegree (i n : ℕ) :
    Integrable (fun ω ↦ (baDegree ω i n : ℝ)) baMeasure := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hm : AEStronglyMeasurable (fun ω ↦ (baDegree ω i n : ℝ)) baMeasure :=
      ((stronglyMeasurable_baDegree i n hn).mono (baFiltration.le (n - 1))).aestronglyMeasurable
    refine Integrable.of_bound hm (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    by_cases h : 1 ≤ i ∧ i ≤ n
    · exact_mod_cast (baDegree_le ω h.1 h.2).trans (Nat.sub_le n 1)
    · simp [baDegree_of_not_mem ω h]

/-- Exact one-step preferential attachment transition probability given `baFiltration k`:
for `k ≥ 1`, `1 ≤ i ≤ k + 1`, and `A ∈ baFiltration k`, the real measure of
`A ∩ {ω | ω (k + 1) = i}` equals the integral of `(baDegree ω i (k + 1) : ℝ) / (2 * k)` over `A`. -/
theorem setIntegral_indicator_eval_succ_baMeasure {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i)
    (hik : i ≤ k + 1) {A : Set BAHistory} (hA : MeasurableSet[baFiltration k] A) :
    baMeasure.real (A ∩ {ω | ω (k + 1) = i}) =
      ∫ ω in A, (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ)) ∂baMeasure := by
  rw [baFiltration_apply] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hjoint : baMeasure.map (fun ω ↦ (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω, ω (k + 1))) =
      (baMeasure.map (Preorder.frestrictLe (π := fun _ ↦ ℕ) k)) ⊗ₘ baStepKernel k := by
    rw [baMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hpre : Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B ∩ {ω | ω (k + 1) = i} =
      (fun ω ↦ (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω, ω (k + 1))) ⁻¹' (B ×ˢ {i}) := by
    ext ω
    simp
  have hmeas_lhs :
      baMeasure (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B ∩ {ω | ω (k + 1) = i}) =
        ∫⁻ ω in Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B,
          baStepKernel k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) {i} ∂baMeasure := by
    rw [hpre, ← Measure.map_apply (by fun_prop) (hB.prod (measurableSet_singleton i)), hjoint,
      Measure.compProd_apply_prod hB (measurableSet_singleton i),
      setLIntegral_map hB (Kernel.measurable_coe _ (measurableSet_singleton i))
        (Preorder.measurable_frestrictLe k)]
  have hae_kernel : ∀ᵐ ω ∂baMeasure,
      baStepKernel k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) {i} =
        ENNReal.ofReal ((baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ))) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hx := hvalid.baPrefixValid_frestrictLe k
    rw [baStepKernel_apply_singleton_of_valid hk hx hi1 hik,
      baPrefixDegree_frestrictLe k ω le_rfl]
    have hpos_den : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [ENNReal.ofReal_div_of_pos hpos_den, ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hmeas_ae :
      ∫⁻ ω in Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B,
          baStepKernel k (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ω) {i} ∂baMeasure =
        ∫⁻ ω in Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B,
          ENNReal.ofReal ((baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ))) ∂baMeasure :=
    lintegral_congr_ae (ae_restrict_of_ae hae_kernel)
  have hint_fn : Integrable (fun ω ↦ (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ))) baMeasure := by
    have hm : AEStronglyMeasurable (fun ω ↦ (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ)))
        baMeasure :=
      (((stronglyMeasurable_baDegree_succ i k).mono
        (baFiltration.le k)).measurable.div_const _).aestronglyMeasurable
    refine Integrable.of_bound hm (1 : ℝ) (Eventually.of_forall fun ω ↦ ?_)
    have hdeg_le : (baDegree ω i (k + 1) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by simpa using baDegree_le ω hi1 hik)
    rw [Real.norm_of_nonneg (by positivity)]
    have hk_pos : (0 : ℝ) < k := by positivity
    calc
      (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ))
          ≤ (k : ℝ) / (2 * (k : ℝ)) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hnonneg : ∀ᵐ ω ∂(baMeasure.restrict (Preorder.frestrictLe (π := fun _ ↦ ℕ) k ⁻¹' B)),
      0 ≤ (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ)) :=
    Eventually.of_forall fun ω ↦ by positivity
  rw [measureReal_def, hmeas_lhs, hmeas_ae,
    ← integral_eq_lintegral_of_nonneg_ae hnonneg hint_fn.integrableOn.aestronglyMeasurable]

/-- One-step conditional expectation identity for `baDegree`: for `k ≥ 1`, `1 ≤ i ≤ k + 1`, and
`A ∈ baFiltration k`, the integral of `baDegree ω i (k + 2)` over `A` equals
`(1 + 1 / (2 * k))` times the integral of `baDegree ω i (k + 1)` over `A`. -/
theorem setIntegral_baDegree_succ_baMeasure {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i)
    (hik : i ≤ k + 1) {A : Set BAHistory} (hA : MeasurableSet[baFiltration k] A) :
    ∫ ω in A, (baDegree ω i (k + 2) : ℝ) ∂baMeasure =
      (1 + 1 / (2 * (k : ℝ))) * ∫ ω in A, (baDegree ω i (k + 1) : ℝ) ∂baMeasure := by
  have hstep : (fun ω : BAHistory ↦ (baDegree ω i (k + 2) : ℝ)) =
      fun ω ↦ (baDegree ω i (k + 1) : ℝ) +
        ({ω' : BAHistory | ω' (k + 1) = i}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [baDegree_succ ω hi1 hik]
    by_cases h : ω (k + 1) = i <;> simp [h]
  have hint_deg : Integrable (fun ω ↦ (baDegree ω i (k + 1) : ℝ)) baMeasure := by
    have hm : AEStronglyMeasurable (fun ω ↦ (baDegree ω i (k + 1) : ℝ)) baMeasure :=
      ((stronglyMeasurable_baDegree_succ i k).mono (baFiltration.le k)).aestronglyMeasurable
    refine Integrable.of_bound hm (k : ℝ) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa using baDegree_le ω hi1 hik)
  have hs_meas : MeasurableSet ({ω : BAHistory | ω (k + 1) = i}) := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω (k + 1)) ⁻¹' ({i} : Set ℕ))
    exact measurable_pi_apply (k + 1) (measurableSet_singleton i)
  have hint_ind : Integrable
      (fun ω ↦ ({ω' : BAHistory | ω' (k + 1) = i}).indicator (fun _ ↦ (1 : ℝ)) ω) baMeasure :=
    (integrable_const (1 : ℝ)).indicator hs_meas
  rw [hstep, integral_add hint_deg.integrableOn hint_ind.integrableOn]
  have hind_eq : ∫ ω in A,
      ({ω' : BAHistory | ω' (k + 1) = i}).indicator (fun _ ↦ (1 : ℝ)) ω ∂baMeasure =
      baMeasure.real (A ∩ {ω | ω (k + 1) = i}) := by
    rw [setIntegral_indicator hs_meas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind_eq, setIntegral_indicator_eval_succ_baMeasure hk hi1 hik hA]
  have hdiv : ∫ ω in A, (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ)) ∂baMeasure =
      (1 / (2 * (k : ℝ))) * ∫ ω in A, (baDegree ω i (k + 1) : ℝ) ∂baMeasure := by
    have hrew : (fun ω : BAHistory ↦ (baDegree ω i (k + 1) : ℝ) / (2 * (k : ℝ))) =
        fun ω ↦ (1 / (2 * (k : ℝ))) * (baDegree ω i (k + 1) : ℝ) := by
      ext ω; ring
    rw [hrew, integral_const_mul]
  rw [hdiv]
  ring

/-- At step `2`, vertex `3` attaches equally likely to vertex `1` or vertex `2`. -/
theorem baMeasure_real_eval_two_eq (i : ℕ) (hi : i = 1 ∨ i = 2) :
    baMeasure.real {ω | ω 2 = i} = 1 / 2 := by
  have hi1 : 1 ≤ i := by rcases hi with rfl | rfl <;> omega
  have hi2 : i ≤ 1 + 1 := by rcases hi with rfl | rfl <;> omega
  have h := setIntegral_indicator_eval_succ_baMeasure (k := 1) (i := i) le_rfl hi1 hi2
    (A := Set.univ) MeasurableSet.univ
  rw [Set.univ_inter] at h
  rw [h, setIntegral_univ]
  have hae : (fun ω : BAHistory ↦ (baDegree ω i 2 : ℝ) / (2 * ((1 : ℕ) : ℝ))) =ᵐ[baMeasure]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have htwo := baDegree_two_two hvalid.one_eq
    rcases hi with rfl | rfl
    · simp [htwo.1]
    · simp
  rw [integral_congr_ae hae, integral_const]
  simp

/-! ### Renormalization sequence, renormalized degrees, limit degrees, and packet -/

/-- Preferential attachment normalization sequence `α_n = ∏ k ∈ Ico 1 (n - 1), (1 + 1 / (2k))`,
so `α_2 = 1` and `α_{n+1} / α_n = 1 + 1 / (2(n - 1))` for `n ≥ 2`. -/
noncomputable def baAlpha (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico 1 (n - 1), (1 + 1 / (2 * (k : ℝ)))

theorem baAlpha_def (n : ℕ) :
    baAlpha n = ∏ k ∈ Finset.Ico 1 (n - 1), (1 + 1 / (2 * (k : ℝ))) :=
  rfl

@[simp]
theorem baAlpha_two : baAlpha 2 = 1 := by
  simp [baAlpha_def]

/-- Recurrence `α_{n+1} = (1 + 1 / (2(n - 1))) * α_n` for `n ≥ 2`. -/
theorem baAlpha_succ {n : ℕ} (hn : 2 ≤ n) :
    baAlpha (n + 1) = (1 + 1 / (2 * ((n : ℝ) - 1))) * baAlpha n := by
  rw [baAlpha_def, baAlpha_def]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  have h1le : 1 ≤ n - 1 := by omega
  have hico : Finset.Ico 1 (n + 1 - 1) = insert (n - 1) (Finset.Ico 1 (n - 1)) := by
    rw [hsub]
    ext k
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hico, Finset.prod_insert (by simp)]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]

/-- Positivity of `baAlpha n` for every `n : ℕ`. -/
theorem baAlpha_pos (n : ℕ) : 0 < baAlpha n := by
  rw [baAlpha_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
  positivity

/-- Renormalized degree `D_i(n) = d_i(n) / (α_n * √π)`. -/
noncomputable def baRenormDegree (ω : BAHistory) (i n : ℕ) : ℝ :=
  (baDegree ω i n : ℝ) / (baAlpha n * Real.sqrt Real.pi)

theorem baRenormDegree_def (ω : BAHistory) (i n : ℕ) :
    baRenormDegree ω i n = (baDegree ω i n : ℝ) / (baAlpha n * Real.sqrt Real.pi) :=
  rfl

/-- Nonnegativity of `baRenormDegree ω i n`. -/
theorem baRenormDegree_nonneg (ω : BAHistory) (i n : ℕ) : 0 ≤ baRenormDegree ω i n := by
  rw [baRenormDegree_def]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (baAlpha_pos n).le (Real.sqrt_nonneg _))

/-- `baFiltration (n - 1)`-strong measurability of `ω ↦ baRenormDegree ω i n` for `n ≥ 1`. -/
theorem stronglyMeasurable_baRenormDegree (i n : ℕ) (hn : 1 ≤ n) :
    StronglyMeasurable[baFiltration (n - 1)] (fun ω ↦ baRenormDegree ω i n) := by
  simp_rw [baRenormDegree_def]
  exact ((stronglyMeasurable_baDegree i n hn).measurable.div_const _).stronglyMeasurable

/-- `baFiltration k`-strong measurability of `ω ↦ baRenormDegree ω i (k + 1)`. -/
theorem stronglyMeasurable_baRenormDegree_succ (i k : ℕ) :
    StronglyMeasurable[baFiltration k] (fun ω ↦ baRenormDegree ω i (k + 1)) :=
  stronglyMeasurable_baRenormDegree i (k + 1) (Nat.succ_pos k)

@[fun_prop]
theorem measurable_baRenormDegree (i n : ℕ) :
    Measurable fun ω ↦ baRenormDegree ω i n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [baRenormDegree_def]
  · exact ((stronglyMeasurable_baRenormDegree i n hn).mono (baFiltration.le (n - 1))).measurable

/-- Integrability of `ω ↦ baRenormDegree ω i n` under `baMeasure`. -/
theorem integrable_baRenormDegree (i n : ℕ) :
    Integrable (fun ω ↦ baRenormDegree ω i n) baMeasure := by
  simp_rw [baRenormDegree_def]
  exact (integrable_baDegree i n).div_const _

/-- Almost sure limit degree `D_i = lim_{n → ∞} D_i(n)` with respect to `baShiftFiltration` and
`baMeasure`, packaged via Mathlib's `Filtration.limitProcess`. -/
noncomputable def baLimitDegree (i : ℕ) (ω : BAHistory) : ℝ :=
  MeasureTheory.Filtration.limitProcess
    (fun n ω' ↦ baRenormDegree ω' i (n + 2)) baShiftFiltration baMeasure ω

theorem baLimitDegree_def (i : ℕ) (ω : BAHistory) :
    baLimitDegree i ω = MeasureTheory.Filtration.limitProcess
      (fun n ω' ↦ baRenormDegree ω' i (n + 2)) baShiftFiltration baMeasure ω :=
  rfl

@[fun_prop]
theorem measurable_baLimitDegree (i : ℕ) : Measurable (baLimitDegree i) := by
  have hm : StronglyMeasurable (MeasureTheory.Filtration.limitProcess
      (fun n ω' ↦ baRenormDegree ω' i (n + 2)) baShiftFiltration baMeasure) :=
    MeasureTheory.Filtration.stronglyMeasurable_limit_process'
  exact hm.measurable

/-- Unlabeled `ε`-packet of a finite simple graph `G`: vertices `u` having a neighbor `v` such
that `D_v * D_u^2 > ε` or `D_u * D_v^2 > ε`, where `D_w = G.degree w / (α_{|V|} * √π)`. -/
noncomputable def baPacket (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := by
  classical
  let n := Fintype.card V
  let scale := baAlpha n * Real.sqrt Real.pi
  let D : V → ℝ := fun u ↦ (G.degree u : ℝ) / scale
  exact Finset.univ.filter fun u ↦
    ∃ v : V, G.Adj u v ∧ (D v * (D u) ^ 2 > ε ∨ D u * (D v) ^ 2 > ε)

theorem baPacket_def (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    baPacket ε G = by
      classical
      exact Finset.univ.filter fun u ↦
        ∃ v : V, G.Adj u v ∧
          ((G.degree v : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi) *
            ((G.degree u : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi)) ^ 2 > ε ∨
           (G.degree u : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi) *
            ((G.degree v : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi)) ^ 2 > ε) :=
  rfl

@[simp]
theorem mem_baPacket_iff {ε : ℝ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} :
    u ∈ baPacket ε G ↔
      ∃ v : V, G.Adj u v ∧
        ((G.degree v : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi) *
          ((G.degree u : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi)) ^ 2 > ε ∨
         (G.degree u : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi) *
          ((G.degree v : ℝ) / (baAlpha (Fintype.card V) * Real.sqrt Real.pi)) ^ 2 > ε) := by
  classical
  simp [baPacket]

@[simp]
theorem baPacket_one_eq_empty (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 1) :
    baPacket ε G = ∅ := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hV
  ext u
  simp only [mem_baPacket_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro v hadj
  exact (G.ne_of_adj hadj (Subsingleton.elim u v)).elim

/-- Invariance of `baPacket` under graph isomorphisms. -/
theorem baPacket_map (ε : ℝ) {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') :
    (baPacket ε G).map φ.toEquiv.toEmbedding = baPacket ε G' := by
  have hcard : Fintype.card V = Fintype.card W := φ.card_eq
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, mem_baPacket_iff]
  constructor
  · rintro ⟨u, ⟨v, huv, hcond⟩, rfl⟩
    refine ⟨φ v, φ.map_adj_iff.2 huv, ?_⟩
    simpa [φ.degree_eq u, φ.degree_eq v, hcard] using hcond
  · rintro ⟨w', hww', hcond⟩
    refine ⟨φ.symm w, ⟨φ.symm w', φ.symm.map_adj_iff.2 hww', ?_⟩, φ.apply_symm_apply w⟩
    have hdeg1 : G.degree (φ.symm w) = G'.degree w := by
      have h := φ.degree_eq (φ.symm w)
      rw [φ.apply_symm_apply w] at h
      exact h.symm
    have hdeg2 : G.degree (φ.symm w') = G'.degree w' := by
      have h := φ.degree_eq (φ.symm w')
      rw [φ.apply_symm_apply w'] at h
      exact h.symm
    rw [hdeg1, hdeg2, hcard]
    exact hcond

/-- Packet used in the main theorem statement: returns `Finset.univ` when `Fintype.card V ≤ 1`
(covering the single-vertex tree `T(1)` which has no edges), and `baPacket ε G` otherwise. -/
noncomputable def baTheoremPacket (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  if Fintype.card V ≤ 1 then Finset.univ else baPacket ε G

theorem baTheoremPacket_def (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    baTheoremPacket ε G = if Fintype.card V ≤ 1 then Finset.univ else baPacket ε G :=
  rfl

@[simp]
theorem baTheoremPacket_one_eq_univ (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 1) :
    baTheoremPacket ε G = Finset.univ :=
  ite_eq_left hV

@[simp]
theorem baTheoremPacket_eq_baPacket_of_two_le (ε : ℝ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    baTheoremPacket ε G = baPacket ε G :=
  ite_eq_right (by omega)

/-- Invariance of `baTheoremPacket` under graph isomorphisms. -/
theorem baTheoremPacket_map (ε : ℝ) {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') :
    (baTheoremPacket ε G).map φ.toEquiv.toEmbedding = baTheoremPacket ε G' := by
  have hcard : Fintype.card V = Fintype.card W := φ.card_eq
  by_cases hV : Fintype.card V ≤ 1
  · have hW : Fintype.card W ≤ 1 := hcard ▸ hV
    rw [baTheoremPacket_one_eq_univ ε G hV, baTheoremPacket_one_eq_univ ε G' hW]
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Finset.mem_univ,
      iff_true]
    exact ⟨φ.symm w, by simp⟩
  · have hV2 : 2 ≤ Fintype.card V := by omega
    have hW2 : 2 ≤ Fintype.card W := hcard ▸ hV2
    rw [baTheoremPacket_eq_baPacket_of_two_le ε G hV2,
      baTheoremPacket_eq_baPacket_of_two_le ε G' hW2]
    exact baPacket_map ε φ

/-- Characterization of membership in `baPacket ε (baTree ω n)` in terms of `baRenormDegree`. -/
theorem mem_baPacket_baTree_iff {ε : ℝ} {ω : BAHistory} (hvalid : baHistoryValid ω)
    {n : ℕ} {u : Fin n} :
    u ∈ baPacket ε (baTree ω n) ↔
      ∃ v : Fin n, (baTree ω n).Adj u v ∧
        (baRenormDegree ω (v.1 + 1) n * (baRenormDegree ω (u.1 + 1) n) ^ 2 > ε ∨
         baRenormDegree ω (u.1 + 1) n * (baRenormDegree ω (v.1 + 1) n) ^ 2 > ε) := by
  rw [mem_baPacket_iff]
  simp only [Fintype.card_fin, degree_baTree hvalid, baRenormDegree_def]

/-! ### Generalized Gamma and Beta density bridges -/

/-- Generalized Gamma measure `GG(u, v)` with density proportional to `x^(u - 1) * exp(-x^v)` on
`(0, ∞)`, implemented via `TauCeti.Probability.generalizedGammaMeasure (u / v) v 1`. -/
noncomputable def ggMeasure (u v : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedGammaMeasure (u / v) v 1

theorem ggMeasure_def (u v : ℝ) :
    ggMeasure u v = TauCeti.Probability.generalizedGammaMeasure (u / v) v 1 :=
  rfl

/-- Real probability density function of `GG(u, v)`, matching
`TauCeti.Probability.generalizedGammaPDFReal`. -/
noncomputable def ggPDFReal (u v x : ℝ) : ℝ :=
  TauCeti.Probability.generalizedGammaPDFReal (u / v) v 1 x

theorem ggPDFReal_def (u v x : ℝ) :
    ggPDFReal u v x = TauCeti.Probability.generalizedGammaPDFReal (u / v) v 1 x :=
  rfl

@[simp]
theorem ggPDFReal_of_pos {u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) :
    ggPDFReal u v x = v / Real.Gamma (u / v) * x ^ (u - 1) * Real.exp (-x ^ v) := by
  rw [ggPDFReal_def, TauCeti.Probability.generalizedGammaPDFReal_of_pos (div_pos hu hv) hv.ne'
    zero_lt_one hx, abs_of_pos hv, one_mul, div_one, div_mul_cancel₀ u hv.ne']

@[simp]
theorem ggPDFReal_of_nonpos {u v x : ℝ} (hx : x ≤ 0) : ggPDFReal u v x = 0 :=
  TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hx

/-- Nonnegativity of `ggPDFReal u v x` for all parameters and arguments. -/
theorem ggPDFReal_nonneg (u v x : ℝ) : 0 ≤ ggPDFReal u v x :=
  TauCeti.Probability.generalizedGammaPDFReal_nonneg (u / v) v 1 x

@[fun_prop]
theorem measurable_ggPDFReal (u v : ℝ) : Measurable (ggPDFReal u v) :=
  TauCeti.Probability.measurable_generalizedGammaPDFReal (u / v) v 1

/-- Density presentation of `ggMeasure u v` against Lebesgue measure. -/
theorem ggMeasure_eq_withDensity (u v : ℝ) :
    ggMeasure u v = volume.withDensity (fun x ↦ ENNReal.ofReal (ggPDFReal u v x)) := by
  rw [ggMeasure_def, TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
  congr 1
  ext x
  exact TauCeti.Probability.generalizedGammaPDF_eq_ofReal (u / v) v 1 x

/-- `ggMeasure u v` is a probability measure whenever `0 < u` and `0 < v`. -/
theorem isProbabilityMeasure_ggMeasure {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IsProbabilityMeasure (ggMeasure u v) :=
  TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure (div_pos hu hv) hv.ne'
    zero_lt_one

/-- `ggMeasure u v` is concentrated on `(0, ∞)` for all parameters. -/
theorem ae_pos_ggMeasure (u v : ℝ) : ∀ᵐ x ∂ggMeasure u v, 0 < x :=
  TauCeti.Probability.ae_pos_generalizedGammaMeasure (u / v) v 1

/-- Explicit Gamma-quotient formula for `betaPDFReal` on `(0, 1)`. -/
@[simp]
theorem betaPDFReal_eq_gamma_div {u v x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    betaPDFReal u v x =
      Real.Gamma (u + v) / (Real.Gamma u * Real.Gamma v) * x ^ (u - 1) * (1 - x) ^ (v - 1) := by
  rw [betaPDFReal, ite_eq_left ⟨hx0, hx1⟩, ProbabilityTheory.beta, one_div, inv_div]

end Papers.arxiv_2303_04752
