module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.StructuralCausalModel
public import PaperLib.Statistics.Causal.ProbabilityOfCausation
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Causal Graphs, Compatibility Conditions, and Minimax Envelope

This module formalizes the causal DAGs (Figures 1, 2, 3a--d, and 4a--b), the compatibility
constraints relating target and external marginal distributions, the Dawid operators $\Delta(z)$
and $\Gamma(z)$, the minimax envelope identities (Equations (4)--(5)), and shared finite-space
conditional probability lemmas used throughout the formalization of `arXiv:2310.08406v1`.

## Main declarations

- `rctArrowGraph`, `vStructureGraph`, `tridentGraph`, `confoundedTridentGraph` (with acyclicity
  and source characterizations)
- `IsCompatibleCond`, `deltaOfCond`, `gammaOfCond`, `compatibility_identity`, `minimax_envelope_eq`
- `cond_real_apply_eq_div`, `measureReal_inter_eq_mul_of_indepFun`, `cond_real_bin_partition`,
  `cond_real_compl_eq_one_sub`, `cond_real_eq_of_indepFun_prod`, `cond_fiber_sum_eq`

## Source correspondence

- `sections/probabilities-of-causation.tex`: Figures 1--2 (`fig:single-rct-graph`,
  `fig:single-rct-with-covariates`), Equations (4)--(5) (`eq:max-baby-form`, `eq:max-adult-form`).
- `sections/borrowing-information.tex`: Figures 3(a)--3(d) (`tr1`, `v_structure`, `v1`, `v2`),
  compatibility identity.
- `sections/merging-observational-experimental.tex`: Figures 4(a)--4(b) (`simple_trident`,
  `confounded_trident`).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Relation Set
open scoped ENNReal

namespace Papers.arxiv_2310_08406

public section

section Graphs

/-- Figure 1 (`arrow.pdf`): single RCT graph $X \to Z$ on `Fin 2` ($0 = X$, $1 = Z$). -/
def rctArrowGraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `rctArrowGraph`. -/
lemma rctArrowGraph_def : rctArrowGraph = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := by rfl

/-- Adjacency characterization for `rctArrowGraph`. -/
@[simp] theorem rctArrowGraph_adj (u v : Fin 2) :
    rctArrowGraph.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

private lemma isAcyclic_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ ⦃u v : V⦄, D.Adj u v → r u < r v) : D.IsAcyclic := by
  have htrans : ∀ ⦃u v : V⦄, TransGen D.Adj u v → r u < r v := by
    intro u v huv
    induction huv with
    | single h => exact hr h
    | tail _ h ih => exact ih.trans (hr h)
  exact fun v hv ↦ Nat.lt_irrefl (r v) (htrans hv)

/-- `rctArrowGraph` is acyclic. -/
theorem isAcyclic_rctArrowGraph : rctArrowGraph.IsAcyclic :=
  isAcyclic_of_rank Fin.val (by rintro u v ⟨rfl, rfl⟩; decide)

/-- Treatment $X$ (`0`) is a source in `rctArrowGraph`, while outcome $Z$ (`1`) is not. -/
theorem isSource_rctArrowGraph :
    rctArrowGraph.IsSource 0 ∧ ¬ rctArrowGraph.IsSource 1 :=
  ⟨fun _ h ↦ by simp at h, fun h ↦ by simpa using h 0⟩

/-- Figure 2 (`pre-treatment-covariates.pdf`) and Figure 3(b)--3(d) (`v_structure.pdf`, `v_1.pdf`,
`v2.pdf`): collider DAG $X \to Z \leftarrow Y$ on `Fin 3` ($0 = X$, $1 = Z$, $2 = Y$). -/
abbrev vStructureGraph : Digraph (Fin 3) := Digraph.colliderDigraphFinThree

/-- Adjacency characterization for `vStructureGraph`. -/
theorem vStructureGraph_adj (u v : Fin 3) :
    vStructureGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) :=
  Digraph.colliderDigraphFinThree_adj u v

/-- `vStructureGraph` is acyclic. -/
theorem isAcyclic_vStructureGraph : vStructureGraph.IsAcyclic :=
  Digraph.isAcyclic_colliderDigraphFinThree

/-- In `vStructureGraph`, $X$ (`0`) and $Y$ (`2`) are sources while $Z$ (`1`) is not. -/
theorem isSource_vStructureGraph :
    vStructureGraph.IsSource 0 ∧ vStructureGraph.IsSource 2 ∧ ¬ vStructureGraph.IsSource 1 :=
  ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simpa using h 0⟩

/-- Figure 3(a) (`trident.pdf`) and Figure 4(a) (`tri1.pdf`): unconfounded trident graph
$X \to Z$, $Y \to Z$, $C \to Z$ on `Fin 4` ($0 = X$, $1 = Z$, $2 = Y$, $3 = C$). -/
def tridentGraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1

/-- Definitional unfolding of `tridentGraph`. -/
lemma tridentGraph_def :
    tridentGraph = ⟨fun u v ↦ (u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1⟩ := by rfl

/-- Adjacency characterization for `tridentGraph`. -/
@[simp] theorem tridentGraph_adj (u v : Fin 4) :
    tridentGraph.Adj u v ↔ (u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1 := .rfl

/-- `tridentGraph` is acyclic. -/
theorem isAcyclic_tridentGraph : tridentGraph.IsAcyclic :=
  isAcyclic_of_rank (fun v ↦ if v = 1 then 1 else 0)
    (by rintro u v ⟨hu, rfl⟩; rcases hu with rfl | rfl | rfl <;> decide)

/-- In `tridentGraph`, $X$ (`0`), $Y$ (`2`), and $C$ (`3`) are sources while $Z$ (`1`) is not. -/
theorem isSource_tridentGraph :
    tridentGraph.IsSource 0 ∧ tridentGraph.IsSource 2 ∧
      tridentGraph.IsSource 3 ∧ ¬ tridentGraph.IsSource 1 :=
  ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun _ h ↦ by simp at h, fun h ↦ by simpa using h 0⟩

/-- Figure 4(b) (`tri2.pdf`): confounded trident graph $C \to X$, $C \to Z$, $X \to Z$, $Y \to Z$
on `Fin 4` ($0 = X$, $1 = Z$, $2 = Y$, $3 = C$). -/
def confoundedTridentGraph : Digraph (Fin 4) where
  Adj u v := (u = 3 ∧ v = 0) ∨ ((u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1)

/-- Definitional unfolding of `confoundedTridentGraph`. -/
lemma confoundedTridentGraph_def :
    confoundedTridentGraph =
      ⟨fun u v ↦ (u = 3 ∧ v = 0) ∨ ((u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1)⟩ := by rfl

/-- Adjacency characterization for `confoundedTridentGraph`. -/
@[simp] theorem confoundedTridentGraph_adj (u v : Fin 4) :
    confoundedTridentGraph.Adj u v ↔
      (u = 3 ∧ v = 0) ∨ ((u = 0 ∨ u = 2 ∨ u = 3) ∧ v = 1) := .rfl

/-- `confoundedTridentGraph` is acyclic. -/
theorem isAcyclic_confoundedTridentGraph : confoundedTridentGraph.IsAcyclic :=
  isAcyclic_of_rank (fun | 3 => 0 | 2 => 0 | 0 => 1 | 1 => 2)
    (by
      rintro u v (⟨rfl, rfl⟩ | ⟨hu, rfl⟩)
      · decide
      · rcases hu with rfl | rfl | rfl <;> decide)

/-- In `confoundedTridentGraph`, $Y$ (`2`) and $C$ (`3`) are sources while $X$ (`0`) and $Z$ (`1`)
are not. -/
theorem isSource_confoundedTridentGraph :
    confoundedTridentGraph.IsSource 2 ∧ confoundedTridentGraph.IsSource 3 ∧
      ¬ confoundedTridentGraph.IsSource 0 ∧ ¬ confoundedTridentGraph.IsSource 1 :=
  ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun h ↦ by simpa using h 3, fun h ↦ by simpa using h 0⟩

end Graphs

section CompatibilityAndMinimax

/-- Compatibility predicate for conditional probabilities $z(b, i) = P(Z = 1 \mid X = b, Y = i)$
given $q_x = P^E(X = 1) \in (0, 1)$, $p_{y_i} = P(Y = i)$, target marginals $(p^T_{10}, p^T_{11})$,
and external marginals $p^E_{1i} = P^E(Z = 1 \mid Y = i)$. -/
def IsCompatibleCond (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ)
    (pT10 pT11 : ℝ) (pE : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) : Prop :=
  (∀ b i, 0 ≤ z b i ∧ z b i ≤ 1) ∧
    (∑ i : Fin (N + 1), py i * z false i = pT10) ∧
    (∑ i : Fin (N + 1), py i * z true i = pT11) ∧
    (∀ i : Fin (N + 1), qx * z true i + (1 - qx) * z false i = pE i)

/-- Definitional characterization of `IsCompatibleCond`. -/
lemma isCompatibleCond_iff (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ)
    (pT10 pT11 : ℝ) (pE : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) :
    IsCompatibleCond N qx py pT10 pT11 pE z ↔
      (∀ b i, 0 ≤ z b i ∧ z b i ≤ 1) ∧
        (∑ i : Fin (N + 1), py i * z false i = pT10) ∧
        (∑ i : Fin (N + 1), py i * z true i = pT11) ∧
        (∀ i : Fin (N + 1), qx * z true i + (1 - qx) * z false i = pE i) :=
  .rfl

/-- Stratified Dawid lower bound operator $\Delta(z)$ for conditional probabilities $z(b, i)$. -/
def deltaOfCond (N : ℕ) (py : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), py i * max 0 (z true i - z false i)

/-- Stratified Dawid upper defect operator $\Gamma(z)$ for conditional probabilities $z(b, i)$. -/
def gammaOfCond (N : ℕ) (py : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), py i * max 0 (z true i - (1 - z false i))

/-- Definitional unfolding of `deltaOfCond`. -/
lemma deltaOfCond_def (N : ℕ) (py : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) :
    deltaOfCond N py z = ∑ i : Fin (N + 1), py i * max 0 (z true i - z false i) := by rfl

/-- Definitional unfolding of `gammaOfCond`. -/
lemma gammaOfCond_def (N : ℕ) (py : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) :
    gammaOfCond N py z = ∑ i : Fin (N + 1), py i * max 0 (z true i - (1 - z false i)) := by rfl

/-- Nonnegativity of `deltaOfCond` when stratum weights are nonnegative. -/
lemma deltaOfCond_nonneg {N : ℕ} {py : Fin (N + 1) → ℝ} (hpy : ∀ i, 0 ≤ py i)
    (z : Bool → Fin (N + 1) → ℝ) : 0 ≤ deltaOfCond N py z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpy i) (le_max_left 0 _)

/-- Nonnegativity of `gammaOfCond` when stratum weights are nonnegative. -/
lemma gammaOfCond_nonneg {N : ℕ} {py : Fin (N + 1) → ℝ} (hpy : ∀ i, 0 ≤ py i)
    (z : Bool → Fin (N + 1) → ℝ) : 0 ≤ gammaOfCond N py z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpy i) (le_max_left 0 _)

/-- Fundamental marginal compatibility identity:
$p^T_{11} q_x + p^T_{10} (1 - q_x) = \sum_{i = 0}^N p_{y_i} p^E_{1i}$. -/
theorem compatibility_identity {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i := by
  rcases hz with ⟨_, h0, h1, he⟩
  calc pT11 * qx + pT10 * (1 - qx)
      = (∑ i, py i * z true i) * qx + (∑ i, py i * z false i) * (1 - qx) := by rw [h0, h1]
    _ = ∑ i, py i * (qx * z true i + (1 - qx) * z false i) := by
          simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∑ i, py i * pE i := by simp_rw [he]

/-- **Equations (4)--(5) (`eq:max-baby-form`, `eq:max-adult-form`)**: over any nonempty
compatible set $S$ of conditional parameters with $\Delta(z) \ge 0$ and $\Gamma(z) \ge 0$, if every
compatible $z \in S$ bounds $\mathrm{PNS} \in [\Delta(z), p^T_{11} - \Gamma(z)]$, then
$\inf_{z \in S} \Delta(z) \le \mathrm{PNS} \le \sup_{z \in S} (p^T_{11} - \Gamma(z)) =
p^T_{11} - \inf_{z \in S} \Gamma(z)$. -/
theorem minimax_envelope_eq {α : Type*} (S : Set α) (hne : S.Nonempty)
    (Δ Γ : α → ℝ) (hΔ0 : ∀ a ∈ S, 0 ≤ Δ a) (hΓ0 : ∀ a ∈ S, 0 ≤ Γ a)
    (pT11 pns : ℝ) (hpns : ∀ a ∈ S, Δ a ≤ pns ∧ pns ≤ pT11 - Γ a) :
    sInf (Δ '' S) ≤ pns ∧ pns ≤ sSup ((fun a ↦ pT11 - Γ a) '' S) ∧
      sSup ((fun a ↦ pT11 - Γ a) '' S) = pT11 - sInf (Γ '' S) := by
  have hΔbdd : BddBelow (Δ '' S) := ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact hΔ0 a ha⟩
  have hΓbdd : BddBelow (Γ '' S) := ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact hΓ0 a ha⟩
  have hUbdd : BddAbove ((fun a ↦ pT11 - Γ a) '' S) :=
    ⟨pT11, by rintro _ ⟨a, ha, rfl⟩; linarith [hΓ0 a ha]⟩
  rcases hne with ⟨a₀, ha₀⟩
  have hle1 : sInf (Δ '' S) ≤ pns :=
    csInf_le hΔbdd ⟨a₀, ha₀, rfl⟩ |>.trans (hpns a₀ ha₀).1
  have hle2 : pns ≤ sSup ((fun a ↦ pT11 - Γ a) '' S) :=
    (hpns a₀ ha₀).2.trans (le_csSup hUbdd ⟨a₀, ha₀, rfl⟩)
  have heq : sSup ((fun a ↦ pT11 - Γ a) '' S) = pT11 - sInf (Γ '' S) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ ⟨a₀, ha₀⟩) ?_
      rintro _ ⟨a, ha, rfl⟩
      linarith [csInf_le hΓbdd ⟨a, ha, rfl⟩]
    · have hge : pT11 - sSup ((fun a ↦ pT11 - Γ a) '' S) ≤ sInf (Γ '' S) := by
        refine le_csInf (Set.Nonempty.image _ ⟨a₀, ha₀⟩) ?_
        rintro _ ⟨a, ha, rfl⟩
        have hsup := le_csSup hUbdd ⟨a, ha, rfl⟩
        linarith
      linarith
  exact ⟨hle1, hle2, heq⟩

end CompatibilityAndMinimax

section SharedProbLemmas

/-- Conditional `Measure.real` of `t` given measurable `s` equals `P.real (s ∩ t) / P.real s`. -/
lemma cond_real_apply_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s t : Set Ω} (hs : MeasurableSet s) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- Real measure of an intersection of preimages of independent measurable functions factors as
the product of marginal real measures. -/
lemma measureReal_inter_eq_mul_of_indepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {f : Ω → α} {g : Ω → β} (hind : IndepFun f g P)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  rw [Measure.real, hind.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]
  rfl

/-- Law of total probability over a measurable `Bool`-valued partition `X`. -/
lemma cond_real_bin_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → Bool} (hX : Measurable X) (s : Set Ω) :
    μ.real s =
      μ.real {ω | X ω = true} * (μ[|{ω | X ω = true}]).real s +
        μ.real {ω | X ω = false} * (μ[|{ω | X ω = false}]).real s := by
  have hsT : MeasurableSet {ω | X ω = true} := hX (measurableSet_singleton true)
  have hsF : MeasurableSet {ω | X ω = false} := hX (measurableSet_singleton false)
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := s) hsT
  have hdiff : s \ {ω | X ω = true} = s ∩ {ω | X ω = false} := by
    ext ω; simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, Bool.not_eq_true]
  rw [hdiff] at hsplit
  have hterm (b : Bool) (hsb : MeasurableSet {ω | X ω = b}) :
      μ.real {ω | X ω = b} * (μ[|{ω | X ω = b}]).real s = μ.real (s ∩ {ω | X ω = b}) := by
    rw [cond_real_apply_eq_div hsb]
    by_cases hb : μ {ω | X ω = b} = 0
    · have hbr : μ.real {ω | X ω = b} = 0 := (measureReal_eq_zero_iff).mpr hb
      have hsbr : μ.real (s ∩ {ω | X ω = b}) = 0 :=
        (measureReal_eq_zero_iff).mpr (measure_mono_null Set.inter_subset_right hb)
      rw [hbr, zero_mul, hsbr]
    · have hbr : μ.real {ω | X ω = b} ≠ 0 := (measureReal_ne_zero_iff).mpr hb
      rw [Set.inter_comm {ω | X ω = b} s, mul_div_cancel₀ _ hbr]
  rw [hterm true hsT, hterm false hsF, hsplit]

/-- Complement rule for a `Bool`-valued measurable variable under a probability measure. -/
lemma prob_real_false_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → Bool} (hZ : Measurable Z) :
    μ.real {ω | Z ω = false} = 1 - μ.real {ω | Z ω = true} := by
  have hU1 : μ.real Set.univ = 1 := by simp [Measure.real]
  have hsZ : MeasurableSet {ω | Z ω = true} := hZ (measurableSet_singleton true)
  have hs := measureReal_add_measureReal_compl (μ := μ) hsZ
  have hc : ({ω | Z ω = true}ᶜ : Set Ω) = {ω | Z ω = false} := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, Bool.not_eq_true]
  rw [hc, hU1] at hs
  linarith

/-- Conditional probability of `W = w` given `(A = a, B = b)` reduces to marginal `P(W = w)`
when `(A, B)` is independent of `W`. -/
lemma cond_real_eq_of_indepFun_prod {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {W : Ω → Bool}
    (hA : Measurable A) (hB : Measurable B)
    (a : α) (b : β) (hab : P {ω | A ω = a ∧ B ω = b} ≠ 0)
    (hind : IndepFun (fun ω ↦ (A ω, B ω)) W P) (w : Bool) :
    (P[|{ω | A ω = a ∧ B ω = b}]).real {ω | W ω = w} = P.real {ω | W ω = w} := by
  have hs : MeasurableSet {ω | A ω = a ∧ B ω = b} :=
    (hA (measurableSet_singleton a)).inter (hB (measurableSet_singleton b))
  have hpre : {ω | A ω = a ∧ B ω = b} = (fun ω ↦ (A ω, B ω)) ⁻¹' {(a, b)} := by
    ext ω; simp [Prod.ext_iff]
  have hpreW : {ω | W ω = w} = W ⁻¹' {w} := rfl
  rw [cond_real_apply_eq_div hs, hpre, hpreW]
  have hmul := measureReal_inter_eq_mul_of_indepFun hind (measurableSet_singleton (a, b))
    (measurableSet_singleton w)
  have hr : P.real ((fun ω ↦ (A ω, B ω)) ⁻¹' {(a, b)}) ≠ 0 := by
    rw [← hpre]; exact (measureReal_ne_zero_iff).mpr hab
  rw [hmul, mul_div_cancel_left₀ _ hr]

/-- Marginalization over independent finite fiber variable `Y`:
$P(Z = 1 \mid X = b) = \sum_y P(Y = y) P(Z = 1 \mid X = b, Y = y)$. -/
lemma cond_fiber_sum_eq {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Bool} {Y : Ω → ι} {Z : Ω → Bool} (hX : Measurable X) (hY : Measurable Y)
    (hindXY : IndepFun X Y P) (b : Bool) (hb' : P {ω | X ω = b} ≠ 0) :
    (P[|{ω | X ω = b}]).real {ω | Z ω = true} =
      ∑ y : ι, P.real {ω | Y ω = y} * (P[|{ω | X ω = b ∧ Y ω = y}]).real {ω | Z ω = true} := by
  have : IsProbabilityMeasure (P[|{ω | X ω = b}]) := cond_isProbabilityMeasure hb'
  have hpre : ∀ S : Finset ι,
      (P[|{ω | X ω = b}]) ({ω | Z ω = true} ∩ Y ⁻¹' (S : Set ι)) =
        ∑ y ∈ S, (P[|{ω | X ω = b}]) ({ω | Z ω = true} ∩ {ω | Y ω = y}) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert y S hy ih =>
      have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
      have hsp := measure_inter_add_sdiff (μ := P[|{ω | X ω = b}])
        ({ω | Z ω = true} ∩ Y ⁻¹' insert y (S : Set ι)) hYs
      have hinter : ({ω | Z ω = true} ∩ Y ⁻¹' insert y (S : Set ι)) ∩ {ω | Y ω = y} =
          {ω | Z ω = true} ∩ {ω | Y ω = y} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hz, _⟩, hy⟩; exact ⟨hz, hy⟩
        · rintro ⟨hz, hy⟩; exact ⟨⟨hz, Or.inl hy⟩, hy⟩
      have hdiff : ({ω | Z ω = true} ∩ Y ⁻¹' insert y (S : Set ι)) \ {ω | Y ω = y} =
          {ω | Z ω = true} ∩ Y ⁻¹' (S : Set ι) := by
        ext ω
        simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_insert_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hz, hyS⟩, hne⟩
          rcases hyS with rfl | hm
          · exact (hne rfl).elim
          · exact ⟨hz, hm⟩
        · rintro ⟨hz, hm⟩
          exact ⟨⟨hz, Or.inr hm⟩, fun heq ↦ hy (heq ▸ hm)⟩
      rw [hinter, hdiff] at hsp
      rw [Finset.coe_insert, ← hsp, ih, Finset.sum_insert hy]
  have hsum : (P[|{ω | X ω = b}]) {ω | Z ω = true} =
      ∑ y : ι, (P[|{ω | X ω = b}]) ({ω | Z ω = true} ∩ {ω | Y ω = y}) := by
    have huniv : {ω | Z ω = true} ∩ Y ⁻¹' ((Finset.univ : Finset ι) : Set ι) =
        {ω | Z ω = true} := by ext ω; simp
    conv_lhs => rw [← huniv]
    exact hpre Finset.univ
  have hreal : (P[|{ω | X ω = b}]).real {ω | Z ω = true} =
      ∑ y : ι, (P[|{ω | X ω = b}]).real ({ω | Z ω = true} ∩ {ω | Y ω = y}) := by
    rw [Measure.real, hsum, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  rw [hreal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hYs : MeasurableSet {ω | Y ω = y} := hY (measurableSet_singleton y)
  have hXs : MeasurableSet {ω | X ω = b} := hX (measurableSet_singleton b)
  have hYcond : (P[|{ω | X ω = b}]).real {ω | Y ω = y} = P.real {ω | Y ω = y} := by
    rw [cond_real_apply_eq_div hXs]
    have hmul := measureReal_inter_eq_mul_of_indepFun hindXY (measurableSet_singleton b)
      (measurableSet_singleton y)
    have hxpre : X ⁻¹' {b} = {ω | X ω = b} := rfl
    have hypre : Y ⁻¹' {y} = {ω | Y ω = y} := rfl
    rw [hxpre, hypre] at hmul
    rw [hmul, mul_div_cancel_left₀ _ ((measureReal_ne_zero_iff).mpr hb')]
  have hcc : (P[|{ω | X ω = b}])[|{ω | Y ω = y}] = P[|{ω | X ω = b ∧ Y ω = y}] := by
    rw [cond_cond_eq_cond_inter hXs hYs]
    congr 1
  rw [← hYcond, ← hcc, cond_real_apply_eq_div hYs]
  by_cases hy : (P[|{ω | X ω = b}]) {ω | Y ω = y} = 0
  · have hyr : (P[|{ω | X ω = b}]).real {ω | Y ω = y} = 0 := (measureReal_eq_zero_iff).mpr hy
    have hsyr : (P[|{ω | X ω = b}]).real ({ω | Z ω = true} ∩ {ω | Y ω = y}) = 0 :=
      (measureReal_eq_zero_iff).mpr (measure_mono_null Set.inter_subset_right hy)
    rw [hsyr, hyr, zero_mul]
  · have hyr : (P[|{ω | X ω = b}]).real {ω | Y ω = y} ≠ 0 := (measureReal_ne_zero_iff).mpr hy
    rw [Set.inter_comm {ω | Y ω = y} {ω | Z ω = true}, mul_div_cancel₀ _ hyr]

end SharedProbLemmas

end

end Papers.arxiv_2310_08406
