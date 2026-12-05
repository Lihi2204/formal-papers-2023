module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2310_14977.Turnstile
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Poissonized $F$-PCSA Construction, State Characterization (Theorem 1), and Concrete Space

This module formalizes Sections 2.2–2.3 (`main.tex:417-490`) of Dingyu Wang, *Probabilistic
Counting in Generalized Turnstile Models* (`arXiv:2310.14977`):

* `poissonSubsketchAlgorithm` and `poissonSubsketchState`: the Poissonized single-subsketch update
  rule (`main.tex:431-442`) and its linear relation `poissonSubsketchAlgorithm_state_eq`
  (`eq:six`, `main.tex:459`).
* **Theorem 1** (`thm_char_typcsa_state`, `thm:char_typcsa_state`, `main.tex:449-490`): mutual
  independence of $(S_i)_{i \in \mathbb{Z}}$ and the exact non-zero probability
  $\mathbb{P}(S_i \ne 0) = (1 - e^{-\|x\|_0 m^{-1} 2^{-i-\theta}}) (1 - |F|^{-1})$.
* Concrete Poissonized probability space (`hitZeroProb`, `hitBernoulliMeasure`, `entryMeasure`,
  `hashTableMeasure`, `hashTableKernel`, `offsetMeasure`, `subsketchMeasure`) realizing all
  assumptions of Sections 2.1–2.2 unconditionally.
* **Source-note counterexample** (`thm_char_typcsa_state_literal_exp_false`): disproof of the
  literal `e^{-i-\theta}` expression printed at `main.tex:453` on the concrete Poissonized model
  for $F = \mathbb{F}_2$, $U = \mathrm{Fin}\,1$, $x = (1)$, $m = 1$, $\theta = 0$, $i = 1$.
-/

public section

namespace Papers.arxiv_2310_14977

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ### Poissonized Single-Subsketch Construction (§2.2, `main.tex:417-445`) -/

section PoissonConstruction

/-- The Poissonized single-subsketch update algorithm (`main.tex:431-442`) driven by tables
`H : U → ℤ → Bool` and `G : U → ℤ → F`: initialized to `0`, upon receiving `(v, k)` it updates
`s i ← s i + k * (if H v i then 1 else 0) * G v i` for every `i : ℤ`. -/
def poissonSubsketchAlgorithm {U F : Type*} [Semiring F]
    (H : U → ℤ → Bool) (G : U → ℤ → F) :
    Cslib.Streaming.Algorithm (ℤ → F) (TurnstileUpdate U F) (ℤ → F) where
  init := 0
  update s uk i := s i + uk.2 * (if H uk.1 i then (1 : F) else 0) * G uk.1 i
  output := id

/-- The closed-form linear memory state $S_i = \sum_{v \in U} x_v H_{v,i} G_{v,i}$
(`eq:six`, `main.tex:459`). -/
def poissonSubsketchState {U F : Type*} [Fintype U] [Semiring F]
    (x : U → F) (H : U → ℤ → Bool) (G : U → ℤ → F) (i : ℤ) : F :=
  ∑ v : U, x v * (if H v i then (1 : F) else 0) * G v i

/-- Measurability of the $j$-th coordinate of `poissonSubsketchState` as a function of the
infinite hash table `(H, G) : U × ℤ → Bool × F`. -/
lemma measurable_poissonSubsketchState_coord {U F : Type*} [Fintype U] [Semiring F]
    [Countable F] [MeasurableSpace F] [DiscreteMeasurableSpace F] (x : U → F) (j : ℤ) :
    Measurable (fun ω : U × ℤ → Bool × F ↦ poissonSubsketchState x
      (fun v l ↦ (ω (v, l)).1) (fun v l ↦ (ω (v, l)).2) j) := by
  unfold poissonSubsketchState
  exact Finset.measurable_sum Finset.univ fun v _ ↦
    (Measurable.of_discrete (f := fun p : Bool × F ↦
      x v * (if p.1 then (1 : F) else 0) * p.2)).comp (measurable_pi_apply (v, j))

private theorem poissonSubsketch_foldl_apply {U F : Type*} [Semiring F]
    (H : U → ℤ → Bool) (G : U → ℤ → F) (s0 : ℤ → F) (stream : List (TurnstileUpdate U F))
    (i : ℤ) :
    (stream.foldl
      (fun s uk j ↦ s j + uk.2 * (if H uk.1 j then (1 : F) else 0) * G uk.1 j) s0) i =
      s0 i + (stream.map (fun uk ↦ uk.2 * (if H uk.1 i then (1 : F) else 0) * G uk.1 i)).sum := by
  induction stream generalizing s0 with
  | nil => simp
  | cons uk stream ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

/-- Exact linear relation (`eq:six`, `main.tex:459`): after processing any stream `stream`, the
Poissonized subsketch memory state equals `poissonSubsketchState (turnstileState stream) H G`. -/
theorem poissonSubsketchAlgorithm_state_eq {U F : Type*} [Fintype U] [DecidableEq U] [Semiring F]
    (H : U → ℤ → Bool) (G : U → ℤ → F) (stream : List (TurnstileUpdate U F)) (i : ℤ) :
    (poissonSubsketchAlgorithm H G).state stream i =
      poissonSubsketchState (turnstileState stream) H G i := by
  change (stream.foldl
    (fun s uk j ↦ s j + uk.2 * (if H uk.1 j then (1 : F) else 0) * G uk.1 j)
    (0 : ℤ → F)) i = _
  rw [poissonSubsketch_foldl_apply, Pi.zero_apply, zero_add]
  unfold poissonSubsketchState
  induction stream with
  | nil => simp [turnstileState_apply]
  | cons uk stream ih =>
    have hstate : turnstileState (uk :: stream) = turnstileState [uk] + turnstileState stream := by
      simpa using turnstileState_append [uk] stream
    rw [hstate]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [← ih]
    congr 1
    symm
    rw [Finset.sum_eq_single uk.1]
    · simp [turnstileState_apply]
    · intro v _ hvu
      simp [turnstileState_apply, Ne.symm hvu]
    · intro hnot
      exact absurd (Finset.mem_univ uk.1) hnot

end PoissonConstruction

/-! ### Theorem 1: Characterization of $F$-PCSA's State (`thm:char_typcsa_state`) -/

section StateCharacterization

private lemma iIndepFun_col_of_prod {Ω U α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite U] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Finite α] {X : U → ℤ → Ω → α}
    (hmeas : ∀ v i, Measurable (X v i))
    (hindep : iIndepFun (fun (p : U × ℤ) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun i : ℤ ↦ fun ω (v : U) ↦ X v i ω) P := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype α := Fintype.ofFinite α
  have hrow_meas : ∀ i : ℤ, Measurable (fun ω (v : U) ↦ X v i ω) :=
    fun i ↦ Measurable.of_eval (fun v ↦ hmeas v i)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hrow_meas]
  apply Measure.eq_infinitePi
  intro s t _
  rw [Measure.map_apply (Measurable.of_eval hrow_meas)
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  let T : Finset ((i : s) → (U → α)) := Fintype.piFinset (fun i : s ↦ (t i.1).toFinset)
  have hpre_fin :
      (fun ω (i : ℤ) (v : U) ↦ X v i ω) ⁻¹' Set.pi (↑s) t =
        ⋃ f ∈ T, ⋂ i : s, {ω | (fun v ↦ X v i.1 ω) = f i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, T, Fintype.mem_piFinset, Set.mem_toFinset]
    constructor
    · intro h
      exact ⟨fun i v ↦ X v i.1 ω, fun i ↦ h i.1 i.2, fun _ ↦ rfl⟩
    · rintro ⟨f, hft, hfeq⟩ i hi
      rw [hfeq ⟨i, hi⟩]
      exact hft ⟨i, hi⟩
  rw [hpre_fin, measure_biUnion_finset]
  · have hterm : ∀ f : (i : s) → (U → α),
        P (⋂ i : s, {ω | (fun v ↦ X v i.1 ω) = f i}) =
          ∏ i : s, P {ω | (fun v ↦ X v i.1 ω) = f i} := by
      intro f
      have h1 : (⋂ i : s, {ω | (fun v ↦ X v i.1 ω) = f i}) =
          ⋂ p : U × s, {ω | X p.1 p.2.1 ω = f p.2 p.1} := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, funext_iff, Prod.forall]
        exact ⟨fun h v i ↦ h i v, fun h i v ↦ h v i⟩
      have hprod_meas :
          P (⋂ p : U × s, {ω | X p.1 p.2.1 ω = f p.2 p.1}) =
            ∏ p : U × s, P {ω | X p.1 p.2.1 ω = f p.2 p.1} := by
        let emb : U × s ↪ U × ℤ :=
          ⟨fun p ↦ (p.1, p.2.1), fun ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ h ↦ by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Subtype.ext h.2)⟩
        have hind_sub : iIndepFun (fun p : U × s ↦ fun ω ↦ X p.1 p.2.1 ω) P :=
          hindep.precomp emb.injective
        exact hind_sub.meas_iInter (fun p ↦ ⟨{f p.2 p.1}, MeasurableSet.of_discrete, rfl⟩)
      have hrow : ∀ i : s,
          P {ω | (fun v ↦ X v i.1 ω) = f i} = ∏ v : U, P {ω | X v i.1 ω = f i v} := by
        intro i
        have h1i : {ω | (fun v ↦ X v i.1 ω) = f i} = ⋂ v : U, {ω | X v i.1 ω = f i v} := by
          ext ω; simp [funext_iff]
        rw [h1i]
        have hind_i : iIndepFun (fun v : U ↦ fun ω ↦ X v i.1 ω) P :=
          hindep.precomp (g := fun v : U ↦ (v, i.1)) (fun v₁ v₂ h ↦ by simpa using h)
        exact hind_i.meas_iInter (fun v ↦ ⟨{f i v}, MeasurableSet.of_discrete, rfl⟩)
      rw [h1, hprod_meas, Fintype.prod_prod_type_right]
      congr 1; ext i; exact (hrow i).symm
    calc
      ∑ f ∈ T, P (⋂ i : s, {ω | (fun v ↦ X v i.1 ω) = f i})
          = ∑ f ∈ T, ∏ i : s, P {ω | (fun v ↦ X v i.1 ω) = f i} := by
        apply Finset.sum_congr rfl; intro f _; exact hterm f
      _ = ∏ i : s, ∑ g ∈ (t i.1).toFinset, P {ω | (fun v ↦ X v i.1 ω) = g} :=
        (Finset.prod_univ_sum (t := fun i : s ↦ (t i.1).toFinset)
          (f := fun i g ↦ P {ω | (fun v ↦ X v i.1 ω) = g})).symm
      _ = ∏ i : s, P ((fun ω (v : U) ↦ X v i.1 ω) ⁻¹' t i.1) := by
        congr 1; ext i
        rw [← measure_biUnion_finset]
        · congr 1; ext ω; simp
        · intro g₁ _ g₂ _ hne
          change Disjoint _ _
          rw [Set.disjoint_left]
          intro ω h1 h2; exact hne (h1.symm.trans h2)
        · intro g _; exact hrow_meas i.1 (measurableSet_singleton g)
      _ = ∏ i ∈ s, (P.map (fun ω (v : U) ↦ X v i ω)) (t i) := by
        rw [Finset.prod_coe_sort s (fun i ↦ P ((fun ω (v : U) ↦ X v i ω) ⁻¹' t i))]
        apply Finset.prod_congr rfl
        intro i _
        exact (Measure.map_apply (hrow_meas i) MeasurableSet.of_discrete).symm
  · intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i v
    have hi1 : (fun w ↦ X w i.1 ω) = f₁ i := by simpa using Set.mem_iInter.mp h1 i
    have hi2 : (fun w ↦ X w i.1 ω) = f₂ i := by simpa using Set.mem_iInter.mp h2 i
    exact congrFun (hi1.symm.trans hi2) v
  · intro f _
    exact MeasurableSet.iInter fun i ↦ hrow_meas i.1 (measurableSet_singleton (f i))

private lemma iIndepFun_pair_of_indep_tables {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite α] [Finite β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {A : ℤ → Ω → α} {B : ℤ → Ω → β}
    (hA_meas : ∀ i, Measurable (A i)) (hB_meas : ∀ i, Measurable (B i))
    (hA_indep : iIndepFun A P) (hB_indep : iIndepFun B P)
    (hAB_indep : IndepFun (fun ω i ↦ A i ω) (fun ω i ↦ B i ω) P) :
    iIndepFun (fun i ω ↦ (A i ω, B i ω)) P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hpair_meas : ∀ i : ℤ, Measurable (fun ω ↦ (A i ω, B i ω)) :=
    fun i ↦ (hA_meas i).prodMk (hB_meas i)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hpair_meas]
  apply Measure.eq_infinitePi
  intro s t _
  rw [Measure.map_apply (Measurable.of_eval hpair_meas)
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  let T : Finset ((i : s) → α × β) := Fintype.piFinset (fun i : s ↦ (t i.1).toFinset)
  have hpre :
      (fun ω (i : ℤ) ↦ (A i ω, B i ω)) ⁻¹' Set.pi (↑s) t =
        ⋃ f ∈ T, ⋂ i : s, {ω | (A i.1 ω, B i.1 ω) = f i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq, T, Fintype.mem_piFinset, Set.mem_toFinset]
    constructor
    · intro h
      exact ⟨fun i ↦ (A i.1 ω, B i.1 ω), fun i ↦ h i.1 i.2, fun _ ↦ rfl⟩
    · rintro ⟨f, hft, hfeq⟩ i hi
      rw [hfeq ⟨i, hi⟩]
      exact hft ⟨i, hi⟩
  rw [hpre, measure_biUnion_finset]
  · have hterm : ∀ f : (i : s) → α × β,
        P (⋂ i : s, {ω | (A i.1 ω, B i.1 ω) = f i}) =
          ∏ i : s, P {ω | (A i.1 ω, B i.1 ω) = f i} := by
      intro f
      have hsplit : (⋂ i : s, {ω | (A i.1 ω, B i.1 ω) = f i}) =
          ((fun ω i ↦ A i ω) ⁻¹' {g | ∀ i : s, g i.1 = (f i).1}) ∩
          ((fun ω i ↦ B i ω) ⁻¹' {g | ∀ i : s, g i.1 = (f i).2}) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Prod.ext_iff, forall_and]
      have hmA : MeasurableSet ({g : ℤ → α | ∀ i : s, g i.1 = (f i).1}) := by
        have : {g : ℤ → α | ∀ i : s, g i.1 = (f i).1} =
            ⋂ i : s, (fun g : ℤ → α ↦ g i.1) ⁻¹' {(f i).1} := by ext g; simp
        rw [this]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
      have hmB : MeasurableSet ({g : ℤ → β | ∀ i : s, g i.1 = (f i).2}) := by
        have : {g : ℤ → β | ∀ i : s, g i.1 = (f i).2} =
            ⋂ i : s, (fun g : ℤ → β ↦ g i.1) ⁻¹' {(f i).2} := by ext g; simp
        rw [this]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (measurableSet_singleton _)
      have hprod_AB :
          P (⋂ i : s, {ω | (A i.1 ω, B i.1 ω) = f i}) =
            P (⋂ i : s, {ω | A i.1 ω = (f i).1}) * P (⋂ i : s, {ω | B i.1 ω = (f i).2}) := by
        rw [hsplit, hAB_indep.measure_inter_preimage_eq_mul _ _ hmA hmB]
        congr 1 <;> (congr 1; ext ω; simp)
      have hA_prod : P (⋂ i : s, {ω | A i.1 ω = (f i).1}) =
          ∏ i : s, P {ω | A i.1 ω = (f i).1} :=
        (hA_indep.precomp Subtype.val_injective).meas_iInter
          (fun i ↦ ⟨{(f i).1}, MeasurableSet.of_discrete, rfl⟩)
      have hB_prod : P (⋂ i : s, {ω | B i.1 ω = (f i).2}) =
          ∏ i : s, P {ω | B i.1 ω = (f i).2} :=
        (hB_indep.precomp Subtype.val_injective).meas_iInter
          (fun i ↦ ⟨{(f i).2}, MeasurableSet.of_discrete, rfl⟩)
      have hsingle : ∀ i : s,
          P {ω | A i.1 ω = (f i).1} * P {ω | B i.1 ω = (f i).2} =
            P {ω | (A i.1 ω, B i.1 ω) = f i} := by
        intro i
        have hind_i : IndepFun (A i.1) (B i.1) P :=
          hAB_indep.comp (measurable_pi_apply i.1) (measurable_pi_apply i.1)
        change P (A i.1 ⁻¹' {(f i).1}) * P (B i.1 ⁻¹' {(f i).2}) = _
        rw [← hind_i.measure_inter_preimage_eq_mul {(f i).1} {(f i).2}
          (measurableSet_singleton _) (measurableSet_singleton _)]
        congr 1; ext ω; simp [Prod.ext_iff]
      rw [hprod_AB, hA_prod, hB_prod, ← Finset.prod_mul_distrib]
      congr 1; ext i; exact hsingle i
    calc
      ∑ f ∈ T, P (⋂ i : s, {ω | (A i.1 ω, B i.1 ω) = f i})
          = ∑ f ∈ T, ∏ i : s, P {ω | (A i.1 ω, B i.1 ω) = f i} := by
        apply Finset.sum_congr rfl; intro f _; exact hterm f
      _ = ∏ i : s, ∑ p ∈ (t i.1).toFinset, P {ω | (A i.1 ω, B i.1 ω) = p} :=
        (Finset.prod_univ_sum (t := fun i : s ↦ (t i.1).toFinset)
          (f := fun i p ↦ P {ω | (A i.1 ω, B i.1 ω) = p})).symm
      _ = ∏ i : s, P ((fun ω ↦ (A i.1 ω, B i.1 ω)) ⁻¹' t i.1) := by
        congr 1; ext i
        rw [← measure_biUnion_finset]
        · congr 1; ext ω; simp
        · intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
        · intro p _; exact hpair_meas i.1 (measurableSet_singleton p)
      _ = ∏ i ∈ s, (P.map (fun ω ↦ (A i ω, B i ω))) (t i) := by
        rw [Finset.prod_coe_sort s (fun i ↦ P ((fun ω ↦ (A i ω, B i ω)) ⁻¹' t i))]
        apply Finset.prod_congr rfl
        intro i _
        exact (Measure.map_apply (hpair_meas i) MeasurableSet.of_discrete).symm
  · intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i
    · have h1i : (A i.1 ω, B i.1 ω) = f₁ i := by simpa using Set.mem_iInter.mp h1 i
      have h2i : (A i.1 ω, B i.1 ω) = f₂ i := by simpa using Set.mem_iInter.mp h2 i
      exact congrArg Prod.fst (h1i.symm.trans h2i)
    · have h1i : (A i.1 ω, B i.1 ω) = f₁ i := by simpa using Set.mem_iInter.mp h1 i
      have h2i : (A i.1 ω, B i.1 ω) = f₂ i := by simpa using Set.mem_iInter.mp h2 i
      exact congrArg Prod.snd (h1i.symm.trans h2i)
  · intro f _
    exact MeasurableSet.iInter fun i ↦ hpair_meas i.1 (measurableSet_singleton (f i))

/-- **Theorem 1 (Characterization of $F$-PCSA's state)** (`thm:char_typcsa_state`,
`main.tex:449-490`, using the intended base-2 rate $2^{-i-\theta}$ from `main.tex:425, 487`; see
`thm_char_typcsa_state_literal_exp_false` below for the literal `e^{-i-\theta}` typo at
`main.tex:453`):
Fix a stream state $x \in F^U$ and offset $\theta \in \mathbb{R}$, with mutually independent
tables $H = (H_{v,i})$ and $G = (G_{v,i})$ such that
$\mathbb{P}(H_{v,i} = 0) = e^{-m^{-1} 2^{-i-\theta}}$
and $G_{v,i} \sim \mathrm{Unif}(F)$. Then for $S_i = \sum_{v \in U} x_v H_{v,i} G_{v,i}$:
1. The coordinates $(S_i)_{i \in \mathbb{Z}}$ are mutually independent.
2. For every $i \in \mathbb{Z}$,
   $\mathbb{P}(S_i \ne 0) = (1 - e^{-\|x\|_0 m^{-1} 2^{-i-\theta}}) (1 - |F|^{-1})$. -/
theorem thm_char_typcsa_state {Ω U F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype U]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {m : ℕ} (x : U → F) (θ : ℝ)
    {H : U → ℤ → Ω → Bool} {G : U → ℤ → Ω → F}
    (hH_meas : ∀ v i, Measurable (H v i))
    (hG_meas : ∀ v i, Measurable (G v i))
    (hH_indep : iIndepFun (fun (p : U × ℤ) ω ↦ H p.1 p.2 ω) P)
    (hG_indep : iIndepFun (fun (p : U × ℤ) ω ↦ G p.1 p.2 ω) P)
    (hHG_indep : IndepFun (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω)
      (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) P)
    (hH_zero : ∀ v i, P {ω | H v i ω = false} =
      ENNReal.ofReal (Real.exp (-(m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ))))
    (hG_unif : ∀ v i, P.map (G v i) = uniformFieldMeasure F) :
    let S : ℤ → Ω → F := fun i ω ↦ poissonSubsketchState x (fun v j ↦ H v j ω)
      (fun v j ↦ G v j ω) i
    iIndepFun S P ∧
    ∀ i : ℤ, P.real {ω | S i ω ≠ 0} =
      (1 - Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ))) *
        (1 - (Fintype.card F : ℝ)⁻¹) := by
  classical
  intro S
  have hH_col_meas : ∀ i : ℤ, Measurable (fun ω (v : U) ↦ H v i ω) :=
    fun i ↦ Measurable.of_eval (fun v ↦ hH_meas v i)
  have hG_col_meas : ∀ i : ℤ, Measurable (fun ω (v : U) ↦ G v i ω) :=
    fun i ↦ Measurable.of_eval (fun v ↦ hG_meas v i)
  have hH_col_indep : iIndepFun (fun i : ℤ ↦ fun ω (v : U) ↦ H v i ω) P :=
    iIndepFun_col_of_prod hH_meas hH_indep
  have hG_col_indep : iIndepFun (fun i : ℤ ↦ fun ω (v : U) ↦ G v i ω) P :=
    iIndepFun_col_of_prod hG_meas hG_indep
  have hHG_col_indep :
      IndepFun (fun ω (i : ℤ) (v : U) ↦ H v i ω) (fun ω (i : ℤ) (v : U) ↦ G v i ω) P := by
    have hflipH : Measurable (fun f : U × ℤ → Bool ↦ fun i v ↦ f (v, i)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun v ↦ measurable_pi_apply (v, i)
    have hflipG : Measurable (fun f : U × ℤ → F ↦ fun i v ↦ f (v, i)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun v ↦ measurable_pi_apply (v, i)
    exact hHG_indep.comp hflipH hflipG
  have hpair_indep :
      iIndepFun (fun i : ℤ ↦ fun ω ↦ ((fun v : U ↦ H v i ω), (fun v : U ↦ G v i ω))) P :=
    iIndepFun_pair_of_indep_tables hH_col_meas hG_col_meas hH_col_indep hG_col_indep hHG_col_indep
  refine ⟨?_, ?_⟩
  · let evalRow : (U → Bool) × (U → F) → F :=
      fun p ↦ ∑ v : U, x v * (if p.1 v then (1 : F) else 0) * p.2 v
    have heval_meas : ∀ _i : ℤ, Measurable evalRow := fun _ ↦ Measurable.of_discrete
    have hcomp := hpair_indep.comp (fun _ ↦ evalRow) heval_meas
    have hSeq : S = fun i ↦ evalRow ∘ (fun ω ↦ ((fun v : U ↦ H v i ω), (fun v : U ↦ G v i ω))) := by
      funext i ω; rfl
    rw [hSeq]
    exact hcomp
  · intro i
    have hHG_i : IndepFun (fun ω (v : U) ↦ H v i ω) (fun ω (v : U) ↦ G v i ω) P :=
      hHG_col_indep.comp (measurable_pi_apply i) (measurable_pi_apply i)
    have hG_i_indep : iIndepFun (fun v : U ↦ G v i) P :=
      hG_indep.precomp (g := fun v : U ↦ (v, i)) (fun v₁ v₂ h ↦ by simpa using h)
    have hpart :
        {ω | S i ω ≠ 0} =
          ⋃ h : U → Bool,
            ({ω | (fun v ↦ H v i ω) = h} ∩
              {ω | ∑ v : U, (x v * (if h v then (1 : F) else 0)) * G v i ω ≠ 0}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, S, poissonSubsketchState]
      constructor
      · intro hne
        exact ⟨fun v ↦ H v i ω, rfl, hne⟩
      · rintro ⟨h, hh, hne⟩
        rw [← hh] at hne
        exact hne
    have hmeas_union :
        P {ω | S i ω ≠ 0} =
          ∑ h : U → Bool,
            P {ω | (fun v ↦ H v i ω) = h} *
              P {ω | ∑ v : U, (x v * (if h v then (1 : F) else 0)) * G v i ω ≠ 0} := by
      rw [hpart, measure_iUnion, tsum_fintype]
      · congr 1; ext h
        exact hHG_i.measure_inter_preimage_eq_mul {h}
          {g : U → F | ∑ v : U, (x v * (if h v then (1 : F) else 0)) * g v ≠ 0}
          (measurableSet_singleton h) MeasurableSet.of_discrete
      · intro h₁ h₂ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.1.symm.trans h2.1)
      · intro h
        exact (hH_col_meas i (measurableSet_singleton h)).inter
          (hG_col_meas i
            (t := {g : U → F | ∑ v : U, (x v * (if h v then (1 : F) else 0)) * g v ≠ 0})
            MeasurableSet.of_discrete)
    have hunif_ne_zero : (uniformFieldMeasure F) {b : F | b ≠ 0} =
        1 - (Fintype.card F : ℝ≥0∞)⁻¹ := by
      have hcompl : {b : F | b ≠ 0} = ({(0 : F)} : Set F)ᶜ := by ext b; simp
      rw [hcompl, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
        uniformFieldMeasure_singleton]
    have hterm_G : ∀ h : U → Bool,
        P {ω | ∑ v : U, (x v * (if h v then (1 : F) else 0)) * G v i ω ≠ 0} =
          if (∃ v : U, x v ≠ 0 ∧ h v = true) then 1 - (Fintype.card F : ℝ≥0∞)⁻¹ else 0 := by
      intro h
      let c : U → F := fun v ↦ x v * (if h v then (1 : F) else 0)
      split_ifs with hex
      · have hc_ne : ∃ v : U, c v ≠ 0 := by
          obtain ⟨v, hvx, hvh⟩ := hex
          exact ⟨v, by simp [c, hvh, hvx]⟩
        have hmap := map_linearComb_uniform_of_exists_ne_zero (fun v ↦ hG_meas v i)
          hG_i_indep (fun v ↦ hG_unif v i) hc_ne
        have hm : Measurable (fun ω ↦ ∑ v : U, c v * G v i ω) :=
          Finset.measurable_sum Finset.univ fun v _ ↦ Measurable.of_discrete.comp (hG_meas v i)
        have h1 : P {ω | ∑ v : U, c v * G v i ω ≠ 0} =
            (P.map (fun ω ↦ ∑ v : U, c v * G v i ω)) {b : F | b ≠ 0} :=
          (Measure.map_apply hm (s := {b : F | b ≠ 0}) MeasurableSet.of_discrete).symm
        rw [h1, hmap, hunif_ne_zero]
      · have hc0 : ∀ v : U, c v = 0 := by
          intro v
          by_cases hv : x v = 0
          · simp [c, hv]
          · have hfalse : h v = false := by
              cases hhv : h v with
              | false => rfl
              | true => exact absurd ⟨v, hv, hhv⟩ hex
            simp [c, hfalse]
        have hempty : {ω | ∑ v : U, c v * G v i ω ≠ 0} = ∅ := by
          ext ω; simp [hc0]
        rw [hempty, measure_empty]
    have hP_ne_zero :
        P {ω | S i ω ≠ 0} =
          P {ω | ∃ v : U, x v ≠ 0 ∧ H v i ω = true} * (1 - (Fintype.card F : ℝ≥0∞)⁻¹) := by
      rw [hmeas_union]
      simp_rw [hterm_G]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun h : U → Bool ↦ ∃ v : U, x v ≠ 0 ∧ h v = true)]
      have hzero :
          ∑ h ∈ Finset.univ.filter (fun h : U → Bool ↦ ¬∃ v : U, x v ≠ 0 ∧ h v = true),
            P {ω | (fun v ↦ H v i ω) = h} *
              (if ∃ v : U, x v ≠ 0 ∧ h v = true then 1 - (Fintype.card F : ℝ≥0∞)⁻¹ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        simp [(Finset.mem_filter.mp hh).2]
      rw [hzero, add_zero]
      have hpos :
          ∑ h ∈ Finset.univ.filter (fun h : U → Bool ↦ ∃ v : U, x v ≠ 0 ∧ h v = true),
            P {ω | (fun v ↦ H v i ω) = h} *
              (if ∃ v : U, x v ≠ 0 ∧ h v = true then 1 - (Fintype.card F : ℝ≥0∞)⁻¹ else 0) =
          (∑ h ∈ Finset.univ.filter (fun h : U → Bool ↦ ∃ v : U, x v ≠ 0 ∧ h v = true),
            P {ω | (fun v ↦ H v i ω) = h}) * (1 - (Fintype.card F : ℝ≥0∞)⁻¹) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h hh
        simp [(Finset.mem_filter.mp hh).2]
      rw [hpos]
      congr 1
      rw [← measure_biUnion_finset]
      · congr 1
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, hh, heq⟩ ↦ by subst heq; exact hh, fun hex ↦ ⟨fun v ↦ H v i ω, hex, rfl⟩⟩
      · intro h₁ _ h₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
      · intro h _; exact hH_col_meas i (measurableSet_singleton h)
    set supp := Finset.univ.filter (fun v : U ↦ x v ≠ 0)
    have hall_zero :
        P {ω | ∀ v ∈ supp, H v i ω = false} =
          ENNReal.ofReal (Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ *
            (2 : ℝ) ^ (-(i : ℝ) - θ))) := by
      have hinter : {ω | ∀ v ∈ supp, H v i ω = false} =
          ⋂ v : supp, H v.1 i ⁻¹' {false} := by
        ext ω; simp
      rw [hinter]
      have hind_supp : iIndepFun (fun v : supp ↦ H v.1 i) P :=
        hH_indep.precomp (g := fun v : supp ↦ (v.1, i)) (fun v₁ v₂ h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Subtype.ext h.1)
      rw [hind_supp.meas_iInter (fun v ↦ ⟨{false}, MeasurableSet.of_discrete, rfl⟩)]
      have hzero' : ∀ v : supp, P (H v.1 i ⁻¹' {false}) =
          ENNReal.ofReal (Real.exp (-(m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ))) :=
        fun v ↦ hH_zero v.1 i
      simp_rw [hzero']
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2
      have hcard : supp.card = hammingNorm x := (hammingNorm_eq_card_filter x).symm
      rw [hcard]
      ring
    have hcompl_hit :
        P {ω | ∃ v : U, x v ≠ 0 ∧ H v i ω = true} =
          1 - ENNReal.ofReal (Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ *
            (2 : ℝ) ^ (-(i : ℝ) - θ))) := by
      have hset : {ω | ∃ v : U, x v ≠ 0 ∧ H v i ω = true} =
          ({ω | ∀ v ∈ supp, H v i ω = false})ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, supp, Finset.mem_filter, Finset.mem_univ,
          true_and, not_forall, Bool.eq_false_iff, not_not, exists_prop]
      have hm_all : MeasurableSet {ω | ∀ v ∈ supp, H v i ω = false} := by
        have : {ω | ∀ v ∈ supp, H v i ω = false} = ⋂ v : supp, {ω | H v.1 i ω = false} := by
          ext ω; simp
        rw [this]
        exact MeasurableSet.iInter fun v ↦ hH_meas v.1 i (measurableSet_singleton false)
      rw [hset, measure_compl hm_all (measure_ne_top _ _), measure_univ, hall_zero]
    rw [Measure.real, hP_ne_zero, hcompl_hit, ENNReal.toReal_mul]
    have hexp_le1 : Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : (0 : ℝ) ≤ (hammingNorm x : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ) := by
        positivity
      linarith
    have h1 : (1 - ENNReal.ofReal (Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ *
        (2 : ℝ) ^ (-(i : ℝ) - θ)))).toReal =
        1 - Real.exp (-(hammingNorm x : ℝ) * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ)) := by
      rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hexp_le1) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hcard_inv_le : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ 1 := by
      have : (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞) := by exact_mod_cast Fintype.card_pos (α := F)
      exact ENNReal.inv_le_one.mpr this
    have h2 : (1 - (Fintype.card F : ℝ≥0∞)⁻¹).toReal = 1 - (Fintype.card F : ℝ)⁻¹ := by
      rw [ENNReal.toReal_sub_of_le hcard_inv_le ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [h1, h2]

end StateCharacterization

/-! ### Concrete Poissonized Probability Space and Disproof of `main.tex:453` Typo -/

section ConcretePoissonModel

/-- Probability that a single Poissonized table entry $H_{v,i}$ equals $0$:
$e^{-m^{-1} 2^{-i-\theta}}$ (`main.tex:425`). -/
noncomputable def hitZeroProb (m : ℕ) (i : ℤ) (θ : ℝ) : ℝ :=
  Real.exp (-(m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ))

lemma hitZeroProb_pos (m : ℕ) (i : ℤ) (θ : ℝ) : 0 < hitZeroProb m i θ :=
  Real.exp_pos _

lemma hitZeroProb_le_one (m : ℕ) (i : ℤ) (θ : ℝ) : hitZeroProb m i θ ≤ 1 := by
  unfold hitZeroProb
  rw [Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ) := by positivity
  linarith

/-- Single-entry Bernoulli distribution of $H_{v,i} \in \mathrm{Bool}$ with
$\mathbb{P}(H_{v,i} = \mathrm{false}) = e^{-m^{-1} 2^{-i-\theta}}$. -/
noncomputable def hitBernoulliMeasure (m : ℕ) (i : ℤ) (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - hitZeroProb m i θ) • Measure.dirac true +
    ENNReal.ofReal (hitZeroProb m i θ) • Measure.dirac false

instance instIsProbabilityMeasureHitBernoulli (m : ℕ) (i : ℤ) (θ : ℝ) :
    IsProbabilityMeasure (hitBernoulliMeasure m i θ) := by
  constructor
  unfold hitBernoulliMeasure
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hitZeroProb_le_one m i θ)) (hitZeroProb_pos m i θ).le,
    sub_add_cancel, ENNReal.ofReal_one]

lemma hitBernoulliMeasure_false (m : ℕ) (i : ℤ) (θ : ℝ) :
    hitBernoulliMeasure m i θ {false} = ENNReal.ofReal (hitZeroProb m i θ) := by
  unfold hitBernoulliMeasure
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

lemma hitBernoulliMeasure_true (m : ℕ) (i : ℤ) (θ : ℝ) :
    hitBernoulliMeasure m i θ {true} = ENNReal.ofReal (1 - hitZeroProb m i θ) := by
  unfold hitBernoulliMeasure
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Single-cell product measure of `(H_{v,i}, G_{v,i})` on `Bool × F`. -/
noncomputable def entryMeasure (F : Type*) [Fintype F] [Nonempty F] [MeasurableSpace F]
    (m : ℕ) (i : ℤ) (θ : ℝ) : Measure (Bool × F) :=
  (hitBernoulliMeasure m i θ).prod (uniformFieldMeasure F)

instance instIsProbabilityMeasureEntryMeasure (F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] (m : ℕ) (i : ℤ) (θ : ℝ) :
    IsProbabilityMeasure (entryMeasure F m i θ) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- Concrete Poissonized hash-table probability measure on `(U × ℤ → Bool × F)` conditioned on
fixed offset `θ : ℝ` (`main.tex:422-428`). -/
noncomputable def hashTableMeasure (U F : Type*) [Fintype F] [Nonempty F] [MeasurableSpace F]
    (m : ℕ) (θ : ℝ) : Measure (U × ℤ → Bool × F) :=
  Measure.infinitePi (fun p : U × ℤ ↦ entryMeasure F m p.2 θ)

instance instIsProbabilityMeasureHashTableMeasure (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] (m : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (hashTableMeasure U F m θ) := by
  unfold hashTableMeasure
  infer_instance

/-- The concrete `hashTableMeasure` satisfies all assumptions of Theorem 1
(`thm:char_typcsa_state`, `main.tex:423-428`). -/
theorem hashTableMeasure_satisfies_assumptions (U F : Type*)
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (m : ℕ) (θ : ℝ) :
    let P := hashTableMeasure U F m θ
    let H : U → ℤ → (U × ℤ → Bool × F) → Bool := fun v i ω ↦ (ω (v, i)).1
    let G : U → ℤ → (U × ℤ → Bool × F) → F := fun v i ω ↦ (ω (v, i)).2
    (∀ v i, Measurable (H v i)) ∧
    (∀ v i, Measurable (G v i)) ∧
    iIndepFun (fun (p : U × ℤ) ω ↦ H p.1 p.2 ω) P ∧
    iIndepFun (fun (p : U × ℤ) ω ↦ G p.1 p.2 ω) P ∧
    IndepFun (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω) (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) P ∧
    (∀ v i, P {ω | H v i ω = false} =
      ENNReal.ofReal (Real.exp (-(m : ℝ)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) - θ)))) ∧
    (∀ v i, P.map (G v i) = uniformFieldMeasure F) := by
  intro P H G
  have hH_meas : ∀ v i, Measurable (H v i) :=
    fun v i ↦ measurable_fst.comp (measurable_pi_apply (v, i))
  have hG_meas : ∀ v i, Measurable (G v i) :=
    fun v i ↦ measurable_snd.comp (measurable_pi_apply (v, i))
  have hH_indep : iIndepFun (fun (p : U × ℤ) ω ↦ H p.1 p.2 ω) P :=
    iIndepFun_infinitePi (X := fun (_ : U × ℤ) (z : Bool × F) ↦ z.1) (fun _ ↦ measurable_fst)
  have hG_indep : iIndepFun (fun (p : U × ℤ) ω ↦ G p.1 p.2 ω) P :=
    iIndepFun_infinitePi (X := fun (_ : U × ℤ) (z : Bool × F) ↦ z.2) (fun _ ↦ measurable_snd)
  have hHG_indep : IndepFun (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω)
      (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) P := by
    have hmH : Measurable (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω) :=
      Measurable.of_eval fun p ↦ hH_meas p.1 p.2
    have hmG : Measurable (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) :=
      Measurable.of_eval fun p ↦ hG_meas p.1 p.2
    rw [indepFun_iff_map_prod_eq_prod_map_map hmH.aemeasurable hmG.aemeasurable]
    have hmapH : P.map (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω) =
        Measure.infinitePi (fun p : U × ℤ ↦ hitBernoulliMeasure m p.2 θ) := by
      have h1 : (fun ω (p : U × ℤ) ↦ H p.1 p.2 ω) = fun ω p ↦ Prod.fst (ω p) := rfl
      rw [h1]
      unfold P hashTableMeasure
      rw [Measure.infinitePi_map_pi (fun p : U × ℤ ↦ entryMeasure F m p.2 θ)
        (f := fun (_ : U × ℤ) ↦ Prod.fst) (fun _ ↦ measurable_fst)]
      congr 1; ext p; unfold entryMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hmapG : P.map (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) =
        Measure.infinitePi (fun _ : U × ℤ ↦ uniformFieldMeasure F) := by
      have h1 : (fun ω (p : U × ℤ) ↦ G p.1 p.2 ω) = fun ω p ↦ Prod.snd (ω p) := rfl
      rw [h1]
      unfold P hashTableMeasure
      rw [Measure.infinitePi_map_pi (fun p : U × ℤ ↦ entryMeasure F m p.2 θ)
        (f := fun (_ : U × ℤ) ↦ Prod.snd) (fun _ ↦ measurable_snd)]
      congr 1; ext p; unfold entryMeasure; rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [hmapH, hmapG]
    let e : (U × ℤ → Bool × F) ≃ᵐ (U × ℤ → Bool) × (U × ℤ → F) :=
      { toFun := fun ω ↦ (fun p ↦ (ω p).1, fun p ↦ (ω p).2)
        invFun := fun fg p ↦ (fg.1 p, fg.2 p)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun := hmH.prodMk hmG
        measurable_invFun := Measurable.of_eval fun p ↦
          ((measurable_pi_apply p).comp measurable_fst).prodMk
            ((measurable_pi_apply p).comp measurable_snd) }
    have hsymm :
        ((Measure.infinitePi fun p : U × ℤ ↦ hitBernoulliMeasure m p.2 θ).prod
          (Measure.infinitePi fun _ : U × ℤ ↦ uniformFieldMeasure F)).map e.symm = P := by
      unfold P hashTableMeasure
      apply Measure.eq_infinitePi
      intro I A _
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi I.countable_toSet
        (fun _ _ ↦ MeasurableSet.of_discrete))]
      classical
      let D : Finset ((p : I) → Bool × F) := Fintype.piFinset (fun p : I ↦ (A p.1).toFinset)
      have hcyl : e.symm ⁻¹' Set.pi (↑I) A =
          ⋃ f ∈ D,
            (Set.pi (↑I) (fun p ↦ if hp : p ∈ I then {(f ⟨p, hp⟩).1} else Set.univ)) ×ˢ
            (Set.pi (↑I) (fun p ↦ if hp : p ∈ I then {(f ⟨p, hp⟩).2} else Set.univ)) := by
        ext ⟨h, g⟩
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_prod,
          D, Fintype.mem_piFinset, Set.mem_toFinset]
        constructor
        · intro hmem
          refine ⟨fun p ↦ (h p.1, g p.1), fun p ↦ hmem p.1 p.2, ?_, ?_⟩
          · intro p hp; simp [hp]
          · intro p hp; simp [hp]
        · rintro ⟨f, hfA, hh, hg⟩ p hp
          have h1 : h p = (f ⟨p, hp⟩).1 := by simpa [hp] using hh p hp
          have h2 : g p = (f ⟨p, hp⟩).2 := by simpa [hp] using hg p hp
          change (h p, g p) ∈ A p
          rw [h1, h2]
          exact hfA ⟨p, hp⟩
      rw [hcyl, measure_biUnion_finset]
      · calc
          ∑ f ∈ D,
              ((Measure.infinitePi fun p : U × ℤ ↦ hitBernoulliMeasure m p.2 θ).prod
                (Measure.infinitePi fun _ : U × ℤ ↦ uniformFieldMeasure F))
                (Set.pi (↑I) (fun p ↦ if hp : p ∈ I then {(f ⟨p, hp⟩).1} else Set.univ) ×ˢ
                 Set.pi (↑I) (fun p ↦ if hp : p ∈ I then {(f ⟨p, hp⟩).2} else Set.univ))
              = ∑ f ∈ D, ∏ p : I, entryMeasure F m p.1.2 θ {f p} := by
            apply Finset.sum_congr rfl
            intro f _
            rw [Measure.prod_prod,
              Measure.infinitePi_pi (μ := fun p : U × ℤ ↦ hitBernoulliMeasure m p.2 θ) (s := I)
                (fun _ _ ↦ MeasurableSet.of_discrete),
              Measure.infinitePi_pi (μ := fun _ : U × ℤ ↦ uniformFieldMeasure F) (s := I)
                (fun _ _ ↦ MeasurableSet.of_discrete),
              ← Finset.prod_mul_distrib,
              ← Finset.prod_coe_sort I (fun p ↦
                hitBernoulliMeasure m p.2 θ (if hp : p ∈ I then {(f ⟨p, hp⟩).1} else Set.univ) *
                  uniformFieldMeasure F (if hp : p ∈ I then {(f ⟨p, hp⟩).2} else Set.univ))]
            apply Finset.prod_congr rfl
            intro p _
            simp only [p.2, ↓reduceDIte]
            unfold entryMeasure
            rw [← Measure.prod_prod, Set.singleton_prod_singleton]
          _ = ∏ p : I, ∑ q ∈ (A p.1).toFinset, entryMeasure F m p.1.2 θ {q} :=
            (Finset.prod_univ_sum (t := fun p : I ↦ (A p.1).toFinset)
              (f := fun p q ↦ entryMeasure F m p.1.2 θ {q})).symm
          _ = ∏ p ∈ I, entryMeasure F m p.2 θ (A p) := by
            rw [Finset.prod_coe_sort I (fun p ↦ ∑ q ∈ (A p).toFinset, entryMeasure F m p.2 θ {q})]
            apply Finset.prod_congr rfl
            intro p _
            rw [← measure_biUnion_finset]
            · congr 1; ext q; simp
            · intro q₁ _ q₂ _ hne
              change Disjoint _ _
              exact Set.disjoint_singleton.mpr hne
            · intro q _; exact measurableSet_singleton q
      · intro f₁ _ f₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro ⟨h, g⟩ ⟨hh1, hg1⟩ ⟨hh2, hg2⟩
        apply hne; ext p
        · have a1 : h p.1 = (f₁ p).1 := by simpa [p.2] using hh1 p.1 p.2
          have a2 : h p.1 = (f₂ p).1 := by simpa [p.2] using hh2 p.1 p.2
          exact a1.symm.trans a2
        · have b1 : g p.1 = (f₁ p).2 := by simpa [p.2] using hg1 p.1 p.2
          have b2 : g p.1 = (f₂ p).2 := by simpa [p.2] using hg2 p.1 p.2
          exact b1.symm.trans b2
      · intro f _
        exact (MeasurableSet.pi I.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete).prod
          (MeasurableSet.pi I.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)
    change P.map e = _
    rw [← hsymm, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  refine ⟨hH_meas, hG_meas, hH_indep, hG_indep, hHG_indep, ?_, ?_⟩
  · intro v i
    have hmap : P.map (H v i) = hitBernoulliMeasure m i θ := by
      have h1 : P.map (fun ω ↦ ω (v, i)) = entryMeasure F m i θ := by
        unfold P hashTableMeasure
        exact Measure.infinitePi_map_eval (fun p : U × ℤ ↦ entryMeasure F m p.2 θ) (v, i)
      rw [show H v i = Prod.fst ∘ (fun ω ↦ ω (v, i)) from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply (v, i)), h1]
      unfold entryMeasure
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hpre : P {ω | H v i ω = false} = (P.map (H v i)) {false} :=
      (Measure.map_apply (hH_meas v i) (measurableSet_singleton false)).symm
    rw [hpre, hmap, hitBernoulliMeasure_false]
    rfl
  · intro v i
    have h1 : P.map (fun ω ↦ ω (v, i)) = entryMeasure F m i θ := by
      unfold P hashTableMeasure
      exact Measure.infinitePi_map_eval (fun p : U × ℤ ↦ entryMeasure F m p.2 θ) (v, i)
    rw [show G v i = Prod.snd ∘ (fun ω ↦ ω (v, i)) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply (v, i)), h1]
    unfold entryMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- **Source-note counterexample to the literal `e^{-i-\theta}` typo at `main.tex:453`**:
On the concrete Poissonized $F$-PCSA probability space (`main.tex:422-428`) for $F = \mathbb{F}_2$,
$U = \mathrm{Fin}\,1$, $x = (1)$, $m = 1$, $\theta = 0$, and $i = 1$, the actual non-zero
probability $\mathbb{P}(S_1 \ne 0) = (1 - e^{-2^{-1}})(1 - 2^{-1})$ is strictly different from
the literal `e^{-i-\theta}` expression $(1 - e^{-e^{-1}})(1 - 2^{-1})$ printed in the statement
of Theorem 1 (`main.tex:453`, whereas the construction at `main.tex:425`, the end of the proof at
`main.tex:487`, and all downstream lemmas use $2^{-i-\theta}$). -/
theorem thm_char_typcsa_state_literal_exp_false :
    let P := hashTableMeasure (Fin 1) (ZMod 2) 1 0
    let x : Fin 1 → ZMod 2 := fun _ ↦ 1
    let S : ℤ → (Fin 1 × ℤ → Bool × ZMod 2) → ZMod 2 :=
      fun i ω ↦ poissonSubsketchState x (fun v j ↦ (ω (v, j)).1) (fun v j ↦ (ω (v, j)).2) i
    P.real {ω | S 1 ω ≠ 0} ≠
      (1 - Real.exp (-(hammingNorm x : ℝ) * (1 : ℝ)⁻¹ * Real.exp (-(1 : ℝ) - 0))) *
        (1 - (Fintype.card (ZMod 2) : ℝ)⁻¹) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro P x S
  obtain ⟨hHm, hGm, hHi, hGi, hHGi, hHz, hGu⟩ :=
    hashTableMeasure_satisfies_assumptions (Fin 1) (ZMod 2) 1 0
  have hthm := (thm_char_typcsa_state (m := 1) x 0 hHm hGm hHi hGi hHGi hHz hGu).2 1
  rw [hthm]
  have hx0 : hammingNorm x = 1 := by
    classical
    rw [hammingNorm_eq_card_filter]
    have : Finset.univ.filter (fun v : Fin 1 ↦ x v ≠ 0) = Finset.univ := by
      ext v; simp [x]
    rw [this, Finset.card_univ, Fintype.card_fin]
  rw [hx0]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcard]
  intro heq
  have hhalf : (1 - (2 : ℝ)⁻¹) ≠ 0 := by norm_num
  have hcancel := mul_right_cancel₀ hhalf heq
  have hexp_eq :
      Real.exp (-(1 : ℝ) * (1 : ℝ)⁻¹ * (2 : ℝ) ^ (-(1 : ℝ) - 0)) =
        Real.exp (-(1 : ℝ) * (1 : ℝ)⁻¹ * Real.exp (-(1 : ℝ) - 0)) := by linarith
  have harg := Real.exp_injective hexp_eq
  have h2pow : (2 : ℝ) ^ (-(1 : ℝ) - 0) = 1 / 2 := by
    rw [sub_zero, Real.rpow_neg_one, one_div]
  rw [h2pow, sub_zero] at harg
  have hlt : Real.exp (-1) < 1 / 2 := Real.exp_neg_one_lt_half
  linarith

private lemma measurable_entryProbabilityMeasure (F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) (i : ℤ) :
    Measurable
      (fun θ : ℝ ↦ (⟨entryMeasure F m i θ, inferInstance⟩ : ProbabilityMeasure (Bool × F))) := by
  classical
  refine Measurable.subtype_mk ?_
  apply Measure.measurable_of_measurable_coe
  intro s _
  have hs : ∀ θ : ℝ, entryMeasure F m i θ s = ∑ p ∈ s.toFinset, entryMeasure F m i θ {p} := by
    intro θ
    rw [← measure_biUnion_finset]
    · congr 1; ext p; simp
    · intro p₁ _ p₂ _ hne; exact Set.disjoint_singleton.mpr hne
    · intro p _; exact measurableSet_singleton p
  simp_rw [hs]
  apply Finset.measurable_sum
  intro p _
  have hval : ∀ θ : ℝ,
      entryMeasure F m i θ {p} =
        (if p.1 then ENNReal.ofReal (1 - hitZeroProb m i θ)
         else ENNReal.ofReal (hitZeroProb m i θ)) *
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
    intro θ
    unfold entryMeasure
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformFieldMeasure_singleton]
    congr 1
    cases hp : p.1 with
    | false => exact hitBernoulliMeasure_false m i θ
    | true => exact hitBernoulliMeasure_true m i θ
  simp_rw [hval]
  have hhz : Measurable (fun θ : ℝ ↦ hitZeroProb m i θ) := by
    unfold hitZeroProb
    fun_prop
  cases p.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (ENNReal.measurable_ofReal.comp hhz).mul_const _
  | true =>
    simp only [↓reduceIte]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.sub hhz)).mul_const _

/-- Markov kernel `θ ↦ hashTableMeasure U F m θ` sending an offset `θ : ℝ` to the conditional
distribution of the Poissonized hash tables `(H, G)` (`main.tex:422-428`). -/
noncomputable def hashTableKernel (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) :
    Kernel ℝ (U × ℤ → Bool × F) where
  toFun θ := hashTableMeasure U F m θ
  measurable' := by
    have hcomp :
        (fun θ : ℝ ↦ hashTableMeasure U F m θ) =
          (fun p : (U × ℤ) → ProbabilityMeasure (Bool × F) ↦
            Measure.infinitePi (fun q ↦ (p q : Measure (Bool × F)))) ∘
          (fun θ (q : U × ℤ) ↦ ⟨entryMeasure F m q.2 θ, inferInstance⟩) := rfl
    rw [hcomp]
    exact TauCeti.MeasureTheory.measurable_infinitePi.comp
      (Measurable.of_eval fun q ↦ measurable_entryProbabilityMeasure F m q.2)

instance instIsMarkovKernelHashTableKernel (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) :
    IsMarkovKernel (hashTableKernel U F m) :=
  ⟨fun θ ↦ show IsProbabilityMeasure (hashTableMeasure U F m θ) from inferInstance⟩

/-- Pointwise evaluation of `hashTableKernel` at an offset `θ : ℝ`. -/
lemma hashTableKernel_apply (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) (θ : ℝ) :
    hashTableKernel U F m θ = hashTableMeasure U F m θ := by
  rfl

/-- The uniform probability measure on the offset interval `[0, 1)`. -/
noncomputable def offsetMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance instIsProbabilityMeasureOffsetMeasure : IsProbabilityMeasure offsetMeasure := by
  constructor
  unfold offsetMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Ico]
  simp

/-- Lebesgue integration against `offsetMeasure` is integration over `[0, 1)`. -/
lemma lintegral_offsetMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂offsetMeasure = ∫⁻ θ in Set.Ico (0 : ℝ) 1, f θ := by
  rfl

/-- The joint probability measure of `(Θ, (H, G))` for a single Poissonized $F$-PCSA subsketch
(`main.tex:422-428`), with $\Theta \sim \mathrm{Unif}([0, 1))$ and conditional law
`hashTableKernel U F m θ`. -/
noncomputable def subsketchMeasure (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) :
    Measure (ℝ × (U × ℤ → Bool × F)) :=
  offsetMeasure ⊗ₘ hashTableKernel U F m

instance instIsProbabilityMeasureSubsketchMeasure (U F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (m : ℕ) :
    IsProbabilityMeasure (subsketchMeasure U F m) := by
  unfold subsketchMeasure
  infer_instance

/-- Pushforward of `subsketchMeasure` equals pushforward of `offsetMeasure ⊗ₘ hashTableKernel`. -/
lemma map_subsketchMeasure {U F α : Type*} [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [MeasurableSpace α] (m : ℕ)
    (f : ℝ × (U × ℤ → Bool × F) → α) :
    (subsketchMeasure U F m).map f = (offsetMeasure ⊗ₘ hashTableKernel U F m).map f := by
  rfl

end ConcretePoissonModel

end Papers.arxiv_2310_14977
