module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Sabor Behmanush, M. Kucukaslan, "Some
   properties of I*-sequential topological space", arXiv:2305.19647,
   https://arxiv.org/abs/2305.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19647.Defs
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Sequences

/-!
# The $\mathcal{I}^*$-Sequential Topology and $\mathcal{I}^*$-Continuity

This module formalizes Section 2 (`main.tex:172-439`) of H. Sabor Behmanush and M. Kucukaslan,
*Some properties of $\mathcal{I}^*$-sequential topological space* (`arXiv:2305.19647`), including
the decomposition characterization, the relation between $\mathcal{I}$- and
$\mathcal{I}^*$-convergence, closure and interior characterizations, the $\mathcal{I}^*$-sequential
topology $\tau_{\mathcal{I}^*}$, comparison with $\tau_{\mathcal{I}}$, $\mathcal{I}^*$-continuity,
and the sharp repair and counterexample (under standard Lean axioms) for Theorem 9
(`main.tex:370-372`).

## Main declarations

- `IStarTendsto.of_tendsto`, `IStarTendsto.const`, `infinite_of_mem_toFilter`,
  `iStarClosure_empty`, `subset_iStarClosure`, `iStarClosure_mono`,
  `iStarClosure_eq_seqClosure`, `isIStarClosed_iff_seqClosed`, `isIStarOpen_iff_seqOpen`,
  `IsOpen.isIOpen`: foundational properties of $\mathcal{I}^*$-convergence and closures.
- `iStarTendsto_iff_exists_add_cofinite_support`: decomposition $x_n = t_n + s_n$ with
  $\mathcal{I}_{Fin}$-convergent $(t_n)$ and $\mathcal{I}$-supported $(s_n)$ (Theorem 1).
- `IStarTendsto.tendsto_toFilter`, `exists_tendsto_partitionIdeal_not_iStarTendsto`:
  $\mathcal{I}^*$-convergence implies $\mathcal{I}$-convergence, with counterexample to the
  converse (Theorem 2 and Example 2).
- `IStarTendsto.mono`, `exists_iStarTendsto_evenExtensionIdeal_not_cofinal`: monotonicity in the
  ideal $\mathcal{I} \subseteq \mathcal{J}$ and failure of the converse (Theorem 3 and Remark).
- `iStarTendsto_cofinal_iff_tendsto_toFilter`, `IsIOpen.isIStarOpen`,
  `isIOpen_cofinal_iff_isIStarOpen`: coincidence for $\mathcal{I}_{Fin}$ and inclusion
  $\tau_{\mathcal{I}} \subseteq \tau_{\mathcal{I}^*}$ for admissible ideals (Theorems 4–5 and
  Corollary 1).
- `isIStarOpen_iff_iStarInterior_eq`, `isIStarClosed_iff_eq_sInter`,
  `isIStarOpen_iff_eq_sUnion`: interior, closed-intersection, and open-union characterizations
  (Proposition 1 and Theorems 6–7).
- `isIStarOpen_iff_forall_iStarEventually`, `IsIStarOpen.inter`: $\mathcal{I}^*$-eventual
  characterization for maximal ideals (Proposition 2) and finite intersections of
  $\mathcal{I}^*$-open sets (Theorem 8).
- `IStarTendsto.forall_isIStarOpen_iStarEventually`, `isIStarOpen_iff_isOpen`,
  `forall_isIStarOpen_iStarEventually_iff_tendsto_toFilter`,
  `iStarTendsto_cofinal_iff_forall_isIStarOpen_iStarEventually`,
  `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt`,
  `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_finite`,
  `exists_maximal_admissible_noAccPt_witness`,
  `exists_maximal_not_isDAdmissible_not_iStarEventually`,
  `exists_maximal_ideal_not_iStarTendsto_of_iStarOpen_eventually`: forward direction,
  $\mathcal{I}$-convergence characterization of the $\mathcal{I}^*$-eventual neighborhood condition,
  sharp equivalences under standard Lean axioms (for $\mathcal{I}_{Fin}$, spaces without limit
  points, and finite spaces, with concrete witnesses), non-admissible counterexample to the forward
  direction, and maximal-admissible counterexample to the converse stated in Theorem 9
  (`main.tex:370-372`).
- `iStarTopology`, `isOpen_iStarTopology_iff`, `isClosed_iStarTopology_iff`,
  `forall_isIStarOpen_iStarEventually_iff_tendsto_iStarTopology`,
  `IsIStarOpen.isIOpen_of_noAccPt`, `iTopologyOfNoAccPt`,
  `iTopologyOfNoAccPt_eq_iStarTopology`: construction of $\tau_{\mathcal{I}^*}$, topological
  characterization of the Theorem 9 condition, and coincidence $\tau_{\mathcal{I}} =
  \tau_{\mathcal{I}^*}$ on spaces with no limit point (Theorems 10–11 and Corollary 2).
- `isSeqIStarContinuous_iff_isIStarContinuous`: equivalence of sequential $\mathcal{I}^*$-continuity
  and $\mathcal{I}^*$-continuity (Theorem 12).

## Source correspondence

- `main.tex`:
  - `main.tex:179-200` (Theorem 1): `iStarTendsto_iff_exists_add_cofinite_support`.
  - `main.tex:205-226` (Theorem 2 / `\label{theorem 1}` & Example 2):
    `IStarTendsto.tendsto_toFilter`, `exists_tendsto_partitionIdeal_not_iStarTendsto`.
  - `main.tex:227-237` (Theorem 3 / `\label{theorem 2}` & Remark):
    `IStarTendsto.mono`, `exists_iStarTendsto_evenExtensionIdeal_not_cofinal`.
  - `main.tex:250-281` (Remark, Theorems 4–5, Corollary 1):
    `iStarClosure_empty`, `subset_iStarClosure`, `iStarTendsto_cofinal_iff_tendsto_toFilter`,
    `IsIOpen.isIStarOpen`, `isIOpen_cofinal_iff_isIStarOpen`.
  - `main.tex:286-336` (Proposition 1, Theorems 6–7):
    `isIStarOpen_iff_iStarInterior_eq`, `isIStarClosed_iff_eq_sInter`,
    `isIStarOpen_iff_eq_sUnion`.
  - `main.tex:342-378` (Proposition 2, Theorems 8–9):
    `isIStarOpen_iff_forall_iStarEventually`, `IsIStarOpen.inter`,
    `IStarTendsto.forall_isIStarOpen_iStarEventually`,
    `forall_isIStarOpen_iStarEventually_iff_tendsto_toFilter`,
    `iStarTendsto_cofinal_iff_forall_isIStarOpen_iStarEventually`,
    `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt`,
    `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_finite`,
    `exists_maximal_admissible_noAccPt_witness`,
    `exists_maximal_not_isDAdmissible_not_iStarEventually`,
    `exists_maximal_ideal_not_iStarTendsto_of_iStarOpen_eventually`.
  - `main.tex:380-410` (Theorems 10–11, Corollary 2):
    `iStarTopology`, `forall_isIStarOpen_iStarEventually_iff_tendsto_iStarTopology`,
    `IsIStarOpen.isIOpen_of_noAccPt`, `iTopologyOfNoAccPt`,
    `iTopologyOfNoAccPt_eq_iStarTopology`.
  - `main.tex:428-439` (Theorem 12): `isSeqIStarContinuous_iff_isIStarContinuous`.

## Formalization Notes

- Theorem 9 (`main.tex:370-372`, `arXiv:2305.19647`): the reverse implication fails in general for
  maximal admissible ideals because allowing $M \in \mathscr{F}(\mathcal{I})$ to depend on $U$
  characterizes $\mathcal{I}$-convergence in $\tau_{\mathcal{I}^*}$
  (`forall_isIStarOpen_iStarEventually_iff_tendsto_iStarTopology`,
  `forall_isIStarOpen_iStarEventually_iff_tendsto_toFilter`) rather than
  $\mathcal{I}^*$-convergence. Counterexample under standard Lean axioms in
  `exists_maximal_ideal_not_iStarTendsto_of_iStarOpen_eventually` (and non-admissible forward
  counterexample in `exists_maximal_not_isDAdmissible_not_iStarEventually`); sharp equivalences
  under standard Lean axioms in `iStarTendsto_cofinal_iff_forall_isIStarOpen_iStarEventually`,
  `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt`, and
  `iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_finite`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2305_19647

section Foundations

lemma not_univ_mem_of_isProper {I : Order.Ideal (Set ℕ)} (hprop : I.IsProper) :
    (Set.univ : Set ℕ) ∉ I := by
  intro huniv
  rw [Order.Ideal.isProper_iff] at hprop
  apply hprop
  ext s
  exact ⟨fun _ ↦ Set.mem_univ s, fun _ ↦ I.lower (Set.subset_univ s) huniv⟩

/-- Every finite subset of $\mathbb{N}$ belongs to any admissible ideal. -/
lemma finite_mem_of_isDAdmissible {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    {A : Set ℕ} (hA : A.Finite) : A ∈ I := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact I.bot_mem
  | @insert a s _ _ ih =>
    rw [← Set.singleton_union]
    exact I.sup_mem ((Order.Ideal.isDAdmissible_nat_iff.mp hI) a) ih

/-- In an admissible proper ideal on $\mathbb{N}$, every element of the dual filter
$\mathscr{F}(\mathcal{I})$ is infinite. -/
theorem infinite_of_mem_toFilter {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hprop : I.IsProper) {M : Set ℕ} (hM : M ∈ I.toFilter) : M.Infinite := by
  intro hfin
  have hM_mem : M ∈ I := finite_mem_of_isDAdmissible hI hfin
  have hMc_mem : Mᶜ ∈ I := (Order.Ideal.mem_toFilter_iff).mp hM
  have huniv : (Set.univ : Set ℕ) ∈ I := by
    rw [← Set.union_compl_self M]
    exact I.sup_mem hM_mem hMc_mem
  exact not_univ_mem_of_isProper hprop huniv

variable {X : Type*} [TopologicalSpace X]

/-- Classical convergence implies $\mathcal{I}^*$-convergence for any proper ideal. -/
theorem IStarTendsto.of_tendsto {x : ℕ → X} {a : X} (I : Order.Ideal (Set ℕ))
    (hx : Filter.Tendsto x Filter.atTop (𝓝 a)) :
    IStarTendsto I x a := by
  refine ⟨Set.univ, Filter.univ_mem, Set.infinite_univ, fun U hU ↦ ?_⟩
  rw [Filter.tendsto_atTop'] at hx
  rcases hx U hU with ⟨N, hN⟩
  exact ⟨N, fun n _ hgt ↦ hN n (le_of_lt hgt)⟩

/-- Constant sequences $\mathcal{I}^*$-converge to their constant value for any ideal. -/
theorem IStarTendsto.const (I : Order.Ideal (Set ℕ)) (a : X) :
    IStarTendsto I (fun _ : ℕ ↦ a) a :=
  IStarTendsto.of_tendsto I tendsto_const_nhds

/-- $\overline{\emptyset}^{\mathcal{I}^*} = \emptyset$ (Remark, `main.tex:251`). -/
@[simp]
theorem iStarClosure_empty (I : Order.Ideal (Set ℕ)) :
    iStarClosure I (∅ : Set X) = ∅ := by
  ext x
  simp

/-- $A \subseteq \overline{A}^{\mathcal{I}^*}$ (Remark, `main.tex:251`). -/
theorem subset_iStarClosure (I : Order.Ideal (Set ℕ)) (A : Set X) :
    A ⊆ iStarClosure I A :=
  fun a ha ↦ ⟨fun _ ↦ a, fun _ ↦ ha, IStarTendsto.const I a⟩

/-- Monotonicity of $\mathcal{I}^*$-closure. -/
theorem iStarClosure_mono {I : Order.Ideal (Set ℕ)} {A B : Set X} (hAB : A ⊆ B) :
    iStarClosure I A ⊆ iStarClosure I B :=
  fun _ ⟨u, huA, hlim⟩ ↦ ⟨u, fun n ↦ hAB (huA n), hlim⟩

/-- The $\mathcal{I}^*$-closure of $A$ coincides with its sequential closure. -/
theorem iStarClosure_eq_seqClosure (I : Order.Ideal (Set ℕ)) (A : Set X) :
    iStarClosure I A =
      {x : X | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Filter.Tendsto u Filter.atTop (𝓝 x)} := by
  ext x
  simp only [mem_iStarClosure_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, huA, hlim⟩ ↦ ?_, fun ⟨u, huA, hlim⟩ ↦ ⟨u, huA, IStarTendsto.of_tendsto I hlim⟩⟩
  rw [iStarTendsto_iff_exists_nth] at hlim
  rcases hlim with ⟨M, _, _, hnth⟩
  exact ⟨fun k ↦ u (Nat.nth (· ∈ M) k), fun k ↦ huA _, hnth⟩

/-- A subset is $\mathcal{I}^*$-closed iff it is sequentially closed. -/
theorem isIStarClosed_iff_seqClosed (I : Order.Ideal (Set ℕ)) (F : Set X) :
    IsIStarClosed I F ↔
      ∀ (u : ℕ → X) (a : X), (∀ n, u n ∈ F) → Filter.Tendsto u Filter.atTop (𝓝 a) → a ∈ F := by
  rw [isIStarClosed_iff, iStarClosure_eq_seqClosure I]
  refine ⟨fun h u a hu hlim ↦ ?_, fun h ↦ Subset.antisymm ?_ ?_⟩
  · rw [← h]
    exact ⟨u, hu, hlim⟩
  · rintro a ⟨u, hu, hlim⟩
    exact h u a hu hlim
  · intro a ha
    exact ⟨fun _ ↦ a, fun _ ↦ ha, tendsto_const_nhds⟩

/-- A subset is $\mathcal{I}^*$-open iff its complement is sequentially closed. -/
theorem isIStarOpen_iff_seqOpen (I : Order.Ideal (Set ℕ)) (U : Set X) :
    IsIStarOpen I U ↔
      ∀ (u : ℕ → X) (a : X), (∀ n, u n ∈ Uᶜ) → Filter.Tendsto u Filter.atTop (𝓝 a) → a ∈ Uᶜ :=
  isIStarClosed_iff_seqClosed I Uᶜ

/-- Every open subset of $(X, \tau)$ is $\mathcal{I}$-open when $\mathcal{I}$ is proper
(`main.tex:170`). -/
theorem IsOpen.isIOpen {I : Order.Ideal (Set ℕ)} (hprop : I.IsProper) {U : Set X}
    (hU : IsOpen U) : IsIOpen I U := by
  rw [isIOpen_iff, isIClosed_iff]
  refine Subset.antisymm ?_ fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩
  rintro x ⟨u, hu, hlim⟩
  by_contra hxU
  rw [Order.Ideal.tendsto_toFilter_iff] at hlim
  have hmem := hlim U (IsOpen.mem_nhds hU (Classical.not_not.mp hxU))
  have huniv : {n : ℕ | u n ∉ U} = Set.univ := by
    ext n
    simpa using hu n
  rw [huniv] at hmem
  exact not_univ_mem_of_isProper hprop hmem

end Foundations

section DecompositionAndComparison

/-- **Theorem 1** (`main.tex:179-200`): In an additive topological group (in particular, a
topological field), a sequence $(x_n)$ $\mathcal{I}^*$-converges to $x$ if and only if
$x_n = t_n + s_n$ where $(t_n)$ is $\mathcal{I}_{Fin}$-convergent to $x$ and
$\{n : s_n \ne 0\} \in \mathcal{I}$. -/
theorem iStarTendsto_iff_exists_add_cofinite_support {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible) (hprop : I.IsProper)
    {x : ℕ → G} {a : G} :
    IStarTendsto I x a ↔
      ∃ t s : ℕ → G, (∀ n, x n = t n + s n) ∧
        Filter.Tendsto t (Order.Ideal.cofinal ℕ).toFilter (𝓝 a) ∧
        {n : ℕ | s n ≠ 0} ∈ I := by
  classical
  refine ⟨fun ⟨M, hM, _, hlim⟩ ↦ ?_, fun ⟨t, s, hadd, ht, hs⟩ ↦ ?_⟩
  · refine ⟨fun n ↦ if n ∈ M then x n else a, fun n ↦ if n ∈ M then 0 else x n - a,
      fun n ↦ ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> simp
    · rw [Order.Ideal.tendsto_cofinal_iff_tendsto_atTop, Filter.tendsto_atTop']
      intro U hU
      rcases hlim U hU with ⟨N, hN⟩
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      by_cases hnM : n ∈ M
      · simp only [hnM, ↓reduceIte]
        exact hN n hnM (by omega)
      · simp only [hnM, ↓reduceIte]
        exact mem_of_mem_nhds hU
    · refine I.lower (fun n hn ↦ ?_) ((Order.Ideal.mem_toFilter_iff).mp hM)
      simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_left_iff, not_forall] at hn
      exact hn.1
  · rw [Order.Ideal.tendsto_cofinal_iff_tendsto_atTop, Filter.tendsto_atTop'] at ht
    let M : Set ℕ := {n : ℕ | s n ≠ 0}ᶜ
    have hM : M ∈ I.toFilter := (Order.Ideal.mem_toFilter_iff).mpr (by simpa [M] using hs)
    refine ⟨M, hM, infinite_of_mem_toFilter hI hprop hM, fun U hU ↦ ?_⟩
    rcases ht U hU with ⟨N, hN⟩
    refine ⟨N, fun n hnM hgt ↦ ?_⟩
    have hsn : s n = 0 := by simpa [M] using hnM
    rw [hadd n, hsn, add_zero]
    exact hN n (le_of_lt hgt)

/-- **Theorem 2** (`main.tex:205-212`): Every $\mathcal{I}^*$-convergent
sequence is $\mathcal{I}$-convergent when $\mathcal{I}$ is admissible. -/
theorem IStarTendsto.tendsto_toFilter {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    (hI : I.IsDAdmissible) {x : ℕ → X} {a : X} (hx : IStarTendsto I x a) :
    Filter.Tendsto x I.toFilter (𝓝 a) := by
  rcases hx with ⟨M, hM, _, hlim⟩
  rw [Order.Ideal.tendsto_toFilter_iff]
  intro U hU
  rcases hlim U hU with ⟨N, hN⟩
  have hsub : {n : ℕ | x n ∉ U} ⊆ Mᶜ ∪ Set.Iic N := by
    intro n hn
    by_cases hnM : n ∈ M
    · right
      by_contra hle
      exact hn (hN n hnM (Nat.lt_of_not_ge hle))
    · exact Or.inl hnM
  exact I.lower hsub (I.sup_mem ((Order.Ideal.mem_toFilter_iff).mp hM)
    (finite_mem_of_isDAdmissible hI (Set.finite_Iic N)))

/-- **Example 2** (`main.tex:214-226`): For the partition ideal `partitionIdeal Δ` associated to
$\Delta_i = \{n \in \mathbb{N} : n.\mathrm{unpair}.1 = i\}$, the sequence
$y_n = \frac{1}{n.\mathrm{unpair}.1 + 1}$ in $\mathbb{R}$ is $\mathcal{I}$-convergent to $0$
but not $\mathcal{I}^*$-convergent to $0$. -/
theorem exists_tendsto_partitionIdeal_not_iStarTendsto :
    let Δ : ℕ → Set ℕ := fun i ↦ {n : ℕ | n.unpair.1 = i}
    let y : ℕ → ℝ := fun n ↦ 1 / ((n.unpair.1 : ℝ) + 1)
    (partitionIdeal Δ).IsDAdmissible ∧
    (partitionIdeal Δ).IsProper ∧
    Filter.Tendsto y (partitionIdeal Δ).toFilter (𝓝 0) ∧
    ¬ IStarTendsto (partitionIdeal Δ) y 0 := by
  intro Δ y
  have hdisj : Pairwise (Function.onFun Disjoint Δ) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    exact hij (hni.symm.trans hnj)
  have hne : ∀ i, (Δ i).Nonempty := fun i ↦ ⟨Nat.pair i 0, by simp [Δ]⟩
  have hΔinf : ∀ i, (Δ i).Infinite := by
    intro i
    refine Set.infinite_of_injective_forall_mem (f := fun k ↦ Nat.pair i k) ?_ ?_
    · intro a b hab
      have h := congrArg Nat.unpair hab
      simpa using h
    · intro k
      simp [Δ]
  refine ⟨isDAdmissible_partitionIdeal hdisj, isProper_partitionIdeal hdisj hne, ?_, ?_⟩
  · rw [Order.Ideal.tendsto_toFilter_iff_dist]
    intro ε hε
    rw [mem_partitionIdeal_iff]
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine (Set.finite_Iio K).subset fun i ⟨n, hndist, hni⟩ ↦ ?_
    rw [Set.mem_Iio]
    by_contra hge
    have hiK : K ≤ i := Nat.not_lt.mp hge
    have h1 : (n.unpair.1 : ℝ) = (i : ℝ) := congrArg Nat.cast hni
    have hypos : 0 ≤ y n := by positivity
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hypos] at hndist
    have hlt : 1 / ε < (n.unpair.1 : ℝ) + 1 := by
      rw [h1]
      have : (K : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hiK
      linarith
    have hinv : y n < ε := by
      dsimp [y]
      rw [div_lt_iff₀ (by positivity)]
      have hmul : 1 < ε * ((n.unpair.1 : ℝ) + 1) := by
        have := (div_lt_iff₀ hε).mp hlt
        linarith
      linarith
    linarith
  · rintro ⟨M, hM, _, hlim⟩
    have hMc : Mᶜ ∈ partitionIdeal Δ := (Order.Ideal.mem_toFilter_iff).mp hM
    rw [mem_partitionIdeal_iff] at hMc
    rcases hMc.bddAbove.exists_ge 0 with ⟨i₀, _, hi₀⟩
    have hsub : Δ (i₀ + 1) ⊆ M := by
      intro n hn
      by_contra hnM
      have hle := hi₀ (i₀ + 1) ⟨n, hnM, hn⟩
      omega
    rcases hlim (Metric.ball (0 : ℝ) (1 / ((i₀ + 1 : ℝ) + 2)))
      (Metric.ball_mem_nhds 0 (by positivity)) with ⟨N, hN⟩
    rcases (hΔinf (i₀ + 1)).exists_gt N with ⟨n, hnΔ, hgt⟩
    have hmem := hN n (hsub hnΔ) hgt
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have h1 : (n.unpair.1 : ℝ) = (i₀ + 1 : ℝ) := by
      have : n.unpair.1 = i₀ + 1 := hnΔ
      exact_mod_cast this
    have hypos : 0 ≤ y n := by positivity
    rw [abs_of_nonneg hypos] at hmem
    dsimp [y] at hmem
    rw [h1] at hmem
    have hden1 : (0 : ℝ) < (i₀ + 1 : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < (i₀ + 1 : ℝ) + 2 := by positivity
    have hlt := (div_lt_div_iff₀ hden1 hden2).mp hmem
    linarith

/-- **Theorem 3** (`main.tex:227-234`): If $\mathcal{I} \subseteq \mathcal{J}$
are two ideals of $\mathbb{N}$ and $(x_n)$ $\mathcal{I}^*$-converges to $x$, then $(x_n)$
$\mathcal{J}^*$-converges to $x$. -/
theorem IStarTendsto.mono {X : Type*} [TopologicalSpace X] {I J : Order.Ideal (Set ℕ)}
    (hIJ : I ≤ J) {x : ℕ → X} {a : X} (hx : IStarTendsto I x a) :
    IStarTendsto J x a := by
  rcases hx with ⟨M, hM, hMinf, hlim⟩
  refine ⟨M, ?_, hMinf, hlim⟩
  exact Order.Ideal.toFilter_le_toFilter_iff.mpr hIJ hM

/-- Counterexample to the converse of Theorem 3 (`main.tex:235-237`):
$\mathcal{I}_{Fin} < \mathcal{I}_{\mathrm{even}}$ and the indicator of odd numbers
$\mathcal{I}_{\mathrm{even}}^*$-converges to $0$ without $\mathcal{I}_{Fin}^*$-converging to $0$. -/
theorem exists_iStarTendsto_evenExtensionIdeal_not_cofinal :
    Order.Ideal.cofinal ℕ < Order.Ideal.evenExtensionIdeal ∧
    ∃ x : ℕ → ℝ, IStarTendsto Order.Ideal.evenExtensionIdeal x 0 ∧
      ¬ IStarTendsto (Order.Ideal.cofinal ℕ) x 0 := by
  refine ⟨Order.Ideal.cofinal_lt_evenExtensionIdeal,
    fun n ↦ if Even n then (1 : ℝ) else 0, ?_, ?_⟩
  · let M : Set ℕ := {n : ℕ | ¬ Even n}
    have hM : M ∈ Order.Ideal.evenExtensionIdeal.toFilter := by
      rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_evenExtensionIdeal_iff]
      have hcompl : Mᶜ = Set.range (2 * · : ℕ → ℕ) := by
        ext n
        simp [M, even_iff_exists_two_mul]
      rw [hcompl, Set.sdiff_self]
      exact Set.finite_empty
    refine ⟨M, hM, infinite_of_mem_toFilter Order.Ideal.isDAdmissible_evenExtensionIdeal
      Order.Ideal.isNontrivial_evenExtensionIdeal.isProper hM, fun U hU ↦ ⟨0, fun n hnM _ ↦ ?_⟩⟩
    have hne : ¬ Even n := hnM
    simp only [hne, ↓reduceIte]
    exact mem_of_mem_nhds hU
  · rintro ⟨M, hM, _, hlim⟩
    rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_cofinal_nat_iff] at hM
    rcases hlim (Metric.ball (0 : ℝ) (1 / 2)) (Metric.ball_mem_nhds 0 (by norm_num)) with ⟨N, hN⟩
    rcases hM.bddAbove.exists_ge (N + 1) with ⟨k, _, hk⟩
    have h2k_not_Mc : 2 * k ∉ Mᶜ := fun hmem ↦ by
      have hle := hk (2 * k) hmem
      omega
    have h2k_M : 2 * k ∈ M := Classical.not_not.mp h2k_not_Mc
    have hlt : N < 2 * k := by omega
    have hball := hN (2 * k) h2k_M hlt
    simp only [even_two, Even.mul_right, ↓reduceIte, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_one] at hball
    norm_num at hball

/-- **Theorem 4** (`main.tex:255-266`): For the finite ideal
$\mathcal{I}_{Fin} = \mathrm{cofinal}\ \mathbb{N}$, $\mathcal{I}$-convergence and
$\mathcal{I}^*$-convergence coincide. -/
theorem iStarTendsto_cofinal_iff_tendsto_toFilter {X : Type*} [TopologicalSpace X]
    {x : ℕ → X} {a : X} :
    IStarTendsto (Order.Ideal.cofinal ℕ) x a ↔
      Filter.Tendsto x (Order.Ideal.cofinal ℕ).toFilter (𝓝 a) := by
  refine ⟨IStarTendsto.tendsto_toFilter Order.Ideal.isDAdmissible_cofinal, fun h ↦ ?_⟩
  rw [Order.Ideal.tendsto_cofinal_iff_tendsto_atTop] at h
  exact IStarTendsto.of_tendsto (Order.Ideal.cofinal ℕ) h

/-- **Theorem 5** (`main.tex:268-277`): If $\mathcal{I}$ is admissible, every $\mathcal{I}$-open
subset of $X$ is $\mathcal{I}^*$-open. -/
theorem IsIOpen.isIStarOpen {X : Type*} [TopologicalSpace X] {I : Order.Ideal (Set ℕ)}
    (hI : I.IsDAdmissible) {U : Set X} (hU : IsIOpen I U) :
    IsIStarOpen I U := by
  rw [isIStarOpen_iff, isIStarClosed_iff]
  rw [isIOpen_iff, isIClosed_iff] at hU
  refine Subset.antisymm ?_ fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, ?_⟩
  · rintro x ⟨u, hu, hlim⟩
    rw [← hU]
    exact ⟨u, hu, hlim.tendsto_toFilter hI⟩
  · refine ⟨Set.univ, Filter.univ_mem, Set.infinite_univ, fun V hV ↦ ⟨0, fun _ _ _ ↦ ?_⟩⟩
    exact mem_of_mem_nhds hV

/-- **Corollary 1** (`main.tex:279-281`): For the finite ideal $\mathcal{I}_{Fin}$, a subset is
$\mathcal{I}$-open if and only if it is $\mathcal{I}^*$-open. -/
theorem isIOpen_cofinal_iff_isIStarOpen {X : Type*} [TopologicalSpace X] (U : Set X) :
    IsIOpen (Order.Ideal.cofinal ℕ) U ↔ IsIStarOpen (Order.Ideal.cofinal ℕ) U := by
  refine ⟨IsIOpen.isIStarOpen Order.Ideal.isDAdmissible_cofinal, fun hU ↦ ?_⟩
  rw [isIOpen_iff, isIClosed_iff]
  rw [isIStarOpen_iff, isIStarClosed_iff] at hU
  refine Subset.antisymm ?_ fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩
  rintro x ⟨u, hu, hlim⟩
  rw [← hU]
  exact ⟨u, hu, iStarTendsto_cofinal_iff_tendsto_toFilter.mpr hlim⟩

end DecompositionAndComparison

section TopologyAndContinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Proposition 1** (`main.tex:286-301`): A subset $A \subseteq X$ is $\mathcal{I}^*$-open if
and only if $A^{o^{\mathcal{I}^*}} = A$. -/
theorem isIStarOpen_iff_iStarInterior_eq (I : Order.Ideal (Set ℕ)) (A : Set X) :
    IsIStarOpen I A ↔ iStarInterior I A = A := by
  rw [isIStarOpen_iff, isIStarClosed_iff, iStarInterior_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    ext x
    simp
  · refine Subset.antisymm ?_ (subset_iStarClosure I Aᶜ)
    intro x hx
    by_contra hxA
    have hxA' : x ∈ A := Classical.not_not.mp hxA
    rw [← h] at hxA'
    exact hxA'.2 hx

/-- **Theorem 6** (`main.tex:303-317`): A subset $A \subseteq X$ is $\mathcal{I}^*$-closed if
and only if $A = \bigcap \{F : F \text{ is } \mathcal{I}^*\text{-closed and } A \subseteq F\}$. -/
theorem isIStarClosed_iff_eq_sInter (I : Order.Ideal (Set ℕ)) (A : Set X) :
    IsIStarClosed I A ↔ A = ⋂₀ {F : Set X | IsIStarClosed I F ∧ A ⊆ F} := by
  refine ⟨fun hA ↦ Subset.antisymm ?_ ?_, fun hA ↦ ?_⟩
  · intro x hx
    rw [Set.mem_sInter]
    rintro F ⟨_, hAF⟩
    exact hAF hx
  · intro x hx
    rw [Set.mem_sInter] at hx
    exact hx A ⟨hA, Subset.rfl⟩
  · rw [isIStarClosed_iff]
    refine Subset.antisymm ?_ (subset_iStarClosure I A)
    rintro x ⟨u, huA, hlim⟩
    rw [hA, Set.mem_sInter]
    rintro F ⟨hF, hAF⟩
    rw [isIStarClosed_iff] at hF
    rw [← hF]
    exact ⟨u, fun n ↦ hAF (huA n), hlim⟩

/-- **Theorem 7** (`main.tex:319-336`): A subset $A \subseteq X$ is $\mathcal{I}^*$-open if
and only if $A = \bigcup \{U : U \text{ is } \mathcal{I}^*\text{-open and } U \subseteq A\}$. -/
theorem isIStarOpen_iff_eq_sUnion (I : Order.Ideal (Set ℕ)) (A : Set X) :
    IsIStarOpen I A ↔ A = ⋃₀ {U : Set X | IsIStarOpen I U ∧ U ⊆ A} := by
  refine ⟨fun hA ↦ Subset.antisymm ?_ ?_, fun hA ↦ ?_⟩
  · intro x hx
    exact ⟨A, ⟨hA, Subset.rfl⟩, hx⟩
  · rintro x ⟨U, ⟨_, hUA⟩, hxU⟩
    exact hUA hxU
  · rw [isIStarOpen_iff_iStarInterior_eq I]
    refine Subset.antisymm Set.sdiff_subset fun x hx ↦ ?_
    rw [hA, Set.mem_sUnion] at hx
    rcases hx with ⟨U, ⟨hU, hUA⟩, hxU⟩
    refine ⟨hUA hxU, fun hxcl ↦ ?_⟩
    rw [isIStarOpen_iff, isIStarClosed_iff] at hU
    have hxU' : x ∈ Uᶜ := by
      rw [← hU]
      exact iStarClosure_mono (Set.compl_subset_compl.mpr hUA) hxcl
    exact hxU' hxU

/-- **Proposition 2** (`main.tex:342-359`): For a maximal admissible ideal $\mathcal{I}$ of
$\mathbb{N}$, a subset $U \subseteq X$ is $\mathcal{I}^*$-open if and only if every sequence
$\mathcal{I}^*$-convergent to a point $x \in U$ is $\mathcal{I}^*$-eventually in $U$. -/
theorem isIStarOpen_iff_forall_iStarEventually {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hmax : Order.Ideal.IsMaximal I) (U : Set X) :
    IsIStarOpen I U ↔
      ∀ (x : ℕ → X) (a : X), a ∈ U → IStarTendsto I x a → IStarEventually I x U := by
  have hprop : I.IsProper := hmax.toIsProper
  refine ⟨fun hU x a haU hlim ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rw [iStarEventually_iff] at hnot
    push Not at hnot
    let E : Set ℕ := {n : ℕ | x n ∉ U}
    have hE_not_I : E ∉ I := fun hEI ↦ by
      have hEc : Eᶜ ∈ I.toFilter := (Order.Ideal.mem_toFilter_iff).mpr (by simpa [E] using hEI)
      rcases hnot Eᶜ hEc with ⟨m, hmEc, hxmU⟩
      exact hmEc hxmU
    have hE_toFilter : E ∈ I.toFilter := by
      rw [Order.Ideal.mem_toFilter_iff]
      let J : Order.Ideal (Set ℕ) :=
        { carrier := {A : Set ℕ | ∃ B ∈ I, A ⊆ B ∪ E}
          lower' := fun {A C} hAC h ↦ by
            rcases h with ⟨B, hBI, hsub⟩
            exact ⟨B, hBI, hAC.trans hsub⟩
          nonempty' := ⟨∅, ⟨∅, I.bot_mem, Set.empty_subset _⟩⟩
          directed' := fun A ⟨B₁, hB₁, hA⟩ C ⟨B₂, hB₂, hC⟩ ↦
            ⟨A ∪ C, ⟨B₁ ∪ B₂, I.sup_mem hB₁ hB₂, fun n hn ↦ by
              rcases hn with hnA | hnC
              · rcases hA hnA with hnB | hnE
                · exact Or.inl (Or.inl hnB)
                · exact Or.inr hnE
              · rcases hC hnC with hnB | hnE
                · exact Or.inl (Or.inr hnB)
                · exact Or.inr hnE⟩,
              Set.subset_union_left, Set.subset_union_right⟩ }
      have hIJ : I < J := by
        refine lt_of_le_of_ne (fun A hAI ↦ ⟨A, hAI, Set.subset_union_left⟩) fun heq ↦ ?_
        have hEJ : E ∈ J := ⟨∅, I.bot_mem, by simp⟩
        rw [← heq] at hEJ
        exact hE_not_I hEJ
      have hJtop : J = ⊤ := hmax.isCoatom.2 J hIJ
      have hunivJ : (Set.univ : Set ℕ) ∈ (J : Set (Set ℕ)) := by
        rw [hJtop]
        trivial
      rcases hunivJ with ⟨B, hBI, huniv_sub⟩
      refine I.lower (fun n hnEc ↦ ?_) hBI
      rcases huniv_sub (Set.mem_univ n) with hnB | hnE
      · exact hnB
      · exact False.elim (hnEc hnE)
    have hEinf : E.Infinite := infinite_of_mem_toFilter hI hprop hE_toFilter
    obtain ⟨n₀, hn₀E⟩ := hEinf.nonempty
    classical
    let y : ℕ → X := fun n ↦ if n ∈ E then x n else x n₀
    have hyUc : ∀ n, y n ∈ Uᶜ := fun n ↦ by
      dsimp [y]
      split_ifs with hnE
      · exact hnE
      · exact hn₀E
    rcases hlim with ⟨M₁, hM₁, _, hlim₁⟩
    let M : Set ℕ := M₁ ∩ E
    have hM : M ∈ I.toFilter := Filter.inter_mem hM₁ hE_toFilter
    have hylim : IStarTendsto I y a := by
      refine ⟨M, hM, infinite_of_mem_toFilter hI hprop hM, fun V hV ↦ ?_⟩
      rcases hlim₁ V hV with ⟨N, hN⟩
      refine ⟨N, fun n ⟨hnM₁, hnE⟩ hgt ↦ ?_⟩
      simp only [y, hnE, ↓reduceIte]
      exact hN n hnM₁ hgt
    rw [isIStarOpen_iff, isIStarClosed_iff] at hU
    have haUc : a ∈ Uᶜ := by
      rw [← hU]
      exact ⟨y, hyUc, hylim⟩
    exact haUc haU
  · rw [isIStarOpen_iff_seqOpen I]
    intro u a hu hlim
    by_contra haU
    have haU' : a ∈ U := Classical.not_not.mp haU
    rcases h u a haU' (IStarTendsto.of_tendsto I hlim) with ⟨M, hM, hMU⟩
    have hne : M.Nonempty := (Order.Ideal.isProper_iff_neBot_toFilter.mp hprop).nonempty_of_mem hM
    rcases hne with ⟨m, hmM⟩
    exact hu m (hMU m hmM)

/-- **Theorem 8** (`main.tex:361-369`): If $U$ and $V$ are $\mathcal{I}^*$-open subsets of $X$,
then $U \cap V$ is $\mathcal{I}^*$-open. -/
theorem IsIStarOpen.inter (I : Order.Ideal (Set ℕ)) {U V : Set X}
    (hU : IsIStarOpen I U) (hV : IsIStarOpen I V) :
    IsIStarOpen I (U ∩ V) := by
  rw [isIStarOpen_iff_seqOpen I] at hU hV ⊢
  intro u a hu hlim
  rw [Set.compl_inter] at hu ⊢
  let A : Set ℕ := {n : ℕ | u n ∈ Uᶜ}
  let B : Set ℕ := {n : ℕ | u n ∈ Vᶜ}
  have huniv : A ∪ B = Set.univ := by
    ext n
    simpa [A, B] using hu n
  have hinf : A.Infinite ∨ B.Infinite := by
    by_contra hnot
    push Not at hnot
    have hfin : (Set.univ : Set ℕ).Finite := by
      rw [← huniv]
      exact hnot.1.union hnot.2
    exact Set.infinite_univ hfin
  rcases hinf with hAinf | hBinf
  · left
    refine hU (fun k ↦ u (Nat.nth (· ∈ A) k)) a (fun k ↦ ?_) ?_
    · exact Nat.nth_mem_of_infinite hAinf k
    · exact hlim.comp (Nat.nth_strictMono hAinf).tendsto_atTop
  · right
    refine hV (fun k ↦ u (Nat.nth (· ∈ B) k)) a (fun k ↦ ?_) ?_
    · exact Nat.nth_mem_of_infinite hBinf k
    · exact hlim.comp (Nat.nth_strictMono hBinf).tendsto_atTop

/-- Every open subset of $(X, \tau)$ is $\mathcal{I}^*$-open. -/
theorem IsOpen.isIStarOpen (I : Order.Ideal (Set ℕ)) {U : Set X} (hU : IsOpen U) :
    IsIStarOpen I U := by
  rw [isIStarOpen_iff_seqOpen I]
  intro u a hu hlim
  exact IsOpen.isClosed_compl hU |>.mem_of_tendsto hlim (Filter.Eventually.of_forall hu)

/-- On a sequential topological space, $\mathcal{I}^*$-openness coincides with openness in
$(X, \tau)$ for every ideal $\mathcal{I}$ on $\mathbb{N}$. -/
theorem isIStarOpen_iff_isOpen [SequentialSpace X] (I : Order.Ideal (Set ℕ)) (U : Set X) :
    IsIStarOpen I U ↔ IsOpen U := by
  refine ⟨fun hU ↦ ?_, IsOpen.isIStarOpen I⟩
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun u a hu hlim ↦ ?_
  exact (isIStarOpen_iff_seqOpen I U).mp hU u a hu hlim

lemma isOpen_singleton_of_not_accPt {a : X} (ha : ¬ AccPt a (𝓟 Set.univ)) :
    IsOpen ({a} : Set X) := by
  rw [isOpen_singleton_iff_nhds_eq_pure]
  by_contra hne
  refine ha (accPt_iff_nhds.mpr fun V hV ↦ ?_)
  by_contra hnot
  push Not at hnot
  have hsub : V ⊆ {a} := fun y hyV ↦ by
    by_contra hyx
    exact hyx (hnot y ⟨hyV, Set.mem_univ y⟩)
  have hpure : 𝓝 a = pure a := le_antisymm
    (fun s hs ↦ Filter.mem_of_superset hV fun y hyV ↦ by
      have : y = a := hsub hyV
      subst this
      exact hs)
    (pure_le_nhds a)
  exact hne hpure

lemma isMaximal_toIdeal_of_ultrafilter (U : Ultrafilter ℕ) :
    Order.Ideal.IsMaximal (U : Filter ℕ).toIdeal := by
  let I : Order.Ideal (Set ℕ) := (U : Filter ℕ).toIdeal
  have hI_prop : I.IsProper := Filter.isProper_toIdeal_iff.mpr U.neBot
  rw [Order.Ideal.isMaximal_iff_isCoatom]
  have hI_not_top : I ≠ ⊤ := by
    rw [Order.Ideal.isProper_iff] at hI_prop
    intro htop
    apply hI_prop
    rw [htop]
    rfl
  refine ⟨hI_not_top, fun J hIJ ↦ ?_⟩
  have hex : ∃ E : Set ℕ, E ∈ J ∧ E ∉ I := by
    by_contra hnot
    push Not at hnot
    exact ne_of_lt hIJ (le_antisymm hIJ.le hnot)
  rcases hex with ⟨E, hEJ, hEI⟩
  rw [Filter.mem_toIdeal_iff] at hEI
  have hEU : E ∈ (U : Filter ℕ) := Ultrafilter.compl_notMem_iff.mp hEI
  have hEcI : Eᶜ ∈ I := by
    rw [Filter.mem_toIdeal_iff, compl_compl]
    exact hEU
  have hunivJ : (Set.univ : Set ℕ) ∈ J := by
    rw [← Set.union_compl_self E]
    exact J.sup_mem hEJ (hIJ.le hEcI)
  ext s
  exact ⟨fun _ ↦ Set.mem_univ s, fun _ ↦ J.lower (Set.subset_univ s) hunivJ⟩

/-- Forward direction of **Theorem 9** (`main.tex:370-372`): if $\mathcal{I}$ is a maximal
admissible ideal and $(x_n)$ $\mathcal{I}^*$-converges to $x$, then for every $\mathcal{I}^*$-open
set $U$ containing $x$, $(x_n)$ is $\mathcal{I}^*$-eventually in $U$. -/
theorem IStarTendsto.forall_isIStarOpen_iStarEventually {I : Order.Ideal (Set ℕ)}
    (hI : I.IsDAdmissible) (hmax : Order.Ideal.IsMaximal I) {x : ℕ → X} {a : X}
    (hx : IStarTendsto I x a) {U : Set X} (hU : IsIStarOpen I U) (haU : a ∈ U) :
    IStarEventually I x U :=
  (isIStarOpen_iff_forall_iStarEventually hI hmax U).mp hU x a haU hx

/-- On any sequential space (in particular, any first-countable or pseudometric space), the
$\mathcal{I}^*$-eventual neighborhood condition in **Theorem 9** (`main.tex:370-372`) characterizes
$\mathcal{I}$-convergence (`Filter.Tendsto x I.toFilter (𝓝 a)`) for every ideal $\mathcal{I}$ on
$\mathbb{N}$. -/
theorem forall_isIStarOpen_iStarEventually_iff_tendsto_toFilter [SequentialSpace X]
    (I : Order.Ideal (Set ℕ)) {x : ℕ → X} {a : X} :
    (∀ U : Set X, IsIStarOpen I U → a ∈ U → IStarEventually I x U) ↔
      Filter.Tendsto x I.toFilter (𝓝 a) := by
  rw [tendsto_nhds]
  refine ⟨fun h U hU haU ↦ ?_, fun h U hU haU ↦ ?_⟩
  · rcases h U (IsOpen.isIStarOpen I hU) haU with ⟨M, hM, hMU⟩
    exact Filter.mem_of_superset hM hMU
  · have hUopen : IsOpen U := (isIStarOpen_iff_isOpen I U).mp hU
    exact ⟨x ⁻¹' U, h U hUopen haU, fun _ hm ↦ hm⟩

/-- Sharp repaired form of **Theorem 9** (`main.tex:370-372`) for the cofinite ideal
$\mathcal{I}_{Fin} = \mathrm{Order.Ideal.cofinal}\ \mathbb{N}$: on every topological space
$(X, \tau)$, a sequence $(x_n)$ $\mathcal{I}_{Fin}^*$-converges to $a$ if and only if for every
$\mathcal{I}_{Fin}^*$-open set $U \ni a$, $(x_n)$ is $\mathcal{I}_{Fin}^*$-eventually in $U$. -/
theorem iStarTendsto_cofinal_iff_forall_isIStarOpen_iStarEventually {x : ℕ → X} {a : X} :
    IStarTendsto (Order.Ideal.cofinal ℕ) x a ↔
      ∀ U : Set X, IsIStarOpen (Order.Ideal.cofinal ℕ) U → a ∈ U →
        IStarEventually (Order.Ideal.cofinal ℕ) x U := by
  refine ⟨fun hx U hU haU ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Filter.Tendsto x Filter.atTop (𝓝 a) := by
      rw [← Order.Ideal.tendsto_cofinal_iff_tendsto_atTop]
      exact iStarTendsto_cofinal_iff_tendsto_toFilter.mp hx
    have hfin : {n : ℕ | x n ∉ U}.Finite := by
      by_contra hinf
      have hinf' : {n : ℕ | x n ∉ U}.Infinite := hinf
      have haUc : a ∈ Uᶜ := (isIStarOpen_iff_seqOpen (Order.Ideal.cofinal ℕ) U).mp hU
        (fun k ↦ x (Nat.nth (· ∈ {n : ℕ | x n ∉ U}) k)) a
        (fun k ↦ Nat.nth_mem_of_infinite hinf' k)
        (hlim.comp (Nat.nth_strictMono hinf').tendsto_atTop)
      exact haUc haU
    refine ⟨{n : ℕ | x n ∈ U}, ?_, fun _ hm ↦ hm⟩
    rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_cofinal_nat_iff]
    exact hfin.subset fun n hn ↦ by simpa using hn
  · refine IStarTendsto.of_tendsto (Order.Ideal.cofinal ℕ) ?_
    rw [tendsto_nhds]
    intro V hV haV
    rcases h V (IsOpen.isIStarOpen (Order.Ideal.cofinal ℕ) hV) haV with ⟨M, hM, hMV⟩
    rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_cofinal_nat_iff] at hM
    rw [Filter.mem_atTop_sets]
    rcases hM.bddAbove.exists_ge 0 with ⟨N, _, hN⟩
    refine ⟨N + 1, fun n hn ↦ hMV n ?_⟩
    by_contra hnM
    have hle := hN n hnM
    omega

/-- Sharp repaired form of **Theorem 9** (`main.tex:370-372`) on spaces without limit points
(matching **Theorem 11**, `main.tex:397-406`): when $\mathcal{I}$ is a maximal admissible ideal of
$\mathbb{N}$ and $(X, \tau)$ has no limit points (`∀ x : X, ¬ AccPt x (𝓟 Set.univ)`), a sequence
$(x_n)$ $\mathcal{I}^*$-converges to $a$ if and only if for every $\mathcal{I}^*$-open set
$U \ni a$, $(x_n)$ is $\mathcal{I}^*$-eventually in $U$. -/
theorem iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt
    {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible) (hmax : Order.Ideal.IsMaximal I)
    (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) {x : ℕ → X} {a : X} :
    IStarTendsto I x a ↔
      ∀ U : Set X, IsIStarOpen I U → a ∈ U → IStarEventually I x U := by
  refine ⟨fun hx U hU haU ↦ hx.forall_isIStarOpen_iStarEventually hI hmax hU haU, fun h ↦ ?_⟩
  have ha_open : IsOpen ({a} : Set X) := isOpen_singleton_of_not_accPt (hno a)
  rcases h {a} (IsOpen.isIStarOpen I ha_open) rfl with ⟨M, hM, hMa⟩
  refine ⟨M, hM, infinite_of_mem_toFilter hI hmax.toIsProper hM,
    fun V hV ↦ ⟨0, fun n hnM _ ↦ ?_⟩⟩
  have hxn : x n = a := hMa n hnM
  rw [hxn]
  exact mem_of_mem_nhds hV

/-- Sharp repaired form of **Theorem 9** (`main.tex:370-372`) on finite topological spaces: when
$\mathcal{I}$ is a maximal admissible ideal of $\mathbb{N}$ and $X$ is finite (even with limit
points), a sequence $(x_n)$ $\mathcal{I}^*$-converges to $a$ if and only if for every
$\mathcal{I}^*$-open set $U \ni a$, $(x_n)$ is $\mathcal{I}^*$-eventually in $U$. -/
theorem iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_finite [Finite X]
    {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible) (hmax : Order.Ideal.IsMaximal I)
    {x : ℕ → X} {a : X} :
    IStarTendsto I x a ↔
      ∀ U : Set X, IsIStarOpen I U → a ∈ U → IStarEventually I x U := by
  refine ⟨fun hx U hU haU ↦ hx.forall_isIStarOpen_iStarEventually hI hmax hU haU, fun h ↦ ?_⟩
  classical
  have hprop : I.IsProper := hmax.toIsProper
  have := Fintype.ofFinite X
  have hex_b : ∃ b : X, {n : ℕ | x n = b} ∉ I := by
    by_contra hnot
    push Not at hnot
    have huniv : (Set.univ : Set ℕ) ∈ I := by
      have hmem : (⋃ b ∈ (Finset.univ : Finset X), {n : ℕ | x n = b}) ∈ I := by
        refine Finset.induction_on (Finset.univ : Finset X) (by simpa using I.bot_mem) ?_
        intro b s _ ih
        rw [Finset.set_biUnion_insert]
        exact I.sup_mem (hnot b) ih
      refine I.lower (fun n _ ↦ ?_) hmem
      exact Set.mem_biUnion (Finset.mem_univ (x n)) rfl
    exact not_univ_mem_of_isProper hprop huniv
  rcases hex_b with ⟨b, hb_not_I⟩
  let M : Set ℕ := {n : ℕ | x n = b}
  have hM : M ∈ I.toFilter := by
    rw [Order.Ideal.mem_toFilter_iff]
    let J : Order.Ideal (Set ℕ) :=
      { carrier := {A : Set ℕ | ∃ B ∈ I, A ⊆ B ∪ M}
        lower' := fun {A C} hAC ⟨B, hBI, hsub⟩ ↦ ⟨B, hBI, hAC.trans hsub⟩
        nonempty' := ⟨∅, ⟨∅, I.bot_mem, Set.empty_subset _⟩⟩
        directed' := fun A ⟨B₁, hB₁, hA⟩ C ⟨B₂, hB₂, hC⟩ ↦
          ⟨A ∪ C, ⟨B₁ ∪ B₂, I.sup_mem hB₁ hB₂, fun n hn ↦ by
            rcases hn with hnA | hnC
            · exact (hA hnA).imp Or.inl id
            · exact (hC hnC).imp Or.inr id⟩,
            Set.subset_union_left, Set.subset_union_right⟩ }
    have hIJ : I < J := by
      refine lt_of_le_of_ne (fun A hAI ↦ ⟨A, hAI, Set.subset_union_left⟩) fun heq ↦ ?_
      have hMJ : M ∈ J := ⟨∅, I.bot_mem, by simp⟩
      rw [← heq] at hMJ
      exact hb_not_I hMJ
    have hJtop : J = ⊤ := hmax.isCoatom.2 J hIJ
    have hunivJ : (Set.univ : Set ℕ) ∈ (J : Set (Set ℕ)) := by
      rw [hJtop]
      trivial
    rcases hunivJ with ⟨B, hBI, huniv_sub⟩
    refine I.lower (fun n hnMc ↦ ?_) hBI
    rcases huniv_sub (Set.mem_univ n) with hnB | hnM
    · exact hnB
    · exact False.elim (hnMc hnM)
  have hneBot : (I.toFilter).NeBot := Order.Ideal.isProper_iff_neBot_toFilter.mp hprop
  refine ⟨M, hM, infinite_of_mem_toFilter hI hprop hM, fun V hV ↦ ⟨0, fun n hnM _ ↦ ?_⟩⟩
  rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, haW⟩
  rcases h W (IsOpen.isIStarOpen I hWopen) haW with ⟨M_W, hMW, hMW_sub⟩
  rcases hneBot.nonempty_of_mem (Filter.inter_mem hM hMW) with ⟨m, hmM, hmW⟩
  have hxm : x m = b := hmM
  have hxn : x n = b := hnM
  rw [hxn, ← hxm]
  exact hWV (hMW_sub m hmW)

/-- Concrete witness under standard Lean axioms showing that the hypotheses of
`iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt` are jointly inhabited by a
non-principal maximal admissible ideal on `Bool` with a non-constant $\mathcal{I}^*$-convergent
sequence. -/
theorem exists_maximal_admissible_noAccPt_witness :
    ∃ (I : Order.Ideal (Set ℕ)) (x : ℕ → Bool),
      I.IsDAdmissible ∧
      Order.Ideal.IsMaximal I ∧
      (∀ b : Bool, ¬ AccPt b (𝓟 Set.univ)) ∧
      x 0 = true ∧
      IStarTendsto I x false ∧
      (∀ U : Set Bool, IsIStarOpen I U → false ∈ U → IStarEventually I x U) := by
  let U_ultra : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  let I : Order.Ideal (Set ℕ) := (U_ultra : Filter ℕ).toIdeal
  have hI_adm : I.IsDAdmissible := by
    rw [Order.Ideal.isDAdmissible_iff_toFilter_le_atTop, Filter.toFilter_toIdeal,
      ← Nat.cofinite_eq_atTop]
    exact Ultrafilter.of_le (Filter.cofinite : Filter ℕ)
  have hI_max : Order.Ideal.IsMaximal I := isMaximal_toIdeal_of_ultrafilter U_ultra
  have hno : ∀ b : Bool, ¬ AccPt b (𝓟 Set.univ) := by
    intro b hacc
    rcases accPt_iff_nhds.mp hacc {b} (IsOpen.mem_nhds (isOpen_discrete {b}) rfl) with
      ⟨y, ⟨hyb, _⟩, hne⟩
    exact hne hyb
  let x : ℕ → Bool := fun n ↦ decide (n = 0)
  have hx : IStarTendsto I x false := by
    refine IStarTendsto.of_tendsto I ?_
    rw [Filter.tendsto_atTop']
    intro V hV
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    simpa [x, hn0] using mem_of_mem_nhds hV
  exact ⟨I, x, hI_adm, hI_max, hno, rfl, hx,
    (iStarTendsto_iff_forall_isIStarOpen_iStarEventually_of_noAccPt hI_adm hI_max hno).mp hx⟩

/-- Without admissibility (`I.IsDAdmissible`), even the forward implication of **Theorem 9**
(`main.tex:370-372`, where admissibility is part of the paper's standing convention at
`main.tex:149`) fails: for the principal maximal ideal
$\mathcal{I} = \{A \subseteq \mathbb{N} : 0 \notin A\}$, the sequence $x_n = \mathrm{decide}(n = 0)$
in `Bool` $\mathcal{I}^*$-converges to `false`, yet `{false}` is $\mathcal{I}^*$-open and $(x_n)$ is
not $\mathcal{I}^*$-eventually in `{false}`. -/
theorem exists_maximal_not_isDAdmissible_not_iStarEventually :
    ∃ (I : Order.Ideal (Set ℕ)) (x : ℕ → Bool),
      Order.Ideal.IsMaximal I ∧
      ¬ I.IsDAdmissible ∧
      IStarTendsto I x false ∧
      IsIStarOpen I ({false} : Set Bool) ∧
      ¬ IStarEventually I x ({false} : Set Bool) := by
  let U : Ultrafilter ℕ := pure 0
  let I : Order.Ideal (Set ℕ) := (U : Filter ℕ).toIdeal
  let x : ℕ → Bool := fun n ↦ decide (n = 0)
  refine ⟨I, x, isMaximal_toIdeal_of_ultrafilter U, ?_, ?_,
    IsOpen.isIStarOpen I (isOpen_discrete _), ?_⟩
  · rw [Order.Ideal.isDAdmissible_nat_iff]
    intro hadm
    have h0 : ({0} : Set ℕ) ∈ I := hadm 0
    rw [Filter.mem_toIdeal_iff] at h0
    exact h0 rfl
  · refine ⟨Set.univ, Filter.univ_mem, Set.infinite_univ, fun V hV ↦ ⟨0, fun n _ hgt ↦ ?_⟩⟩
    have hn0 : n ≠ 0 := by omega
    simpa [x, hn0] using mem_of_mem_nhds hV
  · rintro ⟨M, hM, hMf⟩
    rw [Filter.toFilter_toIdeal] at hM
    have h0M : (0 : ℕ) ∈ M := hM
    have hx0 : x 0 ∈ ({false} : Set Bool) := hMf 0 h0M
    simp [x] at hx0

/-- Counterexample (under standard Lean axioms) to the reverse implication of **Theorem 9**
  (`main.tex:370-372`): there
exists a maximal admissible ideal $\mathcal{I}$ of $\mathbb{N}$ (whose dual filter is a
non-P-point ultrafilter) and a sequence $y_n = \frac{1}{n.\mathrm{unpair}.1 + 1}$ in
$(\mathbb{R}, \tau_e)$ such that for every $\mathcal{I}^*$-open set $U \ni 0$, $(y_n)$ is
$\mathcal{I}^*$-eventually in $U$, yet $(y_n)$ does not $\mathcal{I}^*$-converge to $0$. -/
theorem exists_maximal_ideal_not_iStarTendsto_of_iStarOpen_eventually :
    ∃ (I : Order.Ideal (Set ℕ)) (y : ℕ → ℝ),
      I.IsDAdmissible ∧
      Order.Ideal.IsMaximal I ∧
      (∀ U : Set ℝ, IsIStarOpen I U → (0 : ℝ) ∈ U → IStarEventually I y U) ∧
      ¬ IStarTendsto I y 0 := by
  classical
  let Δ : ℕ → Set ℕ := fun i ↦ {n : ℕ | n.unpair.1 = i}
  let tailSet : ℕ → Set ℕ := fun k ↦ ⋃ i ≥ k, Δ i
  let diagSet : (ℕ → ℕ) → Set ℕ := fun f ↦ ⋃ i : ℕ, {n ∈ Δ i | f i ≤ n}
  let genSets : Set (Set ℕ) := Set.range tailSet ∪ Set.range diagSet
  have hfin_bound : ∀ F : Finset (Set ℕ), (∀ s ∈ F, s ∈ genSets) →
      ∃ (K : ℕ) (f : ℕ → ℕ), ∀ s ∈ F, ∀ i ≥ K, ∀ n ∈ Δ i, f i ≤ n → n ∈ s := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, fun _ ↦ 0, by simp⟩
    | @insert s₀ F' _ ih =>
      intro hF
      rcases ih (fun s hs ↦ hF s (Finset.mem_insert_of_mem hs)) with ⟨K', f', hK'⟩
      rcases hF s₀ (Finset.mem_insert_self s₀ F') with ⟨k, rfl⟩ | ⟨g, rfl⟩
      · refine ⟨max K' k, f', fun s hs i hi n hnΔ hfn ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · rw [Set.mem_iUnion]
          refine ⟨i, ?_⟩
          rw [Set.mem_iUnion]
          exact ⟨(le_max_right K' k).trans hi, hnΔ⟩
        · exact hK' s hs' i ((le_max_left K' k).trans hi) n hnΔ hfn
      · refine ⟨K', fun i ↦ max (f' i) (g i), fun s hs i hi n hnΔ hfn ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · rw [Set.mem_iUnion]
          exact ⟨i, hnΔ, (le_max_right _ _).trans hfn⟩
        · exact hK' s hs' i hi n hnΔ ((le_max_left _ _).trans hfn)
  have hfin_nonempty : ∀ F : Finset (Set ℕ), (∀ s ∈ F, s ∈ genSets) →
      (⋂ s ∈ F, s).Nonempty := by
    intro F hF
    rcases hfin_bound F hF with ⟨K, f, hKf⟩
    refine ⟨Nat.pair K (f K), Set.mem_biInter fun s hsF ↦ ?_⟩
    exact hKf s hsF K le_rfl (Nat.pair K (f K)) (by simp [Δ]) (Nat.right_le_pair K (f K))
  have hne_gen : (Filter.generate genSets).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro S hSsub hSfin
    have h := hfin_nonempty hSfin.toFinset (fun s hs ↦ hSsub (hSfin.mem_toFinset.mp hs))
    simpa [Set.sInter_eq_biInter] using h
  let U : Ultrafilter ℕ := Ultrafilter.of (Filter.generate genSets)
  let I : Order.Ideal (Set ℕ) := (U : Filter ℕ).toIdeal
  have hI_adm : I.IsDAdmissible := by
    rw [Order.Ideal.isDAdmissible_iff_toFilter_le_atTop, Filter.toFilter_toIdeal]
    intro S hS
    rw [Filter.mem_atTop_sets] at hS
    rcases hS with ⟨N, hN⟩
    have htail_gen : tailSet N ∈ genSets := Or.inl ⟨N, rfl⟩
    have htail_U : tailSet N ∈ (U : Filter ℕ) :=
      Ultrafilter.of_le _ (Filter.mem_generate_of_mem htail_gen)
    refine Filter.mem_of_superset htail_U fun n hn ↦ hN n ?_
    rw [Set.mem_iUnion] at hn
    rcases hn with ⟨i, hi⟩
    rw [Set.mem_iUnion] at hi
    rcases hi with ⟨hik, hnΔ⟩
    have h1 : n.unpair.1 ≤ n := by
      have hle := Nat.left_le_pair n.unpair.1 n.unpair.2
      rwa [Nat.pair_unpair] at hle
    have h2 : n.unpair.1 = i := hnΔ
    omega
  have hI_max : Order.Ideal.IsMaximal I := isMaximal_toIdeal_of_ultrafilter U
  let y : ℕ → ℝ := fun n ↦ 1 / ((n.unpair.1 : ℝ) + 1)
  refine ⟨I, y, hI_adm, hI_max, fun V hV h0V ↦ ?_, ?_⟩
  · have hV_nhds : V ∈ 𝓝 (0 : ℝ) := by
      by_contra hnot_nhds
      have h0cl : (0 : ℝ) ∈ closure Vᶜ := by
        rw [mem_closure_iff_nhds]
        intro W hW
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        have hWV : W ⊆ V := fun z hzW ↦ by
          by_contra hzV
          have : z ∈ W ∩ Vᶜ := ⟨hzW, hzV⟩
          rw [hdisj] at this
          exact this
        exact hnot_nhds (Filter.mem_of_superset hW hWV)
      rw [← seqClosure_eq_closure] at h0cl
      rcases h0cl with ⟨u, huVc, hulim⟩
      rw [isIStarOpen_iff_seqOpen I] at hV
      exact hV u 0 huVc hulim h0V
    rcases Metric.mem_nhds_iff.mp hV_nhds with ⟨ε, hε, hball⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have htail_U : tailSet K ∈ I.toFilter := by
      rw [Filter.toFilter_toIdeal]
      exact Ultrafilter.of_le _ (Filter.mem_generate_of_mem (Or.inl ⟨K, rfl⟩))
    refine ⟨tailSet K, htail_U, fun n hn ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [Set.mem_iUnion] at hn
    rcases hn with ⟨i, hi⟩
    rw [Set.mem_iUnion] at hi
    rcases hi with ⟨hiK, hnΔ⟩
    have hypos : 0 ≤ y n := by positivity
    rw [abs_of_nonneg hypos]
    have h1 : (n.unpair.1 : ℝ) = (i : ℝ) := congrArg Nat.cast hnΔ
    have hlt : 1 / ε < (n.unpair.1 : ℝ) + 1 := by
      rw [h1]
      have : (K : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hiK
      linarith
    dsimp [y]
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 1 < ε * ((n.unpair.1 : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    linarith
  · rintro ⟨M, hM, _, hlim⟩
    rw [Filter.toFilter_toIdeal] at hM
    have hfin_block : ∀ i : ℕ, (M ∩ Δ i).Finite := by
      intro i
      rcases hlim (Metric.ball (0 : ℝ) (1 / ((i : ℝ) + 2)))
        (Metric.ball_mem_nhds 0 (by positivity)) with ⟨N, hN⟩
      refine (Set.finite_Iic N).subset fun n ⟨hnM, hnΔ⟩ ↦ ?_
      rw [Set.mem_Iic]
      by_contra hgt
      have hmem := hN n hnM (Nat.not_le.mp hgt)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      have hypos : 0 ≤ y n := by positivity
      rw [abs_of_nonneg hypos] at hmem
      have h1 : (n.unpair.1 : ℝ) = (i : ℝ) := congrArg Nat.cast hnΔ
      dsimp [y] at hmem
      rw [h1] at hmem
      have hden1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hden2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hlt := (div_lt_div_iff₀ hden1 hden2).mp hmem
      linarith
    let f : ℕ → ℕ := fun i ↦ sSup (M ∩ Δ i) + 1
    have hdiag_U : diagSet f ∈ (U : Filter ℕ) :=
      Ultrafilter.of_le _ (Filter.mem_generate_of_mem (Or.inr ⟨f, rfl⟩))
    have hinter_U : M ∩ diagSet f ∈ (U : Filter ℕ) := Filter.inter_mem hM hdiag_U
    rcases U.neBot.nonempty_of_mem hinter_U with ⟨n, hnM, hndiag⟩
    rw [Set.mem_iUnion] at hndiag
    rcases hndiag with ⟨i, hnΔ, hfn⟩
    have hle : n ≤ sSup (M ∩ Δ i) := le_csSup (hfin_block i).bddAbove ⟨hnM, hnΔ⟩
    dsimp [f] at hfn
    omega

/-- **Theorem 10** (`main.tex:380-396`): For any ideal $\mathcal{I}$ on $\mathbb{N}$, the
family $\tau_{\mathcal{I}^*}$ of $\mathcal{I}^*$-open subsets of $X$ forms a topology on $X$. -/
@[instance_reducible]
def iStarTopology (I : Order.Ideal (Set ℕ)) : TopologicalSpace X :=
  TopologicalSpace.ofClosed {F : Set X | IsIStarClosed I F}
    (by simp [isIStarClosed_iff])
    (fun ℱ hℱ ↦ by
      rw [Set.mem_ofPred_eq, isIStarClosed_iff]
      refine Subset.antisymm ?_ (subset_iStarClosure I _)
      rintro x ⟨u, hu, hlim⟩
      rw [Set.mem_sInter]
      intro F hFℱ
      have hF : IsIStarClosed I F := hℱ hFℱ
      rw [isIStarClosed_iff] at hF
      rw [← hF]
      exact ⟨u, fun n ↦ (Set.mem_sInter.mp (hu n)) F hFℱ, hlim⟩)
    (fun F₁ hF₁ F₂ hF₂ ↦ by
      rw [Set.mem_ofPred_eq, ← compl_compl (F₁ ∪ F₂), ← isIStarOpen_iff, Set.compl_union]
      exact IsIStarOpen.inter I
        (by simpa [isIStarOpen_iff] using hF₁)
        (by simpa [isIStarOpen_iff] using hF₂))

@[simp]
theorem isClosed_iStarTopology_iff (I : Order.Ideal (Set ℕ)) (F : Set X) :
    IsClosed[iStarTopology I] F ↔ IsIStarClosed I F := by
  rw [← @isOpen_compl_iff _ F (iStarTopology I)]
  change IsIStarClosed I Fᶜᶜ ↔ IsIStarClosed I F
  rw [compl_compl]

@[simp]
theorem isOpen_iStarTopology_iff (I : Order.Ideal (Set ℕ)) (U : Set X) :
    IsOpen[iStarTopology I] U ↔ IsIStarOpen I U :=
  Iff.rfl

/-- For every ideal $\mathcal{I}$ on $\mathbb{N}$ and every topological space $(X, \tau)$, the
$\mathcal{I}^*$-eventual condition of **Theorem 9** (`main.tex:370-372`) is equivalent to
$\mathcal{I}$-convergence of $(x_n)$ to $a$ with respect to the $\mathcal{I}^*$-sequential topology
$\tau_{\mathcal{I}^*}$. -/
theorem forall_isIStarOpen_iStarEventually_iff_tendsto_iStarTopology
    (I : Order.Ideal (Set ℕ)) {x : ℕ → X} {a : X} :
    (∀ U : Set X, IsIStarOpen I U → a ∈ U → IStarEventually I x U) ↔
      @Filter.Tendsto ℕ X x I.toFilter (@nhds X (iStarTopology I) a) := by
  rw [@tendsto_nhds X (iStarTopology I)]
  refine ⟨fun h U hU haU ↦ ?_, fun h U hU haU ↦ ?_⟩
  · rcases h U ((isOpen_iStarTopology_iff I U).mp hU) haU with ⟨M, hM, hMU⟩
    exact Filter.mem_of_superset hM hMU
  · exact ⟨x ⁻¹' U, h U ((isOpen_iStarTopology_iff I U).mpr hU) haU, fun _ hm ↦ hm⟩

/-- **Theorem 11** (`main.tex:397-406`): If $\mathcal{I}$ is admissible and $(X, \tau)$ has no
limit points (`∀ x : X, ¬ AccPt x (𝓟 Set.univ)`), then every $\mathcal{I}^*$-open set is
$\mathcal{I}$-open. -/
theorem IsIStarOpen.isIOpen_of_noAccPt {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hprop : I.IsProper) (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) {U : Set X}
    (hU : IsIStarOpen I U) : IsIOpen I U := by
  have hdisc : ∀ x : X, IsOpen ({x} : Set X) := fun x ↦ isOpen_singleton_of_not_accPt (hno x)
  rw [isIOpen_iff, isIClosed_iff]
  rw [isIStarOpen_iff, isIStarClosed_iff] at hU
  refine Subset.antisymm ?_ fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩
  rintro x ⟨u, hu, hlim⟩
  rw [← hU]
  refine ⟨u, hu, ?_⟩
  rw [Order.Ideal.tendsto_toFilter_iff] at hlim
  have hmem := hlim {x} (IsOpen.mem_nhds (hdisc x) rfl)
  let M : Set ℕ := {n : ℕ | u n = x}
  have hM : M ∈ I.toFilter := by
    rw [Order.Ideal.mem_toFilter_iff]
    exact hmem
  refine ⟨M, hM, infinite_of_mem_toFilter hI hprop hM, fun V hV ↦ ⟨0, fun n hnM _ ↦ ?_⟩⟩
  have hun : u n = x := hnM
  rw [hun]
  exact mem_of_mem_nhds hV

/-- **Corollary 2** (`main.tex:408-410`): When $(X, \tau)$ has no limit point and $\mathcal{I}$ is
an admissible proper ideal, $\mathcal{I}$-open sets and $\mathcal{I}^*$-open sets coincide, so
$\tau_{\mathcal{I}}$ and $\tau_{\mathcal{I}^*}$ define the exact same topology on $X$. -/
theorem isIOpen_iff_isIStarOpen_of_noAccPt {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hprop : I.IsProper) (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) (U : Set X) :
    IsIOpen I U ↔ IsIStarOpen I U :=
  ⟨IsIOpen.isIStarOpen hI, IsIStarOpen.isIOpen_of_noAccPt hI hprop hno⟩

/-- The $\mathcal{I}$-sequential topology $\tau_{\mathcal{I}}$ on a space without limit points,
which coincides identically with $\tau_{\mathcal{I}^*}$ (`Corollary 2`). -/
@[instance_reducible]
def iTopologyOfNoAccPt (I : Order.Ideal (Set ℕ)) (hI : I.IsDAdmissible) (hprop : I.IsProper)
    (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) : TopologicalSpace X :=
  TopologicalSpace.ofClosed {F : Set X | IsIClosed I F}
    (by
      ext x
      simp)
    (fun ℱ hℱ ↦ by
      rw [Set.mem_ofPred_eq, isIClosed_iff]
      refine Subset.antisymm ?_ fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩
      rintro x ⟨u, hu, hlim⟩
      rw [Set.mem_sInter]
      intro F hFℱ
      have hF : IsIClosed I F := hℱ hFℱ
      rw [isIClosed_iff] at hF
      rw [← hF]
      exact ⟨u, fun n ↦ (Set.mem_sInter.mp (hu n)) F hFℱ, hlim⟩)
    (fun F₁ hF₁ F₂ hF₂ ↦ by
      rw [Set.mem_ofPred_eq, ← compl_compl (F₁ ∪ F₂), ← isIOpen_iff, Set.compl_union,
        isIOpen_iff_isIStarOpen_of_noAccPt hI hprop hno]
      exact IsIStarOpen.inter I
        ((isIOpen_iff_isIStarOpen_of_noAccPt hI hprop hno F₁ᶜ).mp
          (by simpa [isIOpen_iff] using hF₁))
        ((isIOpen_iff_isIStarOpen_of_noAccPt hI hprop hno F₂ᶜ).mp
          (by simpa [isIOpen_iff] using hF₂)))

theorem iTopologyOfNoAccPt_eq_iStarTopology {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hprop : I.IsProper) (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) :
    iTopologyOfNoAccPt I hI hprop hno = iStarTopology I := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_iStarTopology_iff, ← isIOpen_iff_isIStarOpen_of_noAccPt hI hprop hno]
  exact Iff.rfl

/-- **Theorem 12** (`main.tex:428-439`): A map $f : X \to Y$ is sequentially
$\mathcal{I}^*$-continuous if and only if it is $\mathcal{I}^*$-continuous. -/
theorem isSeqIStarContinuous_iff_isIStarContinuous (I : Order.Ideal (Set ℕ)) (f : X → Y) :
    IsSeqIStarContinuous I f ↔ IsIStarContinuous I f := by
  refine ⟨fun hseq U hU ↦ ?_, fun hcont x a hlim ↦ ?_⟩
  · rw [isIStarOpen_iff, isIStarClosed_iff] at hU ⊢
    refine Subset.antisymm ?_ (subset_iStarClosure I _)
    rintro x ⟨u, hu, hlim⟩
    change f x ∈ Uᶜ
    rw [← hU]
    exact ⟨f ∘ u, fun n ↦ hu n, hseq u x hlim⟩
  · rw [iStarTendsto_iff_exists_nth] at hlim ⊢
    rcases hlim with ⟨M, hM, hMinf, hnth⟩
    refine ⟨M, hM, hMinf, ?_⟩
    let u : ℕ → X := fun k ↦ x (Nat.nth (· ∈ M) k)
    change Filter.Tendsto (f ∘ u) Filter.atTop (𝓝 (f a))
    by_contra hnot
    rw [Filter.tendsto_atTop'] at hnot
    push Not at hnot
    rcases hnot with ⟨W, hW_nhds, hfreq⟩
    rcases mem_nhds_iff.mp hW_nhds with ⟨V, hVW, hVopen, haV⟩
    have hV_istar : IsIStarOpen I V := IsOpen.isIStarOpen I hVopen
    have hpreV : IsIStarOpen I (f ⁻¹' V) := hcont V hV_istar
    have hinf_bad : {k : ℕ | f (u k) ∉ V}.Infinite := by
      intro hfin
      rcases hfin.bddAbove.exists_ge 0 with ⟨N, _, hN⟩
      rcases hfreq (N + 1) with ⟨k, hkN, hkW⟩
      have hle := hN k (fun hkV ↦ hkW (hVW hkV))
      omega
    let φ : ℕ → ℕ := Nat.nth (· ∈ {k : ℕ | f (u k) ∉ V})
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf_bad
    have hlim_sub : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 a) := hnth.comp hφ_mono.tendsto_atTop
    rw [isIStarOpen_iff_seqOpen I] at hpreV
    have ha_not_pre : a ∈ (f ⁻¹' V)ᶜ :=
      hpreV (u ∘ φ) a (fun m ↦ Nat.nth_mem_of_infinite hinf_bad m) hlim_sub
    exact ha_not_pre haV

end TopologyAndContinuity

end Papers.arxiv_2305_19647
