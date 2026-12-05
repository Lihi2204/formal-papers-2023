module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.LiminfLimsup
import PaperLib.MeasureTheory.Function.DunfordPettis
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact

/-!
# Equi-integrability and Weak-to-Strong Convergence in $L^1$

This module formalizes the two preparatory results of Appendix A.1 in `arXiv:2307.05418`:

1. Uniform integrability (equi-integrability on small-measure sets) and tightness (smallness
   outside a finite-measure set) for relatively weakly compact subsets of
   $L^1(X; \mathbb R^m)$ on an arbitrary measure space $(X, \mathcal A, \mu)$, deduced from
   the Dunford–Pettis theorem via coordinate projections.
2. Weak-to-strong convergence in $L^1(X)$ for sequences satisfying
   $f(x) \le \liminf_{n \to \infty} f_n(x)$ for $\mu$-a.e. $x \in X$, via equi-integrability,
   tightness, and Egorov's theorem.

## Main declarations

* `equiIntegrable_of_isCompact_closure_toWeakSpace`,
  `equiIntegrable_sSup_of_isCompact_closure_toWeakSpace`: uniform integrability on sets of
  small measure for relatively weakly compact subsets of $L^1(X; \mathbb R^m)$.
* `tight_of_isCompact_closure_toWeakSpace`, `tight_sSup_of_isCompact_closure_toWeakSpace`:
  tightness outside sets of finite measure for relatively weakly compact subsets of
  $L^1(X; \mathbb R^m)$.
* `equiIntegrable_real_of_isCompact_closure_toWeakSpace`,
  `tight_real_of_isCompact_closure_toWeakSpace`: scalar $L^1(X)$ versions.
* `tendsto_of_tendsto_toWeakSpace_of_ae_eventually_sub_le`,
  `tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf`: weak convergence together with an a.e.
  lower semicontinuity / liminf bound implies strong $L^1$ convergence on an arbitrary measure
  space.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Appendix A.1):
  - Lemma `\label{lem:equi-integrable}` (L1093–1111):
    `equiIntegrable_of_isCompact_closure_toWeakSpace`,
    `equiIntegrable_sSup_of_isCompact_closure_toWeakSpace`,
    `tight_of_isCompact_closure_toWeakSpace`, `tight_sSup_of_isCompact_closure_toWeakSpace`.
  - Lemma `\label{lem:weak_gives_strong_nonneg}` (L1115–1159):
    `tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf` (and
    `tendsto_of_tendsto_toWeakSpace_of_ae_eventually_sub_le`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_05418

section EquiIntegrableHelpers

private def coordCLM {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (i : Fin m) : Lp (EuclideanSpace ℝ (Fin m)) 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).compLpL 1 μ

private lemma coordCLM_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) {m : ℕ}
    (i : Fin m) (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    ((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ (f : X → EuclideanSpace ℝ (Fin m)) x i := by
  filter_upwards [(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m ↦ ℝ) i).coeFn_compLpL f] with x hx
  exact hx

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_sq]
    have ih' := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_le_sum_norm_fin {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ∑ i : Fin m, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact sum_sq_le_sq_sum Finset.univ (fun i ↦ ‖v i‖) fun _ _ ↦ norm_nonneg _

private lemma integrable_coeFn_euclid {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) :
    Integrable (f : X → EuclideanSpace ℝ (Fin m)) μ :=
  memLp_one_iff_integrable.mp (Lp.memLp (μ := μ) f)

private lemma setIntegral_norm_le_sum_coordCLM {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (A : Set X) :
    ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ ≤
      ∑ i : Fin m, ∫ x in A, ‖((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ := by
  have hint : ∀ i : Fin m,
      IntegrableOn (fun x ↦ ‖((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) x‖) A μ := fun i ↦
    (memLp_one_iff_integrable.mp (Lp.memLp (coordCLM μ i f))).norm.integrableOn
  calc ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ
      ≤ ∫ x in A, (∑ i : Fin m, ‖((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) x‖) ∂μ := by
        refine integral_mono_ae (integrable_coeFn_euclid f).norm.integrableOn
          (integrable_finsetSum Finset.univ fun i _ ↦ hint i) ?_
        have hae : ∀ᵐ x ∂μ,
            ∀ i : Fin m, ((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) x =
              (f : X → EuclideanSpace ℝ (Fin m)) x i :=
          ae_all_iff.mpr fun i ↦ coordCLM_coeFn μ i f
        filter_upwards [ae_restrict_of_ae hae] with x hx
        refine (norm_le_sum_norm_fin _).trans_eq ?_
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]
    _ = ∑ i : Fin m, ∫ x in A, ‖((coordCLM μ i f : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦ hint i

private lemma isCompact_closure_toWeakSpace_map_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Set E} (hV : IsCompact (closure (toWeakSpace ℝ E '' V)))
    (T : E →L[ℝ] F) {u : ℕ → E} (hu : ∀ n, u n ∈ V) :
    IsCompact (closure (toWeakSpace ℝ F '' Set.range (fun n ↦ T (u n)))) := by
  let K : Set (WeakSpace ℝ F) := WeakSpace.map T '' closure (toWeakSpace ℝ E '' V)
  have hK_compact : IsCompact K := hV.image (WeakSpace.map T).continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hsub : toWeakSpace ℝ F '' Set.range (fun n ↦ T (u n)) ⊆ K := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨toWeakSpace ℝ E (u n), subset_closure (mem_image_of_mem _ (hu n)), ?_⟩
    rfl
  exact hK_compact.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_closed)

private lemma setIntegral_norm_mono_set' {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : Integrable f μ) {S T : Set X} (hST : S ⊆ T) :
    ∫ x in S, ‖f x‖ ∂μ ≤ ∫ x in T, ‖f x‖ ∂μ :=
  setIntegral_mono_set (s := S) (t := T) hf.norm.integrableOn
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ hx ↦ hST hx)

private lemma setIntegral_norm_union_le' {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : Integrable f μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A ∪ B, ‖f x‖ ∂μ ≤ ∫ x in A, ‖f x‖ ∂μ + ∫ x in B, ‖f x‖ ∂μ := by
  rw [← union_sdiff_self (s := A) (t := B),
    setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
      hf.norm.integrableOn hf.norm.integrableOn]
  linarith [setIntegral_norm_mono_set' hf (sdiff_subset (s := B) (t := A))]

private lemma sSup_image_lt_of_forall_lt {α : Type*} {s : Set α} {g : α → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hlt : ∀ x ∈ s, g x < ε / 2) :
    sSup (g '' s) < ε := by
  by_cases hs : s.Nonempty
  · have hle : sSup (g '' s) ≤ ε / 2 :=
      csSup_le (hs.image g) fun y ⟨x, hx, hy⟩ ↦ hy ▸ (hlt x hx).le
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Real.sSup_empty]
    exact hε

end EquiIntegrableHelpers

section EquiIntegrable

/-- **Dunford–Pettis equi-integrability** in $L^1(X; \mathbb R^m)$: if a subset `V` of
`Lp (EuclideanSpace ℝ (Fin m)) 1 μ` has compact closure in the weak topology, then the integrals
of `‖f x‖` over measurable sets `A` converge to `0` uniformly over `f ∈ V` as `μ A → 0`. -/
theorem equiIntegrable_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A < ENNReal.ofReal δ →
        ∀ f ∈ V, ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ < ε := by
  intro ε hε
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, one_pos, fun A _ _ f _ ↦ ?_⟩
    have hzero : ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin 0)) x‖ ∂μ = 0 := by
      simp [Subsingleton.elim ((f : X → EuclideanSpace ℝ (Fin 0)) _) 0]
    rwa [hzero]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ A : Set X, MeasurableSet A ∧
      μ A < ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      ∃ f ∈ V, ε ≤ ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ := fun n ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose A hAm hμA f hfV hge using hstep
  have hui_coord : ∀ i : Fin m,
      IsL1UniformIntegrable (fun n x ↦ ((coordCLM μ i (f n) : Lp ℝ 1 μ) : X → ℝ) x) μ :=
    fun i ↦
      ((MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff
        (fun n ↦ coordCLM μ i (f n))).mp
        (isCompact_closure_toWeakSpace_map_range hV (coordCLM μ i) hfV)).2.1
  have hδ_coord : ∀ i : Fin m, ∃ δ > (0 : ℝ), ∀ S : Set X, MeasurableSet S →
      μ S < ENNReal.ofReal δ →
      ∀ n, ∫ x in S, ‖((coordCLM μ i (f n) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ < ε / (m : ℝ) :=
    fun i ↦ (isL1UniformIntegrable_def _ _).mp (hui_coord i) (ε / (m : ℝ)) (by positivity)
  choose δi hδi_pos hδi using hδ_coord
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty δi
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδi_pos i
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδmin_pos
  have hμA_lt : ∀ i : Fin m, μ (A N) < ENNReal.ofReal (δi i) := fun i ↦ by
    refine (hμA N).trans_le (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (1 / ((N : ℝ) + 1)) < δmin := by simpa only [one_div] using hN
    exact h1.le.trans (Finset.inf'_le δi (Finset.mem_univ i))
  have hsum_lt : ∑ i : Fin m,
      ∫ x in A N, ‖((coordCLM μ i (f N) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ < ε := by
    calc ∑ i : Fin m, ∫ x in A N, ‖((coordCLM μ i (f N) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ
        < ∑ _i : Fin m, (ε / (m : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            hδi i (A N) (hAm N) (hμA_lt i) N
      _ = ε := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
          field_simp [hm0]
  have hle_sum := setIntegral_norm_le_sum_coordCLM (f N) (A N)
  linarith [hge N]

/-- Supremum formulation of equi-integrability for relatively weakly compact subsets of
$L^1(X; \mathbb R^m)$. -/
theorem equiIntegrable_sSup_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A < ENNReal.ofReal δ →
        sSup ((fun f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ ↦
          ∫ x in A, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ) '' V) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := equiIntegrable_of_isCompact_closure_toWeakSpace hV (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun A hA hμA ↦ sSup_image_lt_of_forall_lt hε fun f hf ↦ ?_⟩
  have hlt := h A hA hμA f hf
  linarith

/-- **Dunford–Pettis tightness** in $L^1(X; \mathbb R^m)$: if a subset `V` of
`Lp (EuclideanSpace ℝ (Fin m)) 1 μ` has compact closure in the weak topology, then for every
`ε > 0` there is a measurable set `B` of finite measure outside which `∫ x in Bᶜ, ‖f x‖ ∂μ < ε`
for all `f ∈ V`. -/
theorem tight_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Set X, MeasurableSet B ∧ μ B < ∞ ∧
      ∀ f ∈ V, ∫ x in Bᶜ, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ < ε := by
  intro ε hε
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, MeasurableSet.empty, by simp, fun f _ ↦ ?_⟩
    have hzero : ∫ x in (∅ : Set X)ᶜ, ‖(f : X → EuclideanSpace ℝ (Fin 0)) x‖ ∂μ = 0 := by
      simp [Subsingleton.elim ((f : X → EuclideanSpace ℝ (Fin 0)) _) 0]
    rwa [hzero]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  by_contra hnot
  push Not at hnot
  let State := {E : Set X // MeasurableSet E ∧ μ E < ⊤}
  have hstep : ∀ s : State, ∃ (f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (B : Set X) (s' : State),
      f ∈ V ∧ MeasurableSet B ∧ Disjoint B s.1 ∧ s.1 ⊆ s'.1 ∧ B ⊆ s'.1 ∧
      ε / 2 ≤ ∫ x in B, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ := by
    rintro ⟨E, hEm, hEfin⟩
    obtain ⟨f, hfV, hf_ge⟩ := hnot E hEm hEfin
    obtain ⟨G, hGm, hGfin, hG_lt⟩ := (isL1Tight_def _ _).mp
      (isL1Tight_single (ι := Unit) (integrable_coeFn_euclid f)) (ε / 2) (half_pos hε)
    have hG' : ∫ x in Gᶜ, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ < ε / 2 := by
      simpa using hG_lt ()
    let B : Set X := G \ E
    have hBm : MeasurableSet B := hGm.diff hEm
    have hE'm : MeasurableSet (E ∪ G) := hEm.union hGm
    have hE'fin : μ (E ∪ G) < ⊤ := measure_union_lt_top hEfin hGfin
    have hsub : Eᶜ ⊆ B ∪ Gᶜ := fun x hx ↦
      by_cases (fun hxG : x ∈ G ↦ Or.inl ⟨hxG, hx⟩) (fun hxG ↦ Or.inr hxG)
    have hle1 := setIntegral_norm_mono_set' (integrable_coeFn_euclid f) hsub
    have hle2 := setIntegral_norm_union_le' (integrable_coeFn_euclid f) hBm hGm.compl
    exact ⟨f, B, ⟨E ∪ G, hE'm, hE'fin⟩, hfV, hBm, disjoint_sdiff_self_left,
      subset_union_left, sdiff_subset.trans subset_union_right, by linarith⟩
  choose f B nxtS hfV hBm hBdisj hsub_s hsub_B hBmass using hstep
  let st : ℕ → State := fun n ↦
    Nat.rec ⟨∅, MeasurableSet.empty, by simp⟩ (fun _ prev ↦ nxtS prev) n
  have hst_mono : Monotone (fun n ↦ (st n).1) := monotone_nat_of_le_succ fun n ↦ hsub_s (st n)
  let seqF : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 1 μ := fun n ↦ f (st n)
  let seqB : ℕ → Set X := fun n ↦ B (st n)
  have hseqF_V : ∀ n, seqF n ∈ V := fun n ↦ hfV (st n)
  have hseqBm : ∀ n, MeasurableSet (seqB n) := fun n ↦ hBm (st n)
  have hseqB_disj : Pairwise (Function.onFun Disjoint seqB) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hsub_ij : seqB i ⊆ (st j).1 :=
      (hsub_B (st i)).trans (hst_mono (Nat.succ_le_of_lt hlt))
    exact (hBdisj (st j)).symm.mono_left hsub_ij
  have htight_coord : ∀ i : Fin m,
      IsL1Tight (fun n x ↦ ((coordCLM μ i (seqF n) : Lp ℝ 1 μ) : X → ℝ) x) μ :=
    fun i ↦
      ((MeasureTheory.Lp.isCompact_closure_toWeakSpace_range_iff
        (fun n ↦ coordCLM μ i (seqF n))).mp
        (isCompact_closure_toWeakSpace_map_range hV (coordCLM μ i) hseqF_V)).2.2
  have hH_coord : ∀ i : Fin m, ∃ H : Set X, MeasurableSet H ∧ μ H < ⊤ ∧
      ∀ n, ∫ x in Hᶜ, ‖((coordCLM μ i (seqF n) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ <
        ε / (4 * (m : ℝ)) :=
    fun i ↦ (isL1Tight_def _ _).mp (htight_coord i) (ε / (4 * (m : ℝ))) (by positivity)
  choose H hHm hHfin hH_lt using hH_coord
  let Binf : Set X := ⋃ i : Fin m, H i
  have hBinfm : MeasurableSet Binf := MeasurableSet.iUnion hHm
  have hBinffin : μ Binf < ⊤ := by
    rw [show Binf = ⋃ i ∈ (Finset.univ : Finset (Fin m)), H i by simp [Binf]]
    exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ hHfin i)
  have hBinf_tail : ∀ n,
      ∫ x in Binfᶜ, ‖(seqF n : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ < ε / 4 := by
    intro n
    have hsum : ∑ i : Fin m,
        ∫ x in Binfᶜ, ‖((coordCLM μ i (seqF n) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ < ε / 4 := by
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      calc ∑ i : Fin m, ∫ x in Binfᶜ, ‖((coordCLM μ i (seqF n) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ
          ≤ ∑ i : Fin m,
              ∫ x in (H i)ᶜ, ‖((coordCLM μ i (seqF n) : Lp ℝ 1 μ) : X → ℝ) x‖ ∂μ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine setIntegral_norm_mono_set'
              (memLp_one_iff_integrable.mp (Lp.memLp (coordCLM μ i (seqF n)))) ?_
            exact compl_subset_compl.mpr (subset_iUnion H i)
        _ < ∑ _i : Fin m, (ε / (4 * (m : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hH_lt i n
        _ = ε / 4 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
            field_simp [hm0]
    exact (setIntegral_norm_le_sum_coordCLM (seqF n) Binfᶜ).trans_lt hsum
  have hC_ge : ∀ n, ε / 4 ≤
      ∫ x in seqB n ∩ Binf, ‖(seqF n : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ := by
    intro n
    have hsub : seqB n ⊆ (seqB n ∩ Binf) ∪ Binfᶜ := fun x hx ↦
      by_cases (fun hxB : x ∈ Binf ↦ Or.inl ⟨hx, hxB⟩) (fun hxB ↦ Or.inr hxB)
    have hle1 := setIntegral_norm_mono_set' (integrable_coeFn_euclid (seqF n)) hsub
    have hle2 := setIntegral_norm_union_le' (integrable_coeFn_euclid (seqF n))
      ((hseqBm n).inter hBinfm) hBinfm.compl
    linarith [hBmass (st n), hBinf_tail n]
  obtain ⟨δ, hδ_pos, hδ_ui⟩ :=
    equiIntegrable_of_isCompact_closure_toWeakSpace hV (ε / 4) (by positivity)
  have hex_small : ∃ N : ℕ, μ (seqB N ∩ Binf) < ENNReal.ofReal δ := by
    by_contra hbig
    push Not at hbig
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.mpr hδ_pos).ne' hBinffin.ne
    have hsum_le : (K : ℝ≥0∞) * ENNReal.ofReal δ ≤ μ Binf := by
      calc (K : ℝ≥0∞) * ENNReal.ofReal δ
          = ∑ _n ∈ Finset.range K, ENNReal.ofReal δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range K, μ (seqB n ∩ Binf) :=
            Finset.sum_le_sum fun n _ ↦ hbig n
        _ = μ (⋃ n ∈ Finset.range K, seqB n ∩ Binf) := by
            symm
            refine measure_biUnion_finset (fun i _ j _ hij ↦ ?_)
              fun n _ ↦ (hseqBm n).inter hBinfm
            exact (hseqB_disj hij).mono inter_subset_left inter_subset_left
        _ ≤ μ Binf := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)
    exact (hK.trans_le hsum_le).false
  obtain ⟨N, hN⟩ := hex_small
  have hlt := hδ_ui (seqB N ∩ Binf) ((hseqBm N).inter hBinfm) hN (seqF N) (hseqF_V N)
  linarith [hC_ge N]

/-- Supremum formulation of tightness for relatively weakly compact subsets of
$L^1(X; \mathbb R^m)$. -/
theorem tight_sSup_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {V : Set (Lp (EuclideanSpace ℝ (Fin m)) 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Set X, MeasurableSet B ∧ μ B < ∞ ∧
      sSup ((fun f : Lp (EuclideanSpace ℝ (Fin m)) 1 μ ↦
        ∫ x in Bᶜ, ‖(f : X → EuclideanSpace ℝ (Fin m)) x‖ ∂μ) '' V) < ε := by
  intro ε hε
  obtain ⟨B, hBm, hBfin, h⟩ := tight_of_isCompact_closure_toWeakSpace hV (ε / 2) (half_pos hε)
  refine ⟨B, hBm, hBfin, sSup_image_lt_of_forall_lt hε fun f hf ↦ ?_⟩
  have hlt := h f hf
  linarith

end EquiIntegrable

section ScalarEquiIntegrable

private def realToEuclid1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private lemma norm_realToEuclid1CLM (r : ℝ) : ‖realToEuclid1CLM r‖ = ‖r‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h0 : realToEuclid1CLM r 0 = r := by simp [realToEuclid1CLM]
  rw [h0, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma liftEuclid1_compact {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V : Set (Lp ℝ 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' V))) :
    IsCompact (closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ''
      ((realToEuclid1CLM.compLpL 1 μ) '' V))) := by
  let T := realToEuclid1CLM.compLpL 1 μ
  let K : Set (WeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin 1)) 1 μ)) :=
    WeakSpace.map T '' closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' V)
  have hK_compact : IsCompact K := hV.image (WeakSpace.map T).continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hsub : toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) '' (T '' V) ⊆ K := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨toWeakSpace ℝ (Lp ℝ 1 μ) f, subset_closure (mem_image_of_mem _ hf), rfl⟩
  exact hK_compact.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_closed)

/-- Scalar $L^1(X)$ equi-integrability: if `V : Set (Lp ℝ 1 μ)` has compact weak closure, then
`∫ x in A, ‖f x‖ ∂μ → 0` uniformly over `f ∈ V` as `μ A → 0`. -/
theorem equiIntegrable_real_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Set (Lp ℝ 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ A : Set X, MeasurableSet A → μ A < ENNReal.ofReal δ →
        ∀ f ∈ V, ∫ x in A, ‖(f : X → ℝ) x‖ ∂μ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ :=
    equiIntegrable_of_isCompact_closure_toWeakSpace (liftEuclid1_compact hV) ε hε
  refine ⟨δ, hδ, fun A hA hμA f hf ↦ ?_⟩
  have hcongr : ∫ x in A, ‖(f : X → ℝ) x‖ ∂μ =
      ∫ x in A, ‖((realToEuclid1CLM.compLpL 1 μ f :
        Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) : X → EuclideanSpace ℝ (Fin 1)) x‖ ∂μ := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [realToEuclid1CLM.coeFn_compLpL (p := 1) (μ := μ) f] with x hx
    rw [hx, norm_realToEuclid1CLM]
  rw [hcongr]
  exact h A hA hμA _ (mem_image_of_mem _ hf)

/-- Scalar $L^1(X)$ tightness: if `V : Set (Lp ℝ 1 μ)` has compact weak closure, then for every
`ε > 0` there is a measurable set `B` of finite measure outside which `∫ x in Bᶜ, ‖f x‖ ∂μ < ε`
for all `f ∈ V`. -/
theorem tight_real_of_isCompact_closure_toWeakSpace
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Set (Lp ℝ 1 μ)}
    (hV : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' V))) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Set X, MeasurableSet B ∧ μ B < ∞ ∧
      ∀ f ∈ V, ∫ x in Bᶜ, ‖(f : X → ℝ) x‖ ∂μ < ε := by
  intro ε hε
  obtain ⟨B, hBm, hBfin, h⟩ :=
    tight_of_isCompact_closure_toWeakSpace (liftEuclid1_compact hV) ε hε
  refine ⟨B, hBm, hBfin, fun f hf ↦ ?_⟩
  have hcongr : ∫ x in Bᶜ, ‖(f : X → ℝ) x‖ ∂μ =
      ∫ x in Bᶜ, ‖((realToEuclid1CLM.compLpL 1 μ f :
        Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) : X → EuclideanSpace ℝ (Fin 1)) x‖ ∂μ := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [realToEuclid1CLM.coeFn_compLpL (p := 1) (μ := μ) f] with x hx
    rw [hx, norm_realToEuclid1CLM]
  rw [hcongr]
  exact h _ (mem_image_of_mem _ hf)

end ScalarEquiIntegrable

section WeakGivesStrongNonneg

private lemma abs_eq_add_two_max_neg (r : ℝ) : |r| = r + 2 * max 0 (-r) := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, max_eq_left (neg_nonpos.mpr hr)]
    ring
  · push Not at hr
    rw [abs_of_neg hr, max_eq_right (neg_nonneg.mpr hr.le)]
    ring

private lemma isCompact_closure_toWeakSpace_range_of_tendsto_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {vSeq : ℕ → E}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (vSeq n)) atTop (𝓝 0)) :
    IsCompact (closure (toWeakSpace ℝ E '' Set.range vSeq)) := by
  let K : Set (WeakSpace ℝ E) :=
    insert 0 (Set.range fun n ↦ toWeakSpace ℝ E (vSeq n))
  have hK_compact : IsCompact K := hv.isCompact_insert_range
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hsub : toWeakSpace ℝ E '' Set.range vSeq ⊆ K := by
    rw [← Set.range_comp]
    exact Set.subset_insert 0 _
  exact hK_compact.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_closed)

/-- On an arbitrary measure space `(X, μ)`, if `fSeq n ⇀ f` weakly in `Lp ℝ 1 μ` and for
`μ`-a.e. `x` we have `∀ ε > 0, ∀ᶠ n in atTop, f x - ε ≤ fSeq n x`, then `fSeq n → f` strongly
in `Lp ℝ 1 μ`. -/
theorem tendsto_of_tendsto_toWeakSpace_of_ae_eventually_sub_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {fSeq : ℕ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (fSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) f)))
    (hliminf' : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (f : X → ℝ) x - ε ≤ (fSeq n : X → ℝ) x) :
    Tendsto fSeq atTop (𝓝 f) := by
  let vSeq : ℕ → Lp ℝ 1 μ := fun n ↦ fSeq n - f
  have hweak_v0 : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (vSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) 0)) := by
    have hsub := hweak.sub_const (toWeakSpace ℝ (Lp ℝ 1 μ) f)
    simpa only [vSeq, map_sub, sub_self, map_zero] using hsub
  have hweak_v : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (vSeq n)) atTop (𝓝 0) := by
    simpa only [map_zero] using hweak_v0
  have hcomp_v :
      IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' Set.range vSeq)) :=
    isCompact_closure_toWeakSpace_range_of_tendsto_zero hweak_v
  let w : ℕ → X → ℝ := fun n x ↦ max 0 (-((vSeq n : X → ℝ) x))
  have hw_sm : ∀ n, StronglyMeasurable (w n) := fun n ↦
    (continuous_const.max continuous_neg).comp_stronglyMeasurable (Lp.stronglyMeasurable (vSeq n))
  have hw_ae_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ w n x) atTop (𝓝 0) := by
    have hae_sub : ∀ᵐ x ∂μ,
        ∀ n : ℕ, (vSeq n : X → ℝ) x = (fSeq n : X → ℝ) x - (f : X → ℝ) x :=
      ae_all_iff.mpr fun n ↦ Lp.coeFn_sub (fSeq n) f
    filter_upwards [hliminf', hae_sub] with x hx hsub
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx (η / 2) (half_pos hη))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnonneg : 0 ≤ w n x := le_max_left _ _
    have hle : w n x ≤ η / 2 := by
      dsimp only [w]
      rw [hsub n]
      refine max_le (half_pos hη).le ?_
      linarith [hN n hn]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hBm, hBfin, hB_tail⟩ :=
    tight_real_of_isCompact_closure_toWeakSpace hcomp_v (ε / 4) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_ui⟩ :=
    equiIntegrable_real_of_isCompact_closure_toWeakSpace hcomp_v (ε / 4) (by positivity)
  obtain ⟨A, hAB, hAm, hμA_le, hEgorov⟩ :=
    tendstoUniformlyOn_of_ae_tendsto hw_sm stronglyMeasurable_const hBm hBfin.ne
      (hw_ae_tendsto.mono fun x hx _ ↦ hx) (ENNReal.ofReal_pos.mpr (half_pos hδ_pos))
  have hμA_lt : μ A < ENNReal.ofReal δ :=
    hμA_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
  have hBA_bound : ∃ N : ℕ, ∀ n ≥ N,
      ∫ x in B \ A, ‖(vSeq n : X → ℝ) x‖ ∂μ < ε / 2 := by
    by_cases hμBA0 : μ (B \ A) = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      have hzero : ∫ x in B \ A, ‖(vSeq n : X → ℝ) x‖ ∂μ = 0 := by
        rw [Measure.restrict_eq_zero.mpr hμBA0, integral_zero_measure]
      rw [hzero]
      exact half_pos hε
    · have hμBA_fin : μ (B \ A) < ⊤ := (measure_mono sdiff_subset).trans_lt hBfin
      let mBA : ℝ := (μ (B \ A)).toReal
      have hmBA_pos : 0 < mBA := ENNReal.toReal_pos hμBA0 hμBA_fin.ne
      obtain ⟨n₁, hn₁⟩ :=
        eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hEgorov (ε / (8 * mBA))
          (by positivity))
      have hset_lim :
          Tendsto (fun n ↦ ∫ x in B \ A, (vSeq n : X → ℝ) x ∂μ) atTop (𝓝 0) := by
        have h0 := MeasureTheory.Lp.tendsto_setIntegral_of_tendsto_toWeakSpace hweak_v0 (B \ A)
        have hz : ∫ x in B \ A, ((0 : Lp ℝ 1 μ) : X → ℝ) x ∂μ = 0 := by
          rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 1 μ))]
          simp
        simpa only [hz] using h0
      obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (hset_lim.eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < ε / 4)))
      refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
      have h1 : ∀ x ∈ B \ A,
          ‖(vSeq n : X → ℝ) x‖ ≤ (vSeq n : X → ℝ) x + ε / (4 * mBA) := fun x hx ↦ by
        have hdist := hn₁ n ((le_max_left n₁ n₂).trans hn) x hx
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_max_left _ _)] at hdist
        rw [Real.norm_eq_abs, abs_eq_add_two_max_neg ((vSeq n : X → ℝ) x)]
        change (vSeq n : X → ℝ) x + 2 * w n x ≤ (vSeq n : X → ℝ) x + ε / (4 * mBA)
        have hmul : 2 * (ε / (8 * mBA)) = ε / (4 * mBA) := by ring
        linarith
      have hint_v : IntegrableOn (fun x ↦ (vSeq n : X → ℝ) x) (B \ A) μ :=
        (memLp_one_iff_integrable.mp (Lp.memLp (vSeq n))).integrableOn
      have hint_c : IntegrableOn (fun _ : X ↦ ε / (4 * mBA)) (B \ A) μ :=
        integrableOn_const hμBA_fin.ne
      have hmono : ∫ x in B \ A, ‖(vSeq n : X → ℝ) x‖ ∂μ ≤
          ∫ x in B \ A, ((vSeq n : X → ℝ) x + ε / (4 * mBA)) ∂μ :=
        integral_mono_ae hint_v.norm (hint_v.add hint_c)
          ((ae_restrict_mem (hBm.diff hAm)).mono fun x hx ↦ h1 x hx)
      have hadd : ∫ x in B \ A, ((vSeq n : X → ℝ) x + ε / (4 * mBA)) ∂μ =
          (∫ x in B \ A, (vSeq n : X → ℝ) x ∂μ) + ε / 4 := by
        rw [integral_add hint_v hint_c, setIntegral_const, smul_eq_mul, measureReal_def]
        change (∫ x in B \ A, (vSeq n : X → ℝ) x ∂μ) + mBA * (ε / (4 * mBA)) =
          (∫ x in B \ A, (vSeq n : X → ℝ) x ∂μ) + ε / 4
        have hmBA_ne : mBA ≠ 0 := hmBA_pos.ne'
        field_simp [hmBA_ne]
      have h2 := hn₂ n ((le_max_right n₁ n₂).trans hn)
      linarith
  obtain ⟨N, hN⟩ := hBA_bound
  refine ⟨N, fun n hn ↦ ?_⟩
  have hint_norm : Integrable (fun x ↦ ‖(vSeq n : X → ℝ) x‖) μ :=
    (memLp_one_iff_integrable.mp (Lp.memLp (vSeq n))).norm
  have hnorm_eq : dist (fSeq n) f = ∫ x, ‖(vSeq n : X → ℝ) x‖ ∂μ := by
    rw [dist_eq_norm, Lp.norm_def,
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (vSeq n)),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (vSeq n))]
  have hsplit1 : ∫ x, ‖(vSeq n : X → ℝ) x‖ ∂μ =
      ∫ x in Bᶜ, ‖(vSeq n : X → ℝ) x‖ ∂μ + ∫ x in B, ‖(vSeq n : X → ℝ) x‖ ∂μ := by
    rw [← setIntegral_univ (f := fun x ↦ ‖(vSeq n : X → ℝ) x‖), ← compl_union_self B]
    exact setIntegral_union disjoint_compl_left hBm hint_norm.integrableOn hint_norm.integrableOn
  have hsplit2 : ∫ x in B, ‖(vSeq n : X → ℝ) x‖ ∂μ =
      ∫ x in B \ A, ‖(vSeq n : X → ℝ) x‖ ∂μ + ∫ x in A, ‖(vSeq n : X → ℝ) x‖ ∂μ := by
    conv_lhs => rw [← sdiff_union_of_subset hAB]
    exact setIntegral_union disjoint_sdiff_self_left hAm
      hint_norm.integrableOn hint_norm.integrableOn
  have htail := hB_tail (vSeq n) (mem_range_self n)
  have hsmall := hδ_ui A hAm hμA_lt (vSeq n) (mem_range_self n)
  have hmid := hN n hn
  rw [hnorm_eq, hsplit1, hsplit2]
  linarith

/-- On an arbitrary measure space `(X, μ)`, if `fSeq n ⇀ f` weakly in `Lp ℝ 1 μ` and
`f x ≤ liminf_{n → ∞} fSeq n x` for `μ`-a.e. `x`, then `fSeq n → f` strongly in `Lp ℝ 1 μ`. -/
theorem tendsto_of_tendsto_toWeakSpace_of_ae_le_liminf
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {fSeq : ℕ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (fSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) f)))
    (hliminf : ∀ᵐ x ∂μ, ((f : X → ℝ) x : EReal) ≤
      Filter.liminf (fun n ↦ ((fSeq n : X → ℝ) x : EReal)) atTop) :
    Tendsto fSeq atTop (𝓝 f) := by
  refine tendsto_of_tendsto_toWeakSpace_of_ae_eventually_sub_le hweak ?_
  filter_upwards [hliminf] with x hx ε hε
  have hlt_ereal : (((f : X → ℝ) x - ε : ℝ) : EReal) <
      Filter.liminf (fun n ↦ ((fSeq n : X → ℝ) x : EReal)) atTop := by
    refine lt_of_lt_of_le ?_ hx
    exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
  have hev := Filter.eventually_lt_of_lt_liminf hlt_ereal
  refine hev.mono fun n hn ↦ ?_
  exact (EReal.coe_lt_coe_iff.mp hn).le

end WeakGivesStrongNonneg

end Papers.arxiv_2307_05418
