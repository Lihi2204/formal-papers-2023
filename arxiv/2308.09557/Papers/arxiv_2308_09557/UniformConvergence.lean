module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.Defs
import Mathlib.Topology.UrysohnsLemma

/-!
# Section 3 of `arXiv:2308.09557v1`: Spaces Not Distinguishing Uniform Convergence

This module formalizes Section 3 of Rafał Filipów and Adam Kwela, *Spaces not distinguishing ideal
pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`, `paper.tex:393-738`) under
standard Lean axioms:

1. **Proposition 3.1** (`prop:easy-implications-one-ideal`, `paper.tex:396-432`): the chain of
   implications $\mathcal{I}\text{-u} \Rightarrow \mathcal{I}\text{-}\sigma\text{-u} \Rightarrow
   \mathcal{I}\text{-qn} \Rightarrow \mathcal{I}\text{-p}$ and upward monotonicity in the ideal.
2. **Proposition 3.2 & Figure 1** (`prop:uniform-implies-pointwise`, `fig:diag-1`,
   `paper.tex:435-576`): for free ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$ and any
   nonempty topological space $X$, each of the six downward implications in Figure 1 is equivalent
   to $\mathcal{I} \subseteq \mathcal{J}$.
3. **Proposition 3.3 & Figure 2** (`prop:sigma-uniform-implies-uniform`, `fig:diag-2`,
   `paper.tex:580-661`): for a nonempty normal Hausdorff ($T_4$) space $X$, each of the three
   implications into $\mathcal{J}$-uniform convergence is equivalent to $|X| < \omega \land
   \mathcal{I} \subseteq \mathcal{J}$.
4. **Corollary 3.4** (`cor:pointwise-versus-uniform-two-ideals`, `paper.tex:663-681`): equivalence
   of $\mathcal{I}\text{-p}/\mathcal{I}\text{-qn}/\mathcal{I}\text{-}\sigma\text{-u}$ with
   $\mathcal{J}\text{-u}$ on a nonempty $T_4$ space holds iff $|X| < \omega \land \mathcal{I} =
   \mathcal{J}$.
5. **Corollary 3.5** (`cor:pointwise-versus-uniform`, `paper.tex:683-707`): values of
   $\mathrm{non}(\alpha, \mathcal{J}\text{-u})$ and characterization of the classes
   $(\mathcal{I}\text{-p}, \mathcal{I}\text{-u})$, $(\mathcal{I}\text{-qn}, \mathcal{I}\text{-u})$,
   and $(\mathcal{I}\text{-}\sigma\text{-u}, \mathcal{I}\text{-u})$.
6. **Corollary 3.6** (`cor:only-one-class`, `paper.tex:709-737`): decomposition of
   $(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$ into
   $(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn}) \cap
   (\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ and the resulting minimum formula
   for $\mathrm{non}(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$.

## Main declarations

- `Papers.arxiv_2308_09557.TendstoIdealUniform.tendstoIdealSigmaUniform`,
  `Papers.arxiv_2308_09557.TendstoIdealSigmaUniform.tendstoIdealQuasiNormal`,
  `Papers.arxiv_2308_09557.TendstoIdealQuasiNormal.tendstoIdealPointwise`,
  `Papers.arxiv_2308_09557.prop_easy_implications_one_ideal`
- `Papers.arxiv_2308_09557.prop_uniform_implies_pointwise_tfae`,
  `Papers.arxiv_2308_09557.uniform_implies_sigmaUniform_iff_le`,
  `Papers.arxiv_2308_09557.uniform_implies_quasiNormal_iff_le`,
  `Papers.arxiv_2308_09557.sigmaUniform_implies_quasiNormal_iff_le`,
  `Papers.arxiv_2308_09557.sigmaUniform_implies_pointwise_iff_le`,
  `Papers.arxiv_2308_09557.uniform_implies_pointwise_iff_le`,
  `Papers.arxiv_2308_09557.quasiNormal_implies_pointwise_iff_le`
- `Papers.arxiv_2308_09557.prop_sigmaUniform_implies_uniform_tfae`,
  `Papers.arxiv_2308_09557.pointwise_implies_uniform_iff_finite_and_le`,
  `Papers.arxiv_2308_09557.quasiNormal_implies_uniform_iff_finite_and_le`,
  `Papers.arxiv_2308_09557.sigmaUniform_implies_uniform_iff_finite_and_le`
- `Papers.arxiv_2308_09557.cor_pointwise_vs_uniform_two_ideals_tfae`
- `Papers.arxiv_2308_09557.cor_nonConv_uniform_of_ne`,
  `Papers.arxiv_2308_09557.cor_inConvClass_uniform_iff_finite`,
  `Papers.arxiv_2308_09557.cor_inConvClass_uniform_tfae`,
  `Papers.arxiv_2308_09557.cor_nonConv_uniform_eq_aleph0`,
  `Papers.arxiv_2308_09557.cor_not_inConvClass_uniform_of_infinite`
- `Papers.arxiv_2308_09557.cor_inConvClass_pointwise_sigmaUniform_iff`,
  `Papers.arxiv_2308_09557.cor_nonConv_pointwise_sigmaUniform_eq_min`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 3 (`paper.tex:393-738`).
-/

public section

namespace Papers.arxiv_2308_09557

open Filter Function Order Set
open scoped Cardinal Topology

/-! ### Private Helpers -/

private theorem biUnion_mem_ideal {α ι : Type*} {I : Order.Ideal (Set ι)}
    (s : Finset α) {g : α → Set ι} (hg : ∀ a ∈ s, g a ∈ I) :
    (⋃ a ∈ s, g a) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using I.bot_mem
  | @insert a s has ih =>
    have heq : (⋃ b ∈ insert a s, g b) = g a ∪ ⋃ b ∈ s, g b := by
      ext i
      simp [Finset.mem_insert]
    rw [heq]
    exact I.sup_mem (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private noncomputable def indicatorConstSeq (X : Type*) (A : Set ℕ) : ℕ → X → ℝ :=
  fun n _ ↦ by classical exact if n ∈ A then 1 else 0

private theorem continuous_indicatorConstSeq {X : Type*} [TopologicalSpace X]
    (A : Set ℕ) (n : ℕ) : Continuous (indicatorConstSeq X A n) := by
  unfold indicatorConstSeq
  exact continuous_const

private theorem tendstoIdealUniform_indicatorConstSeq {X : Type*} {I : Order.Ideal (Set ℕ)}
    {A : Set ℕ} (hA : A ∈ I) : TendstoIdealUniform I (indicatorConstSeq X A) := by
  classical
  rw [tendstoIdealUniform_iff]
  intro ε hε
  refine I.lower ?_ hA
  rintro n ⟨x, hx⟩
  by_contra hnA
  have hval : indicatorConstSeq X A n x = 0 := by
    simp [indicatorConstSeq, hnA]
  rw [hval, abs_zero] at hx
  linarith

private theorem mem_ideal_of_pointwise_indicatorConstSeq {X : Type*} [Nonempty X]
    {J : Order.Ideal (Set ℕ)} {A : Set ℕ}
    (hJ : TendstoIdealPointwise J (indicatorConstSeq X A)) : A ∈ J := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hmem := tendstoIdealPointwise_iff.mp hJ x₀ (1 / 2) (by norm_num)
  refine J.lower ?_ hmem
  intro n hnA
  change |(indicatorConstSeq X A n x₀)| ≥ 1 / 2
  have hval : indicatorConstSeq X A n x₀ = 1 := by
    simp [indicatorConstSeq, hnA]
  rw [hval, abs_one]
  norm_num

/-- Every infinite Hausdorff space admits an infinite sequence of pairwise disjoint nonempty
open subsets (`paper.tex:641-642`). -/
private theorem exists_pairwise_disjoint_nonempty_isOpen_of_infinite
    {X : Type*} [TopologicalSpace X] [T2Space X] [Infinite X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧ Pairwise (Disjoint on U) := by
  classical
  by_cases hfin : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V.Finite
  · have hiso : ∀ x : X, IsOpen ({x} : Set X) := by
      intro x
      obtain ⟨V, hVo, hxV, hVf⟩ := hfin x
      have hcl : IsClosed (V \ {x}) := (hVf.sdiff).isClosed
      have heq : ({x} : Set X) = V ∩ (V \ {x})ᶜ := by
        ext y
        simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
        constructor
        · rintro rfl
          exact ⟨hxV, fun h ↦ h.2 rfl⟩
        · rintro ⟨hyV, hnot⟩
          by_contra hne
          exact hnot ⟨hyV, hne⟩
      rw [heq]
      exact hVo.inter hcl.isOpen_compl
    let e : ℕ ↪ X := Infinite.natEmbedding X
    refine ⟨fun n ↦ {e n}, fun n ↦ hiso (e n), fun n ↦ singleton_nonempty (e n), ?_⟩
    intro i j hij
    exact disjoint_singleton.mpr (e.injective.ne hij)
  · push Not at hfin
    obtain ⟨y, hy⟩ := hfin
    let N := {V : Set X // IsOpen V ∧ y ∈ V}
    have hstep : ∀ v : N, ∃ U : Set X, ∃ w : N,
        IsOpen U ∧ U.Nonempty ∧ U ⊆ v.1 ∧ w.1 ⊆ v.1 ∧ Disjoint U w.1 := by
      intro v
      have hinf : v.1.Infinite := hy v.1 v.2.1 v.2.2
      have hne : (v.1 \ {y}).Nonempty := (hinf.sdiff (finite_singleton y)).nonempty
      obtain ⟨x, hxV, hxy⟩ := hne
      have hne_xy : x ≠ y := hxy
      obtain ⟨U', W, hU'o, hWo, hxU', hyW, hdisj⟩ := t2_separation hne_xy
      refine ⟨v.1 ∩ U', ⟨v.1 ∩ W, v.2.1.inter hWo, v.2.2, hyW⟩,
        v.2.1.inter hU'o, ⟨x, hxV, hxU'⟩, inter_subset_left, inter_subset_left, ?_⟩
      exact hdisj.mono inter_subset_right inter_subset_right
    let nextN : N → N := fun v ↦ (hstep v).choose_spec.choose
    let pickU : N → Set X := fun v ↦ (hstep v).choose
    have hpickU_open : ∀ v : N, IsOpen (pickU v) := fun v ↦ (hstep v).choose_spec.choose_spec.1
    have hpickU_ne : ∀ v : N, (pickU v).Nonempty := fun v ↦ (hstep v).choose_spec.choose_spec.2.1
    have hpickU_sub : ∀ v : N, pickU v ⊆ v.1 := fun v ↦ (hstep v).choose_spec.choose_spec.2.2.1
    have hnext_sub : ∀ v : N, (nextN v).1 ⊆ v.1 :=
      fun v ↦ (hstep v).choose_spec.choose_spec.2.2.2.1
    have hdisj_step : ∀ v : N, Disjoint (pickU v) (nextN v).1 :=
      fun v ↦ (hstep v).choose_spec.choose_spec.2.2.2.2
    let seq : ℕ → N := Nat.rec ⟨Set.univ, isOpen_univ, mem_univ y⟩ (fun _ v ↦ nextN v)
    have hanti : Antitone (fun n ↦ (seq n).1) :=
      antitone_nat_of_succ_le (fun n ↦ hnext_sub (seq n))
    refine ⟨fun n ↦ pickU (seq n), fun n ↦ hpickU_open (seq n), fun n ↦ hpickU_ne (seq n), ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : pickU (seq j) ⊆ (seq (i + 1)).1 :=
        (hpickU_sub (seq j)).trans (hanti hlt)
      exact (hdisj_step (seq i)).mono_right hsub
    · have hsub : pickU (seq i) ⊆ (seq (j + 1)).1 :=
        (hpickU_sub (seq i)).trans (hanti hgt)
      exact ((hdisj_step (seq j)).mono_right hsub).symm

/-! ### 1. Proposition 3.1 (`prop:easy-implications-one-ideal`, `paper.tex:396-432`) -/

section Proposition31

/-- $\mathcal{I}$-uniform convergence implies $\mathcal{I}$-$\sigma$-uniform convergence
(`prop:easy-implications-one-ideal`, item 1). -/
theorem TendstoIdealUniform.tendstoIdealSigmaUniform {ι X : Type*} {I : Order.Ideal (Set ι)}
    {f : ι → X → ℝ} (hf : TendstoIdealUniform I f) : TendstoIdealSigmaUniform I f := by
  rw [tendstoIdealSigmaUniform_iff]
  refine ⟨fun _ ↦ Set.univ, iUnion_const Set.univ, fun _ ε hε ↦ ?_⟩
  refine I.lower ?_ (tendstoIdealUniform_iff.mp hf ε hε)
  rintro i ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- For a free ideal $\mathcal{I}$ on $\mathbb{N}$, $\mathcal{I}$-$\sigma$-uniform convergence
implies $\mathcal{I}$-quasi-normal convergence (`prop:easy-implications-one-ideal`, item 1). -/
theorem TendstoIdealSigmaUniform.tendstoIdealQuasiNormal {X : Type*} {I : Order.Ideal (Set ℕ)}
    {f : ℕ → X → ℝ} (hf : TendstoIdealSigmaUniform I f) [hI : I.IsFree] :
    TendstoIdealQuasiNormal I f := by
  classical
  obtain ⟨Xk, hcov, hunif⟩ := tendstoIdealSigmaUniform_iff.mp hf
  let B : ℕ → Set ℕ := fun m ↦
    ⋃ k ∈ Finset.range (m + 1), {n : ℕ | ∃ x ∈ Xk k, |f n x| ≥ 1 / ((m : ℝ) + 1)}
  have hB_mem : ∀ m : ℕ, B m ∈ I := by
    intro m
    exact biUnion_mem_ideal (Finset.range (m + 1)) fun k _ ↦
      hunif k (1 / ((m : ℝ) + 1)) (by positivity)
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun m ↦ n ∉ B m)
  let ε : ℕ → ℝ := fun n ↦
    if h : (S n).Nonempty then 1 / ((((S n).max' h : ℕ) : ℝ) + 1) else 1
  rw [tendstoIdealQuasiNormal_iff]
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro n
    dsimp only [ε]
    split_ifs
    · positivity
    · norm_num
  · rw [idealTendstoZero_iff]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    have hsub : {n : ℕ | |ε n| ≥ δ} ⊆ B M ∪ {n : ℕ | n < M} := by
      intro n hn
      by_contra hnot
      rw [mem_union, not_or] at hnot
      obtain ⟨hnB, hnlt⟩ := hnot
      have hMn : M ≤ n := Nat.le_of_not_lt hnlt
      have hMS : M ∈ S n := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hMn, hnB⟩
      have hne : (S n).Nonempty := ⟨M, hMS⟩
      have hMle : M ≤ (S n).max' hne := Finset.le_max' (S n) M hMS
      have hε_eq : ε n = 1 / ((((S n).max' hne : ℕ) : ℝ) + 1) := dite_eq_left hne
      have hε_le : ε n ≤ 1 / ((M : ℝ) + 1) := by
        rw [hε_eq]
        have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hle : (M : ℝ) + 1 ≤ (((S n).max' hne : ℕ) : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hMle 1
        exact one_div_le_one_div_of_le hpos hle
      have hε_pos : 0 < ε n := by
        rw [hε_eq]
        positivity
      have hge : |ε n| ≥ δ := hn
      rw [abs_of_pos hε_pos] at hge
      linarith
    exact I.lower hsub (I.sup_mem (hB_mem M) (hI.finite_mem (Set.finite_lt_nat M)))
  · intro x
    have hx : x ∈ ⋃ k : ℕ, Xk k := hcov ▸ mem_univ x
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    have hsub : {n : ℕ | |f n x| ≥ ε n} ⊆ B k ∪ {n : ℕ | n < k} := by
      intro n hn
      by_contra hnot
      rw [mem_union, not_or] at hnot
      obtain ⟨hnB, hnlt⟩ := hnot
      have hkn : k ≤ n := Nat.le_of_not_lt hnlt
      have hkS : k ∈ S n := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hkn, hnB⟩
      have hne : (S n).Nonempty := ⟨k, hkS⟩
      set m := (S n).max' hne
      have hkm : k ≤ m := Finset.le_max' (S n) k hkS
      have hmS : m ∈ S n := Finset.max'_mem (S n) hne
      have hnmB : n ∉ B m := (Finset.mem_filter.mp hmS).2
      have hε_eq : ε n = 1 / ((m : ℝ) + 1) := dite_eq_left hne
      have hge : |f n x| ≥ 1 / ((m : ℝ) + 1) := hε_eq ▸ hn
      apply hnmB
      exact mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) ⟨x, hxk, hge⟩
    exact I.lower hsub (I.sup_mem (hB_mem k) (hI.finite_mem (Set.finite_lt_nat k)))

/-- $\mathcal{I}$-quasi-normal convergence implies $\mathcal{I}$-pointwise convergence
(`prop:easy-implications-one-ideal`, item 1). -/
theorem TendstoIdealQuasiNormal.tendstoIdealPointwise {ι X : Type*} {I : Order.Ideal (Set ι)}
    {f : ι → X → ℝ} (hf : TendstoIdealQuasiNormal I f) : TendstoIdealPointwise I f := by
  obtain ⟨ε, hpos, hlim, hdom⟩ := tendstoIdealQuasiNormal_iff.mp hf
  rw [tendstoIdealPointwise_iff]
  intro x δ hδ
  have hsub : {i : ι | |f i x| ≥ δ} ⊆ {i : ι | |f i x| ≥ ε i} ∪ {i : ι | |ε i| ≥ δ} := by
    intro i hi
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : |f i x| < ε i := not_le.mp hnot.1
    have h2 : |ε i| < δ := not_le.mp hnot.2
    rw [abs_of_pos (hpos i)] at h2
    have hge : |f i x| ≥ δ := hi
    linarith
  exact I.lower hsub (I.sup_mem (hdom x) (idealTendstoZero_iff.mp hlim δ hδ))

/-- Upward ideal monotonicity of `TendstoIdealUniform` (`prop:easy-implications-one-ideal`, 2a). -/
theorem TendstoIdealUniform.mono_ideal {ι X : Type*} {I J : Order.Ideal (Set ι)} (hIJ : I ≤ J)
    {f : ι → X → ℝ} (hf : TendstoIdealUniform I f) : TendstoIdealUniform J f := by
  rw [tendstoIdealUniform_iff] at hf ⊢
  exact fun ε hε ↦ hIJ (hf ε hε)

/-- Upward ideal monotonicity of `TendstoIdealSigmaUniform`
(`prop:easy-implications-one-ideal`, 2b). -/
theorem TendstoIdealSigmaUniform.mono_ideal {ι X : Type*} {I J : Order.Ideal (Set ι)}
    (hIJ : I ≤ J) {f : ι → X → ℝ} (hf : TendstoIdealSigmaUniform I f) :
    TendstoIdealSigmaUniform J f := by
  rw [tendstoIdealSigmaUniform_iff] at hf ⊢
  obtain ⟨Xk, hcov, hunif⟩ := hf
  exact ⟨Xk, hcov, fun k ε hε ↦ hIJ (hunif k ε hε)⟩

/-- Upward ideal monotonicity of `TendstoIdealQuasiNormal`
(`prop:easy-implications-one-ideal`, 2c). -/
theorem TendstoIdealQuasiNormal.mono_ideal {ι X : Type*} {I J : Order.Ideal (Set ι)}
    (hIJ : I ≤ J) {f : ι → X → ℝ} (hf : TendstoIdealQuasiNormal I f) :
    TendstoIdealQuasiNormal J f := by
  rw [tendstoIdealQuasiNormal_iff] at hf ⊢
  obtain ⟨ε, hpos, hlim, hdom⟩ := hf
  exact ⟨ε, hpos, hlim.mono_ideal hIJ, fun x ↦ hIJ (hdom x)⟩

/-- Upward ideal monotonicity of `TendstoIdealPointwise`
(`prop:easy-implications-one-ideal`, 2d). -/
theorem TendstoIdealPointwise.mono_ideal {ι X : Type*} {I J : Order.Ideal (Set ι)} (hIJ : I ≤ J)
    {f : ι → X → ℝ} (hf : TendstoIdealPointwise I f) : TendstoIdealPointwise J f := by
  rw [tendstoIdealPointwise_iff] at hf ⊢
  exact fun x ε hε ↦ hIJ (hf x ε hε)

/-- **Proposition 3.1** (`prop:easy-implications-one-ideal`, `paper.tex:396-432`):
basic implications between ideal convergence modes and upward ideal monotonicity. -/
theorem prop_easy_implications_one_ideal {X : Type*} (I J : Order.Ideal (Set ℕ)) [I.IsFree]
    {f : ℕ → X → ℝ} :
    ((TendstoIdealUniform I f → TendstoIdealSigmaUniform I f) ∧
     (TendstoIdealSigmaUniform I f → TendstoIdealQuasiNormal I f) ∧
     (TendstoIdealQuasiNormal I f → TendstoIdealPointwise I f)) ∧
    (I ≤ J →
      (TendstoIdealUniform I f → TendstoIdealUniform J f) ∧
      (TendstoIdealSigmaUniform I f → TendstoIdealSigmaUniform J f) ∧
      (TendstoIdealQuasiNormal I f → TendstoIdealQuasiNormal J f) ∧
      (TendstoIdealPointwise I f → TendstoIdealPointwise J f)) := by
  refine ⟨⟨TendstoIdealUniform.tendstoIdealSigmaUniform,
    fun hf ↦ hf.tendstoIdealQuasiNormal,
    TendstoIdealQuasiNormal.tendstoIdealPointwise⟩, fun hIJ ↦
    ⟨TendstoIdealUniform.mono_ideal hIJ, TendstoIdealSigmaUniform.mono_ideal hIJ,
     TendstoIdealQuasiNormal.mono_ideal hIJ, TendstoIdealPointwise.mono_ideal hIJ⟩⟩

end Proposition31

/-! ### 2. Proposition 3.2 & Figure 1 (`prop:uniform-implies-pointwise`, `paper.tex:435-576`) -/

section Proposition32

/-- **Proposition 3.2** (`prop:uniform-implies-pointwise`, `fig:diag-1`, `paper.tex:435-576`):
for free ideals `I, J` on `ℕ` and any nonempty topological space `X`, each of the six downward
implications on continuous sequences is equivalent to `I ≤ J`. -/
theorem prop_uniform_implies_pointwise_tfae {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    List.TFAE
      [ I ≤ J
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealUniform I f → TendstoIdealSigmaUniform J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealUniform I f → TendstoIdealQuasiNormal J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealSigmaUniform I f → TendstoIdealQuasiNormal J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealSigmaUniform I f → TendstoIdealPointwise J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealUniform I f → TendstoIdealPointwise J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealQuasiNormal I f → TendstoIdealPointwise J f ] := by
  tfae_have 1 → 2 := fun hIJ f _ hf ↦ (hf.mono_ideal hIJ).tendstoIdealSigmaUniform
  tfae_have 2 → 3 := fun h f hcont hf ↦ (h f hcont hf).tendstoIdealQuasiNormal
  tfae_have 3 → 6 := fun h f hcont hf ↦ (h f hcont hf).tendstoIdealPointwise
  tfae_have 1 → 4 := fun hIJ f _ hf ↦ (hf.mono_ideal hIJ).tendstoIdealQuasiNormal
  tfae_have 4 → 5 := fun h f hcont hf ↦ (h f hcont hf).tendstoIdealPointwise
  tfae_have 5 → 6 := fun h f hcont hf ↦ h f hcont hf.tendstoIdealSigmaUniform
  tfae_have 1 → 7 := fun hIJ f _ hf ↦ (hf.mono_ideal hIJ).tendstoIdealPointwise
  tfae_have 6 → 1 := by
    intro h A hA
    exact mem_ideal_of_pointwise_indicatorConstSeq
      (h (indicatorConstSeq X A) (continuous_indicatorConstSeq A)
        (tendstoIdealUniform_indicatorConstSeq hA))
  tfae_have 7 → 1 := by
    intro h A hA
    exact mem_ideal_of_pointwise_indicatorConstSeq
      (h (indicatorConstSeq X A) (continuous_indicatorConstSeq A)
        (tendstoIdealUniform_indicatorConstSeq hA).tendstoIdealSigmaUniform.tendstoIdealQuasiNormal)
  tfae_finish

/-- Figure 1 arrow $\mathcal{I}\text{-u} \Rightarrow \mathcal{J}\text{-}\sigma\text{-u}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem uniform_implies_sigmaUniform_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealUniform I f → TendstoIdealSigmaUniform J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 2 1

/-- Figure 1 arrow $\mathcal{I}\text{-u} \Rightarrow \mathcal{J}\text{-qn}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem uniform_implies_quasiNormal_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealUniform I f → TendstoIdealQuasiNormal J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 3 1

/-- Figure 1 arrow $\mathcal{I}\text{-}\sigma\text{-u} \Rightarrow \mathcal{J}\text{-qn}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem sigmaUniform_implies_quasiNormal_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealSigmaUniform I f → TendstoIdealQuasiNormal J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 4 1

/-- Figure 1 arrow $\mathcal{I}\text{-}\sigma\text{-u} \Rightarrow \mathcal{J}\text{-p}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem sigmaUniform_implies_pointwise_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealSigmaUniform I f → TendstoIdealPointwise J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 5 1

/-- Figure 1 arrow $\mathcal{I}\text{-u} \Rightarrow \mathcal{J}\text{-p}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem uniform_implies_pointwise_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealUniform I f → TendstoIdealPointwise J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 6 1

/-- Figure 1 arrow $\mathcal{I}\text{-qn} \Rightarrow \mathcal{J}\text{-p}$
iff $\mathcal{I} \subseteq \mathcal{J}$. -/
theorem quasiNormal_implies_pointwise_iff_le {X : Type*} [TopologicalSpace X] [Nonempty X]
    (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealQuasiNormal I f → TendstoIdealPointwise J f) ↔ I ≤ J := by
  exact (prop_uniform_implies_pointwise_tfae (X := X) I J).out 7 1

end Proposition32

/-! ### 3. Proposition 3.3 & Figure 2 (`prop:sigma-uniform-implies-uniform`, `paper.tex:580-661`) -/

section Proposition33

/-- **Proposition 3.3** (`prop:sigma-uniform-implies-uniform`, `fig:diag-2`, `paper.tex:580-661`):
for free ideals `I, J` on `ℕ` and a nonempty normal Hausdorff ($T_4$) space `X`, each implication
into $\mathcal{J}$-uniform convergence on $\mathcal{C}(X)$ is equivalent to `Finite X ∧ I ≤ J`. -/
theorem prop_sigmaUniform_implies_uniform_tfae {X : Type*} [TopologicalSpace X] [T4Space X]
    [Nonempty X] (I J : Order.Ideal (Set ℕ)) [hI : I.IsFree] [hJ : J.IsFree] :
    List.TFAE
      [ Finite X ∧ I ≤ J
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealPointwise I f → TendstoIdealUniform J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealQuasiNormal I f → TendstoIdealUniform J f
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          TendstoIdealSigmaUniform I f → TendstoIdealUniform J f ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hfin, hIJ⟩ f _ hf
    have : Fintype X := Fintype.ofFinite X
    rw [tendstoIdealUniform_iff]
    intro ε hε
    have heq : {n : ℕ | ∃ x : X, |f n x| ≥ ε} = ⋃ x ∈ (Finset.univ : Finset X),
        {n : ℕ | |f n x| ≥ ε} := by
      ext n
      simp
    rw [heq]
    exact hIJ (biUnion_mem_ideal Finset.univ fun x _ ↦ tendstoIdealPointwise_iff.mp hf x ε hε)
  tfae_have 2 → 3 := fun h f hcont hf ↦ h f hcont hf.tendstoIdealPointwise
  tfae_have 3 → 4 := fun h f hcont hf ↦ h f hcont hf.tendstoIdealQuasiNormal
  tfae_have 4 → 1 := by
    intro h
    have hIJ : I ≤ J := by
      intro A hA
      have hunif := h (indicatorConstSeq X A) (continuous_indicatorConstSeq A)
        (tendstoIdealUniform_indicatorConstSeq hA).tendstoIdealSigmaUniform
      exact mem_ideal_of_pointwise_indicatorConstSeq
        hunif.tendstoIdealSigmaUniform.tendstoIdealQuasiNormal.tendstoIdealPointwise
    refine ⟨?_, hIJ⟩
    by_contra hnotfin
    have : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨U, hUo, hUne, hUdisj⟩ := exists_pairwise_disjoint_nonempty_isOpen_of_infinite (X := X)
    let x : ℕ → X := fun n ↦ (hUne n).some
    have hxU : ∀ n, x n ∈ U n := fun n ↦ (hUne n).some_mem
    have hury : ∀ n, ∃ g : C(X, ℝ),
        EqOn g 0 (U n)ᶜ ∧ EqOn g 1 {x n} ∧ ∀ y, g y ∈ Icc (0 : ℝ) 1 := by
      intro n
      have hdisj : Disjoint (U n)ᶜ ({x n} : Set X) :=
        disjoint_singleton_right.mpr (not_not.mpr (hxU n))
      exact exists_continuous_zero_one_of_isClosed (hUo n).isClosed_compl isClosed_singleton hdisj
    let f : ℕ → X → ℝ := fun n y ↦ (hury n).choose y
    have hf_cont : ∀ n, Continuous (f n) := fun n ↦ (hury n).choose.continuous
    have hf_zero : ∀ n y, y ∉ U n → f n y = 0 :=
      fun n y hy ↦ (hury n).choose_spec.1 hy
    have hf_one : ∀ n, f n (x n) = 1 :=
      fun n ↦ (hury n).choose_spec.2.1 (mem_singleton (x n))
    have hsigma : TendstoIdealSigmaUniform I f := by
      rw [tendstoIdealSigmaUniform_iff]
      let Xk : ℕ → Set X := fun k ↦ match k with
        | 0 => (⋃ m : ℕ, U m)ᶜ
        | k + 1 => U k
      refine ⟨Xk, ?_, ?_⟩
      · ext y
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hy : y ∈ ⋃ m : ℕ, U m
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hy
          exact ⟨m + 1, hm⟩
        · exact ⟨0, hy⟩
      · intro k ε hε
        cases k with
        | zero =>
          have hemp : {n : ℕ | ∃ y ∈ Xk 0, |f n y| ≥ ε} = ∅ := by
            ext n
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
            intro y hy
            have hny : y ∉ U n := fun hyn ↦ hy (mem_iUnion.mpr ⟨n, hyn⟩)
            rw [hf_zero n y hny, abs_zero]
            linarith
          rw [hemp]
          exact I.bot_mem
        | succ k =>
          have hsub : {n : ℕ | ∃ y ∈ Xk (k + 1), |f n y| ≥ ε} ⊆ {k} := by
            rintro n ⟨y, hyUk, hge⟩
            change n = k
            by_contra hne
            have hny : y ∉ U n := Set.disjoint_right.mp (hUdisj hne) hyUk
            rw [hf_zero n y hny, abs_zero] at hge
            linarith
          exact I.lower hsub (hI.singleton_mem k)
    have hJunif : TendstoIdealUniform J f := h f hf_cont hsigma
    have hmem := tendstoIdealUniform_iff.mp hJunif (1 / 2) (by norm_num)
    have huniv : Set.univ ⊆ {n : ℕ | ∃ y : X, |f n y| ≥ 1 / 2} := by
      intro n _
      refine ⟨x n, ?_⟩
      rw [hf_one n, abs_one]
      norm_num
    have htop : (⊤ : Set ℕ) ∈ J := J.lower huniv hmem
    exact hJ.toIsProper.top_notMem htop
  tfae_finish

/-- Figure 2 arrow $\mathcal{I}\text{-p} \Rightarrow \mathcal{J}\text{-u}$
iff $|X| < \omega \land \mathcal{I} \subseteq \mathcal{J}$. -/
theorem pointwise_implies_uniform_iff_finite_and_le {X : Type*} [TopologicalSpace X] [T4Space X]
    [Nonempty X] (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealPointwise I f → TendstoIdealUniform J f) ↔ Finite X ∧ I ≤ J := by
  exact (prop_sigmaUniform_implies_uniform_tfae (X := X) I J).out 2 1

/-- Figure 2 arrow $\mathcal{I}\text{-qn} \Rightarrow \mathcal{J}\text{-u}$
iff $|X| < \omega \land \mathcal{I} \subseteq \mathcal{J}$. -/
theorem quasiNormal_implies_uniform_iff_finite_and_le {X : Type*} [TopologicalSpace X] [T4Space X]
    [Nonempty X] (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealQuasiNormal I f → TendstoIdealUniform J f) ↔ Finite X ∧ I ≤ J := by
  exact (prop_sigmaUniform_implies_uniform_tfae (X := X) I J).out 3 1

/-- Figure 2 arrow $\mathcal{I}\text{-}\sigma\text{-u} \Rightarrow \mathcal{J}\text{-u}$
iff $|X| < \omega \land \mathcal{I} \subseteq \mathcal{J}$. -/
theorem sigmaUniform_implies_uniform_iff_finite_and_le {X : Type*} [TopologicalSpace X] [T4Space X]
    [Nonempty X] (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
        TendstoIdealSigmaUniform I f → TendstoIdealUniform J f) ↔ Finite X ∧ I ≤ J := by
  exact (prop_sigmaUniform_implies_uniform_tfae (X := X) I J).out 4 1

end Proposition33

/-! ### 4. Corollaries 3.4, 3.5, and 3.6 (`paper.tex:663-737`) -/

section Corollaries

/-- **Corollary 3.4** (`cor:pointwise-versus-uniform-two-ideals`, `paper.tex:663-681`):
on a nonempty $T_4$ space `X`, equivalence of $\mathcal{I}$-pointwise, $\mathcal{I}$-quasi-normal,
or $\mathcal{I}$-$\sigma$-uniform convergence with $\mathcal{J}$-uniform convergence holds iff
`Finite X ∧ I = J`. -/
theorem cor_pointwise_vs_uniform_two_ideals_tfae {X : Type*} [TopologicalSpace X] [T4Space X]
    [Nonempty X] (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    List.TFAE
      [ Finite X ∧ I = J
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          (TendstoIdealPointwise I f ↔ TendstoIdealUniform J f)
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          (TendstoIdealQuasiNormal I f ↔ TendstoIdealUniform J f)
      , ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
          (TendstoIdealSigmaUniform I f ↔ TendstoIdealUniform J f) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hfin, rfl⟩ f hcont
    exact ⟨(pointwise_implies_uniform_iff_finite_and_le I I).mpr ⟨hfin, le_rfl⟩ f hcont,
      (uniform_implies_pointwise_iff_le I I).mpr le_rfl f hcont⟩
  tfae_have 1 → 3 := by
    rintro ⟨hfin, rfl⟩ f hcont
    exact ⟨(quasiNormal_implies_uniform_iff_finite_and_le I I).mpr ⟨hfin, le_rfl⟩ f hcont,
      (uniform_implies_quasiNormal_iff_le I I).mpr le_rfl f hcont⟩
  tfae_have 1 → 4 := by
    rintro ⟨hfin, rfl⟩ f hcont
    exact ⟨(sigmaUniform_implies_uniform_iff_finite_and_le I I).mpr ⟨hfin, le_rfl⟩ f hcont,
      (uniform_implies_sigmaUniform_iff_le I I).mpr le_rfl f hcont⟩
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨hfin, hIJ⟩ := (pointwise_implies_uniform_iff_finite_and_le I J).mp
      (fun f hcont hf ↦ (h f hcont).mp hf)
    have hJI : J ≤ I := (uniform_implies_pointwise_iff_le J I).mp
      (fun f hcont hf ↦ (h f hcont).mpr hf)
    exact ⟨hfin, le_antisymm hIJ hJI⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨hfin, hIJ⟩ := (quasiNormal_implies_uniform_iff_finite_and_le I J).mp
      (fun f hcont hf ↦ (h f hcont).mp hf)
    have hJI : J ≤ I := (uniform_implies_quasiNormal_iff_le J I).mp
      (fun f hcont hf ↦ (h f hcont).mpr hf)
    exact ⟨hfin, le_antisymm hIJ hJI⟩
  tfae_have 4 → 1 := by
    intro h
    obtain ⟨hfin, hIJ⟩ := (sigmaUniform_implies_uniform_iff_finite_and_le I J).mp
      (fun f hcont hf ↦ (h f hcont).mp hf)
    have hJI : J ≤ I := (uniform_implies_sigmaUniform_iff_le J I).mp
      (fun f hcont hf ↦ (h f hcont).mpr hf)
    exact ⟨hfin, le_antisymm hIJ hJI⟩
  tfae_finish

private theorem tendstoIdealUniform_of_isEmpty {ι X : Type*} [IsEmpty X]
    (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : TendstoIdealUniform I f := by
  rw [tendstoIdealUniform_iff]
  intro ε _
  have hemp : {i : ι | ∃ x : X, |f i x| ≥ ε} = ∅ := by
    ext i
    simp
  rw [hemp]
  exact I.bot_mem

private theorem tendstoIdealPointwise_of_isEmpty {ι X : Type*} [IsEmpty X]
    (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : TendstoIdealPointwise I f := by
  rw [tendstoIdealPointwise_iff]
  intro x
  exact isEmptyElim x

private theorem inConvClass_of_forall {ι : Type*} {X : Type*} [TopologicalSpace X] [T4Space X]
    {α β : (ι → X → ℝ) → Prop} (hα : ∀ f, α f) (hβ : ∀ f, β f) :
    InConvClass X α β := by
  rw [inConvClass_iff]
  exact ⟨inferInstance, fun f _ ↦ ⟨fun _ ↦ hβ f, fun _ ↦ hα f⟩⟩

private theorem nonConv_eq_one_of_not_inConvClass_punit
    {α β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop}
    (hα : ∀ (X : Type) [IsEmpty X] (f : ℕ → X → ℝ), α f)
    (hβ : ∀ (X : Type) [IsEmpty X] (f : ℕ → X → ℝ), β f)
    (hpunit : ¬ InConvClass PUnit α β) :
    nonConv α β = 1 := by
  apply le_antisymm
  · have hle := nonConv_le_of_not_inConvClass (α := α) (β := β) PUnit hpunit
    simpa [Cardinal.mk_punit] using hle
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    by_cases hne : Nonempty X
    · have h1 : (1 : Cardinal.{0}) ≤ #X := Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)
      exact_mod_cast h1
    · have : IsEmpty X := not_nonempty_iff.mp hne
      let _ := htop
      exact (hnot (inConvClass_of_forall (hα X) (hβ X))).elim

/-- **Corollary 3.5(1)** (`cor:pointwise-versus-uniform`, `paper.tex:689-690`):
if `I ≠ J` are free ideals on `ℕ`, then
`nonConv (I-p, J-u) = nonConv (I-qn, J-u) = nonConv (I-σ-u, J-u) = 1`. -/
theorem cor_nonConv_uniform_of_ne (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree]
    (hIJ : I ≠ J) :
    nonConv (TendstoIdealPointwise I) (TendstoIdealUniform J) = 1 ∧
    nonConv (TendstoIdealQuasiNormal I) (TendstoIdealUniform J) = 1 ∧
    nonConv (TendstoIdealSigmaUniform I) (TendstoIdealUniform J) = 1 := by
  have htfae := cor_pointwise_vs_uniform_two_ideals_tfae (X := PUnit) I J
  refine ⟨?_, ?_, ?_⟩
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ ↦ tendstoIdealPointwise_of_isEmpty I)
      (fun X _ ↦ tendstoIdealUniform_of_isEmpty J) ?_
    intro h
    have hfinIJ : Finite PUnit ∧ I = J := (htfae.out 2 1).mp (inConvClass_iff.mp h).2
    exact hIJ hfinIJ.2
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ f ↦
        (tendstoIdealUniform_of_isEmpty I f).tendstoIdealSigmaUniform.tendstoIdealQuasiNormal)
      (fun X _ ↦ tendstoIdealUniform_of_isEmpty J) ?_
    intro h
    have hfinIJ : Finite PUnit ∧ I = J := (htfae.out 3 1).mp (inConvClass_iff.mp h).2
    exact hIJ hfinIJ.2
  · refine nonConv_eq_one_of_not_inConvClass_punit
      (fun X _ f ↦ (tendstoIdealUniform_of_isEmpty I f).tendstoIdealSigmaUniform)
      (fun X _ ↦ tendstoIdealUniform_of_isEmpty J) ?_
    intro h
    have hfinIJ : Finite PUnit ∧ I = J := (htfae.out 4 1).mp (inConvClass_iff.mp h).2
    exact hIJ hfinIJ.2

/-- **Corollary 3.5(2)** (`cor:only-one-class:uniform`, `paper.tex:691-697`):
a normal Hausdorff ($T_4$) space belongs to `(I-p, I-u)`, `(I-qn, I-u)`, or `(I-σ-u, I-u)`
if and only if it is finite. -/
theorem cor_inConvClass_uniform_iff_finite {X : Type*} [TopologicalSpace X] [T4Space X]
    (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    (InConvClass X (TendstoIdealPointwise I) (TendstoIdealUniform I) ↔ Finite X) ∧
    (InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealUniform I) ↔ Finite X) ∧
    (InConvClass X (TendstoIdealSigmaUniform I) (TendstoIdealUniform I) ↔ Finite X) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ ↦ Finite.of_subsingleton, fun _ ↦
        inConvClass_of_forall (tendstoIdealPointwise_of_isEmpty I)
          (tendstoIdealUniform_of_isEmpty I)⟩
    · exact ⟨fun _ ↦ Finite.of_subsingleton, fun _ ↦
        inConvClass_of_forall
          (fun f ↦
            (tendstoIdealUniform_of_isEmpty I f).tendstoIdealSigmaUniform.tendstoIdealQuasiNormal)
          (tendstoIdealUniform_of_isEmpty I)⟩
    · exact ⟨fun _ ↦ Finite.of_subsingleton, fun _ ↦
        inConvClass_of_forall
          (fun f ↦ (tendstoIdealUniform_of_isEmpty I f).tendstoIdealSigmaUniform)
          (tendstoIdealUniform_of_isEmpty I)⟩
  · have htfae := cor_pointwise_vs_uniform_two_ideals_tfae (X := X) I I
    refine ⟨?_, ?_, ?_⟩
    · rw [inConvClass_iff]
      exact ⟨fun h ↦ ((htfae.out 2 1 (b := Finite X ∧ I = I)).mp h.2).1,
        fun hf ↦ ⟨inferInstance, (htfae.out 1 2).mp (⟨hf, rfl⟩ : Finite X ∧ I = I)⟩⟩
    · rw [inConvClass_iff]
      exact ⟨fun h ↦ ((htfae.out 3 1 (b := Finite X ∧ I = I)).mp h.2).1,
        fun hf ↦ ⟨inferInstance, (htfae.out 1 3).mp (⟨hf, rfl⟩ : Finite X ∧ I = I)⟩⟩
    · rw [inConvClass_iff]
      exact ⟨fun h ↦ ((htfae.out 4 1 (b := Finite X ∧ I = I)).mp h.2).1,
        fun hf ↦ ⟨inferInstance, (htfae.out 1 4).mp (⟨hf, rfl⟩ : Finite X ∧ I = I)⟩⟩

/-- **Corollary 3.5(2)** in `List.TFAE` form (`cor:only-one-class:uniform`, `paper.tex:691-697`). -/
theorem cor_inConvClass_uniform_tfae {X : Type*} [TopologicalSpace X] [T4Space X]
    (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    List.TFAE
      [ InConvClass X (TendstoIdealPointwise I) (TendstoIdealUniform I)
      , InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealUniform I)
      , InConvClass X (TendstoIdealSigmaUniform I) (TendstoIdealUniform I)
      , Finite X ] := by
  have h := cor_inConvClass_uniform_iff_finite (X := X) I
  tfae_have 1 ↔ 4 := h.1
  tfae_have 2 ↔ 4 := h.2.1
  tfae_have 3 ↔ 4 := h.2.2
  tfae_finish

/-- **Corollary 3.5(3)** (`cor:pointwise-versus-uniform:non`, `paper.tex:699`):
for any free ideal `I` on `ℕ`,
`nonConv (I-p, I-u) = nonConv (I-qn, I-u) = nonConv (I-σ-u, I-u) = ℵ₀`. -/
theorem cor_nonConv_uniform_eq_aleph0 (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    nonConv (TendstoIdealPointwise I) (TendstoIdealUniform I) = (ℵ₀ : WithTop Cardinal.{0}) ∧
    nonConv (TendstoIdealQuasiNormal I) (TendstoIdealUniform I) = (ℵ₀ : WithTop Cardinal.{0}) ∧
    nonConv (TendstoIdealSigmaUniform I) (TendstoIdealUniform I) = (ℵ₀ : WithTop Cardinal.{0}) := by
  have hnat := cor_inConvClass_uniform_iff_finite (X := ℕ) I
  have hinf : ¬ Finite ℕ := not_finite_iff_infinite.mpr inferInstance
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · simpa [Cardinal.mk_nat] using nonConv_le_of_not_inConvClass ℕ fun h ↦ hinf (hnat.1.mp h)
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    let _ := htop
    have : Infinite X := not_finite_iff_infinite.mp
      fun hf ↦ hnot ((cor_inConvClass_uniform_iff_finite (X := X) I).1.mpr hf)
    exact_mod_cast Cardinal.aleph0_le_mk X
  · simpa [Cardinal.mk_nat] using nonConv_le_of_not_inConvClass ℕ fun h ↦ hinf (hnat.2.1.mp h)
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    let _ := htop
    have : Infinite X := not_finite_iff_infinite.mp
      fun hf ↦ hnot ((cor_inConvClass_uniform_iff_finite (X := X) I).2.1.mpr hf)
    exact_mod_cast Cardinal.aleph0_le_mk X
  · simpa [Cardinal.mk_nat] using nonConv_le_of_not_inConvClass ℕ fun h ↦ hinf (hnat.2.2.mp h)
  · rw [nonConv_def]
    refine le_sInf ?_
    rintro _ ⟨X, htop, ht4, hnot, rfl⟩
    let _ := htop
    have : Infinite X := not_finite_iff_infinite.mp
      fun hf ↦ hnot ((cor_inConvClass_uniform_iff_finite (X := X) I).2.2.mpr hf)
    exact_mod_cast Cardinal.aleph0_le_mk X

/-- **Corollary 3.5(4)** (`cor:pointwise-versus-uniform:space`, `paper.tex:700`):
no infinite normal Hausdorff ($T_4$) space belongs to `(I-p, I-u)`, `(I-qn, I-u)`,
or `(I-σ-u, I-u)`. -/
theorem cor_not_inConvClass_uniform_of_infinite {X : Type*} [TopologicalSpace X] [T4Space X]
    [Infinite X] (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealUniform I) ∧
    ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealUniform I) ∧
    ¬ InConvClass X (TendstoIdealSigmaUniform I) (TendstoIdealUniform I) := by
  have h := cor_inConvClass_uniform_iff_finite (X := X) I
  exact ⟨fun hc ↦ (not_finite_iff_infinite.mpr inferInstance) (h.1.mp hc),
    fun hc ↦ (not_finite_iff_infinite.mpr inferInstance) (h.2.1.mp hc),
    fun hc ↦ (not_finite_iff_infinite.mpr inferInstance) (h.2.2.mp hc)⟩

/-- **Corollary 3.6(1)** (`cor:only-one-class:nonuniform`, `paper.tex:715-716`):
a topological space (in particular any normal Hausdorff ($T_4$) space) belongs to
`(I-p, I-σ-u)` iff it belongs to both `(I-p, I-qn)` and `(I-qn, I-σ-u)`. -/
theorem cor_inConvClass_pointwise_sigmaUniform_iff {X : Type*} [TopologicalSpace X]
    (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ↔
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  simp only [inConvClass_iff]
  constructor
  · rintro ⟨ht4, h⟩
    refine ⟨⟨ht4, fun f hcont ↦ ?_⟩, ⟨ht4, fun f hcont ↦ ?_⟩⟩
    · exact ⟨fun hp ↦ ((h f hcont).mp hp).tendstoIdealQuasiNormal,
        TendstoIdealQuasiNormal.tendstoIdealPointwise⟩
    · exact ⟨fun hqn ↦ (h f hcont).mp hqn.tendstoIdealPointwise,
        fun hsu ↦ hsu.tendstoIdealQuasiNormal⟩
  · rintro ⟨⟨ht4, h1⟩, ⟨_, h2⟩⟩
    exact ⟨ht4, fun f hcont ↦ (h1 f hcont).trans (h2 f hcont)⟩

/-- **Corollary 3.6(2)** (`cor:only-one-class:nonuniform-non`, `paper.tex:718-719`):
`nonConv (I-p, I-σ-u) = min (nonConv (I-p, I-qn)) (nonConv (I-qn, I-σ-u))`. -/
theorem cor_nonConv_pointwise_sigmaUniform_eq_min (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    nonConv (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) =
      min (nonConv (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I))
        (nonConv (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I)) := by
  apply le_antisymm
  · apply le_min
    · rw [nonConv_def, nonConv_def]
      refine sInf_le_sInf ?_
      rintro c ⟨X, htop, ht4, h1, rfl⟩
      exact ⟨X, htop, ht4,
        fun h ↦ h1 ((cor_inConvClass_pointwise_sigmaUniform_iff I).mp h).1, rfl⟩
    · rw [nonConv_def, nonConv_def]
      refine sInf_le_sInf ?_
      rintro c ⟨X, htop, ht4, h2, rfl⟩
      exact ⟨X, htop, ht4,
        fun h ↦ h2 ((cor_inConvClass_pointwise_sigmaUniform_iff I).mp h).2, rfl⟩
  · conv_rhs => rw [nonConv_def]
    refine le_sInf ?_
    rintro c ⟨X, htop, ht4, hnot, rfl⟩
    have hor : ¬ InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∨
        ¬ InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
      rw [← not_and_or]
      exact fun h ↦ hnot ((cor_inConvClass_pointwise_sigmaUniform_iff I).mpr h)
    let _ := htop
    let _ := ht4
    rcases hor with h1 | h2
    · exact min_le_of_left_le (@nonConv_le_of_not_inConvClass _ _ _ X htop ht4 h1)
    · exact min_le_of_right_le (@nonConv_le_of_not_inConvClass _ _ _ X htop ht4 h2)

end Corollaries

end Papers.arxiv_2308_09557
