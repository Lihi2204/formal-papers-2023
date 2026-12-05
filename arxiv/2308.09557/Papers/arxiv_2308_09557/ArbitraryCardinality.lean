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

public import Papers.arxiv_2308_09557.CardinalBounds

import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Section 6.0 of `arXiv:2308.09557v1`: Spaces of Arbitrary Cardinality

This module formalizes Section 6.0 (`paper.tex:1787-1925`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence*
(`arXiv:2308.09557v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 6.1** (`lem_sigmaUniform_of_const_outside_lt_bSigma`): if every continuous real-valued
   function on $X$ is constant outside a set of cardinality strictly smaller than
   $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$ (for free ideals $\mathcal{I} \subseteq
   \mathcal{J}$), then $\mathcal{I}$-pointwise convergence implies $\mathcal{J}$-$\sigma$-uniform
   convergence on $\mathcal{C}(X)$.
2. **Lemma 6.2** (`lem_sigmaUniform_of_point_nhd_lt_bSigma`): if $X$ has a point $p$ every
   neighborhood of which has complement of cardinality strictly smaller than
   $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$, then $\mathcal{I}$-pointwise convergence
   implies $\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$.
3. **Theorem 6.3** (`thm_exists_t4_compact_of_card`): for any free ideals $\mathcal{I} \subseteq
   \mathcal{J}$ and every cardinal $\kappa$, there exists a compact Hausdorff ($T_4$) space of
   cardinality $\kappa$ on which $\mathcal{I}$-pointwise convergence implies
   $\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$.
4. **Theorem 6.4** (`thm_exists_separable_seqCompact_countable_isolated`): for any free ideals
   $\mathcal{I} \subseteq \mathcal{J}$ and every cardinal $\kappa \le \mathfrak{c}$, there exists
   a compact, Hausdorff ($T_4$), separable, sequentially compact space of cardinality $\kappa$
   having only countably many isolated points on which $\mathcal{I}$-pointwise convergence implies
   $\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$, constructed via the Alexandroff
   one-point compactification of a Mrówka--Isbell $\Psi$-space under standard Lean axioms.
5. **Corollary 6.5** (`cor_inConvClass_arbitrary_card`): for every free ideal $\mathcal{I}$ and
   every cardinal $\kappa$, each of $(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
   $(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$, and
   $(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ contains a $T_4$ space of
   cardinality $\kappa$.

## Main declarations

- `Papers.arxiv_2308_09557.lem_sigmaUniform_of_const_outside_lt_bSigma`
- `Papers.arxiv_2308_09557.lem_sigmaUniform_of_point_nhd_lt_bSigma`
- `Papers.arxiv_2308_09557.thm_exists_t4_compact_of_card`
- `Papers.arxiv_2308_09557.thm_exists_separable_seqCompact_countable_isolated`
- `Papers.arxiv_2308_09557.cor_inConvClass_arbitrary_card`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 6.0
(`paper.tex:1787-1925`): Lemma 6.1, Lemma 6.2, Theorem 6.3, Theorem 6.4, and Corollary 6.5.
-/

public section

universe u

namespace Papers.arxiv_2308_09557

open Filter Function Order Set TopologicalSpace
open scoped Cardinal OnePoint Topology

/-! ### 1. Cardinality and Topological Helpers -/

section Helpers

private lemma card_iUnion_nat_lt_bSigma {X : Type u} {I J : Order.Ideal (Set ℕ)}
    [I.IsFree] [J.IsFree] (hIJ : I ≤ J) (Y : ℕ → Set X)
    (hY : ∀ n : ℕ, (#(Y n) : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0}) :
    (#(⋃ n : ℕ, Y n) : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0} := by
  obtain ⟨κ, hκ, hcof⟩ := bSigma_cof_ge_aleph_one I J hIJ
  rw [hκ, WithTop.map_coe] at hY ⊢
  rw [WithTop.coe_lt_coe]
  let a : Cardinal.{u} := Cardinal.lift.{u, 0} κ
  have hYa : ∀ n : ℕ, #(Y n) < a := fun n ↦ WithTop.coe_lt_coe.mp (hY n)
  have hcof_a : Cardinal.lift.{u, 0} (Cardinal.aleph 1) ≤ a.ord.cof := by
    dsimp only [a]
    rw [← Cardinal.lift_ord, ← Ordinal.lift_cof]
    exact Cardinal.lift_le.mpr hcof
  have haleph0_lt_cof : Cardinal.lift.{u, 0} #ℕ < (Cardinal.lift.{0, u} a).ord.cof := by
    rw [Cardinal.lift_id'.{0, u}, Cardinal.mk_denumerable ℕ]
    exact (Cardinal.lift_lt.mpr Cardinal.aleph0_lt_aleph_one).trans_le hcof_a
  have hiSup_lt : (⨆ n : ℕ, #(Y n)) < a :=
    Cardinal.lift_iSup_lt_of_lt_cof_ord haleph0_lt_cof hYa
  have hc_le : Cardinal.aleph 1 ≤ κ := hcof.trans (Ordinal.cof_ord_le κ)
  have h0_lt_k : Cardinal.aleph0 < κ := Cardinal.aleph0_lt_aleph_one.trans_le hc_le
  have hc₀_le : Cardinal.aleph0 ≤ a := by
    rw [← Cardinal.lift_aleph0.{u, 0}]
    exact Cardinal.lift_le.{u, 0}.mpr h0_lt_k.le
  have haleph0_lt_a : Cardinal.lift.{u, 0} #ℕ < a := by
    rw [Cardinal.mk_denumerable ℕ]
    exact Cardinal.lift_lt.{0, u}.mpr h0_lt_k
  rw [← Cardinal.lift_id'.{0, u} #(⋃ n : ℕ, Y n)]
  refine Cardinal.mk_iUnion_le_sum_mk_lift.trans_lt ?_
  refine (Cardinal.sum_le_lift_mk_mul_iSup fun n ↦ #(Y n)).trans_lt ?_
  exact Cardinal.mul_lt_of_lt hc₀_le haleph0_lt_a hiSup_lt

private lemma onePoint_card_eq_of_aleph0_le {D : Type u} (hinf : Cardinal.aleph0 ≤ #D) :
    #(OnePoint D) = #D := by
  let e : Option D ≃ OnePoint D :=
    { toFun := fun x ↦ x.elim ∞ (fun d : D ↦ (d : OnePoint D))
      invFun := OnePoint.rec none some
      left_inv := fun x ↦ by cases x with | none => rfl | some d => rfl
      right_inv := fun x ↦ by
        induction x using OnePoint.rec with | infty => rfl | coe d => rfl }
  rw [← Cardinal.mk_congr e, Cardinal.mk_option, Cardinal.add_one_eq hinf]

private lemma lt_bSigma_of_finite {X : Type u} [Finite X] {I J : Order.Ideal (Set ℕ)}
    (hIJ : I ≤ J) :
    (#X : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0} := by
  have h1 : (Cardinal.lift.{u, 0} (Cardinal.aleph 1) : WithTop Cardinal.{u}) ≤
      (bSigma I J).map Cardinal.lift.{u, 0} := by
    have := (WithTop.map_le_iff Cardinal.lift.{u, 0}
      (fun {_ _} ↦ Cardinal.lift_le)).mpr (aleph_one_le_bSigma_of_le hIJ)
    simpa [WithTop.map_coe] using this
  refine lt_of_lt_of_le ?_ h1
  rw [WithTop.coe_lt_coe]
  refine (Cardinal.lt_aleph0_iff_finite.mpr ‹Finite X›).trans ?_
  simp

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  have h0 : ∃ n, n ∈ S := hS.nonempty
  have hnext : ∀ m : ℕ, ∃ n, n ∈ S ∧ m < n := hS.exists_gt
  let step : ℕ → ℕ := fun m ↦ (hnext m).choose
  let φ : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ step prev
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hnext (φ k)).choose_spec.2, ?_⟩
  intro k
  cases k with
  | zero => exact h0.choose_spec
  | succ k => exact (hnext (φ k)).choose_spec.1

private lemma exists_strictMono_inj_of_infinite {α : Type*} {I : Set ℕ} (hI : I.Infinite)
    (g : ℕ → α) (hfin : ∀ i : ℕ, (I ∩ {m : ℕ | g m = g i}).Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, φ k ∈ I) ∧ Function.Injective (g ∘ φ) := by
  have hnext : ∀ t : Finset ℕ, ∃ m, m ∈ I ∧ (∀ i ∈ t, i < m) ∧ (∀ i ∈ t, g m ≠ g i) := by
    intro t
    let B : Set ℕ := (Set.Iic (t.sup id)) ∪ ⋃ i ∈ t, (I ∩ {m : ℕ | g m = g i})
    have hBfin : B.Finite :=
      (Set.finite_le_nat _).union (t.finite_toSet.biUnion fun i _ ↦ hfin i)
    obtain ⟨m, hmI, hmB⟩ := (hI.sdiff hBfin).nonempty
    refine ⟨m, hmI, fun i hit ↦ ?_, fun i hit hgi ↦ ?_⟩
    · by_contra! hle
      exact hmB (Or.inl (hle.trans (Finset.le_sup (f := id) hit)))
    · exact hmB (Or.inr (mem_iUnion₂.mpr ⟨i, hit, hmI, hgi⟩))
  let step : Finset ℕ → ℕ := fun t ↦ (hnext t).choose
  have hstep_mem : ∀ t, step t ∈ I := fun t ↦ (hnext t).choose_spec.1
  have hstep_gt : ∀ t, ∀ i ∈ t, i < step t := fun t ↦ (hnext t).choose_spec.2.1
  have hstep_ne : ∀ t, ∀ i ∈ t, g (step t) ≠ g i := fun t ↦ (hnext t).choose_spec.2.2
  let T : ℕ → Finset ℕ := Nat.rec ∅ fun _ t ↦ insert (step t) t
  let φ : ℕ → ℕ := fun k ↦ step (T k)
  have hT_sub : ∀ k m, k < m → φ k ∈ T m := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkm
    induction d with
    | zero => exact Finset.mem_insert_self _ _
    | succ d ih => exact Finset.mem_insert_of_mem (ih (by omega))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
    hstep_gt (T (k + 1)) (φ k) (Finset.mem_insert_self _ _), fun k ↦ hstep_mem (T k), ?_⟩
  intro k m hkm
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · exact absurd hkm.symm (hstep_ne (T m) (φ k) (hT_sub k m hlt))
  · rfl
  · exact absurd hkm (hstep_ne (T k) (φ m) (hT_sub m k hgt))

end Helpers

/-! ### 2. Lemmas 6.1 and 6.2 (`paper.tex:1798-1852`) -/

section PointwiseToSigmaUniformLemmas

/-- **Lemma 6.1**
(`lem:continuous-function-is-constant-everywhere-but-less-than-bs-many-points`,
`paper.tex:1798-1828`): if $\mathcal{I} \subseteq \mathcal{J}$ are free ideals on $\mathbb{N}$
and every continuous $g : X \to \mathbb{R}$ is constant outside a subset of cardinality strictly
smaller than $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$, then $\mathcal{I}$-pointwise
convergence implies $\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$. -/
theorem lem_sigmaUniform_of_const_outside_lt_bSigma
    {X : Type u} [TopologicalSpace X] {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J)
    [I.IsFree] [J.IsFree]
    (hconst : ∀ g : X → ℝ, Continuous g →
      ∃ Y : Set X, (#Y : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0} ∧
        ∃ c : ℝ, ∀ x ∉ Y, g x = c)
    {f : ℕ → X → ℝ} (hfcont : ∀ n : ℕ, Continuous (f n))
    (hf : TendstoIdealPointwise I f) :
    TendstoIdealSigmaUniform J f := by
  classical
  choose Y_ hY_card c hc using fun n : ℕ ↦ hconst (f n) (hfcont n)
  let Y : Set X := ⋃ n : ℕ, Y_ n
  let Z : Set X := Yᶜ
  have hY_lt : (#Y : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0} :=
    card_iUnion_nat_lt_bSigma hIJ Y_ hY_card
  have hZ_unif : TendstoIdealUniformOn J f Z := by
    rw [tendstoIdealUniformOn_iff]
    intro ε hε
    rcases Z.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · have h0 : {n : ℕ | ∃ x ∈ Z, |f n x| ≥ ε} = ∅ := by
        ext n
        simp [hemp]
      rw [h0]
      exact J.bot_mem
    · refine J.lower ?_ (hIJ (tendstoIdealPointwise_iff.mp hf z₀ ε hε))
      rintro n ⟨x, hxZ, hxge⟩
      have hxY : x ∉ Y_ n := fun h ↦ hxZ (mem_iUnion.mpr ⟨n, h⟩)
      have hzY : z₀ ∉ Y_ n := fun h ↦ hz₀ (mem_iUnion.mpr ⟨n, h⟩)
      change ε ≤ |f n z₀|
      rwa [hc n z₀ hzY, ← hc n x hxY]
  have hY_sigma : TendstoIdealSigmaUniform J (seqRestrict f Y) :=
    thm_pointwise_implies_sigmaUniform_of_card_lt hY_lt (hf.restrict Y)
  obtain ⟨Yk, hYk_cov, hYk_unif⟩ := tendstoIdealSigmaUniform_iff.mp hY_sigma
  let Xk : ℕ → Set X := fun k ↦ match k with
    | 0 => Z
    | k + 1 => Subtype.val '' Yk k
  rw [tendstoIdealSigmaUniform_iff]
  refine ⟨Xk, ?_, fun k ε hε ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxZ : x ∈ Z
    · exact ⟨0, hxZ⟩
    · have hxY : x ∈ Y := not_not.mp hxZ
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hYk_cov ▸ mem_univ (⟨x, hxY⟩ : Y))
      exact ⟨k + 1, ⟨x, hxY⟩, hk, rfl⟩
  · cases k with
    | zero => exact tendstoIdealUniformOn_iff.mp hZ_unif ε hε
    | succ k =>
      refine J.lower ?_ (hYk_unif k ε hε)
      rintro n ⟨x, ⟨y, hy, rfl⟩, hxge⟩
      exact ⟨y, hy, by simpa [seqRestrict_apply] using hxge⟩

/-- **Lemma 6.2**
(`lem:point-with-nghds-that-are-of-cardinality-co-but-less-than-bs-many-points`,
`paper.tex:1830-1852`): if $\mathcal{I} \subseteq \mathcal{J}$ are free ideals on $\mathbb{N}$
and some point $p \in X$ has $|X \setminus N| < \mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$
for every neighborhood $N$ of $p$, then $\mathcal{I}$-pointwise convergence implies
$\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$. -/
theorem lem_sigmaUniform_of_point_nhd_lt_bSigma
    {X : Type u} [TopologicalSpace X] {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J)
    [I.IsFree] [J.IsFree]
    (hp : ∃ p : X, ∀ N ∈ 𝓝 p,
      (#(Nᶜ : Set X) : WithTop Cardinal.{u}) < (bSigma I J).map Cardinal.lift.{u, 0})
    {f : ℕ → X → ℝ} (hfcont : ∀ n : ℕ, Continuous (f n))
    (hf : TendstoIdealPointwise I f) :
    TendstoIdealSigmaUniform J f := by
  obtain ⟨p, hp⟩ := hp
  refine lem_sigmaUniform_of_const_outside_lt_bSigma hIJ (fun g hg ↦ ?_) hfcont hf
  let N : ℕ → Set X := fun n ↦ {x : X | |g x - g p| < 1 / ((n : ℝ) + 1)}
  have hN_nhd : ∀ n : ℕ, N n ∈ 𝓝 p := fun n ↦
    Metric.tendsto_nhds.mp hg.continuousAt (1 / ((n : ℝ) + 1)) (by positivity)
  let Y : Set X := ⋃ n : ℕ, (N n)ᶜ
  refine ⟨Y, card_iUnion_nat_lt_bSigma hIJ (fun n ↦ (N n)ᶜ) (fun n ↦ hp (N n) (hN_nhd n)),
    g p, fun x hxY ↦ ?_⟩
  have hxN : ∀ n : ℕ, |g x - g p| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ not_not.mp fun h ↦ hxY (mem_iUnion.mpr ⟨n, h⟩)
  by_contra hne
  have hpos : 0 < |g x - g p| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact absurd (hxN n) (not_lt.mpr hn.le)

end PointwiseToSigmaUniformLemmas

/-! ### 3. Theorem 6.3: Compact Hausdorff ($T_4$) Examples of Arbitrary Cardinality -/

section Theorem63

/-- **Theorem 6.3** (`paper.tex:1856-1870`): for any free ideals $\mathcal{I} \subseteq
\mathcal{J}$ on $\mathbb{N}$ and every cardinal $\kappa$, there exists a compact Hausdorff
($T_4$) space $X$ of cardinality $\kappa$ on which $\mathcal{I}$-pointwise convergence implies
$\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$. -/
theorem thm_exists_t4_compact_of_card
    (κ : Cardinal.{u}) {I J : Order.Ideal (Set ℕ)} [I.IsFree] [J.IsFree] (hIJ : I ≤ J) :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧ T4Space X ∧ #X = κ ∧
      ∀ f : ℕ → X → ℝ, (∀ n : ℕ, Continuous (f n)) →
        TendstoIdealPointwise I f → TendstoIdealSigmaUniform J f := by
  by_cases hfin : κ < Cardinal.aleph0
  · let _ : TopologicalSpace κ.out := ⊥
    have _ : DiscreteTopology κ.out := ⟨rfl⟩
    have _ : Finite κ.out :=
      Cardinal.lt_aleph0_iff_finite.mp (by simpa [Cardinal.mk_out] using hfin)
    refine ⟨κ.out, inferInstance, inferInstance, inferInstance, inferInstance,
      Cardinal.mk_out κ, fun f _ hf ↦ ?_⟩
    exact thm_pointwise_implies_sigmaUniform_of_card_lt (lt_bSigma_of_finite hIJ) hf
  · have hinf : Cardinal.aleph0 ≤ κ := not_lt.mp hfin
    let _ : TopologicalSpace κ.out := ⊥
    have _ : DiscreteTopology κ.out := ⟨rfl⟩
    have _ : LocallyCompactSpace κ.out := inferInstance
    have _ : T2Space κ.out := inferInstance
    refine ⟨OnePoint κ.out, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
      fun f hfcont hf ↦ ?_⟩
    · exact (onePoint_card_eq_of_aleph0_le (by simpa [Cardinal.mk_out] using hinf)).trans
        (Cardinal.mk_out κ)
    · refine lem_sigmaUniform_of_point_nhd_lt_bSigma hIJ ⟨∞, fun N hN ↦ ?_⟩ hfcont hf
      obtain ⟨K, ⟨_, hKcomp⟩, hKN⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hN
      have hKfin : K.Finite := hKcomp.finite_of_discrete
      have hNc_sub : Nᶜ ⊆ ((↑) : κ.out → OnePoint κ.out) '' K := by
        intro x hxN
        induction x using OnePoint.rec with
        | infty => exact absurd (hKN (Or.inr rfl)) hxN
        | coe d =>
          refine ⟨d, ?_, rfl⟩
          by_contra hdK
          exact hxN (hKN (Or.inl ⟨d, hdK, rfl⟩))
      have _ : Finite (Nᶜ : Set (OnePoint κ.out)) := (hKfin.image _).subset hNc_sub
      exact lt_bSigma_of_finite hIJ

end Theorem63

/-! ### 4. Theorem 6.4: Separable Sequentially Compact Examples -/

section Theorem64

private lemma isCompact_psiBasicNbhd {𝒜 : Set (Set ℕ)} (A : 𝒜) (F : Set ℕ) :
    IsCompact (Topology.psiBasicNbhd A F) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (Topology.rem_mem_psiBasicNbhd A F))
  have hSfin : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀}.Finite :=
    Topology.isOpen_psiSpace_iff.mp (hUo i₀) A hi₀
  let S : Set ℕ := {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ U i₀ ∧ n ∉ F}
  have hS : S.Finite := hSfin.subset fun _ hn ↦ ⟨hn.1, hn.2.1⟩
  have hex : ∀ n ∈ S, ∃ i : ι, Topology.PsiSpace.nat n ∈ U i := fun n hn ↦
    mem_iUnion.mp (hcov (Topology.mem_psiBasicNbhd_nat.mpr ⟨hn.1, hn.2.2⟩))
  let pick : ℕ → ι := fun n ↦ if h : n ∈ S then (hex n h).choose else i₀
  refine ⟨insert i₀ (hS.toFinset.image pick), fun z hz ↦ ?_⟩
  rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨B, rfl⟩
  · obtain ⟨hnA, hnF⟩ := Topology.mem_psiBasicNbhd_nat.mp hz
    by_cases hnU : Topology.PsiSpace.nat n ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hnU⟩
    · have hnS : n ∈ S := ⟨hnA, hnU, hnF⟩
      refine mem_iUnion₂.mpr ⟨pick n, Finset.mem_insert_of_mem ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨n, hS.mem_toFinset.mpr hnS, rfl⟩
      · dsimp only [pick]
        rw [dite_eq_left hnS]
        exact (hex n hnS).choose_spec
  · rw [Topology.mem_psiBasicNbhd_rem.mp hz]
    exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hi₀⟩

private lemma locallyCompactSpace_psiSpace {𝒜 : Set (Set ℕ)} :
    LocallyCompactSpace (Topology.PsiSpace 𝒜) := by
  refine LocallyCompactSpace.mk fun x n hn ↦ ?_
  rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩
  · exact ⟨{Topology.PsiSpace.nat m}, (Topology.isClopen_singleton_nat m).isOpen.mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩
  · obtain ⟨W, hWn, hWo, hAW⟩ := mem_nhds_iff.mp hn
    let F : Set ℕ := {k : ℕ | k ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat k ∉ W}
    have hF : F.Finite := Topology.isOpen_psiSpace_iff.mp hWo A hAW
    refine ⟨Topology.psiBasicNbhd A F,
      (Topology.isOpen_psiBasicNbhd A hF).mem_nhds (Topology.rem_mem_psiBasicNbhd A F),
      fun z hz ↦ hWn ?_, isCompact_psiBasicNbhd A F⟩
    rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨k, rfl⟩ | ⟨B, rfl⟩
    · obtain ⟨hkA, hkF⟩ := Topology.mem_psiBasicNbhd_nat.mp hz
      by_contra hkW
      exact hkF ⟨hkA, hkW⟩
    · rw [Topology.mem_psiBasicNbhd_rem.mp hz]
      exact hAW

private lemma psiSpace_compact_rem_finite {𝒜 : Set (Set ℕ)}
    {K : Set (Topology.PsiSpace 𝒜)} (hK : IsCompact K) :
    (K ∩ Set.range Topology.PsiSpace.rem).Finite := by
  have hcl : IsClosed (Set.range (Topology.PsiSpace.rem (𝒜 := 𝒜))) := by
    simpa [Set.image_univ] using Topology.isClosed_image_rem (Set.univ : Set 𝒜)
  have hKrem : IsCompact (K ∩ Set.range Topology.PsiSpace.rem) := hK.inter_right hcl
  obtain ⟨t, ht⟩ := hKrem.elim_finite_subcover (fun A : 𝒜 ↦ Topology.psiBasicNbhd A ∅)
    (fun A ↦ Topology.isOpen_psiBasicNbhd A Set.finite_empty)
    (by
      rintro _ ⟨_, ⟨A, rfl⟩⟩
      exact mem_iUnion.mpr ⟨A, Topology.rem_mem_psiBasicNbhd A ∅⟩)
  refine ((t.finite_toSet).image Topology.PsiSpace.rem).subset fun x hx ↦ ?_
  have hxt := ht hx
  obtain ⟨_, ⟨A, rfl⟩⟩ := hx
  obtain ⟨B, hBt, hAB⟩ := mem_iUnion₂.mp hxt
  rw [Topology.mem_psiBasicNbhd_rem.mp hAB]
  exact ⟨B, hBt, rfl⟩

private lemma psiSpace_compact_countable {𝒜 : Set (Set ℕ)}
    {K : Set (Topology.PsiSpace 𝒜)} (hK : IsCompact K) : K.Countable := by
  have hsub : K ⊆ Set.range Topology.PsiSpace.nat ∪ (K ∩ Set.range Topology.PsiSpace.rem) := by
    intro x hx
    rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨hx, A, rfl⟩
  exact ((Set.countable_range _).union (psiSpace_compact_rem_finite hK).countable).mono hsub

private lemma onePoint_psiSpace_separable {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsAlmostDisjointFamily 𝒜) (h𝒜inf : 𝒜.Infinite) :
    SeparableSpace (OnePoint (Topology.PsiSpace 𝒜)) := by
  let X := OnePoint (Topology.PsiSpace 𝒜)
  let D : Set X := Set.range fun n : ℕ ↦ ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X)
  refine ⟨⟨D, Set.countable_range _, dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_⟩⟩
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨K, ⟨hKcl, hKcomp⟩, hKU⟩ :=
      OnePoint.hasBasis_nhds_infty.mem_iff.mp (hUo.mem_nhds hxU)
    have hKrem_fin : (Topology.PsiSpace.rem ⁻¹' K : Set 𝒜).Finite :=
      ((psiSpace_compact_rem_finite hKcomp).preimage
        Topology.PsiSpace.rem_injective.injOn).subset fun A hA ↦ ⟨hA, A, rfl⟩
    have h𝒜univ_inf : (Set.univ : Set 𝒜).Infinite :=
      Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr h𝒜inf)
    obtain ⟨A, -, hAK⟩ := (h𝒜univ_inf.sdiff hKrem_fin).nonempty
    have hFfin : {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∈ K}.Finite := by
      simpa using Topology.isOpen_psiSpace_iff.mp hKcl.isOpen_compl A hAK
    obtain ⟨n, hnA, hnK⟩ := ((h𝒜.infinite_of_mem A.2).sdiff hFfin).nonempty
    refine ⟨((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X),
      hKU (Or.inl ⟨_, fun h ↦ hnK ⟨hnA, h⟩, rfl⟩), n, rfl⟩
  | coe y =>
    rcases Topology.PsiSpace.eq_nat_or_rem y with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨_, hxU, n, rfl⟩
    · have hU' : IsOpen (((↑) : Topology.PsiSpace 𝒜 → X) ⁻¹' U) :=
        OnePoint.continuous_coe.isOpen_preimage U hUo
      have hFfin :
          {n : ℕ | n ∈ (A : Set ℕ) ∧
            ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X) ∉ U}.Finite :=
        Topology.isOpen_psiSpace_iff.mp hU' A hxU
      obtain ⟨n, hnA, hnU⟩ := ((h𝒜.infinite_of_mem A.2).sdiff hFfin).nonempty
      exact ⟨((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X),
        by_contra fun h ↦ hnU ⟨hnA, h⟩, n, rfl⟩

private lemma onePoint_psiSpace_seqCompact {𝒜 : Set (Set ℕ)} :
    SeqCompactSpace (OnePoint (Topology.PsiSpace 𝒜)) := by
  classical
  refine SeqCompactSpace.mk fun s _ ↦ ?_
  let X := OnePoint (Topology.PsiSpace 𝒜)
  let I_inf : Set ℕ := {k : ℕ | s k = ∞}
  let I_rem : Set ℕ := {k : ℕ | ∃ A : 𝒜, s k = (Topology.PsiSpace.rem A : X)}
  let I_nat : Set ℕ :=
    {k : ℕ | ∃ n : ℕ, s k = ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X)}
  have huniv : (Set.univ : Set ℕ) ⊆ I_inf ∪ I_rem ∪ I_nat := fun k _ ↦ by
    cases h : s k using OnePoint.rec with
    | infty => exact Or.inl (Or.inl h)
    | coe y =>
      rcases Topology.PsiSpace.eq_nat_or_rem y with ⟨n, rfl⟩ | ⟨A, rfl⟩
      · exact Or.inr ⟨n, h⟩
      · exact Or.inl (Or.inr ⟨A, h⟩)
  have hor : I_inf.Infinite ∨ I_rem.Infinite ∨ I_nat.Infinite := by
    by_contra! hnot
    exact Set.infinite_univ (((hnot.1.union hnot.2.1).union hnot.2.2).subset huniv)
  rcases hor with hinf | hrem | hnat
  · obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hinf
    refine ⟨∞, mem_univ _, φ, hφ_mono, ?_⟩
    have hconst : s ∘ φ = fun _ ↦ (∞ : X) := funext fun k ↦ hφ_mem k
    rw [hconst]
    exact tendsto_const_nhds
  · by_cases hexA : ∃ A : 𝒜, {k : ℕ | s k = (Topology.PsiSpace.rem A : X)}.Infinite
    · obtain ⟨A, hAinf⟩ := hexA
      obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hAinf
      refine ⟨(Topology.PsiSpace.rem A : X), mem_univ _, φ, hφ_mono, ?_⟩
      have hconst : s ∘ φ = fun _ ↦ (Topology.PsiSpace.rem A : X) := funext fun k ↦ hφ_mem k
      rw [hconst]
      exact tendsto_const_nhds
    · push Not at hexA
      have hfin_rem : ∀ i : ℕ, (I_rem ∩ {m : ℕ | s m = s i}).Finite := by
        intro i
        by_cases hex : ∃ m ∈ I_rem, s m = s i
        · obtain ⟨m, ⟨A, hA⟩, hm⟩ := hex
          exact (hexA A).subset fun k ⟨_, hk⟩ ↦ hk.trans (hm.symm.trans hA)
        · push Not at hex
          have hemp : I_rem ∩ {m : ℕ | s m = s i} = ∅ :=
            Set.eq_empty_of_forall_notMem fun k ⟨hk1, hk2⟩ ↦ hex k hk1 hk2
          exact hemp ▸ Set.finite_empty
      obtain ⟨φ, hφ_mono, hφ_mem, hφ_inj⟩ := exists_strictMono_inj_of_infinite hrem s hfin_rem
      refine ⟨∞, mem_univ _, φ, hφ_mono, OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_⟩
      rintro K ⟨_, hKcomp⟩
      let E : Set X := ((↑) : Topology.PsiSpace 𝒜 → X) '' (K ∩ Set.range Topology.PsiSpace.rem)
      have hEfin : ((s ∘ φ) ⁻¹' E).Finite :=
        ((psiSpace_compact_rem_finite hKcomp).image _).preimage hφ_inj.injOn
      obtain ⟨N, hN⟩ := hEfin.bddAbove
      refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
      obtain ⟨A, hA⟩ := hφ_mem k
      refine Or.inl ⟨Topology.PsiSpace.rem A, fun hKmem ↦ ?_, hA.symm⟩
      have hkE : k ∈ (s ∘ φ) ⁻¹' E := by
        change s (φ k) ∈ E
        rw [hA]
        exact ⟨Topology.PsiSpace.rem A, ⟨hKmem, A, rfl⟩, rfl⟩
      have := hN hkE
      omega
  · by_cases hexn : ∃ n : ℕ,
        {k : ℕ | s k = ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X)}.Infinite
    · obtain ⟨n, hninf⟩ := hexn
      obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hninf
      refine ⟨((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X),
        mem_univ _, φ, hφ_mono, ?_⟩
      have hconst : s ∘ φ = fun _ ↦ ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X) :=
        funext fun k ↦ hφ_mem k
      rw [hconst]
      exact tendsto_const_nhds
    · push Not at hexn
      have hfin_nat : ∀ i : ℕ, (I_nat ∩ {m : ℕ | s m = s i}).Finite := by
        intro i
        by_cases hex : ∃ m ∈ I_nat, s m = s i
        · obtain ⟨m, ⟨n, hn⟩, hm⟩ := hex
          exact (hexn n).subset fun k ⟨_, hk⟩ ↦ hk.trans (hm.symm.trans hn)
        · push Not at hex
          have hemp : I_nat ∩ {m : ℕ | s m = s i} = ∅ :=
            Set.eq_empty_of_forall_notMem fun k ⟨hk1, hk2⟩ ↦ hex k hk1 hk2
          exact hemp ▸ Set.finite_empty
      obtain ⟨φ, hφ_mono, hφ_mem, hφ_inj⟩ := exists_strictMono_inj_of_infinite hnat s hfin_nat
      choose n hn using hφ_mem
      have hn_inj : Function.Injective n := by
        intro i j hij
        apply hφ_inj
        change s (φ i) = s (φ j)
        rw [hn i, hn j, hij]
      let S : Set ℕ := Set.range n
      by_cases hexA : ∃ A : 𝒜, (S ∩ (A : Set ℕ)).Infinite
      · obtain ⟨A, hSAinf⟩ := hexA
        have hidx_inf : {k : ℕ | n k ∈ (A : Set ℕ)}.Infinite := by
          intro hfin
          refine hSAinf ((hfin.image n).subset fun m ⟨⟨k, hk⟩, hmA⟩ ↦ ?_)
          exact ⟨k, by change n k ∈ (A : Set ℕ); rwa [hk], hk⟩
        obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_mem_of_infinite hidx_inf
        refine ⟨(Topology.PsiSpace.rem A : X), mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono, ?_⟩
        rw [tendsto_nhds]
        intro U hUo hAU
        have hU' : IsOpen (((↑) : Topology.PsiSpace 𝒜 → X) ⁻¹' U) :=
          OnePoint.continuous_coe.isOpen_preimage U hUo
        have hFfin :
            {m : ℕ | m ∈ (A : Set ℕ) ∧
              ((Topology.PsiSpace.nat m : Topology.PsiSpace 𝒜) : X) ∉ U}.Finite :=
          Topology.isOpen_psiSpace_iff.mp hU' A hAU
        have hbad_fin : ((n ∘ ψ) ⁻¹' {m : ℕ | m ∈ (A : Set ℕ) ∧
            ((Topology.PsiSpace.nat m : Topology.PsiSpace 𝒜) : X) ∉ U}).Finite :=
          hFfin.preimage (hn_inj.comp hψ_mono.injective).injOn
        obtain ⟨N, hN⟩ := hbad_fin.bddAbove
        refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
        change s (φ (ψ k)) ∈ U
        rw [hn (ψ k)]
        by_contra hkU
        have := hN (show n (ψ k) ∈ {m : ℕ | m ∈ (A : Set ℕ) ∧
            ((Topology.PsiSpace.nat m : Topology.PsiSpace 𝒜) : X) ∉ U}
          from ⟨hψ_mem k, hkU⟩)
        omega
      · push Not at hexA
        refine ⟨∞, mem_univ _, φ, hφ_mono,
          OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_⟩
        rintro K ⟨_, hKcomp⟩
        have hF_fin : (Topology.PsiSpace.rem ⁻¹' K : Set 𝒜).Finite :=
          (psiSpace_compact_rem_finite hKcomp).preimage Topology.PsiSpace.rem_injective.injOn
            |>.subset fun A hA ↦ ⟨hA, A, rfl⟩
        let F : Finset 𝒜 := hF_fin.toFinset
        let V : Set (Topology.PsiSpace 𝒜) := ⋃ A ∈ F, Topology.psiBasicNbhd A ∅
        have hVo : IsOpen V :=
          isOpen_biUnion fun A _ ↦ Topology.isOpen_psiBasicNbhd A Set.finite_empty
        have hKV_comp : IsCompact (K \ V) := hKcomp.diff hVo
        have hKV_sub : K \ V ⊆ Set.range (Topology.PsiSpace.nat (𝒜 := 𝒜)) := by
          intro x ⟨hxK, hxV⟩
          rcases Topology.PsiSpace.eq_nat_or_rem x with ⟨m, rfl⟩ | ⟨A, rfl⟩
          · exact ⟨m, rfl⟩
          · exfalso
            exact hxV (mem_iUnion₂.mpr ⟨A, hF_fin.mem_toFinset.mpr hxK,
              Topology.rem_mem_psiBasicNbhd A ∅⟩)
        obtain ⟨t, ht⟩ := hKV_comp.elim_finite_subcover
          (fun m : ℕ ↦ {Topology.PsiSpace.nat m})
          (fun m ↦ (Topology.isClopen_singleton_nat m).isOpen)
          (fun x hx ↦ by
            obtain ⟨m, rfl⟩ := hKV_sub hx
            exact mem_iUnion.mpr ⟨m, rfl⟩)
        have hKV_fin : (K \ V).Finite :=
          ((t.finite_toSet).biUnion
            fun m _ ↦ Set.finite_singleton (Topology.PsiSpace.nat m)).subset fun x hx ↦ by
              obtain ⟨m, hmt, hxm⟩ := mem_iUnion₂.mp (ht hx)
              exact mem_iUnion₂.mpr ⟨m, hmt, hxm⟩
        have hKV_nat_fin : ((K ∩ V) ∩ Topology.PsiSpace.nat '' S).Finite := by
          refine ((F.finite_toSet).biUnion fun A _ ↦
            ((hexA A).image Topology.PsiSpace.nat)).subset ?_
          rintro x ⟨⟨_, hxV⟩, m, hmS, rfl⟩
          obtain ⟨A, hAF, hxA⟩ := mem_iUnion₂.mp hxV
          exact mem_iUnion₂.mpr
            ⟨A, hAF, m, ⟨hmS, (Topology.mem_psiBasicNbhd_nat.mp hxA).1⟩, rfl⟩
        have hK_nat_fin : (K ∩ Topology.PsiSpace.nat '' S).Finite :=
          (hKV_fin.union hKV_nat_fin).subset fun x ⟨hxK, hxS⟩ ↦ by
            by_cases hxV : x ∈ V
            · exact Or.inr ⟨⟨hxK, hxV⟩, hxS⟩
            · exact Or.inl ⟨hxK, hxV⟩
        have hbad_fin : {k : ℕ | s (φ k) ∈ ((↑) : Topology.PsiSpace 𝒜 → X) '' K}.Finite := by
          refine (hK_nat_fin.preimage
            (Topology.PsiSpace.nat_injective.comp hn_inj).injOn).subset fun k hk ↦ ?_
          change s (φ k) ∈ ((↑) : Topology.PsiSpace 𝒜 → X) '' K at hk
          rw [hn k] at hk
          obtain ⟨y, hyK, hy⟩ := hk
          have hy_eq : y = Topology.PsiSpace.nat (n k) := OnePoint.coe_injective hy
          exact ⟨by dsimp; rwa [← hy_eq], n k, ⟨k, rfl⟩, rfl⟩
        obtain ⟨N, hN⟩ := hbad_fin.bddAbove
        refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
        refine Or.inl ⟨Topology.PsiSpace.nat (n k), fun hKmem ↦ ?_, (hn k).symm⟩
        have hkbad : k ∈ {j : ℕ | s (φ j) ∈ ((↑) : Topology.PsiSpace 𝒜 → X) '' K} := by
          change s (φ k) ∈ ((↑) : Topology.PsiSpace 𝒜 → X) '' K
          rw [hn k]
          exact ⟨Topology.PsiSpace.nat (n k), hKmem, rfl⟩
        have := hN hkbad
        omega

private lemma onePoint_psiSpace_isolated_countable {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsAlmostDisjointFamily 𝒜) (h𝒜inf : 𝒜.Infinite) :
    {x : OnePoint (Topology.PsiSpace 𝒜) |
      IsOpen ({x} : Set (OnePoint (Topology.PsiSpace 𝒜)))}.Countable := by
  let X := OnePoint (Topology.PsiSpace 𝒜)
  refine (Set.countable_range
    fun n : ℕ ↦ ((Topology.PsiSpace.nat n : Topology.PsiSpace 𝒜) : X)).mono fun x hx ↦ ?_
  induction x using OnePoint.rec with
  | infty =>
    exfalso
    have hcomp : IsCompact (Set.univ : Set (Topology.PsiSpace 𝒜)) := by
      simpa [OnePoint.coe_preimage_infty] using (OnePoint.isOpen_iff_of_mem rfl).mp hx |>.2
    have hrem_fin : (Set.range (Topology.PsiSpace.rem (𝒜 := 𝒜))).Finite := by
      simpa using psiSpace_compact_rem_finite hcomp
    have h𝒜fin : (Set.univ : Set 𝒜).Finite :=
      (hrem_fin.preimage Topology.PsiSpace.rem_injective.injOn).subset fun A _ ↦ ⟨A, rfl⟩
    exact (Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr h𝒜inf)) h𝒜fin
  | coe y =>
    rcases Topology.PsiSpace.eq_nat_or_rem y with ⟨n, rfl⟩ | ⟨A, rfl⟩
    · exact ⟨n, rfl⟩
    · exfalso
      have hopen : IsOpen ({Topology.PsiSpace.rem A} : Set (Topology.PsiSpace 𝒜)) := by
        have hpre : ((↑) : Topology.PsiSpace 𝒜 → X) ⁻¹'
            {(Topology.PsiSpace.rem A : X)} = {Topology.PsiSpace.rem A} := by
          ext z
          simp
        exact hpre ▸ OnePoint.continuous_coe.isOpen_preimage _ hx
      have hfin := Topology.isOpen_psiSpace_iff.mp hopen A rfl
      have hA_sub : (A : Set ℕ) ⊆
          {n : ℕ | n ∈ (A : Set ℕ) ∧ Topology.PsiSpace.nat n ∉ ({Topology.PsiSpace.rem A} :
            Set (Topology.PsiSpace 𝒜))} :=
        fun n hnA ↦ ⟨hnA, fun h ↦ Topology.PsiSpace.nat_ne_rem n A (mem_singleton_iff.mp h)⟩
      exact h𝒜.infinite_of_mem A.2 (hfin.subset hA_sub)

/-- **Theorem 6.4** (`paper.tex:1874-1905`): for any free ideals $\mathcal{I} \subseteq
\mathcal{J}$ on $\mathbb{N}$ and every cardinal $\kappa \le \mathfrak{c}$, there exists a
compact, Hausdorff ($T_4$), separable, sequentially compact space $X$ of cardinality $\kappa$
having only countably many isolated points on which $\mathcal{I}$-pointwise convergence implies
$\mathcal{J}$-$\sigma$-uniform convergence on $\mathcal{C}(X)$. -/
theorem thm_exists_separable_seqCompact_countable_isolated
    (κ : Cardinal.{0}) (hκ : κ ≤ Cardinal.continuum)
    {I J : Order.Ideal (Set ℕ)} [I.IsFree] [J.IsFree] (hIJ : I ≤ J) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧ T4Space X ∧ SeparableSpace X ∧ SeqCompactSpace X ∧
      #X = κ ∧ {x : X | IsOpen ({x} : Set X)}.Countable ∧
      ∀ f : ℕ → X → ℝ, (∀ n : ℕ, Continuous (f n)) →
        TendstoIdealPointwise I f → TendstoIdealSigmaUniform J f := by
  by_cases hfin : κ < Cardinal.aleph0
  · let _ : TopologicalSpace κ.out := ⊥
    have _ : DiscreteTopology κ.out := ⟨rfl⟩
    have _ : Finite κ.out :=
      Cardinal.lt_aleph0_iff_finite.mp (by simpa [Cardinal.mk_out] using hfin)
    refine ⟨κ.out, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Cardinal.mk_out κ, Set.to_countable _, fun f _ hf ↦ ?_⟩
    exact thm_pointwise_implies_sigmaUniform_of_card_lt (lt_bSigma_of_finite hIJ) hf
  · have hinf : Cardinal.aleph0 ≤ κ := not_lt.mp hfin
    have htree_card : #Topology.treeBranchFamily = Cardinal.continuum := by
      have hmk : #(Set.range Topology.treeBranchSet) = #(ℕ → Bool) := by
        simpa only [Cardinal.lift_id] using
          Cardinal.mk_range_eq_of_injective Topology.treeBranchSet_injective
      rw [Topology.treeBranchFamily_def, hmk, Cardinal.mk_arrow, Cardinal.mk_bool,
        Cardinal.mk_denumerable ℕ, Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
    obtain ⟨𝒜, h𝒜sub, h𝒜card⟩ :=
      Cardinal.le_mk_iff_exists_subset.mp (hκ.trans_eq htree_card.symm)
    have h𝒜 : Topology.IsAlmostDisjointFamily 𝒜 :=
      Topology.isAlmostDisjointFamily_treeBranchFamily.mono h𝒜sub
    have h𝒜inf : 𝒜.Infinite :=
      Set.infinite_coe_iff.mp (Cardinal.infinite_iff.mpr (by simpa [h𝒜card] using hinf))
    have _ : T2Space (Topology.PsiSpace 𝒜) := Topology.t2Space_psiSpace h𝒜
    have _ : LocallyCompactSpace (Topology.PsiSpace 𝒜) := locallyCompactSpace_psiSpace
    have _ : SeparableSpace (OnePoint (Topology.PsiSpace 𝒜)) :=
      onePoint_psiSpace_separable h𝒜 h𝒜inf
    have _ : SeqCompactSpace (OnePoint (Topology.PsiSpace 𝒜)) := onePoint_psiSpace_seqCompact
    refine ⟨OnePoint (Topology.PsiSpace 𝒜), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_,
      onePoint_psiSpace_isolated_countable h𝒜 h𝒜inf, fun f hfcont hf ↦ ?_⟩
    · let e : ℕ ⊕ 𝒜 ≃ Topology.PsiSpace 𝒜 := Equiv.ofBijective
        (Sum.elim Topology.PsiSpace.nat Topology.PsiSpace.rem)
        ⟨fun x y hxy ↦ by
          rcases x with m | A <;> rcases y with n | B
          · exact congrArg Sum.inl (Topology.PsiSpace.nat_inj.mp hxy)
          · exact absurd hxy (Topology.PsiSpace.nat_ne_rem m B)
          · exact absurd hxy (Topology.PsiSpace.rem_ne_nat A n)
          · exact congrArg Sum.inr (Topology.PsiSpace.rem_inj.mp hxy),
        fun z ↦ by
          rcases Topology.PsiSpace.eq_nat_or_rem z with ⟨n, rfl⟩ | ⟨A, rfl⟩
          · exact ⟨Sum.inl n, rfl⟩
          · exact ⟨Sum.inr A, rfl⟩⟩
      have hpsi_card : #(Topology.PsiSpace 𝒜) = κ := by
        rw [← Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id,
          Cardinal.mk_denumerable ℕ, h𝒜card, add_comm, Cardinal.add_eq_left hinf hinf]
      have hpsi_inf : Cardinal.aleph0 ≤ #(Topology.PsiSpace 𝒜) := hpsi_card ▸ hinf
      exact (onePoint_card_eq_of_aleph0_le hpsi_inf).trans hpsi_card
    · refine lem_sigmaUniform_of_point_nhd_lt_bSigma hIJ ⟨∞, fun N hN ↦ ?_⟩ hfcont hf
      obtain ⟨K, ⟨_, hKcomp⟩, hKN⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hN
      have hNc_sub :
          Nᶜ ⊆ ((↑) : Topology.PsiSpace 𝒜 → OnePoint (Topology.PsiSpace 𝒜)) '' K := by
        intro x hxN
        induction x using OnePoint.rec with
        | infty => exact absurd (hKN (Or.inr rfl)) hxN
        | coe y =>
          refine ⟨y, ?_, rfl⟩
          by_contra hyK
          exact hxN (hKN (Or.inl ⟨y, hyK, rfl⟩))
      have hNc_cnt : (Nᶜ : Set (OnePoint (Topology.PsiSpace 𝒜))).Countable :=
        ((psiSpace_compact_countable hKcomp).image _).mono hNc_sub
      have hNc_le : #(Nᶜ : Set (OnePoint (Topology.PsiSpace 𝒜))) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hNc_cnt
      have h1 : (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤
          (bSigma I J).map Cardinal.lift.{0, 0} := by
        have h := (WithTop.map_le_iff Cardinal.lift.{0, 0}
          (fun {_ _} ↦ Cardinal.lift_le)).mpr (aleph_one_le_bSigma_of_le hIJ)
        rwa [WithTop.map_coe, Cardinal.lift_id] at h
      refine lt_of_lt_of_le ?_ h1
      rw [WithTop.coe_lt_coe]
      exact hNc_le.trans_lt Cardinal.aleph0_lt_aleph_one

end Theorem64

/-! ### 5. Corollary 6.5 (`paper.tex:1908-1924`) -/

section Corollary65

/-- **Corollary 6.5** (`cor:spaces-of-arbitrary-cardinality-may-distinguis-convergences`,
`paper.tex:1908-1924`): for every free ideal $\mathcal{I}$ on $\mathbb{N}$ and every cardinal
$\kappa$, the classes $(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
$(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$, and
$(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ contain $T_4$ spaces of
cardinality $\kappa$. -/
theorem cor_inConvClass_arbitrary_card
    (κ : Cardinal.{u}) (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      #X = κ ∧
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) := by
  obtain ⟨X, htop, _, _, ht4, hcard, himp⟩ := thm_exists_t4_compact_of_card κ (le_refl I)
  let _ := htop
  have hp_su : InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) :=
    inConvClass_iff.mpr ⟨ht4, fun f hcont ↦
      ⟨himp f hcont, fun hsu ↦ hsu.tendstoIdealQuasiNormal.tendstoIdealPointwise⟩⟩
  have ⟨hp_qn, hqn_su⟩ := (cor_inConvClass_pointwise_sigmaUniform_iff I).mp hp_su
  exact ⟨X, htop, hcard, hp_su, hp_qn, hqn_su⟩

end Corollary65

end Papers.arxiv_2308_09557
