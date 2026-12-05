module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_03163.IsoscelesFree

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Strongly Rigid Countable Subspaces and Extension Operators

Formalization of the Polish-space construction and extension operator from Section 3 of Christian
Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 556–607) in Lean under
standard Lean axioms.

## Main declarations

- `bisector`, `bisector_def`, `mem_bisector`, `isClosed_bisector`, `bisector_symm`: metric
  bisectors of pairs of points.
- `exists_dense_stronglyRigid_countable`, `isNowhereDense_sphere`, `isNowhereDense_bisector`,
  `exists_dense_stronglyRigid_countable_strictConvex`,
  `exists_dense_stronglyRigid_countable_euclideanSpace`, `not_isNowhereDense_bisector_fin_two`:
  dense countable strongly rigid (hence isosceles-free) subspaces when spheres and bisectors are
  nowhere dense, instantiated on nontrivial separable strictly convex real normed spaces and
  $\mathbb{R}^d$ ($d \ge 1$), with a counterexample on $\ell_\infty^2$.
- `IsometryEmbedding`, `IsometryEmbedding.id`, `IsometryEmbedding.comp`, `toIsometryEmbedding`,
  `IsExtensionOperator`, `evalEquiv`, `existsUnique_isExtensionOperator`,
  `IsometryEmbedding.extensionOp`, `IsometryEmbedding.extensionOp_spec`,
  `IsometryEmbedding.extensionOp_eq`, `IsometryEmbedding.injective_extensionOp`,
  `evalMap_extensionOp`, `extensionOp_eq_evalEquiv_symm`, `extensionOp_id`, `extensionOp_comp`:
  bundled isometric embeddings and the functorial extension operator on automorphism groups.

## Source correspondence

- Nowhere-dense spheres & bisectors (`main.tex` lines 556–563): `bisector`,
  `exists_dense_stronglyRigid_countable`, `isNowhereDense_sphere`, `isNowhereDense_bisector`,
  `exists_dense_stronglyRigid_countable_strictConvex`,
  `exists_dense_stronglyRigid_countable_euclideanSpace`.
- Extension operator (`main.tex` lines 567–607):
  `IsometryEmbedding`, `IsExtensionOperator`, `IsExtensionOperator.injective`,
  `existsUnique_isExtensionOperator`, `IsometryEmbedding.extensionOp`, `evalMap_extensionOp`,
  `extensionOp_eq_evalEquiv_symm`, `extensionOp_id`, `extensionOp_comp`.

## Formalization Notes

- Scope note (`main.tex` line 562): the source lists "a Banach space" among spaces where spheres
  and bisectors are nowhere dense. Spheres in nontrivial real normed spaces
  (`isNowhereDense_sphere`) and bisectors of distinct points in strictly convex real normed spaces
  (`isNowhereDense_bisector`) are nowhere dense—covering all nontrivial separable strictly convex
  real normed or Banach spaces (`exists_dense_stronglyRigid_countable_strictConvex`) and
  `EuclideanSpace ℝ (Fin d)` for `1 ≤ d` (`exists_dense_stronglyRigid_countable_euclideanSpace`)—but
  general separable Banach spaces such as $\ell_\infty^2 = \mathrm{Fin}\;2 \to \mathbb{R}$ can
  have bisectors with nonempty interior (`not_isNowhereDense_bisector_fin_two`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Bisectors and dense strongly rigid countable subspaces -/

section Bisector

/-- The metric bisector $\{x \in X \mid d(a, x) = d(x, b)\}$ of two points $a, b$ in a
pseudometric space $X$. -/
def bisector {X : Type*} [PseudoMetricSpace X] (a b : X) : Set X := {x | dist a x = dist x b}

/-- Definitional expansion of `bisector`. -/
theorem bisector_def {X : Type*} [PseudoMetricSpace X] (a b : X) :
    bisector a b = {x | dist a x = dist x b} := rfl

@[simp, grind =] theorem mem_bisector {X : Type*} [PseudoMetricSpace X] {a b x : X} :
    x ∈ bisector a b ↔ dist a x = dist x b := Iff.rfl

/-- Every metric bisector is closed. -/
theorem isClosed_bisector {X : Type*} [PseudoMetricSpace X] (a b : X) : IsClosed (bisector a b) :=
  isClosed_eq (continuous_const.dist continuous_id) (continuous_id.dist continuous_const)

/-- The metric bisector is symmetric in its two endpoints. -/
theorem bisector_symm {X : Type*} [PseudoMetricSpace X] (a b : X) :
    bisector a b = bisector b a := by ext x; simp [dist_comm, eq_comm]

end Bisector

section StronglyRigidConstruction

private def rigidPrefixCond {X : Type*} [MetricSpace X] (U : ℕ → Set X) {n : ℕ}
    (f : Fin n → X) : Prop :=
  Function.Injective f ∧ (∀ i : Fin n, f i ∈ U i.1) ∧
    ∀ i j k l : Fin n, i ≠ j → k ≠ l → dist (f i) (f j) = dist (f k) (f l) →
      ({(i : ℕ), (j : ℕ)} : Set ℕ) = {(k : ℕ), (l : ℕ)}

private lemma exists_mem_open_sdiff_isNowhereDense {X : Type*} [TopologicalSpace X]
    {U F : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hF : IsNowhereDense F) :
    (U \ F).Nonempty := by
  by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have hU_sub : U ⊆ interior (closure F) := interior_maximal (h_empty.trans subset_closure) hU_open
  rw [hF, Set.subset_empty_iff] at hU_sub; exact hU_ne.ne_empty hU_sub

private def snocFun {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) (p : Fin (n + 1)) : X :=
  if h : p.1 < n then f ⟨p.1, h⟩ else x

private lemma snocFun_lt {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) {p : Fin (n + 1)}
    (h : p.1 < n) : snocFun f x p = f ⟨p.1, h⟩ := by simp [snocFun, h]

private lemma snocFun_ge {X : Type*} {n : ℕ} (f : Fin n → X) (x : X) {p : Fin (n + 1)}
    (h : ¬ p.1 < n) : snocFun f x p = x := by simp [snocFun, h]

private lemma rigidPrefix_last_pair {X : Type*} [MetricSpace X] {n : ℕ} {f : Fin n → X} {x : X}
    (hx_not2 : ∀ i j k : Fin n, dist x (f k) ≠ dist (f i) (f j))
    (hx_not3 : ∀ i j : Fin n, i ≠ j → dist x (f i) ≠ dist x (f j))
    (i : Fin n) {r s : Fin (n + 1)} (hrs : r ≠ s)
    (hd : dist x (f i) = dist (snocFun f x r) (snocFun f x s)) :
    ({n, (i : ℕ)} : Set ℕ) = {(r : ℕ), (s : ℕ)} := by
  by_cases hr : r.1 < n <;> by_cases hs : s.1 < n
  · rw [snocFun_lt f x hr, snocFun_lt f x hs] at hd; exact absurd hd (hx_not2 _ _ i)
  · rw [snocFun_lt f x hr, snocFun_ge f x hs, dist_comm (f ⟨r.1, hr⟩) x] at hd
    by_cases hir : i = ⟨r.1, hr⟩
    · have hrs_eq : (s : ℕ) = n := by omega
      rw [hir, hrs_eq, Set.pair_comm]
    · exact absurd hd (hx_not3 i ⟨r.1, hr⟩ hir)
  · rw [snocFun_ge f x hr, snocFun_lt f x hs] at hd
    by_cases his : i = ⟨s.1, hs⟩
    · have hrr_eq : (r : ℕ) = n := by omega
      rw [his, hrr_eq]
    · exact absurd hd (hx_not3 i ⟨s.1, hs⟩ his)
  · exact absurd (Fin.ext (by omega : r.1 = s.1)) hrs

private lemma rigidPrefix_rigid {X : Type*} [MetricSpace X] {n : ℕ} {f : Fin n → X} {x : X}
    (hf_rigid : ∀ i j k l : Fin n, i ≠ j → k ≠ l → dist (f i) (f j) = dist (f k) (f l) →
      ({(i : ℕ), (j : ℕ)} : Set ℕ) = {(k : ℕ), (l : ℕ)})
    (hx_not2 : ∀ i j k : Fin n, dist x (f k) ≠ dist (f i) (f j))
    (hx_not3 : ∀ i j : Fin n, i ≠ j → dist x (f i) ≠ dist x (f j))
    {p q r s : Fin (n + 1)} (hpq : p ≠ q) (hrs : r ≠ s)
    (hd : dist (snocFun f x p) (snocFun f x q) = dist (snocFun f x r) (snocFun f x s)) :
    ({(p : ℕ), (q : ℕ)} : Set ℕ) = {(r : ℕ), (s : ℕ)} := by
  by_cases hp : p.1 < n <;> by_cases hq : q.1 < n
  · by_cases hr : r.1 < n <;> by_cases hs : s.1 < n
    · rw [snocFun_lt f x hp, snocFun_lt f x hq, snocFun_lt f x hr, snocFun_lt f x hs] at hd
      exact hf_rigid ⟨p.1, hp⟩ ⟨q.1, hq⟩ ⟨r.1, hr⟩ ⟨s.1, hs⟩
        (fun h ↦ hpq (Fin.ext (Fin.mk.inj h))) (fun h ↦ hrs (Fin.ext (Fin.mk.inj h))) hd
    · rw [snocFun_lt f x hr, snocFun_ge f x hs, dist_comm (f ⟨r.1, hr⟩) x] at hd
      have hsn : (s : ℕ) = n := by omega
      rw [hsn, Set.pair_comm (r : ℕ)]
      exact (rigidPrefix_last_pair hx_not2 hx_not3 ⟨r.1, hr⟩ hpq hd.symm).symm
    · rw [snocFun_ge f x hr, snocFun_lt f x hs] at hd
      have hrn : (r : ℕ) = n := by omega
      rw [hrn]; exact (rigidPrefix_last_pair hx_not2 hx_not3 ⟨s.1, hs⟩ hpq hd.symm).symm
    · exact absurd (Fin.ext (by omega : r.1 = s.1)) hrs
  · rw [snocFun_lt f x hp, snocFun_ge f x hq, dist_comm (f ⟨p.1, hp⟩) x] at hd
    have hqn : (q : ℕ) = n := by omega
    rw [hqn, Set.pair_comm (p : ℕ)]; exact rigidPrefix_last_pair hx_not2 hx_not3 ⟨p.1, hp⟩ hrs hd
  · rw [snocFun_ge f x hp, snocFun_lt f x hq] at hd
    have hpn : (p : ℕ) = n := by omega
    rw [hpn]; exact rigidPrefix_last_pair hx_not2 hx_not3 ⟨q.1, hq⟩ hrs hd
  · exact absurd (Fin.ext (by omega : p.1 = q.1)) hpq

private lemma exists_rigidPrefix_ext {X : Type*} [MetricSpace X]
    (hsphere : ∀ (a : X) (r : ℝ), IsNowhereDense (Metric.sphere a r))
    (hbis : ∀ a b : X, a ≠ b → IsNowhereDense (bisector a b))
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {n : ℕ} {f : Fin n → X} (hf_inj : Function.Injective f) :
    ∃ x ∈ U, (∀ i : Fin n, x ≠ f i) ∧ (∀ i j k : Fin n, dist x (f k) ≠ dist (f i) (f j)) ∧
      (∀ i j : Fin n, i ≠ j → dist x (f i) ≠ dist x (f j)) := by
  have hF₁ : IsNowhereDense (⋃ i : Fin n, Metric.sphere (f i) 0) :=
    IsNowhereDense.iUnion fun i ↦ hsphere (f i) 0
  have hF₂ : IsNowhereDense
      (⋃ p : Fin n × Fin n × Fin n, Metric.sphere (f p.1) (dist (f p.2.1) (f p.2.2))) :=
    IsNowhereDense.iUnion fun p ↦ hsphere (f p.1) (dist (f p.2.1) (f p.2.2))
  have hF₃ : IsNowhereDense
      (⋃ p : {q : Fin n × Fin n // q.1 ≠ q.2}, bisector (f p.1.1) (f p.1.2)) :=
    IsNowhereDense.iUnion fun p ↦ hbis (f p.1.1) (f p.1.2) (hf_inj.ne p.2)
  obtain ⟨x, hxU, hxF⟩ :=
    exists_mem_open_sdiff_isNowhereDense hU_open hU_ne ((hF₁.union hF₂).union hF₃)
  refine ⟨x, hxU,
    fun i hxi ↦ hxF (Or.inl (Or.inl (Set.mem_iUnion.mpr
      ⟨i, Metric.mem_sphere.mpr (by rw [hxi, dist_self])⟩))),
    fun i j k hd ↦ hxF (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(k, i, j), Metric.mem_sphere.mpr hd⟩))),
    fun i j hij hd ↦ hxF (Or.inr (Set.mem_iUnion.mpr
      ⟨⟨(i, j), hij⟩, mem_bisector.mpr (by rw [dist_comm, hd])⟩))⟩

private lemma extend_rigidPrefix {X : Type*} [MetricSpace X]
    (hsphere : ∀ (a : X) (r : ℝ), IsNowhereDense (Metric.sphere a r))
    (hbis : ∀ a b : X, a ≠ b → IsNowhereDense (bisector a b))
    (U : ℕ → Set X) (hU_open : ∀ n, IsOpen (U n)) (hU_ne : ∀ n, (U n).Nonempty)
    {n : ℕ} (f : Fin n → X) (hf : rigidPrefixCond U f) :
    ∃ x : X, rigidPrefixCond U (snocFun f x) := by
  rcases hf with ⟨hf_inj, hf_mem, hf_rigid⟩
  obtain ⟨x, hxU, hx_not1, hx_not2, hx_not3⟩ :=
    exists_rigidPrefix_ext hsphere hbis (hU_open n) (hU_ne n) hf_inj
  refine ⟨x, ?_, ?_, fun _ _ _ _ hpq hrs hd ↦ rigidPrefix_rigid hf_rigid hx_not2 hx_not3 hpq hrs hd⟩
  · intro p q hpq
    by_cases hp : p.1 < n <;> by_cases hq : q.1 < n
    · rw [snocFun_lt f x hp, snocFun_lt f x hq] at hpq; exact Fin.ext (Fin.mk.inj (hf_inj hpq))
    · rw [snocFun_lt f x hp, snocFun_ge f x hq] at hpq; exact absurd hpq.symm (hx_not1 _)
    · rw [snocFun_ge f x hp, snocFun_lt f x hq] at hpq; exact absurd hpq (hx_not1 _)
    · exact Fin.ext (by omega)
  · intro p
    by_cases hp : p.1 < n
    · rw [snocFun_lt f x hp]; exact hf_mem ⟨p.1, hp⟩
    · rw [snocFun_ge f x hp]; have hpn : (p : ℕ) = n := by omega
      rw [hpn]; exact hxU

private noncomputable def rigidPrefixSeq {X : Type*} [MetricSpace X]
    (hsphere : ∀ (a : X) (r : ℝ), IsNowhereDense (Metric.sphere a r))
    (hbis : ∀ a b : X, a ≠ b → IsNowhereDense (bisector a b))
    (U : ℕ → Set X) (hU_open : ∀ n, IsOpen (U n)) (hU_ne : ∀ n, (U n).Nonempty) :
    ∀ n : ℕ, {f : Fin n → X // rigidPrefixCond U f}
  | 0 => ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | n + 1 =>
    let prev := rigidPrefixSeq hsphere hbis U hU_open hU_ne n
    let h_ext := extend_rigidPrefix hsphere hbis U hU_open hU_ne prev.1 prev.2
    ⟨snocFun prev.1 h_ext.choose, h_ext.choose_spec⟩

private lemma rigidPrefixSeq_cast {X : Type*} [MetricSpace X]
    (hsphere : ∀ (a : X) (r : ℝ), IsNowhereDense (Metric.sphere a r))
    (hbis : ∀ a b : X, a ≠ b → IsNowhereDense (bisector a b))
    (U : ℕ → Set X) (hU_open : ∀ n, IsOpen (U n)) (hU_ne : ∀ n, (U n).Nonempty)
    {n m k : ℕ} (hk : k < n) (hnm : n ≤ m) :
    (rigidPrefixSeq hsphere hbis U hU_open hU_ne m).1 ⟨k, lt_of_lt_of_le hk hnm⟩ =
      (rigidPrefixSeq hsphere hbis U hU_open hU_ne n).1 ⟨k, hk⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hkm : k < m := lt_of_lt_of_le hk (Nat.le_of_lt_succ hlt)
      change snocFun (rigidPrefixSeq hsphere hbis U hU_open hU_ne m).1 _ ⟨k, _⟩ = _
      rw [snocFun_lt _ _ hkm]; exact ih (Nat.le_of_lt_succ hlt)

/-- In any separable nonempty metric space where every sphere and every bisector of distinct
points is nowhere dense, there exists a dense countable strongly rigid (hence isosceles-free)
sequence `A : ℕ → X`. -/
theorem exists_dense_stronglyRigid_countable {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    (hsphere : ∀ (a : X) (r : ℝ), IsNowhereDense (Metric.sphere a r))
    (hbis : ∀ a b : X, a ≠ b → IsNowhereDense (bisector a b)) :
    ∃ A : ℕ → X, Function.Injective A ∧ Dense (Set.range A) ∧ IsIsoscelesFree (Set.range A) ∧
      ∀ i j k l : ℕ, i ≠ j → k ≠ l → dist (A i) (A j) = dist (A k) (A l) →
        ({i, j} : Set ℕ) = {k, l} := by
  let u := TopologicalSpace.denseSeq X; have hu := TopologicalSpace.denseRange_denseSeq X
  let U : ℕ → Set X := fun n ↦ Metric.ball (u (Nat.unpair n).1) (1 / ((Nat.unpair n).2 + 1 : ℝ))
  let seq := rigidPrefixSeq hsphere hbis U (fun _ ↦ Metric.isOpen_ball)
    (fun n ↦ ⟨u (Nat.unpair n).1, Metric.mem_ball_self (by positivity)⟩)
  let A : ℕ → X := fun n ↦ (seq (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  have hA_eq : ∀ {N n : ℕ} (hn : n < N), A n = (seq N).1 ⟨n, hn⟩ := fun {N n} hn ↦
    (rigidPrefixSeq_cast hsphere hbis U _ _ (Nat.lt_succ_self n) hn).symm
  have h_rigid : ∀ i j k l : ℕ, i ≠ j → k ≠ l → dist (A i) (A j) = dist (A k) (A l) →
      ({i, j} : Set ℕ) = {k, l} := fun i j k l hij hkl hd ↦ by
    let N := max (max i j) (max k l) + 1
    have hi : i < N := by omega
    have hj : j < N := by omega
    have hk : k < N := by omega
    have hl : l < N := by omega
    rw [hA_eq hi, hA_eq hj, hA_eq hk, hA_eq hl] at hd
    exact (seq N).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
      (fun h ↦ hij (congrArg Fin.val h)) (fun h ↦ hkl (congrArg Fin.val h)) hd
  have h_inj : Function.Injective A := fun i j h ↦ by
    let N := max i j + 1; rw [hA_eq (by omega : i < N), hA_eq (by omega : j < N)] at h
    exact congrArg Fin.val ((seq N).2.1 h)
  have h_dense : Dense (Set.range A) := by
    rw [Metric.dense_iff]; intro x r hr
    obtain ⟨k, hk⟩ := hu.exists_dist_lt x (half_pos hr)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
    let n := Nat.pair k m; refine ⟨A n, ?_, ⟨n, rfl⟩⟩
    have hAn : dist (A n) (u k) < 1 / (m + 1 : ℝ) := by
      simpa [A, U, n, Nat.unpair_pair] using (seq (n + 1)).2.2.1 ⟨n, Nat.lt_succ_self n⟩
    rw [Metric.mem_ball]
    calc dist (A n) x ≤ dist (A n) (u k) + dist (u k) x := dist_triangle _ _ _
      _ < 1 / (m + 1 : ℝ) + r / 2 := by rw [dist_comm (u k) x]; exact add_lt_add hAn hk
      _ < r / 2 + r / 2 := by gcongr
      _ = r := add_halves r
  have h_iso : IsIsoscelesFree (Set.range A) := ⟨fun {x y z} hd ↦ by
    rcases x with ⟨_, i, rfl⟩; rcases y with ⟨_, j, rfl⟩; rcases z with ⟨_, k, rfl⟩
    by_cases hij : i = j
    · subst hij; change dist (A i) (A i) = dist (A i) (A k) at hd
      rw [dist_self, eq_comm, dist_eq_zero] at hd; exact Subtype.ext hd
    · by_cases hik : i = k
      · subst hik; change dist (A i) (A j) = dist (A i) (A i) at hd
        rw [dist_self, dist_eq_zero] at hd; exact Subtype.ext hd.symm
      · have hj_mem : j ∈ ({i, k} : Set ℕ) := by
          rw [← h_rigid i j i k hij hik hd]; exact Set.mem_insert_of_mem i (Set.mem_singleton j)
        rcases hj_mem with hji | hjk
        · exact absurd hji.symm hij
        · rw [Set.mem_singleton_iff] at hjk; subst hjk; rfl⟩
  exact ⟨A, h_inj, h_dense, h_iso, h_rigid⟩

/-- Every sphere in a nontrivial real normed space is nowhere dense. -/
theorem isNowhereDense_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (a : E) (r : ℝ) : IsNowhereDense (Metric.sphere a r) :=
  Metric.isClosed_sphere.isNowhereDense_iff.mpr (interior_sphere' a r)

/-- Every metric bisector of distinct points in a strictly convex real normed space is nowhere
dense. -/
theorem isNowhereDense_bisector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {a b : E} (hab : a ≠ b) : IsNowhereDense (bisector a b) := by
  rw [(isClosed_bisector a b).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_mem : dist a x = dist x b := interior_subset hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  have hax_pos : 0 < dist a x := dist_pos.mpr fun h ↦ hab (by
    rw [h, dist_self, eq_comm, dist_eq_zero] at hx_mem; exact h.trans hx_mem)
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * dist a x))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_mul_lt : t * dist a x < ε := by
    calc t * dist a x ≤ (ε / (2 * dist a x)) * dist a x :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hax_pos.le
      _ = ε / 2 := by field_simp [hax_pos.ne']
      _ < ε := by linarith
  let y : E := AffineMap.lineMap x a t
  have hxy : dist x y = t * dist x b := by
    dsimp only [y]
    rw [dist_left_lineMap, Real.norm_of_nonneg ht_pos.le, dist_comm x a, hx_mem]
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_comm, hxy, ← hx_mem]; exact ht_mul_lt
  have hy_mem : dist a y = dist y b := hball hy_ball
  have hay : dist a y = (1 - t) * dist x b := by
    dsimp only [y]
    rw [dist_right_lineMap, Real.norm_of_nonneg (by linarith), dist_comm x a, hx_mem]
  have hy_eq : y = AffineMap.lineMap x b t :=
    eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hxy (hy_mem.symm.trans hay)
  have hline : AffineMap.lineMap x a t = AffineMap.lineMap x b t := hy_eq
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hline
  exact hab (smul_right_injective E ht_pos.ne' (add_left_cancel hline))

/-- Every nontrivial separable strictly convex real normed space contains a dense countable
strongly rigid (hence isosceles-free) sequence `A : ℕ → E`. -/
theorem exists_dense_stronglyRigid_countable_strictConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    ∃ A : ℕ → E, Function.Injective A ∧ Dense (Set.range A) ∧ IsIsoscelesFree (Set.range A) ∧
      ∀ i j k l : ℕ, i ≠ j → k ≠ l → dist (A i) (A j) = dist (A k) (A l) →
        ({i, j} : Set ℕ) = {k, l} :=
  exists_dense_stronglyRigid_countable isNowhereDense_sphere
    (fun _ _ hab ↦ isNowhereDense_bisector hab)

/-- Real Euclidean space $\mathbb{R}^d$ ($d \ge 1$) contains a dense countable strongly rigid
(hence isosceles-free) subspace. -/
theorem exists_dense_stronglyRigid_countable_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : ℕ → EuclideanSpace ℝ (Fin d),
      Function.Injective A ∧ Dense (Set.range A) ∧ IsIsoscelesFree (Set.range A) ∧
      ∀ i j k l : ℕ, i ≠ j → k ≠ l → dist (A i) (A j) = dist (A k) (A l) →
        ({i, j} : Set ℕ) = {k, l} := by
  have h_nontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), 0, fun h ↦
    by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at h0⟩⟩
  exact exists_dense_stronglyRigid_countable_strictConvex

/-- In the Banach space `Fin 2 → ℝ` ($\ell_\infty^2$), the bisector of two distinct points can
have nonempty interior and thus fail to be nowhere dense. -/
theorem not_isNowhereDense_bisector_fin_two :
    ¬ IsNowhereDense (bisector (![1, 1] : Fin 2 → ℝ) ![1, -1]) := by
  have hball : Metric.ball (![4, 0] : Fin 2 → ℝ) 1 ⊆
      bisector (![1, 1] : Fin 2 → ℝ) ![1, -1] := by
    intro x hx; rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have hx0 : |x 0 - 4| < 1 := by simpa [Real.dist_eq] using hx 0
    have hx1 : |x 1 - 0| < 1 := by simpa [Real.dist_eq] using hx 1
    rw [abs_lt] at hx0 hx1
    have h_eq : ∀ s : ℝ, |s| = 1 → dist (1 : ℝ) (x 0) = x 0 - 1 ∧
        dist s (x 1) ≤ x 0 - 1 := fun s hs ↦ by
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : 1 - x 0 < 0), abs_le]
      rcases abs_eq zero_le_one |>.mp hs with rfl | rfl <;>
        exact ⟨by ring, by constructor <;> linarith⟩
    have h_dist : ∀ u : Fin 2 → ℝ, u 0 = 1 → |u 1| = 1 → dist u x = x 0 - 1 := fun u hu0 hu1 ↦
      le_antisymm ((dist_pi_le_iff (by linarith)).mpr fun i ↦ by
        fin_cases i
        · change dist (u 0) (x 0) ≤ x 0 - 1; rw [hu0]; exact (h_eq (u 1) hu1).1.le
        · change dist (u 1) (x 1) ≤ x 0 - 1; exact (h_eq (u 1) hu1).2)
        (by simpa [hu0, (h_eq (u 1) hu1).1] using dist_le_pi_dist u x 0)
    rw [mem_bisector, dist_comm x,
      h_dist ![1, 1] rfl (by norm_num), h_dist ![1, -1] rfl (by norm_num)]
  intro hnd
  have hsub : Metric.ball (![4, 0] : Fin 2 → ℝ) 1 ⊆
      interior (closure (bisector (![1, 1] : Fin 2 → ℝ) ![1, -1])) :=
    interior_maximal (hball.trans subset_closure) Metric.isOpen_ball
  rw [hnd, Set.subset_empty_iff] at hsub
  have hmem : (![4, 0] : Fin 2 → ℝ) ∈ Metric.ball (![4, 0] : Fin 2 → ℝ) 1 :=
    Metric.mem_ball_self zero_lt_one
  rw [hsub] at hmem; exact hmem

end StronglyRigidConstruction

/-! ### Isometric embeddings and extension operators -/

section IsometryEmbedding

/-- Bundled isometric embedding between pseudometric spaces $X$ and $Y$. -/
@[ext]
structure IsometryEmbedding (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] where
  /-- Underlying function of an isometric embedding. -/
  toFun : X → Y
  /-- Proof that `toFun` preserves distances. -/
  isometry_toFun : Isometry toFun

instance {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    FunLike (IsometryEmbedding X Y) X Y where
  coe := IsometryEmbedding.toFun; coe_injective f g h := by cases f; cases g; congr

instance {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    IsometryClass (IsometryEmbedding X Y) X Y where isometry := IsometryEmbedding.isometry_toFun

namespace IsometryEmbedding

/-- The identity isometric embedding on a pseudometric space. -/
protected def id (X : Type*) [PseudoMetricSpace X] : IsometryEmbedding X X := ⟨id, isometry_id⟩

@[simp] theorem id_apply {X : Type*} [PseudoMetricSpace X] (x : X) :
    IsometryEmbedding.id X x = x := rfl

section PseudoMetric
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

@[simp] theorem coe_mk (f : X → Y) (hf : Isometry f) : ⇑(mk f hf) = f := rfl

/-- The underlying map of a `IsometryEmbedding` is an isometry. -/
protected theorem isometry (f : IsometryEmbedding X Y) : Isometry f := f.isometry_toFun

/-- Every `IsometryEmbedding` preserves pairwise distances. -/
protected theorem dist_eq (f : IsometryEmbedding X Y) (x₁ x₂ : X) :
    dist (f x₁) (f x₂) = dist x₁ x₂ := f.isometry.dist_eq x₁ x₂

/-- Composition of isometric embeddings. -/
def comp (g : IsometryEmbedding Y Z) (f : IsometryEmbedding X Y) : IsometryEmbedding X Z :=
  ⟨g ∘ f, g.isometry.comp f.isometry⟩

@[simp] theorem comp_apply (g : IsometryEmbedding Y Z) (f : IsometryEmbedding X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end PseudoMetric

/-- Every `IsometryEmbedding` from a metric space is injective. -/
protected theorem injective {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (f : IsometryEmbedding X Y) : Function.Injective f := f.isometry.injective

end IsometryEmbedding

/-- Converts an isometric bijection `X ≃ᵢ Y` into a bundled `IsometryEmbedding X Y`. -/
def toIsometryEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : IsometryEmbedding X Y := ⟨e, e.isometry⟩

@[simp] theorem coe_toIsometryEmbedding {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (x : X) : (toIsometryEmbedding e) x = e x := rfl

end IsometryEmbedding

section ExtensionOperator

/-- A group homomorphism `extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y)` is an extension operator along an
isometric embedding `e : IsometryEmbedding X Y` if `extOp f (e x) = e (f x)` for all `f, x`. -/
def IsExtensionOperator {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : IsometryEmbedding X Y) (extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y)) : Prop :=
  ∀ f : X ≃ᵢ X, ∀ x : X, extOp f (e x) = e (f x)

/-- Definitional expansion of `IsExtensionOperator`. -/
theorem isExtensionOperator_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : IsometryEmbedding X Y) (extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y)) :
    IsExtensionOperator e extOp = (∀ f : X ≃ᵢ X, ∀ x : X, extOp f (e x) = e (f x)) := rfl

/-- Every extension operator along an isometric embedding from a metric space is injective. -/
theorem IsExtensionOperator.injective {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {e : IsometryEmbedding X Y} {extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y)}
    (h : IsExtensionOperator e extOp) : Function.Injective extOp := fun f g hfg ↦ by
  ext x; exact e.injective ((h f x).symm.trans ((DFunLike.congr_fun hfg (e x)).trans (h g x)))

/-- In a $1$-homogeneous isosceles-free metric space $Y$, the evaluation map `evalMap b`
at any point $b \in Y$ is a bijection `(Y ≃ᵢ Y) ≃ Y`. -/
noncomputable def evalEquiv {Y : Type*} [MetricSpace Y] [IsIsoscelesFree Y]
    (hY : IsHomogeneousOfDegree Y 1) (b : Y) : (Y ≃ᵢ Y) ≃ Y :=
  Equiv.ofBijective (evalMap b)
    ((homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨hY, inferInstance⟩ b).2)

@[simp, grind =] theorem evalEquiv_apply {Y : Type*} [MetricSpace Y] [IsIsoscelesFree Y]
    (hY : IsHomogeneousOfDegree Y 1) (b : Y) (g : Y ≃ᵢ Y) : evalEquiv hY b g = g b := rfl

@[simp, grind =] theorem evalEquiv_symm_apply_self {Y : Type*} [MetricSpace Y] [IsIsoscelesFree Y]
    (hY : IsHomogeneousOfDegree Y 1) (b y : Y) : (evalEquiv hY b).symm y b = y :=
  (evalEquiv hY b).apply_symm_apply y

/-- Every isometric embedding of a metric space $X$ into a $1$-homogeneous isosceles-free metric
space $Y$ admits a unique extension operator `(X ≃ᵢ X) →* (Y ≃ᵢ Y)`. -/
theorem existsUnique_isExtensionOperator {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (hY : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) :
    ∃! extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y), IsExtensionOperator e extOp := by
  have huniq : ∀ op₁ op₂ : (X ≃ᵢ X) →* (Y ≃ᵢ Y),
      IsExtensionOperator e op₁ → IsExtensionOperator e op₂ → op₁ = op₂ := fun op₁ op₂ h₁ h₂ ↦ by
    ext f y
    by_cases hne : Nonempty X
    · obtain ⟨a⟩ := hne
      rw [IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
        (op₁ f).isometry (op₂ f).isometry (x := e a) ((h₁ f a).trans (h₂ f a).symm)))]
    · rw [show f = 1 from IsometryEquiv.ext fun x ↦ False.elim (hne ⟨x⟩), map_one, map_one]
  by_cases hne : Nonempty X
  · obtain ⟨a⟩ := hne
    let phi : (X ≃ᵢ X) → (Y ≃ᵢ Y) := fun f ↦ (evalEquiv hY (e a)).symm (e (f a))
    have hphi_ext : ∀ f : X ≃ᵢ X, ∀ x : X, phi f (e x) = e (f x) := fun f x ↦
      congrFun (IsIsoscelesFree.isometry_eq_of_eq_at ((phi f).isometry.comp e.isometry)
        (e.isometry.comp f.isometry) (x := a) (evalEquiv_symm_apply_self hY (e a) (e (f a)))) x
    let extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y) :=
      { toFun := phi
        map_one' := IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
          (phi 1).isometry (1 : Y ≃ᵢ Y).isometry (x := e a) (by simpa using hphi_ext 1 a)))
        map_mul' := fun f g ↦ IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
          (phi (f * g)).isometry (phi f * phi g).isometry (x := e a) (by
            rw [hphi_ext (f * g) a, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
              hphi_ext g a, hphi_ext f (g a)]))) }
    exact ⟨extOp, hphi_ext, fun op' hop' ↦ huniq op' extOp hop' hphi_ext⟩
  · exact ⟨{ toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ (mul_one 1).symm },
      fun _ x ↦ False.elim (hne ⟨x⟩), fun op' hop' ↦
        huniq op' _ hop' fun _ x ↦ False.elim (hne ⟨x⟩)⟩

/-- The unique extension operator `(X ≃ᵢ X) →* (Y ≃ᵢ Y)` along an isometric embedding `e` of
a metric space $X$ into a $1$-homogeneous isosceles-free space $Y$. -/
noncomputable def IsometryEmbedding.extensionOp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (e : IsometryEmbedding X Y)
    (hY : IsHomogeneousOfDegree Y 1) : (X ≃ᵢ X) →* (Y ≃ᵢ Y) :=
  (existsUnique_isExtensionOperator hY e).choose

/-- The operator `e.extensionOp hY` satisfies `IsExtensionOperator e`. -/
theorem IsometryEmbedding.extensionOp_spec {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (e : IsometryEmbedding X Y)
    (hY : IsHomogeneousOfDegree Y 1) : IsExtensionOperator e (e.extensionOp hY) :=
  (existsUnique_isExtensionOperator hY e).choose_spec.1

/-- Any extension operator along `e` equals `e.extensionOp hY`. -/
theorem IsometryEmbedding.extensionOp_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (e : IsometryEmbedding X Y)
    (hY : IsHomogeneousOfDegree Y 1) (extOp : (X ≃ᵢ X) →* (Y ≃ᵢ Y))
    (h : IsExtensionOperator e extOp) : extOp = e.extensionOp hY :=
  (existsUnique_isExtensionOperator hY e).choose_spec.2 extOp h

@[simp, grind =] theorem IsometryEmbedding.extensionOp_apply {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [IsIsoscelesFree Y] (e : IsometryEmbedding X Y)
    (hY : IsHomogeneousOfDegree Y 1) (f : X ≃ᵢ X) (x : X) :
    e.extensionOp hY f (e x) = e (f x) := e.extensionOp_spec hY f x

/-- The extension operator `e.extensionOp hY` is an injective group homomorphism. -/
theorem IsometryEmbedding.injective_extensionOp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (e : IsometryEmbedding X Y)
    (hY : IsHomogeneousOfDegree Y 1) : Function.Injective (e.extensionOp hY) :=
  (e.extensionOp_spec hY).injective

/-- For any basepoint $a \in X$, evaluation at $e(a)$ intertwines `e.extensionOp hY` with `e`:
$E_{e(a)}(e_*(f)) = e(E_a(f))$. -/
theorem evalMap_extensionOp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (hY : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) (a : X) (f : X ≃ᵢ X) :
    evalMap (e a) (e.extensionOp hY f) = e (evalMap a f) := by simp

/-- Pointwise formula $e_*(f) = E_{e(a)}^{-1}(e(E_a(f)))$ for any basepoint $a \in X$. -/
theorem extensionOp_eq_evalEquiv_symm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] (hY : IsHomogeneousOfDegree Y 1)
    (e : IsometryEmbedding X Y) (a : X) (f : X ≃ᵢ X) :
    e.extensionOp hY f = (evalEquiv hY (e a)).symm (e (evalMap a f)) :=
  (evalEquiv hY (e a)).eq_symm_apply.mpr (evalMap_extensionOp hY e a f)

/-- Functoriality on identity embeddings: `((IsometryEmbedding.id X).extensionOp hX) = id`. -/
theorem extensionOp_id {X : Type*} [MetricSpace X] [IsIsoscelesFree X]
    (hX : IsHomogeneousOfDegree X 1) :
    (IsometryEmbedding.id X).extensionOp hX = MonoidHom.id (X ≃ᵢ X) :=
  ((IsometryEmbedding.id X).extensionOp_eq hX (MonoidHom.id (X ≃ᵢ X)) fun _ _ ↦ rfl).symm

/-- Functoriality on compositions of isometric embeddings: $(j \circ i)_* = j_* \circ i_*$. -/
theorem extensionOp_comp {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [IsIsoscelesFree Y] [IsIsoscelesFree Z]
    (hY : IsHomogeneousOfDegree Y 1) (hZ : IsHomogeneousOfDegree Z 1)
    (i : IsometryEmbedding X Y) (j : IsometryEmbedding Y Z) :
    (j.comp i).extensionOp hZ = (j.extensionOp hZ).comp (i.extensionOp hY) :=
  ((j.comp i).extensionOp_eq hZ ((j.extensionOp hZ).comp (i.extensionOp hY)) fun _ _ ↦ by
    simp).symm

end ExtensionOperator

end Papers.arxiv_2305_03163
