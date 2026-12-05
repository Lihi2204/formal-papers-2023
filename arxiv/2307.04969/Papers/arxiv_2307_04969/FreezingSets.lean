module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2307_04969.DigitalImages

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.Ring

/-!
# Freezing Sets in Digital Images

This module formalizes Section 3 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital
Topology, 7* (`arXiv:2307.04969`), covering freezing sets in digital images, invariance under
digital isomorphisms, coordinate-monotonicity along $c_u$-adjacent edges, retracts and reduction
points, digital boundaries, minimal freezing sets of digital $n$-boxes, and coordinate
projections of freezing sets in normal products.

## Main declarations

- `Papers.arxiv_2307_04969.IsFreezingSet`: definition of a freezing set $A \subseteq X$ for a
  digital image $(X, \kappa)$ (Definition 3.1).
- `Papers.arxiv_2307_04969.IsFreezingSet.image_of_iso`: preservation of freezing sets under
  digital isomorphisms (Section 3.1, Theorem 5.3 of `\cite{BxFPsets2}`).
- `Papers.arxiv_2307_04969.proj_gt_of_cuGraph_adj_of_gt`,
  `Papers.arxiv_2307_04969.proj_lt_of_cuGraph_adj_of_lt`,
  `Papers.arxiv_2307_04969.almu_thm25_le_counterexample`: strict coordinate displacement
  propagation along $c_u$-adjacent points (Section 3.2, Lemma 5.5 of `\cite{BxFPsets2}`) and a
  counterexample showing non-strict inequalities fail.
- `Papers.arxiv_2307_04969.IsDigitalRetract`, `Papers.arxiv_2307_04969.IsReductionPoint`,
  `Papers.arxiv_2307_04969.not_isFreezingSet_of_ssubset_retract`,
  `Papers.arxiv_2307_04969.mem_freezingSet_of_isReductionPoint`,
  `Papers.arxiv_2307_04969.almu_thm26_i_counterexample`: proper retracts contain no freezing
  sets and reduction points belong to every freezing set (Section 3.3, Theorem 5.6 and
  Corollary 5.7 of `\cite{BxFPsets2}`).
- `Papers.arxiv_2307_04969.digitalBoundary`,
  `Papers.arxiv_2307_04969.isFreezingSet_of_superset`,
  `Papers.arxiv_2307_04969.subset_fix_of_boundary_subset_fix`: digital boundary $Bd(X)$ and
  interior fixed-point propagation from $Bd(A) \subseteq \mathrm{Fix}(f)$ (Section 3.4,
  Proposition 5.12 of `\cite{BxFPsets2}`).
- `Papers.arxiv_2307_04969.IsMinimalFreezingSet`,
  `Papers.arxiv_2307_04969.isMinimalFreezingSet_boundary_box`: minimality of $Bd(X)$ for a
  digital box $X = \prod_{i=1}^n [0, m_i]_{\mathbb{Z}}$ with $m_i > 1$ (Section 3.5,
  Theorem 5.17 of `\cite{BxFPsets2}`).
- `Papers.arxiv_2307_04969.normalProductGraph`,
  `Papers.arxiv_2307_04969.isFreezingSet_proj_of_normalProduct`: normal product adjacency
  $NP_v(\kappa_1, \ldots, \kappa_v)$ and freezing-set projection (Section 3.6, Theorem 5.18 of
  `\cite{BxFPsets2}`).

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Section 3):
  - Definition 3.1 (`\label{freezeDef}`, lines 421–431): `IsFreezingSet`.
  - Section 3.1 (lines 452–475): `IsFreezingSet.image_of_iso`.
  - Section 3.2 (lines 476–519): `proj_gt_of_cuGraph_adj_of_gt`,
    `proj_lt_of_cuGraph_adj_of_lt`, `almu_thm25_le_counterexample`.
  - Section 3.3 (lines 520–557): `IsDigitalRetract`, `IsReductionPoint`,
    `not_isFreezingSet_of_ssubset_retract`, `mem_freezingSet_of_isReductionPoint`,
    `almu_thm26_i_counterexample`.
  - Section 3.4 (lines 558–592): `digitalBoundary`, `isFreezingSet_of_superset`,
    `subset_fix_of_boundary_subset_fix`.
  - Section 3.5 (lines 593–613): `IsMinimalFreezingSet`,
    `isMinimalFreezingSet_boundary_box`.
  - Section 3.6 (lines 614–645): `normalProductGraph`,
    `isFreezingSet_proj_of_normalProduct`.

## Formalization Notes

None in Section 3 (the text critiques errors in `\cite{AlmuEtAl}` and states the corrected
theorems from `\cite{BxFPsets2}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section FreezingDefinition

variable {X : Type*} (G : SimpleGraph X)

/-- A subset $A \subseteq X$ is a *freezing set* for $(X, \kappa)$ (Definition 3.1) if every
$\kappa$-continuous map $g : X \to X$ with
$A \subseteq \mathrm{Fix}(g)$ satisfies $g = \mathrm{id}_X$. -/
def IsFreezingSet (A : Set X) : Prop :=
  ∀ g : X → X, IsDigitallyContinuous G G g → A ⊆ digitalFixedPoints g → g = id

/-- Definitional unfolding of `IsFreezingSet`. -/
lemma isFreezingSet_def (A : Set X) :
    IsFreezingSet G A =
      (∀ g : X → X, IsDigitallyContinuous G G g → A ⊆ digitalFixedPoints g → g = id) := rfl

/-- The whole vertex set $X$ is always a freezing set for $(X, \kappa)$. -/
lemma isFreezingSet_univ : IsFreezingSet G Set.univ := by
  intro g _ hfix
  ext x
  exact hfix (Set.mem_univ x)

/-- Any superset of a freezing set is a freezing set (Section 3.4, lines 578–579). -/
theorem isFreezingSet_of_superset {A B : Set X} (hA : IsFreezingSet G A) (hAB : A ⊆ B) :
    IsFreezingSet G B :=
  fun g hg hfix ↦ hA g hg (hAB.trans hfix)

/-- Section 3.1 (Theorem 5.3 of `\cite{BxFPsets2}`): If $A$ is a freezing set for $(X, \kappa)$
and $F : (X, \kappa) \simeq_g (Y, \lambda)$ is a digital isomorphism, then $F(A)$ is a freezing
set for $(Y, \lambda)$. -/
theorem IsFreezingSet.image_of_iso {Y : Type*} {H : SimpleGraph Y} {A : Set X}
    (hA : IsFreezingSet G A) (F : G ≃g H) :
    IsFreezingSet H (F '' A) := by
  intro g hg hfix
  let g' : X → X := fun x ↦ F.symm (g (F x))
  have hg' : IsDigitallyContinuous G G g' := by
    rw [isDigitallyContinuous_iff] at hg ⊢
    intro x y hadj
    rcases hg (F x) (F y) (F.map_rel_iff.mpr hadj) with h | h
    · exact Or.inl (F.symm.map_rel_iff.mpr h)
    · exact Or.inr (congrArg F.symm h)
  have hfix' : A ⊆ digitalFixedPoints g' := by
    intro a ha
    have hfa : g (F a) = F a := hfix ⟨a, ha, rfl⟩
    simp [g', hfa]
  have hid' : g' = id := hA g' hg' hfix'
  ext y
  have hy := congrFun hid' (F.symm y)
  have hy' := congrArg F hy
  simpa [g'] using hy'

end FreezingDefinition

section CoordinateMonotonicity

/-- Section 3.2 (Lemma 5.5(1) of `\cite{BxFPsets2}`): Let $(X, c_u) \subset \mathbb{Z}^n$,
$q \leftrightarrow_{c_u} q'$ in $X$, and $f \in C(X, c_u)$. If $p_i(f(q)) > p_i(q) > p_i(q')$,
then $p_i(f(q')) > p_i(q')$. -/
theorem proj_gt_of_cuGraph_adj_of_gt {n u : ℕ} {X : Set (Fin n → ℤ)}
    {q q' : X} (hadj : ((cuGraph n u).induce X).Adj q q')
    {f : X → X}
    (hf : IsDigitallyContinuous ((cuGraph n u).induce X) ((cuGraph n u).induce X) f)
    (i : Fin n) (h1 : coordProj i (f q).1 > coordProj i q.1)
    (h2 : coordProj i q.1 > coordProj i q'.1) :
    coordProj i (f q').1 > coordProj i q'.1 := by
  rw [isDigitallyContinuous_iff] at hf
  have hq_diff : |q.1 i - q'.1 i| ≤ 1 := abs_sub_le_one_of_cuGraph_adj hadj i
  have hfq_diff : |(f q).1 i - (f q').1 i| ≤ 1 := by
    rcases hf q q' hadj with h | h
    · exact abs_sub_le_one_of_cuGraph_adj h i
    · simp [h]
  rw [abs_le] at hq_diff hfq_diff
  simp only [coordProj_apply] at h1 h2 ⊢
  omega

/-- Section 3.2 (Lemma 5.5(2) of `\cite{BxFPsets2}`): Let $(X, c_u) \subset \mathbb{Z}^n$,
$q \leftrightarrow_{c_u} q'$ in $X$, and $f \in C(X, c_u)$. If $p_i(f(q)) < p_i(q) < p_i(q')$,
then $p_i(f(q')) < p_i(q')$. -/
theorem proj_lt_of_cuGraph_adj_of_lt {n u : ℕ} {X : Set (Fin n → ℤ)}
    {q q' : X} (hadj : ((cuGraph n u).induce X).Adj q q')
    {f : X → X}
    (hf : IsDigitallyContinuous ((cuGraph n u).induce X) ((cuGraph n u).induce X) f)
    (i : Fin n) (h1 : coordProj i (f q).1 < coordProj i q.1)
    (h2 : coordProj i q.1 < coordProj i q'.1) :
    coordProj i (f q').1 < coordProj i q'.1 := by
  rw [isDigitallyContinuous_iff] at hf
  have hq_diff : |q.1 i - q'.1 i| ≤ 1 := abs_sub_le_one_of_cuGraph_adj hadj i
  have hfq_diff : |(f q).1 i - (f q').1 i| ≤ 1 := by
    rcases hf q q' hadj with h | h
    · exact abs_sub_le_one_of_cuGraph_adj h i
    · simp [h]
  rw [abs_le] at hq_diff hfq_diff
  simp only [coordProj_apply] at h1 h2 ⊢
  omega

/-- Counterexample confirming Section 3.2 (lines 493–498): replacing strict inequalities `>` by
non-strict inequalities `≥` in Lemma 5.5(1) fails on $X = \{0, 1\} \subset \mathbb{Z}^1$ with
$c_1$-adjacency and the identity map $f = \mathrm{id}_X$. -/
theorem almu_thm25_le_counterexample :
    let X : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1}
    ∃ (q q' : X) (f : X → X),
      ((cuGraph 1 1).induce X).Adj q q' ∧
      IsDigitallyContinuous ((cuGraph 1 1).induce X) ((cuGraph 1 1).induce X) f ∧
      coordProj 0 (f q).1 ≥ coordProj 0 q.1 ∧
      coordProj 0 q.1 ≥ coordProj 0 q'.1 ∧
      ¬ coordProj 0 (f q').1 > coordProj 0 q'.1 := by
  intro X
  let q₀ : X := ⟨fun _ ↦ 0, by simp [X]⟩
  let q₁ : X := ⟨fun _ ↦ 1, by simp [X]⟩
  refine ⟨q₁, q₀, id, ?_, isDigitallyContinuous_id _, ?_, ?_, ?_⟩
  · rw [SimpleGraph.comap_adj, cuGraph_one_one_adj_iff]
    simp only [q₀, q₁]
    decide
  · simp [q₁]
  · simp [q₀, q₁]
  · simp [q₀]

end CoordinateMonotonicity

section RetractsAndReductionPoints

variable {X : Type*} (G : SimpleGraph X)

/-- A subset $X' \subseteq X$ is a *$\kappa$-retract* of $(X, \kappa)$ if there exists a
$\kappa$-continuous map $r : X \to X$ with $r(X) \subseteq X'$ and $r|_{X'} = \mathrm{id}_{X'}$. -/
def IsDigitalRetract (X' : Set X) : Prop :=
  ∃ r : X → X, IsDigitallyContinuous G G r ∧ (∀ x ∈ X', r x = x) ∧ ∀ x : X, r x ∈ X'

/-- Definitional unfolding of `IsDigitalRetract`. -/
lemma isDigitalRetract_def (X' : Set X) :
    IsDigitalRetract G X' =
      (∃ r : X → X, IsDigitallyContinuous G G r ∧ (∀ x ∈ X', r x = x) ∧ ∀ x : X, r x ∈ X') :=
  rfl

/-- A point $x \in X$ is a *reduction point* of $(X, \kappa)$ (Section 3.3) if $X \setminus \{x\}$
is a $\kappa$-retract of $X$. -/
def IsReductionPoint (x : X) : Prop :=
  IsDigitalRetract G (Set.univ \ {x})

/-- Definitional unfolding of `IsReductionPoint`. -/
lemma isReductionPoint_def (x : X) :
    IsReductionPoint G x = IsDigitalRetract G (Set.univ \ {x}) := rfl

/-- Any vertex $x \in X$ whose open neighborhood is dominated by an adjacent vertex $y \ne x$
is a reduction point of $(X, \kappa)$. -/
lemma IsReductionPoint.of_dominated_neighbor {x y : X} (hyx : y ≠ x) (hadj : G.Adj x y)
    (hdom : ∀ z : X, z ≠ y → G.Adj x z → G.Adj y z) :
    IsReductionPoint G x := by
  classical
  refine ⟨fun z ↦ if z = x then y else z, ?_, ?_, ?_⟩
  · rw [isDigitallyContinuous_iff]
    intro a b hab
    by_cases hax : a = x <;> by_cases hbx : b = x
    · subst hax hbx; exact Or.inr rfl
    · subst hax
      by_cases hby : b = y
      · subst hby; simp
      · simp only [↓reduceIte, hbx]
        exact Or.inl (hdom b hby hab)
    · subst hbx
      by_cases hay : a = y
      · subst hay; simp
      · simp only [hax, ↓reduceIte]
        exact Or.inl (hdom a hay hab.symm).symm
    · simp only [hax, hbx, ↓reduceIte]
      exact Or.inl hab
  · intro z hz
    have hzx : z ≠ x := by simpa using hz
    simp [hzx]
  · intro z
    by_cases hzx : z = x <;> simp [hzx, hyx]

/-- Section 3.3 (Theorem 5.6 of `\cite{BxFPsets2}`): If $X'$ is a proper subset of $X$ that is
a $\kappa$-retract of $X$, then $X'$ does not contain a freezing set for $(X, \kappa)$. -/
theorem not_isFreezingSet_of_ssubset_retract {X' A : Set X}
    (hprop : X' ⊂ Set.univ) (hret : IsDigitalRetract G X') (hAX' : A ⊆ X') :
    ¬ IsFreezingSet G A := by
  intro hA
  obtain ⟨r, hr_cont, hr_fix, hr_range⟩ := hret
  have hfix : A ⊆ digitalFixedPoints r := fun a ha ↦ hr_fix a (hAX' ha)
  have hrid : r = id := hA r hr_cont hfix
  have hex : ∃ x₀ : X, x₀ ∉ X' := by
    by_contra h
    push Not at h
    exact hprop.ne (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hr_eq : r x₀ = x₀ := congrFun hrid x₀
  exact hx₀ (hr_eq ▸ hr_range x₀)

/-- Section 3.3 (Corollary 5.7 of `\cite{BxFPsets2}`): If $x$ is a reduction point of $(X, \kappa)$
and $A$ is a freezing set for $(X, \kappa)$, then $x \in A$. -/
theorem mem_freezingSet_of_isReductionPoint {x : X} (hx : IsReductionPoint G x)
    {A : Set X} (hA : IsFreezingSet G A) : x ∈ A := by
  by_contra hxA
  have hsub : A ⊆ Set.univ \ {x} := fun a ha ↦ ⟨Set.mem_univ a, fun hax ↦ hxA (hax ▸ ha)⟩
  have hprop : Set.univ \ ({x} : Set X) ⊂ Set.univ := by
    refine ⟨Set.subset_univ _, fun heq ↦ ?_⟩
    have hx_mem : x ∈ Set.univ \ ({x} : Set X) := heq (Set.mem_univ x)
    exact hx_mem.2 rfl
  exact not_isFreezingSet_of_ssubset_retract G hprop hx hsub hA

/-- Counterexample confirming Section 3.3 (lines 535–537): a non-proper retract $A = U$ does
have a freezing set (namely $U$ itself), refuting Theorem 2.6(i) of `\cite{AlmuEtAl}` without
properness. -/
theorem almu_thm26_i_counterexample :
    IsDigitalRetract G Set.univ ∧ IsFreezingSet G Set.univ :=
  ⟨⟨id, isDigitallyContinuous_id G, fun _ _ ↦ rfl, fun _ ↦ Set.mem_univ _⟩,
    isFreezingSet_univ G⟩

end RetractsAndReductionPoints

section DigitalBoundary

/-- The digital boundary $Bd(X) = \{x \in X \mid \exists y \in \mathbb{Z}^n \setminus X,\
y \leftrightarrow_{c_1} x\}$ of a subset $X \subseteq \mathbb{Z}^n$ (Section 3.4, line 561). -/
def digitalBoundary {n : ℕ} (X : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {x ∈ X | ∃ y ∉ X, (cuGraph n 1).Adj y x}

/-- Definitional unfolding of `digitalBoundary`. -/
lemma mem_digitalBoundary_iff {n : ℕ} (X : Set (Fin n → ℤ)) (x : Fin n → ℤ) :
    x ∈ digitalBoundary X ↔ x ∈ X ∧ ∃ y ∉ X, (cuGraph n 1).Adj y x := Iff.rfl

private lemma stepVec_cuGraph_one_adj {n : ℕ} (a : Fin n → ℤ) (i : Fin n) (d : ℤ) :
    (cuGraph n 1).Adj (Function.update a i (d + 1)) (Function.update a i d) := by
  rw [cuGraph_adj_iff_abs_le_one]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun h i
    simp at this
  · intro j
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, add_sub_cancel_left]; decide
    · simp [hji]
  · have hsub :
        (Finset.univ.filter fun j : Fin n ↦
          |Function.update a i (d + 1) j - Function.update a i d j| = 1) ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hji : j = i
      · simp [hji]
      · simp [hji] at hj
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Section 3.4 (Proposition 5.12 of `\cite{BxFPsets2}`): Let $X \subset \mathbb{Z}^n$ be finite,
$1 \le u \le n$, $A \subseteq X$, and $f \in C(X, c_u)$. If $Bd(A) \subseteq \mathrm{Fix}(f)$,
then $A \subseteq \mathrm{Fix}(f)$. -/
theorem subset_fix_of_boundary_subset_fix {n u : ℕ} (hu : 1 ≤ u) {X : Set (Fin n → ℤ)}
    (hX : X.Finite) {A : Set (Fin n → ℤ)} (hAX : A ⊆ X) {f : X → X}
    (hf : IsDigitallyContinuous ((cuGraph n u).induce X) ((cuGraph n u).induce X) f)
    (hbd : ∀ b ∈ digitalBoundary A, ∃ hb : b ∈ X, f ⟨b, hb⟩ = ⟨b, hb⟩) :
    ∀ a ∈ A, ∃ ha : a ∈ X, f ⟨a, ha⟩ = ⟨a, ha⟩ := by
  classical
  have hA_fin : A.Finite := hX.subset hAX
  intro a haA
  refine ⟨hAX haA, Subtype.ext (funext fun i ↦ ?_)⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case `(f ⟨a, hAX haA⟩).1 i < a i`: walk in the `+e_i` direction until exiting `A`.
    let S : Set ℤ := (fun x : Fin n → ℤ ↦ x i) '' A
    have hS_fin : S.Finite := hA_fin.image _
    have hS_bdd : BddAbove S := hS_fin.bddAbove
    let M : ℤ := sSup S
    have hle_M : ∀ x ∈ A, x i ≤ M := fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩
    let step : ℕ → Fin n → ℤ := fun t ↦ Function.update a i (a i + (t : ℤ))
    have hex_out : ∃ t : ℕ, step (t + 1) ∉ A := by
      refine ⟨(M - a i).toNat, fun hmem ↦ ?_⟩
      have h1 := hle_M _ hmem
      simp only [step, Function.update_self, Nat.cast_add, Nat.cast_one] at h1
      omega
    let t₀ : ℕ := Nat.find hex_out
    have ht₀_out : step (t₀ + 1) ∉ A := Nat.find_spec hex_out
    have ht₀_in : ∀ s : ℕ, s ≤ t₀ → step s ∈ A := by
      intro s hs
      induction s with
      | zero => simpa [step] using haA
      | succ s ih =>
        by_contra hnot
        have hlt_find : t₀ ≤ s := Nat.find_min' hex_out hnot
        omega
    have hbd_mem : step t₀ ∈ digitalBoundary A := by
      refine ⟨ht₀_in t₀ le_rfl, step (t₀ + 1), ht₀_out, ?_⟩
      simpa [step, add_assoc] using stepVec_cuGraph_one_adj a i (a i + (t₀ : ℤ))
    obtain ⟨hbX, hfb⟩ := hbd _ hbd_mem
    have hprop : ∀ s : ℕ, (hs : s ≤ t₀) →
        (f ⟨step s, hAX (ht₀_in s hs)⟩).1 i < (step s) i := by
      intro s
      induction s with
      | zero =>
        intro _
        have hstep0 : (⟨step 0, hAX (ht₀_in 0 (Nat.zero_le t₀))⟩ : X) = ⟨a, hAX haA⟩ := by
          ext; simp [step]
        simpa [hstep0, step] using hlt
      | succ s ih =>
        intro hs
        have hs' : s ≤ t₀ := Nat.le_of_succ_le hs
        have hprev := ih hs'
        have hadj1 : (cuGraph n 1).Adj (step s) (step (s + 1)) := by
          have := (stepVec_cuGraph_one_adj a i (a i + (s : ℤ))).symm
          simpa [step, add_assoc] using this
        have hadju : ((cuGraph n u).induce X).Adj
            ⟨step s, hAX (ht₀_in s hs')⟩ ⟨step (s + 1), hAX (ht₀_in (s + 1) hs)⟩ :=
          cuGraph_le_of_le hu hadj1
        have h2 : coordProj i (step s) < coordProj i (step (s + 1)) := by
          simp only [coordProj_apply, step, Function.update_self]
          omega
        exact proj_lt_of_cuGraph_adj_of_lt hadju hf i hprev h2
    have hcontra := hprop t₀ le_rfl
    have hfix_val : (f ⟨step t₀, hAX (ht₀_in t₀ le_rfl)⟩).1 i = (step t₀) i :=
      congrArg (fun z : X ↦ z.1 i) hfb
    omega
  · -- Case `(f ⟨a, hAX haA⟩).1 i > a i`: walk in the `-e_i` direction until exiting `A`.
    let S : Set ℤ := (fun x : Fin n → ℤ ↦ x i) '' A
    have hS_fin : S.Finite := hA_fin.image _
    have hS_bdd : BddBelow S := hS_fin.bddBelow
    let m : ℤ := sInf S
    have hge_m : ∀ x ∈ A, m ≤ x i := fun x hx ↦ csInf_le hS_bdd ⟨x, hx, rfl⟩
    let step : ℕ → Fin n → ℤ := fun t ↦ Function.update a i (a i - (t : ℤ))
    have hex_out : ∃ t : ℕ, step (t + 1) ∉ A := by
      refine ⟨(a i - m).toNat, fun hmem ↦ ?_⟩
      have h1 := hge_m _ hmem
      simp only [step, Function.update_self, Nat.cast_add, Nat.cast_one] at h1
      omega
    let t₀ : ℕ := Nat.find hex_out
    have ht₀_out : step (t₀ + 1) ∉ A := Nat.find_spec hex_out
    have ht₀_in : ∀ s : ℕ, s ≤ t₀ → step s ∈ A := by
      intro s hs
      induction s with
      | zero => simpa [step] using haA
      | succ s ih =>
        by_contra hnot
        have hlt_find : t₀ ≤ s := Nat.find_min' hex_out hnot
        omega
    have hbd_mem : step t₀ ∈ digitalBoundary A := by
      refine ⟨ht₀_in t₀ le_rfl, step (t₀ + 1), ht₀_out, ?_⟩
      have hrew : a i - (t₀ : ℤ) = (a i - ((t₀ + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      have hstep_eq : step t₀ = Function.update a i ((a i - ((t₀ + 1 : ℕ) : ℤ)) + 1) := by
        simp [step, hrew]
      rw [hstep_eq]
      exact (stepVec_cuGraph_one_adj a i (a i - ((t₀ + 1 : ℕ) : ℤ))).symm
    obtain ⟨hbX, hfb⟩ := hbd _ hbd_mem
    have hprop : ∀ s : ℕ, (hs : s ≤ t₀) →
        (f ⟨step s, hAX (ht₀_in s hs)⟩).1 i > (step s) i := by
      intro s
      induction s with
      | zero =>
        intro _
        have hstep0 : (⟨step 0, hAX (ht₀_in 0 (Nat.zero_le t₀))⟩ : X) = ⟨a, hAX haA⟩ := by
          ext; simp [step]
        simpa [hstep0, step] using hgt
      | succ s ih =>
        intro hs
        have hs' : s ≤ t₀ := Nat.le_of_succ_le hs
        have hprev := ih hs'
        have hadj1 : (cuGraph n 1).Adj (step s) (step (s + 1)) := by
          have hrew : a i - (s : ℤ) = (a i - ((s + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
          have hstep_eq : step s = Function.update a i ((a i - ((s + 1 : ℕ) : ℤ)) + 1) := by
            simp [step, hrew]
          rw [hstep_eq]
          exact stepVec_cuGraph_one_adj a i (a i - ((s + 1 : ℕ) : ℤ))
        have hadju : ((cuGraph n u).induce X).Adj
            ⟨step s, hAX (ht₀_in s hs')⟩ ⟨step (s + 1), hAX (ht₀_in (s + 1) hs)⟩ :=
          cuGraph_le_of_le hu hadj1
        have h2 : coordProj i (step s) > coordProj i (step (s + 1)) := by
          simp only [coordProj_apply, step, Function.update_self]
          omega
        exact proj_gt_of_cuGraph_adj_of_gt hadju hf i hprev h2
    have hcontra := hprop t₀ le_rfl
    have hfix_val : (f ⟨step t₀, hAX (ht₀_in t₀ le_rfl)⟩).1 i = (step t₀) i :=
      congrArg (fun z : X ↦ z.1 i) hfb
    omega

end DigitalBoundary

section MinimalBoxFreezingSet

/-- A subset $A \subseteq X$ is a *minimal freezing set* for $(X, \kappa)$ (Section 3.5) if $A$
is a freezing set for $(X, \kappa)$ and no proper subset $B \subset A$ is a freezing set for
$(X, \kappa)$. -/
def IsMinimalFreezingSet {X : Type*} (G : SimpleGraph X) (A : Set X) : Prop :=
  IsFreezingSet G A ∧ ∀ B : Set X, B ⊂ A → ¬ IsFreezingSet G B

/-- Definitional unfolding of `IsMinimalFreezingSet`. -/
lemma isMinimalFreezingSet_def {X : Type*} (G : SimpleGraph X) (A : Set X) :
    IsMinimalFreezingSet G A =
      (IsFreezingSet G A ∧ ∀ B : Set X, B ⊂ A → ¬ IsFreezingSet G B) := rfl

/-- Section 3.5 (Theorem 5.17 of `\cite{BxFPsets2}`): Let $X = \prod_{i=1}^n [0, m_i]_{\mathbb{Z}}
\subset \mathbb{Z}^n$, where $m_i > 1$ for all $i$. Then $Bd(X)$ is a minimal freezing set for
$(X, c_n)$. -/
theorem isMinimalFreezingSet_boundary_box {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i : Fin n, 1 < m i) :
    let X : Set (Fin n → ℤ) := {x | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ (m i : ℤ)}
    IsMinimalFreezingSet ((cuGraph n n).induce X) {x : X | x.1 ∈ digitalBoundary X} := by
  intro X
  have hX_fin : X.Finite := by
    refine (Finset.Icc (0 : Fin n → ℤ) (fun i ↦ (m i : ℤ))).finite_toSet.subset ?_
    intro x hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩
  refine ⟨?_, ?_⟩
  · -- `Bd(X)` is a freezing set for `(X, c_n)` by Proposition 5.12 (`A = X`).
    by_cases hn : n = 0
    · subst hn
      intro g _ _
      ext x i
      exact Fin.elim0 i
    · have hun : 1 ≤ n := Nat.pos_of_ne_zero hn
      intro g hg hfix
      ext x : 1
      have hres := subset_fix_of_boundary_subset_fix hun hX_fin (Set.Subset.rfl) hg
        (fun b hb ↦ ⟨hb.1, hfix hb⟩) x.1 x.2
      exact hres.2
  · -- No proper subset `B ⊂ Bd(X)` is a freezing set.
    intro B hB hB_freeze
    obtain ⟨b, hb_bd, hb_notB⟩ : ∃ b : X, b.1 ∈ digitalBoundary X ∧ b ∉ B := by
      by_contra h
      push Not at h
      exact hB.ne (Set.Subset.antisymm hB.1 h)
    -- Construct the interior point `b'` obtained by shifting boundary coordinates inward by 1.
    let b' : Fin n → ℤ := fun i ↦
      if b.1 i = 0 then 1
      else if b.1 i = (m i : ℤ) then (m i : ℤ) - 1
      else b.1 i
    have hb'_interior : ∀ i : Fin n, 0 < b' i ∧ b' i < (m i : ℤ) := by
      intro i
      have hmi : 1 < m i := hm i
      have hbi := b.2 i
      dsimp only [b']
      split_ifs with h0 hm_eq <;> omega
    have hb'_mem : b' ∈ X := fun i ↦ ⟨(hb'_interior i).1.le, (hb'_interior i).2.le⟩
    have hb'_not_bd : b' ∉ digitalBoundary X := by
      rintro ⟨_, y, hyX, hadj⟩
      apply hyX
      intro i
      have hdiff : |y i - b' i| ≤ 1 := abs_sub_le_one_of_cuGraph_adj hadj i
      rw [abs_le] at hdiff
      have hint := hb'_interior i
      omega
    have hbb'_ne : b ≠ ⟨b', hb'_mem⟩ := by
      intro h
      have hval : b.1 = b' := congrArg Subtype.val h
      exact hb'_not_bd (hval ▸ hb_bd)
    have hbb'_adj : ((cuGraph n n).induce X).Adj b ⟨b', hb'_mem⟩ := by
      rw [SimpleGraph.comap_adj, cuGraph_adj_iff_abs_le_one]
      refine ⟨fun h ↦ hbb'_ne (Subtype.ext h), fun i ↦ ?_, (Finset.card_le_univ _).trans (by simp)⟩
      change |b.1 i - b' i| ≤ 1
      dsimp only [b']
      split_ifs with h0 hm_eq
      · simp only [h0, zero_sub, abs_neg]; decide
      · rw [abs_le]; omega
      · simp
    have hdom : ∀ v : X, v ≠ ⟨b', hb'_mem⟩ → ((cuGraph n n).induce X).Adj b v →
        ((cuGraph n n).induce X).Adj ⟨b', hb'_mem⟩ v := by
      intro v hv_ne hadj
      rw [SimpleGraph.comap_adj, cuGraph_adj_iff_abs_le_one]
      refine ⟨fun h ↦ hv_ne (Subtype.ext h.symm), fun i ↦ ?_,
        (Finset.card_le_univ _).trans (by simp)⟩
      have hbv : |b.1 i - v.1 i| ≤ 1 := abs_sub_le_one_of_cuGraph_adj hadj i
      rw [abs_le] at hbv
      have hv_bounds := v.2 i
      change |b' i - v.1 i| ≤ 1
      dsimp only [b']
      split_ifs with h0 hm_eq <;> rw [abs_le] <;> omega
    have hred : IsReductionPoint ((cuGraph n n).induce X) b :=
      IsReductionPoint.of_dominated_neighbor _ hbb'_ne.symm hbb'_adj hdom
    exact hb_notB (mem_freezingSet_of_isReductionPoint _ hred hB_freeze)

end MinimalBoxFreezingSet

section NormalProduct

/-- The normal product adjacency $NP_v(\kappa_1, \ldots, \kappa_v)$ on $\prod_{i=1}^v X_i$
(Section 3.6): distinct tuples $x \ne y$ are adjacent iff for every coordinate $i$,
$x_i \leftrightarroweq_{\kappa_i} y_i$. -/
def normalProductGraph {v : ℕ} {Z : Fin v → Type*} (G : ∀ i : Fin v, SimpleGraph (Z i)) :
    SimpleGraph (∀ i : Fin v, Z i) where
  Adj x y := x ≠ y ∧ ∀ i : Fin v, AdjOrEq (G i) (x i) (y i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ (h.2 i).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `normalProductGraph`. -/
lemma normalProductGraph_adj_iff {v : ℕ} {Z : Fin v → Type*}
    (G : ∀ i : Fin v, SimpleGraph (Z i)) (x y : ∀ i : Fin v, Z i) :
    (normalProductGraph G).Adj x y ↔ x ≠ y ∧ ∀ i : Fin v, AdjOrEq (G i) (x i) (y i) :=
  Iff.rfl

/-- Section 3.6 (Theorem 5.18 of `\cite{BxFPsets2}`): Let $(X_i, \kappa_i)$ be digital images
for $i \in \{1, \ldots, v\}$ and $X = \prod_{i=1}^v X_i$. If $A \subseteq X$ is a freezing set
for $(X, NP_v(\kappa_1, \ldots, \kappa_v))$, then for each $j$, $p_j(A)$ is a freezing set
for $(X_j, \kappa_j)$. -/
theorem isFreezingSet_proj_of_normalProduct {v : ℕ} {Z : Fin v → Type*}
    [∀ i : Fin v, Nonempty (Z i)]
    (G : ∀ i : Fin v, SimpleGraph (Z i)) {A : Set (∀ i : Fin v, Z i)}
    (hA : IsFreezingSet (normalProductGraph G) A) (j : Fin v) :
    IsFreezingSet (G j) (coordProj j '' A) := by
  intro gj hgj hfix
  classical
  let g : (∀ i : Fin v, Z i) → (∀ i : Fin v, Z i) :=
    fun x i ↦ if hij : i = j then hij ▸ gj (x j) else x i
  have hg_cont : IsDigitallyContinuous (normalProductGraph G) (normalProductGraph G) g := by
    rw [isDigitallyContinuous_iff] at hgj ⊢
    intro x y hadj
    by_cases hxy : g x = g y
    · exact Or.inr hxy
    · refine Or.inl ⟨hxy, fun i ↦ ?_⟩
      dsimp only [g]
      split_ifs with hij
      · subst hij
        rcases hadj.2 i with h | h
        · exact hgj (x i) (y i) h
        · exact Or.inr (congrArg gj h)
      · exact hadj.2 i
  have hA_fix : A ⊆ digitalFixedPoints g := by
    intro a ha
    have hja : gj (a j) = a j := hfix ⟨a, ha, rfl⟩
    funext i
    dsimp only [g]
    split_ifs with hij
    · subst hij
      exact hja
    · rfl
  have hgid : g = id := hA g hg_cont hA_fix
  ext z
  let x₀ : ∀ i : Fin v, Z i := fun i ↦ if hij : i = j then hij ▸ z else Classical.arbitrary (Z i)
  have hx₀j : x₀ j = z := by simp [x₀]
  have hz := congrFun (congrFun hgid x₀) j
  simpa [g, hx₀j] using hz

end NormalProduct

end Papers.arxiv_2307_04969
