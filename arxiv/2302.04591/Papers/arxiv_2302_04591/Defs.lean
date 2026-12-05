module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zacharie Ales, Sourour Elloumi, "Compact
   MILP formulations for the $p$-center problem", arXiv:2302.04591,
   https://arxiv.org/abs/2302.04591, DOI: https://doi.org/10.1007/978-3-319-96151-4_2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.Real

/-!
# Core Definitions and Classical MILP Formulations for the $p$-Center Problem

Defines finite $p$-center instances, the combinatorial minimax radius objective, the sorted
distinct distance sequence $D^0 < D^1 < \dots < D^K$, and the classical mixed-integer linear
programming formulations $(P_1)$, $(P_2)$, $(P_3)$, and $(P_4)$ along with their linear
programming relaxations.

## Main declarations

* `PCenterInstance`: finite client set, candidate facility set, distance matrix, and budget $p$.
* `optRadius`: combinatorial optimal $p$-center radius
  $\min_{1 \le |S| \le p} \max_i \min_{j \in S} d_{ij}$.
* `sortedDist`: strictly increasing enumeration $D^0 < D^1 < \dots < D^K$ of distinct distances.
* `IsFeasibleP1`, `IsFeasibleP1LP`, `optValP1`, `optValP1LP`: classical formulation $(P_1)$ and LP.
* `IsFeasibleP2`, `IsFeasibleP2LP`, `optValP2`, `optValP2LP`: formulation $(P_2)$ and LP.
* `IsFeasibleP3`, `IsFeasibleP3LP`, `IsFeasibleP4`, `IsFeasibleP4LP`: formulations $(P_3), (P_4)$.
-/

namespace Papers.arxiv_2302_04591

@[expose] public section

/-! ### Combinatorial $p$-center problem -/

/-- A finite instance of the discrete $p$-center problem with client index type `ι`,
candidate facility site type `κ`, pairwise distances `dist`, and maximum center count `p`. -/
@[ext]
structure PCenterInstance (ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- Distance $d_{ij}$ between client $i$ and candidate facility site $j$. -/
  dist : ι → κ → ℝ
  /-- Maximum number $p$ of facilities that may be opened. -/
  p : ℕ

section Combinatorial

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A subset `S : Finset κ` of open facilities is valid when $1 \le |S| \le p$. -/
def IsValidFacilitySet (I : PCenterInstance ι κ) (S : Finset κ) : Prop :=
  1 ≤ S.card ∧ S.card ≤ I.p

@[simp]
lemma isValidFacilitySet_iff (I : PCenterInstance ι κ) (S : Finset κ) :
    IsValidFacilitySet I S ↔ 1 ≤ S.card ∧ S.card ≤ I.p :=
  Iff.rfl

/-- Distance from client `i` to its closest open facility in a nonempty set `S`. -/
def clientDist (I : PCenterInstance ι κ) (S : Finset κ) (hS : S.Nonempty) (i : ι) : ℝ :=
  S.inf' hS (I.dist i)

/-- Radius $\max_{i \in \mathcal{N}} \min_{j \in S} d_{ij}$ of a nonempty facility selection `S`. -/
def radius (I : PCenterInstance ι κ) (S : Finset κ) [Nonempty ι] (hS : S.Nonempty) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (clientDist I S hS)

/-- The set of radii achieved by all valid facility subsets $S \subseteq \mathcal{M}$ with
$1 \le |S| \le p$. -/
def feasibleRadii (I : PCenterInstance ι κ) [Nonempty ι] : Set ℝ :=
  {r | ∃ (S : Finset κ) (hS : S.Nonempty), S.card ≤ I.p ∧ radius I S hS = r}

/-- Optimal combinatorial $p$-center radius $v^*(P)$. -/
noncomputable def optRadius (I : PCenterInstance ι κ) [Nonempty ι] : ℝ :=
  sInf (feasibleRadii I)

lemma clientDist_mem_range (I : PCenterInstance ι κ) (S : Finset κ) (hS : S.Nonempty) (i : ι) :
    clientDist I S hS i ∈ Set.range (Function.uncurry I.dist) := by
  obtain ⟨j, _, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
  exact ⟨(i, j), hmin.symm⟩

lemma radius_mem_range (I : PCenterInstance ι κ) (S : Finset κ) [Nonempty ι] (hS : S.Nonempty) :
    radius I S hS ∈ Set.range (Function.uncurry I.dist) := by
  obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (clientDist I S hS)
  rw [radius, hmax]
  exact clientDist_mem_range I S hS i

lemma feasibleRadii_finite (I : PCenterInstance ι κ) [Nonempty ι] :
    (feasibleRadii I).Finite := by
  refine (Set.finite_range (Function.uncurry I.dist)).subset ?_
  rintro r ⟨S, hS, _, rfl⟩
  exact radius_mem_range I S hS

lemma feasibleRadii_nonempty (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    (feasibleRadii I).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine ⟨radius I {j₀} (Finset.singleton_nonempty j₀), {j₀},
    Finset.singleton_nonempty j₀, ?_, rfl⟩
  simpa using hp

/-- When $\mathcal{N} \neq \emptyset$, $\mathcal{M} \neq \emptyset$, and $1 \le p$, the optimal
$p$-center radius is attained by a valid facility subset $S$. -/
theorem exists_opt_facilitySet (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    ∃ (S : Finset κ) (hS : S.Nonempty), S.card ≤ I.p ∧ radius I S hS = optRadius I := by
  have hfin := feasibleRadii_finite I
  have hne := feasibleRadii_nonempty I hp
  have hmem : sInf (feasibleRadii I) ∈ feasibleRadii I := by
    let F : Finset ℝ := hfin.toFinset
    have hFne : F.Nonempty := hfin.toFinset_nonempty.mpr hne
    have hmin_mem : F.min' hFne ∈ feasibleRadii I := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
    have hmin_eq : sInf (feasibleRadii I) = F.min' hFne := by
      apply le_antisymm
      · exact csInf_le hfin.bddBelow hmin_mem
      · refine le_csInf hne fun r hr ↦ ?_
        exact Finset.min'_le F r (hfin.mem_toFinset.mpr hr)
    rwa [hmin_eq]
  exact hmem

theorem optRadius_le_radius (I : PCenterInstance ι κ) (S : Finset κ) [Nonempty ι]
    (hS : S.Nonempty) (hcard : S.card ≤ I.p) :
    optRadius I ≤ radius I S hS :=
  csInf_le (feasibleRadii_finite I).bddBelow ⟨S, hS, hcard, rfl⟩

/-! ### Sorted distinct distances $D^0 < D^1 < \dots < D^K$ -/

/-- Finset of distinct distance values $\{d_{ij} \mid i \in \mathcal{N}, j \in \mathcal{M}\}$. -/
noncomputable def distinctDistances (I : PCenterInstance ι κ) : Finset ℝ := by
  classical
  exact Finset.univ.image (Function.uncurry I.dist)

lemma mem_distinctDistances_iff (I : PCenterInstance ι κ) (r : ℝ) :
    r ∈ distinctDistances I ↔ ∃ i j, I.dist i j = r := by
  classical
  simp [distinctDistances, Function.uncurry]

lemma distinctDistances_nonempty (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    (distinctDistances I).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact ⟨I.dist i j, (mem_distinctDistances_iff I _).mpr ⟨i, j, rfl⟩⟩

/-- Number $K$ of positive distance steps, where there are $K + 1$ distinct distances
$D^0 < D^1 < \dots < D^K$. -/
noncomputable def numDistinctSteps (I : PCenterInstance ι κ) : ℕ :=
  (distinctDistances I).card - 1

lemma numDistinctSteps_add_one (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    numDistinctSteps I + 1 = (distinctDistances I).card :=
  Nat.sub_add_cancel (Finset.one_le_card.mpr (distinctDistances_nonempty I))

/-- Strictly increasing order embedding $k \mapsto D^k$ from `Fin (K + 1)` onto the distinct
distances of `I`. -/
noncomputable def sortedDist (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    Fin (numDistinctSteps I + 1) ↪o ℝ :=
  (distinctDistances I).orderEmbOfFin (numDistinctSteps_add_one I).symm

section SortedDistAPI

variable [Nonempty ι] [Nonempty κ]

lemma sortedDist_strictMono (I : PCenterInstance ι κ) :
    StrictMono (sortedDist I) :=
  (sortedDist I).strictMono

lemma sortedDist_mem (I : PCenterInstance ι κ) (k : Fin (numDistinctSteps I + 1)) :
    sortedDist I k ∈ distinctDistances I :=
  Finset.orderEmbOfFin_mem (distinctDistances I) (numDistinctSteps_add_one I).symm k

lemma exists_sortedDist_eq (I : PCenterInstance ι κ) (i : ι) (j : κ) :
    ∃ k : Fin (numDistinctSteps I + 1), sortedDist I k = I.dist i j := by
  have hmem : I.dist i j ∈ distinctDistances I :=
    (mem_distinctDistances_iff I _).mpr ⟨i, j, rfl⟩
  have hrange : Set.range (sortedDist I) = (distinctDistances I : Set ℝ) :=
    Finset.range_orderEmbOfFin (distinctDistances I) (numDistinctSteps_add_one I).symm
  have hmem' : I.dist i j ∈ Set.range (sortedDist I) := by
    rw [hrange]
    exact Finset.mem_coe.mpr hmem
  exact hmem'

lemma sortedDist_zero_le (I : PCenterInstance ι κ) (i : ι) (j : κ) :
    sortedDist I 0 ≤ I.dist i j := by
  obtain ⟨k, hk⟩ := exists_sortedDist_eq I i j
  rw [← hk]
  exact (sortedDist I).monotone (Fin.zero_le k)

lemma le_sortedDist_last (I : PCenterInstance ι κ) (i : ι) (j : κ) :
    I.dist i j ≤ sortedDist I (Fin.last (numDistinctSteps I)) := by
  obtain ⟨k, hk⟩ := exists_sortedDist_eq I i j
  rw [← hk]
  exact (sortedDist I).monotone (Fin.le_last k)

lemma optRadius_mem_range_sortedDist (I : PCenterInstance ι κ) (hp : 1 ≤ I.p) :
    optRadius I ∈ Set.range (sortedDist I) := by
  obtain ⟨S, hS, _, hrad⟩ := exists_opt_facilitySet I hp
  rw [← hrad]
  obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (clientDist I S hS)
  rw [radius, hmax]
  obtain ⟨j, _, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
  rw [clientDist, hmin]
  exact exists_sortedDist_eq I i j

lemma telescope_sortedDist (I : PCenterInstance ι κ) (m : Fin (numDistinctSteps I + 1)) :
    sortedDist I 0 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
        (sortedDist I k.succ - sortedDist I k.castSucc) =
    sortedDist I m := by
  have aux : ∀ (n : ℕ) (hn : n < numDistinctSteps I + 1),
      sortedDist I 0 +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < n),
          (sortedDist I k.succ - sortedDist I k.castSucc) =
      sortedDist I ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hemp : Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < 0) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, add_zero]
      rfl
    | succ n ih =>
      intro hn
      have hn' : n < numDistinctSteps I + 1 := Nat.lt_of_succ_lt hn
      have hnK : n < numDistinctSteps I := Nat.succ_lt_succ_iff.mp hn
      let kn : Fin (numDistinctSteps I) := ⟨n, hnK⟩
      have hsplit :
          Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < n + 1) =
          insert kn (Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < n)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kn]
        omega
      have hnotmem : kn ∉ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < n) := by
        simp [kn]
      rw [hsplit, Finset.sum_insert hnotmem, add_comm (sortedDist I kn.succ - _), ← add_assoc,
        ih hn']
      have hcast : kn.castSucc = ⟨n, hn'⟩ := rfl
      have hsucc : kn.succ = ⟨n + 1, hn⟩ := rfl
      rw [hcast, hsucc]
      ring
  exact aux m.val m.isLt

end SortedDistAPI

/-! ### Classical Formulation $(P_1)$ and its LP Relaxation $\overline{P_1}$ -/

/-- Decision variables $(y, x, R)$ for the classical MILP formulation $(P_1)$. -/
@[ext]
structure P1Point (ι κ : Type*) where
  /-- Facility opening variables $y_j$ ($j \in \mathcal{M}$). -/
  y : κ → ℝ
  /-- Client-to-facility assignment variables $x_{ij}$ ($i \in \mathcal{N}, j \in \mathcal{M}$). -/
  x : ι → κ → ℝ
  /-- Radius variable $R \in \mathbb{R}$. -/
  R : ℝ

/-- Embeds a `P1Point` into the flat Euclidean coordinate space `κ ⊕ (ι × κ) ⊕ Unit → ℝ`. -/
def P1Point.toVec (sol : P1Point ι κ) : κ ⊕ (ι × κ) ⊕ Unit → ℝ
  | Sum.inl j => sol.y j
  | Sum.inr (Sum.inl p) => sol.x p.1 p.2
  | Sum.inr (Sum.inr ()) => sol.R

/-- Linear programming relaxation feasibility for $(P_1)$. -/
def IsFeasibleP1LP (I : PCenterInstance ι κ) (sol : P1Point ι κ) : Prop :=
  (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
  (∀ i j, 0 ≤ sol.x i j ∧ sol.x i j ≤ 1) ∧
  (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
  (∀ i : ι, ∑ j : κ, sol.x i j = 1) ∧
  (∀ i : ι, ∀ j : κ, sol.x i j ≤ sol.y j) ∧
  (∀ i : ι, ∑ j : κ, I.dist i j * sol.x i j ≤ sol.R)

/-- Integer feasibility for $(P_1)$: LP feasibility together with $y_j, x_{ij} \in \{0, 1\}$. -/
def IsFeasibleP1 (I : PCenterInstance ι κ) (sol : P1Point ι κ) : Prop :=
  IsFeasibleP1LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ i : ι, ∀ j : κ, sol.x i j ∈ ({0, 1} : Set ℝ))

/-- Optimal MILP value $v(P_1)$. -/
noncomputable def optValP1 (I : PCenterInstance ι κ) : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP1 I sol ∧ sol.R = r}

/-- Optimal LP relaxation value $v(\overline{P_1})$. -/
noncomputable def optValP1LP (I : PCenterInstance ι κ) : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP1LP I sol ∧ sol.R = r}

lemma isFeasibleP1_iff_mixedIntPoints (I : PCenterInstance ι κ) (sol : P1Point ι κ) :
    IsFeasibleP1 I sol ↔
      IsFeasibleP1LP I sol ∧
      sol.toVec ∈ mixedIntPoints
        {v | Sum.isLeft v ∨ Sum.isLeft (Sum.getRight? v |>.getD (Sum.inr ()))} := by
  refine ⟨fun ⟨hlp, hy, hx⟩ ↦ ⟨hlp, fun v hv ↦ ?_⟩,
    fun ⟨hlp, hint⟩ ↦ ⟨hlp, fun j ↦ ?_, fun i j ↦ ?_⟩⟩
  · cases v with
    | inl j =>
      rcases hy j with h0 | h1
      · exact ⟨0, by simp [P1Point.toVec, h0]⟩
      · rw [Set.mem_singleton_iff] at h1
        exact ⟨1, by simp [P1Point.toVec, h1]⟩
    | inr w =>
      cases w with
      | inl p =>
        rcases hx p.1 p.2 with h0 | h1
        · exact ⟨0, by simp [P1Point.toVec, h0]⟩
        · rw [Set.mem_singleton_iff] at h1
          exact ⟨1, by simp [P1Point.toVec, h1]⟩
      | inr u =>
        simp at hv
  · obtain ⟨z, hz⟩ := hint (Sum.inl j) (by simp)
    simp only [P1Point.toVec] at hz
    have h0 : (0 : ℝ) ≤ (z : ℝ) := hz ▸ (hlp.1 j).1
    have h1 : (z : ℝ) ≤ 1 := hz ▸ (hlp.1 j).2
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)
  · obtain ⟨z, hz⟩ := hint (Sum.inr (Sum.inl (i, j))) (by simp)
    simp only [P1Point.toVec] at hz
    have h0 : (0 : ℝ) ≤ (z : ℝ) := hz ▸ (hlp.2.1 i j).1
    have h1 : (z : ℝ) ≤ 1 := hz ▸ (hlp.2.1 i j).2
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)

theorem optValP1LP_le_optValP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValP1LP I ≤ optValP1 I := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2), ?_⟩
    rintro _ ⟨sol, hlp, rfl⟩
    have hle : Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2) ≤
        ∑ j : κ, I.dist i₀ j * sol.x i₀ j := by
      calc
        Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)
            = (Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)) *
              (∑ j : κ, sol.x i₀ j) := by rw [hlp.2.2.2.1 i₀, mul_one]
        _ = ∑ j : κ,
              (Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)) *
              sol.x i₀ j := by rw [Finset.mul_sum]
        _ ≤ ∑ j : κ, I.dist i₀ j * sol.x i₀ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (Finset.inf'_le _ (Finset.mem_univ (i₀, j))) (hlp.2.1 i₀ j).1
    exact hle.trans (hlp.2.2.2.2.2 i₀)
  · let sol₀ : P1Point ι κ :=
      { y := fun j ↦ if j = j₀ then 1 else 0
        x := fun _ j ↦ if j = j₀ then 1 else 0
        R := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ I.dist i j₀) }
    refine ⟨sol₀.R, ⟨sol₀, ?_, rfl⟩⟩
    refine ⟨⟨fun j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
      fun i j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
      ?_, fun i ↦ by simp [sol₀], fun i j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
      fun i ↦ ?_⟩,
      fun j ↦ by dsimp [sol₀]; split_ifs <;> simp,
      fun i j ↦ by dsimp [sol₀]; split_ifs <;> simp⟩
    · simp only [sol₀, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact_mod_cast hp
    · simp only [sol₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact Finset.le_sup' (fun i ↦ I.dist i j₀) (Finset.mem_univ i)
  · rintro r ⟨sol, hfeas, rfl⟩
    exact ⟨sol, hfeas.1, rfl⟩

/-- Formulation $(P_1)$ is a valid MILP formulation of the $p$-center problem:
$v(P_1) = v^*(P)$. -/
theorem optValP1_eq_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValP1 I = optRadius I := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  apply le_antisymm
  · obtain ⟨S, hS, hcard, hrad⟩ := exists_opt_facilitySet I hp
    rw [← hrad]
    have hassign : ∀ i : ι, ∃ j ∈ S, I.dist i j = clientDist I S hS i := fun i ↦ by
      obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
      exact ⟨j, hj, hmin.symm⟩
    choose φ hφS hφd using hassign
    let sol : P1Point ι κ :=
      { y := fun j ↦ if j ∈ S then 1 else 0
        x := fun i j ↦ if j = φ i then 1 else 0
        R := radius I S hS }
    refine csInf_le ?_ ⟨sol, ?_, rfl⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hle : Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2) ≤
          ∑ j : κ, I.dist i₀ j * s.x i₀ j := by
        calc
          Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)
              = (Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)) *
                (∑ j : κ, s.x i₀ j) := by rw [hs.1.2.2.2.1 i₀, mul_one]
          _ = ∑ j : κ,
                (Finset.univ.inf' Finset.univ_nonempty (fun p : ι × κ ↦ I.dist p.1 p.2)) *
                s.x i₀ j := by rw [Finset.mul_sum]
          _ ≤ ∑ j : κ, I.dist i₀ j * s.x i₀ j :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
                (Finset.inf'_le _ (Finset.mem_univ (i₀, j))) (hs.1.2.1 i₀ j).1
      exact hle.trans (hs.1.2.2.2.2.2 i₀)
    · refine ⟨⟨fun j ↦ by dsimp [sol]; split_ifs <;> norm_num,
        fun i j ↦ by dsimp [sol]; split_ifs <;> norm_num,
        ?_, fun i ↦ by simp [sol], fun i j ↦ ?_, fun i ↦ ?_⟩,
        fun j ↦ by dsimp [sol]; split_ifs <;> simp,
        fun i j ↦ by dsimp [sol]; split_ifs <;> simp⟩
      · simp only [sol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast hcard
      · dsimp [sol]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1 ▸ hφS i) h2
        · norm_num
        · exact le_rfl
      · simp only [sol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hφd]
        exact Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)
  · refine le_csInf ?_ ?_
    · let sol₀ : P1Point ι κ :=
        { y := fun j ↦ if j = j₀ then 1 else 0
          x := fun _ j ↦ if j = j₀ then 1 else 0
          R := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ I.dist i j₀) }
      refine ⟨sol₀.R, ⟨sol₀, ?_, rfl⟩⟩
      refine ⟨⟨fun j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
        fun i j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
        ?_, fun i ↦ by simp [sol₀], fun i j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
        fun i ↦ ?_⟩,
        fun j ↦ by dsimp [sol₀]; split_ifs <;> simp,
        fun i j ↦ by dsimp [sol₀]; split_ifs <;> simp⟩
      · simp only [sol₀, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact_mod_cast hp
      · simp only [sol₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        exact Finset.le_sup' (fun i ↦ I.dist i j₀) (Finset.mem_univ i)
    · rintro _ ⟨sol, ⟨hlp, hy, hx⟩, rfl⟩
      let S : Finset κ := Finset.univ.filter (fun j ↦ sol.y j = 1)
      have hS_ne : S.Nonempty := by
        have hsum := hlp.2.2.2.1 i₀
        have hex : ∃ j ∈ Finset.univ, sol.x i₀ j ≠ 0 := by
          by_contra hall
          push Not at hall
          simp [hall] at hsum
        obtain ⟨j, _, hjx⟩ := hex
        have hx1 : sol.x i₀ j = 1 := (hx i₀ j).resolve_left hjx
        have hy1 : sol.y j = 1 :=
          le_antisymm (hlp.1 j).2 (hx1 ▸ hlp.2.2.2.2.1 i₀ j)
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy1⟩⟩
      have hS_card : S.card ≤ I.p := by
        have hsum_eq : (S.card : ℝ) = ∑ j : κ, sol.y j := by
          rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases hy j with hy0 | hy1
          · simp [hy0]
          · rw [Set.mem_singleton_iff] at hy1
            simp [hy1]
        exact_mod_cast (hsum_eq.trans_le hlp.2.2.1)
      refine (optRadius_le_radius I S hS_ne hS_card).trans ?_
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hsum := hlp.2.2.2.1 i
      have hex : ∃ j ∈ Finset.univ, sol.x i j ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hsum
      obtain ⟨j₁, _, hj₁x⟩ := hex
      have hx1 : sol.x i j₁ = 1 := (hx i j₁).resolve_left hj₁x
      have hy1 : sol.y j₁ = 1 :=
        le_antisymm (hlp.1 j₁).2 (hx1 ▸ hlp.2.2.2.2.1 i j₁)
      have hj₁S : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hy1⟩
      have hdist_le : I.dist i j₁ ≤ sol.R := by
        have hterm : ∑ j : κ, I.dist i j * sol.x i j = I.dist i j₁ := by
          rw [Finset.sum_eq_single j₁]
          · rw [hx1, mul_one]
          · intro j _ hne
            have hxj0 : sol.x i j = 0 := by
              rcases hx i j with h0 | h1
              · exact h0
              · rw [Set.mem_singleton_iff] at h1
                exfalso
                have hsum1 : ∑ j' : κ, sol.x i j' = 1 := hlp.2.2.2.1 i
                have hge : 1 + 1 ≤ ∑ j' : κ, sol.x i j' := by
                  calc
                    1 + 1 = sol.x i j + sol.x i j₁ := by rw [h1, hx1]
                    _ ≤ ∑ j' : κ, sol.x i j' :=
                        Finset.add_le_sum (fun j' _ ↦ (hlp.2.1 i j').1)
                          (Finset.mem_univ j) (Finset.mem_univ j₁) hne
                linarith
            simp [hxj0]
          · intro hnotmem
            exact absurd (Finset.mem_univ j₁) hnotmem
        linarith [hlp.2.2.2.2.2 i]
      exact (Finset.inf'_le (I.dist i) hj₁S).trans hdist_le

/-! ### Formulation $(P_2)$ (Elloumi–Labbé–Pochet 2004) -/

/-- Decision variables $(y, z)$ for formulations $(P_2)$, $(P_2')$, and $(CP_1)$, where
`k : Fin K` corresponds to $k + 1 \in \{1, \dots, K\}$. -/
@[ext]
structure P2Point (κ : Type*) (K : ℕ) where
  /-- Facility opening variables $y_j$ ($j \in \mathcal{M}$). -/
  y : κ → ℝ
  /-- Step variables $z^{k+1}$ ($k \in \{0, \dots, K-1\}$). -/
  z : Fin K → ℝ

/-- Embeds a `P2Point` into `κ ⊕ Fin K → ℝ`. -/
def P2Point.toVec {K : ℕ} (sol : P2Point κ K) : κ ⊕ Fin K → ℝ
  | Sum.inl j => sol.y j
  | Sum.inr k => sol.z k

/-- Objective function $D^0 + \sum_{k=1}^K (D^k - D^{k-1}) z^k$ of $(P_2)$, $(P_2')$, and
$(CP_1)$. -/
noncomputable def objP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : ℝ :=
  sortedDist I 0 +
    ∑ k : Fin (numDistinctSteps I),
      (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k

/-- LP relaxation feasibility for $(P_2)$. -/
noncomputable def IsFeasibleP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop := by
  classical
  exact
    (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
    (∀ k, 0 ≤ sol.z k ∧ sol.z k ≤ 1) ∧
    (1 ≤ ∑ j : κ, sol.y j) ∧
    (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
    (∀ (i : ι) (k : Fin (numDistinctSteps I)),
      1 ≤ sol.z k +
        ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ), sol.y j)

/-- Integer feasibility for $(P_2)$. -/
noncomputable def IsFeasibleP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleP2LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ k : Fin (numDistinctSteps I), sol.z k ∈ ({0, 1} : Set ℝ))

/-- Optimal MILP value $v(P_2)$. -/
noncomputable def optValP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP2 I sol ∧ objP2 I sol = r}

/-- Optimal LP relaxation value $v(\overline{P_2})$. -/
noncomputable def optValP2LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP2LP I sol ∧ objP2 I sol = r}

lemma objP2_ge_sortedDist_zero (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2LP I sol) :
    sortedDist I 0 ≤ objP2 I sol := by
  unfold objP2
  have hsum : 0 ≤ ∑ k : Fin (numDistinctSteps I),
      (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hsol.2.1 k).1
    have hlt : sortedDist I k.castSucc < sortedDist I k.succ :=
      sortedDist_strictMono I Fin.castSucc_lt_succ
    linarith
  linarith

lemma exists_feasibleP2_of_facilitySet (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {S : Finset κ} (hS : S.Nonempty) (hcard : S.card ≤ I.p) :
    ∃ sol : P2Point κ (numDistinctSteps I),
      IsFeasibleP2 I sol ∧ objP2 I sol = radius I S hS := by
  classical
  let R := radius I S hS
  let sol : P2Point κ (numDistinctSteps I) :=
    { y := fun j ↦ if j ∈ S then 1 else 0
      z := fun k ↦ if sortedDist I k.succ ≤ R then 1 else 0 }
  refine ⟨sol, ⟨⟨fun j ↦ by dsimp [sol]; split_ifs <;> norm_num,
    fun k ↦ by dsimp [sol]; split_ifs <;> norm_num, ?_, ?_, fun i k ↦ ?_⟩,
    fun j ↦ by dsimp [sol]; split_ifs <;> simp,
    fun k ↦ by dsimp [sol]; split_ifs <;> simp⟩, ?_⟩
  · simp only [sol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast Finset.one_le_card.mpr hS
  · simp only [sol, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast hcard
  · by_cases hk : sortedDist I k.succ ≤ R
    · have hz : sol.z k = 1 := by simp [sol, hk]
      have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ),
          sol.y j :=
        Finset.sum_nonneg fun j _ ↦ by dsimp [sol]; split_ifs <;> norm_num
      linarith
    · push Not at hk
      obtain ⟨j, hjS, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
      have hdist_lt : I.dist i j < sortedDist I k.succ := by
        calc
          I.dist i j = clientDist I S hS i := hmin.symm
          _ ≤ R := Finset.le_sup' (clientDist I S hS) (Finset.mem_univ i)
          _ < sortedDist I k.succ := hk
      have hjmem : j ∈ Finset.univ.filter (fun j' ↦ I.dist i j' < sortedDist I k.succ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdist_lt⟩
      have hyj : sol.y j = 1 := by simp [sol, hjS]
      have hle_sum : 1 ≤ ∑ j' ∈ Finset.univ.filter (fun j' ↦ I.dist i j' < sortedDist I k.succ),
          sol.y j' := by
        rw [← hyj]
        refine Finset.single_le_sum (fun j' _ ↦ ?_) hjmem
        dsimp [sol]; split_ifs <;> norm_num
      have hz0 : sol.z k = 0 := by simp [sol, not_le.mpr hk]
      linarith
  · obtain ⟨i₀, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (clientDist I S hS)
    obtain ⟨j₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i₀)
    obtain ⟨m, hm⟩ := exists_sortedDist_eq I i₀ j₀
    have hRm : sortedDist I m = R := by
      rw [hm]
      dsimp [R, radius]
      rw [hmax]
      exact hmin.symm
    unfold objP2
    have hsum :
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
          (sortedDist I k.succ - sortedDist I k.castSucc) := by
      calc
        (∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k)
            = ∑ k : Fin (numDistinctSteps I),
                if k.val < m.val then (sortedDist I k.succ - sortedDist I k.castSucc) else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp [sol]
              split_ifs with h1 h2 h2
              · ring
              · exfalso
                rw [← hRm] at h1
                have hle : k.succ ≤ m := (sortedDist I).le_iff_le.mp h1
                exact h2 (Nat.lt_of_succ_le hle)
              · exfalso
                apply h1
                rw [← hRm]
                exact (sortedDist I).monotone (Nat.succ_le_of_lt h2)
              · ring
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
              (sortedDist I k.succ - sortedDist I k.castSucc) := by
              rw [Finset.sum_filter]
    rw [hsum, telescope_sortedDist I m, hRm]

lemma radius_le_objP2_of_feasibleP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P2Point κ (numDistinctSteps I)} (hsol : IsFeasibleP2 I sol) :
    ∃ (S : Finset κ) (hS : S.Nonempty), S.card ≤ I.p ∧ radius I S hS ≤ objP2 I sol := by
  classical
  let S : Finset κ := Finset.univ.filter (fun j ↦ sol.y j = 1)
  have hsum_y : (S.card : ℝ) = ∑ j : κ, sol.y j := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hsol.2.1 j with hy0 | hy1
    · simp [hy0]
    · rw [Set.mem_singleton_iff] at hy1
      simp [hy1]
  have hS : S.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := hsum_y ▸ hsol.1.2.2.1
    exact_mod_cast h1
  have hcard : S.card ≤ I.p := by
    exact_mod_cast (hsum_y.trans_le hsol.1.2.2.2.1)
  refine ⟨S, hS, hcard, ?_⟩
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  obtain ⟨j₀, hj₀S, hmin⟩ := Finset.exists_mem_eq_inf' hS (I.dist i)
  rw [clientDist, hmin]
  obtain ⟨m, hm⟩ := exists_sortedDist_eq I i j₀
  rw [← hm]
  have hzk : ∀ k : Fin (numDistinctSteps I), k.val < m.val → sol.z k = 1 := by
    intro k hk
    have hlt : sortedDist I k.succ ≤ sortedDist I m :=
      (sortedDist I).monotone (Nat.succ_le_of_lt hk)
    have hempty : ∀ j ∈ Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ),
        sol.y j = 0 := by
      intro j hj
      have hdlt : I.dist i j < sortedDist I k.succ := (Finset.mem_filter.mp hj).2
      rcases hsol.2.1 j with hy0 | hy1
      · exact hy0
      · exfalso
        rw [Set.mem_singleton_iff] at hy1
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy1⟩
        have hle : I.dist i j₀ ≤ I.dist i j := by
          rw [← hmin]
          exact Finset.inf'_le (I.dist i) hjS
        rw [← hm] at hle
        linarith
    have hcon := hsol.1.2.2.2.2 i k
    rw [Finset.sum_eq_zero hempty, add_zero] at hcon
    exact (hsol.2.2 k).resolve_left (by linarith)
  rw [← telescope_sortedDist I m]
  unfold objP2
  gcongr
  calc
    (∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
      (sortedDist I k.succ - sortedDist I k.castSucc))
        = ∑ k ∈ Finset.univ.filter (fun k : Fin (numDistinctSteps I) ↦ k.val < m.val),
            (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hzk k (Finset.mem_filter.mp hk).2, mul_one]
    _ ≤ ∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        have hlt := sortedDist_strictMono I (Fin.castSucc_lt_succ (i := k))
        exact mul_nonneg (by linarith) (hsol.1.2.1 k).1

/-- Formulation $(P_2)$ is a valid MILP formulation of the $p$-center problem:
$v(P_2) = v^*(P)$. -/
theorem optValP2_eq_optRadius (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] (hp : 1 ≤ I.p) :
    optValP2 I = optRadius I := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard, hrad⟩ := exists_opt_facilitySet I hp
    obtain ⟨sol, hfeas, hobj⟩ := exists_feasibleP2_of_facilitySet I hS hcard
    rw [← hrad, ← hobj]
    exact csInf_le ⟨sortedDist I 0, by rintro _ ⟨s, hs, rfl⟩; exact objP2_ge_sortedDist_zero I hs.1⟩
      ⟨sol, hfeas, rfl⟩
  · obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
    obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2_of_facilitySet I hS₀ hcard₀
    refine le_csInf ⟨objP2 I sol₀, ⟨sol₀, hfeas₀, rfl⟩⟩ ?_
    rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨S, hS, hcard, hrad⟩ := radius_le_objP2_of_feasibleP2 I hfeas
    exact (optRadius_le_radius I S hS hcard).trans hrad

/-! ### Formulations $(P_4)$ and $(P_3)$ (Calik–Tansel 2013) -/

/-- Decision variables $(y, u)$ for formulations $(P_4)$ and $(P_3)$, where
`k : Fin K` indexes $k + 1 \in \{1, \dots, K\}$. -/
@[ext]
structure P4Point (κ : Type*) (K : ℕ) where
  /-- Facility opening variables $y_j$ ($j \in \mathcal{M}$). -/
  y : κ → ℝ
  /-- Exact-radius indicator variables $u_{k+1}$ ($k \in \{0, \dots, K-1\}$). -/
  u : Fin K → ℝ

/-- Objective function $\sum_{k=1}^K D^k u_k$ of $(P_4)$ and $(P_3)$. -/
noncomputable def objP4 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) : ℝ :=
  ∑ k : Fin (numDistinctSteps I), sortedDist I k.succ * sol.u k

/-- LP relaxation feasibility for $(P_4)$. -/
noncomputable def IsFeasibleP4LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) : Prop := by
  classical
  exact
    (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
    (∀ k, 0 ≤ sol.u k ∧ sol.u k ≤ 1) ∧
    (1 ≤ ∑ j : κ, sol.y j) ∧
    (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
    (∑ k : Fin (numDistinctSteps I), sol.u k = 1) ∧
    (∀ (i : ι) (k : Fin (numDistinctSteps I)),
      (∑ q ∈ Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val), sol.u q) ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I k.succ), sol.y j)

/-- Integer feasibility for $(P_4)$. -/
noncomputable def IsFeasibleP4 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleP4LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ k : Fin (numDistinctSteps I), sol.u k ∈ ({0, 1} : Set ℝ))

/-- LP relaxation feasibility for the weaker formulation $(P_3)$. -/
noncomputable def IsFeasibleP3LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) : Prop := by
  classical
  exact
    (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
    (∀ k, 0 ≤ sol.u k ∧ sol.u k ≤ 1) ∧
    (1 ≤ ∑ j : κ, sol.y j) ∧
    (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
    (∑ k : Fin (numDistinctSteps I), sol.u k = 1) ∧
    (∀ (i : ι) (k : Fin (numDistinctSteps I)),
      sol.u k ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I k.succ), sol.y j)

/-- Integer feasibility for $(P_3)$. -/
noncomputable def IsFeasibleP3 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) : Prop :=
  IsFeasibleP3LP I sol ∧
  (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
  (∀ k : Fin (numDistinctSteps I), sol.u k ∈ ({0, 1} : Set ℝ))

/-- Optimal LP relaxation value $v(\overline{P_4})$. -/
noncomputable def optValP4LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP4LP I sol ∧ objP4 I sol = r}

/-- Optimal LP relaxation value $v(\overline{P_3})$. -/
noncomputable def optValP3LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] : ℝ :=
  sInf {r | ∃ sol, IsFeasibleP3LP I sol ∧ objP4 I sol = r}

lemma isFeasibleP3LP_of_isFeasibleP4LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    {sol : P4Point κ (numDistinctSteps I)} (hsol : IsFeasibleP4LP I sol) :
    IsFeasibleP3LP I sol := by
  classical
  refine ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2.1, fun i k ↦ ?_⟩
  have hkmem : k ∈ Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
  calc
    sol.u k ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val),
        sol.u q :=
      Finset.single_le_sum (fun q _ ↦ (hsol.2.1 q).1) hkmem
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I k.succ), sol.y j :=
      hsol.2.2.2.2.2 i k

/-- Every LP solution of $(P_4)$ is LP-feasible for $(P_3)$, so
$v(\overline{P_3}) \le v(\overline{P_4})$. -/
theorem optValP3LP_le_optValP4LP (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hK : 0 < numDistinctSteps I) (hp : 1 ≤ I.p) :
    optValP3LP I ≤ optValP4LP I := by
  classical
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨sol, hlp, rfl⟩
    calc
      sortedDist I 0 = sortedDist I 0 * ∑ k : Fin (numDistinctSteps I), sol.u k := by
        rw [hlp.2.2.2.2.1, mul_one]
      _ = ∑ k : Fin (numDistinctSteps I), sortedDist I 0 * sol.u k := Finset.mul_sum _ _ _
      _ ≤ objP4 I sol := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          ((sortedDist I).monotone (Fin.zero_le k.succ)) (hlp.2.1 k).1
  · obtain ⟨j₀⟩ := ‹Nonempty κ›
    let klast : Fin (numDistinctSteps I) := ⟨numDistinctSteps I - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
    let sol₀ : P4Point κ (numDistinctSteps I) :=
      { y := fun j ↦ if j = j₀ then 1 else 0
        u := fun k ↦ if k = klast then 1 else 0 }
    refine ⟨objP4 I sol₀, ⟨sol₀, ?_, rfl⟩⟩
    refine ⟨fun j ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
      fun k ↦ by dsimp [sol₀]; split_ifs <;> norm_num,
      by simp [sol₀],
      by simp only [sol₀, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact_mod_cast hp,
      by simp [sol₀], fun i k ↦ ?_⟩
    have hsucc : klast.succ = Fin.last (numDistinctSteps I) := by
      ext; simp [klast]; omega
    have hall : ∀ j : κ, I.dist i j ≤ sortedDist I klast.succ := by
      intro j; rw [hsucc]; exact le_sortedDist_last I i j
    by_cases hk : k = klast
    · subst hk
      have hfilt : Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I klast.succ) =
          Finset.univ := by
        ext j; simp [hall j]
      simp [sol₀, hfilt]
    · have hzero :
          ∑ q ∈ Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val),
            sol₀.u q = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqle : q.val ≤ k.val := (Finset.mem_filter.mp hq).2
        have hne : q ≠ klast := by
          intro hqeq
          apply hk
          ext
          have := k.isLt
          have : q.val = numDistinctSteps I - 1 := by simp [hqeq, klast]
          dsimp [klast]
          omega
        simp [sol₀, hne]
      rw [hzero]
      exact Finset.sum_nonneg fun j _ ↦ by dsimp [sol₀]; split_ifs <;> norm_num
  · rintro _ ⟨sol, hlp, rfl⟩
    exact ⟨sol, isFeasibleP3LP_of_isFeasibleP4LP I hlp, rfl⟩

/-! ### Definitional and Equivalence APIs -/

lemma clientDist_def (I : PCenterInstance ι κ) (S : Finset κ) (hS : S.Nonempty) (i : ι) :
    clientDist I S hS i = S.inf' hS (I.dist i) :=
  rfl

lemma radius_def (I : PCenterInstance ι κ) (S : Finset κ) [Nonempty ι] (hS : S.Nonempty) :
    radius I S hS = Finset.univ.sup' Finset.univ_nonempty (clientDist I S hS) :=
  rfl

lemma feasibleRadii_def (I : PCenterInstance ι κ) [Nonempty ι] :
    feasibleRadii I =
      {r | ∃ (S : Finset κ) (hS : S.Nonempty), S.card ≤ I.p ∧ radius I S hS = r} :=
  rfl

lemma optRadius_def (I : PCenterInstance ι κ) [Nonempty ι] :
    optRadius I = sInf (feasibleRadii I) :=
  rfl

lemma distinctDistances_def (I : PCenterInstance ι κ) [DecidableEq ℝ] :
    distinctDistances I = Finset.univ.image (Function.uncurry I.dist) := by
  classical
  ext r
  simp [distinctDistances]

lemma numDistinctSteps_def (I : PCenterInstance ι κ) :
    numDistinctSteps I = (distinctDistances I).card - 1 :=
  rfl

lemma sortedDist_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    sortedDist I = (distinctDistances I).orderEmbOfFin (numDistinctSteps_add_one I).symm :=
  rfl

lemma isFeasibleP1LP_iff (I : PCenterInstance ι κ) (sol : P1Point ι κ) :
    IsFeasibleP1LP I sol ↔
      (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (∀ i j, 0 ≤ sol.x i j ∧ sol.x i j ≤ 1) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      (∀ i : ι, ∑ j : κ, sol.x i j = 1) ∧
      (∀ i : ι, ∀ j : κ, sol.x i j ≤ sol.y j) ∧
      (∀ i : ι, ∑ j : κ, I.dist i j * sol.x i j ≤ sol.R) :=
  Iff.rfl

lemma isFeasibleP1_iff (I : PCenterInstance ι κ) (sol : P1Point ι κ) :
    IsFeasibleP1 I sol ↔
      IsFeasibleP1LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ i : ι, ∀ j : κ, sol.x i j ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

lemma optValP1_def (I : PCenterInstance ι κ) :
    optValP1 I = sInf {r | ∃ sol, IsFeasibleP1 I sol ∧ sol.R = r} :=
  rfl

lemma optValP1LP_def (I : PCenterInstance ι κ) :
    optValP1LP I = sInf {r | ∃ sol, IsFeasibleP1LP I sol ∧ sol.R = r} :=
  rfl

lemma objP2_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    objP2 I sol =
      sortedDist I 0 +
        ∑ k : Fin (numDistinctSteps I),
          (sortedDist I k.succ - sortedDist I k.castSucc) * sol.z k :=
  rfl

lemma isFeasibleP2LP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleP2LP I sol ↔
      (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (∀ k, 0 ≤ sol.z k ∧ sol.z k ≤ 1) ∧
      (1 ≤ ∑ j : κ, sol.y j) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      (∀ (i : ι) (k : Fin (numDistinctSteps I)),
        1 ≤ sol.z k +
          ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j < sortedDist I k.succ), sol.y j) := by
  classical
  simp [IsFeasibleP2LP]

lemma isFeasibleP2_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P2Point κ (numDistinctSteps I)) :
    IsFeasibleP2 I sol ↔
      IsFeasibleP2LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ k : Fin (numDistinctSteps I), sol.z k ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

lemma optValP2_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP2 I = sInf {r | ∃ sol, IsFeasibleP2 I sol ∧ objP2 I sol = r} :=
  rfl

lemma optValP2LP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP2LP I = sInf {r | ∃ sol, IsFeasibleP2LP I sol ∧ objP2 I sol = r} :=
  rfl

lemma objP4_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) :
    objP4 I sol = ∑ k : Fin (numDistinctSteps I), sortedDist I k.succ * sol.u k :=
  rfl

lemma isFeasibleP4LP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) :
    IsFeasibleP4LP I sol ↔
      (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (∀ k, 0 ≤ sol.u k ∧ sol.u k ≤ 1) ∧
      (1 ≤ ∑ j : κ, sol.y j) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      (∑ k : Fin (numDistinctSteps I), sol.u k = 1) ∧
      (∀ (i : ι) (k : Fin (numDistinctSteps I)),
        (∑ q ∈ Finset.univ.filter (fun q : Fin (numDistinctSteps I) ↦ q.val ≤ k.val), sol.u q) ≤
          ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I k.succ), sol.y j) := by
  classical
  simp [IsFeasibleP4LP]

lemma isFeasibleP4_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) :
    IsFeasibleP4 I sol ↔
      IsFeasibleP4LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ k : Fin (numDistinctSteps I), sol.u k ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

lemma isFeasibleP3LP_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) :
    IsFeasibleP3LP I sol ↔
      (∀ j, 0 ≤ sol.y j ∧ sol.y j ≤ 1) ∧
      (∀ k, 0 ≤ sol.u k ∧ sol.u k ≤ 1) ∧
      (1 ≤ ∑ j : κ, sol.y j) ∧
      (∑ j : κ, sol.y j ≤ (I.p : ℝ)) ∧
      (∑ k : Fin (numDistinctSteps I), sol.u k = 1) ∧
      (∀ (i : ι) (k : Fin (numDistinctSteps I)),
        sol.u k ≤
          ∑ j ∈ Finset.univ.filter (fun j ↦ I.dist i j ≤ sortedDist I k.succ), sol.y j) := by
  classical
  simp [IsFeasibleP3LP]

lemma isFeasibleP3_iff (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (sol : P4Point κ (numDistinctSteps I)) :
    IsFeasibleP3 I sol ↔
      IsFeasibleP3LP I sol ∧
      (∀ j : κ, sol.y j ∈ ({0, 1} : Set ℝ)) ∧
      (∀ k : Fin (numDistinctSteps I), sol.u k ∈ ({0, 1} : Set ℝ)) :=
  Iff.rfl

lemma optValP4LP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP4LP I = sInf {r | ∃ sol, IsFeasibleP4LP I sol ∧ objP4 I sol = r} :=
  rfl

lemma optValP3LP_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] :
    optValP3LP I = sInf {r | ∃ sol, IsFeasibleP3LP I sol ∧ objP4 I sol = r} :=
  rfl

theorem optValP2LP_le_optValP2 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) :
    optValP2LP I ≤ optValP2 I := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ := exists_opt_facilitySet I hp
  obtain ⟨sol₀, hfeas₀, _⟩ := exists_feasibleP2_of_facilitySet I hS₀ hcard₀
  refine csInf_le_csInf ?_ ⟨objP2 I sol₀, ⟨sol₀, hfeas₀, rfl⟩⟩ ?_
  · refine ⟨sortedDist I 0, ?_⟩
    rintro _ ⟨sol, hlp, rfl⟩
    exact objP2_ge_sortedDist_zero I hlp
  · rintro r ⟨sol, hfeas, rfl⟩
    exact ⟨sol, hfeas.1, rfl⟩

end Combinatorial

end

end Papers.arxiv_2302_04591
