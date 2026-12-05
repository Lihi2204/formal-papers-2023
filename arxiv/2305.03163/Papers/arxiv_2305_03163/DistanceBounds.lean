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

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2305_03163.BinaryExpSpaces
public import Papers.arxiv_2305_03163.ComponentDecompositions

/-!
# Maximal Number of Distances in Homogeneous Finite Spaces

Formalizes the definitions of $\delta(X)$, $\Delta_k(n)$, and $\Delta_\omega(n)$ together with the
circle-graph lower bound, singleton-distance bound, isosceles-free extremal characterization,
$2$-homogeneous upper bound $\beta_n$, and odd-cardinality $1$-homogeneous bound from Section 6 of
Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 1566–1642) under standard
Lean axioms.

## Main declarations

- `distCard`, `deltaHom`, `deltaUltra`, `distCard_le_deltaHom`, `distCard_le_deltaUltra`,
  `exists_metricSpace_card_eq_deltaHom`, `exists_metricSpace_card_eq_deltaUltra`,
  `deltaHom_le_of_le`, `deltaUltra_le_deltaHom`, `deltaHom_le_self`, `cycleSpace_deltaUltra_ge`:
  distance cardinality $\delta(X)$, extremal functions $\Delta_k(n)$ and $\Delta_\omega(n)$,
  monotonicity, and `\label{circle-graph-2}`.
- `ncard_singletonDistSet_add_two_mul_le_card`, `two_mul_distCard_le_singleton_add_card`,
  `distCard_le_half_singleton_add_card`, `real_distCard_le_half_singleton_add_card`:
  singleton-distance upper bound.
- `distCard_eq_card_iff_isIsoscelesFree`, `isUltrahomogeneous_and_two_pow_of_distCard_eq_card`,
  `deltaUltra_eq_deltaHom_one_eq_of_two_pow`, `deltaHom_one_lt_of_not_two_pow`,
  `deltaHom_one_eq_iff_exists_two_pow`, `deltaUltra_eq_iff_exists_two_pow`: characterization of
  $\delta(X) = n$.
- `betaBound`, `betaBound_eq`, `betaBound_two_pow`, `betaBound_odd`, `betaBound_le_self`,
  `two_mul_betaBound_eq`, `singletonDistSet_ncard_eq_card_equivClass_isoFreeSetoid`,
  `distCard_le_betaBound_of_two_homogeneous`, `deltaHom_two_le_betaBound`: $2$-homogeneous bound
  $\beta_n$.
- `singletonDistSet_eq_zero_of_odd_card`, `distCard_le_of_odd_card`,
  `deltaHom_one_le_of_odd`: odd-cardinality upper bound for $1$-homogeneous spaces.

## Source correspondence

- Definitions of $\delta, \Delta_k, \Delta_\omega$ and `\label{circle-graph-2}` (`main.tex` lines
  1566–1577): `distCard`, `deltaHom`, `deltaUltra`, `deltaHom_le_of_le`,
  `deltaUltra_le_deltaHom`, `cycleSpace_deltaUltra_ge`.
- `\label{singleton-bound}` (`main.tex` lines 1581–1585):
  `ncard_singletonDistSet_add_two_mul_le_card`, `two_mul_distCard_le_singleton_add_card`,
  `distCard_le_half_singleton_add_card`.
- `\label{n-distances}` (`main.tex` lines 1587–1599): `distCard_eq_card_iff_isIsoscelesFree`,
  `isUltrahomogeneous_and_two_pow_of_distCard_eq_card`, `deltaUltra_eq_deltaHom_one_eq_of_two_pow`,
  `deltaHom_one_lt_of_not_two_pow`.
- `\label{thm:number-of-distances}` (`main.tex` lines 1601–1613): `betaBound`, `betaBound_eq`,
  `distCard_le_betaBound_of_two_homogeneous`, `deltaHom_two_le_betaBound`.
- Odd-cardinality $1$-homogeneous proposition (`main.tex` lines 1632–1642):
  `singletonDistSet_eq_zero_of_odd_card`, `distCard_le_of_odd_card`, `deltaHom_one_le_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Distance count and extremal homogeneity invariants -/

section DistanceCardDefinitions

/-- The number $\delta(X) = |\mathrm{Dist}(X)|$ of distinct distances attained in a pseudometric
space $X$. -/
noncomputable def distCard (X : Type*) [PseudoMetricSpace X] : ℕ :=
  (distSet X).ncard

/-- Definitional expansion of `distCard`. -/
theorem distCard_def (X : Type*) [PseudoMetricSpace X] : distCard X = (distSet X).ncard := rfl

/-- In a finite pseudometric space, `distSet X` is finite. -/
theorem distSet_finite (X : Type*) [PseudoMetricSpace X] [Finite X] : (distSet X).Finite := by
  rw [distSet_def]
  exact Set.finite_range _

/-- Isometric equivalences preserve `distCard`. -/
theorem distCard_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : distCard X = distCard Y := by
  rw [distCard_def, distCard_def, distSet_isometryEquiv e]

/-- Every finite nonempty pseudometric space has at least one distance ($0$). -/
theorem one_le_distCard (X : Type*) [PseudoMetricSpace X] [Nonempty X] [Finite X] :
    1 ≤ distCard X := by
  rw [distCard_def]
  exact (Set.ncard_pos (distSet_finite X)).mpr ⟨0, zero_mem_distSet⟩

/-- In a finite $1$-homogeneous pseudometric space, $\delta(X) \le |X|$. -/
theorem distCard_le_card_of_one_homogeneous {X : Type*} [PseudoMetricSpace X] [Finite X]
    (h1 : IsHomogeneousOfDegree X 1) : distCard X ≤ Nat.card X := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨a⟩⟩
  · have hD : distSet X = ∅ := by ext r; simp [mem_distSet]
    rw [distCard_def, hD, Set.ncard_empty]
    exact Nat.zero_le _
  · have hsurj : Function.Surjective (distMap a) := h1.surjective_distMap a
    have _ : Finite (distSet X) := (distSet_finite X).to_subtype
    have hle := Nat.card_le_card_of_surjective (distMap a) hsurj
    simpa only [distCard_def, Nat.card_coe_set_eq] using hle

/-- In any finite pseudometric space, $\delta(X) \le |X|^2$. -/
theorem distCard_le_mul_self (X : Type*) [PseudoMetricSpace X] [Finite X] :
    distCard X ≤ Nat.card X * Nat.card X := by
  have _ : Finite (distSet X) := (distSet_finite X).to_subtype
  have hsurj : Function.Surjective (fun p : X × X ↦ (⟨dist p.1 p.2, dist_mem_distSet p.1 p.2⟩ :
      distSet X)) := fun ⟨_, hx⟩ ↦ by
    obtain ⟨a, b, rfl⟩ := mem_distSet.mp hx
    exact ⟨(a, b), rfl⟩
  have hle := Nat.card_le_card_of_surjective _ hsurj
  simpa only [distCard_def, Nat.card_coe_set_eq, Nat.card_prod] using hle

/-- `CycleSpace n` ($n \ge 1$) has $\delta(C_n) = \lfloor n / 2 \rfloor + 1$. -/
theorem cycleSpace_distCard (n : ℕ) [NeZero n] : distCard (CycleSpace n) = n / 2 + 1 :=
  CycleSpace.distSet_ncard n

/-- `BinExpFinite m` has $\delta(X_m) = 2^m$. -/
theorem binExpFinite_distCard (m : ℕ) : distCard (BinExpFinite m) = 2 ^ m :=
  BinExpFinite.distSet_ncard m

@[instance_reducible]
private def pullBackMetricSpace {X Y : Type*} [MetricSpace X] (e : Y ≃ X) : MetricSpace Y where
  dist y₁ y₂ := dist (e y₁) (e y₂)
  dist_self y := dist_self (e y)
  dist_comm y₁ y₂ := dist_comm (e y₁) (e y₂)
  dist_triangle y₁ y₂ y₃ := dist_triangle (e y₁) (e y₂) (e y₃)
  eq_of_dist_eq_zero h := e.injective (dist_eq_zero.mp h)

private def pullBackIsometryEquiv {X Y : Type*} [MetricSpace X] (e : Y ≃ X) :
    let _ := pullBackMetricSpace e
    Y ≃ᵢ X :=
  let _ := pullBackMetricSpace e
  { toEquiv := e
    isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }

private lemma exists_metricSpace_fin_equiv {X : Type*} [MetricSpace X] {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card X = n) :
    ∃ m : MetricSpace (Fin n), Nonempty (let _ := m; (Fin n) ≃ᵢ X) := by
  have _ : Finite X := Nat.finite_of_card_ne_zero (hcard ▸ hn.ne')
  have _ : Fintype X := Fintype.ofFinite X
  have hfc : Fintype.card X = n := by rw [← Nat.card_eq_fintype_card, hcard]
  let e : Fin n ≃ X := (Fintype.equivFinOfCardEq hfc).symm
  exact ⟨pullBackMetricSpace e, ⟨pullBackIsometryEquiv e⟩⟩

/-- Maximal number $\Delta_k(n)$ of distinct distances in a $k$-homogeneous $n$-point metric
space. -/
noncomputable def deltaHom (k n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
    @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
      @distCard (Fin n) m.toPseudoMetricSpace = d}

/-- Maximal number $\Delta_\omega(n)$ of distinct distances in an ultrahomogeneous $n$-point metric
space. -/
noncomputable def deltaUltra (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
    @IsUltrahomogeneous (Fin n) m.toPseudoMetricSpace ∧
      @distCard (Fin n) m.toPseudoMetricSpace = d}

/-- Definitional expansion of `deltaHom`. -/
theorem deltaHom_def (k n : ℕ) :
    deltaHom k n = sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := rfl

/-- Definitional expansion of `deltaUltra`. -/
theorem deltaUltra_def (n : ℕ) :
    deltaUltra n = sSup {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsUltrahomogeneous (Fin n) m.toPseudoMetricSpace ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := rfl

private lemma deltaUltra_set_nonempty {n : ℕ} (hn : 0 < n) :
    {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsUltrahomogeneous (Fin n) m.toPseudoMetricSpace ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d}.Nonempty := by
  have _ : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ CycleSpace n := (CycleSpace.equivFin n).symm
  let m := pullBackMetricSpace e
  let eIso := pullBackIsometryEquiv e
  refine ⟨@distCard (Fin n) m.toPseudoMetricSpace, m, ?_, rfl⟩
  exact (@isUltrahomogeneous_congr (Fin n) (CycleSpace n) m.toPseudoMetricSpace _ eIso).mpr
    (CycleSpace.isUltrahomogeneous n)

private lemma deltaHom_set_nonempty {k n : ℕ} (hn : 0 < n) :
    {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d}.Nonempty := by
  obtain ⟨d, m, hu, hd⟩ := deltaUltra_set_nonempty hn
  exact ⟨d, m, @IsUltrahomogeneous.isHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace hu k, hd⟩

private lemma deltaHom_set_bddAbove (k n : ℕ) :
    BddAbove {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := by
  refine ⟨n * n, ?_⟩
  rintro d ⟨m, _, rfl⟩
  simpa using @distCard_le_mul_self (Fin n) m.toPseudoMetricSpace inferInstance

private lemma deltaUltra_set_bddAbove (n : ℕ) :
    BddAbove {d : ℕ | ∃ m : MetricSpace (Fin n),
      @IsUltrahomogeneous (Fin n) m.toPseudoMetricSpace ∧
        @distCard (Fin n) m.toPseudoMetricSpace = d} := by
  refine ⟨n, ?_⟩
  rintro d ⟨m, hu, rfl⟩
  simpa using @distCard_le_card_of_one_homogeneous (Fin n) m.toPseudoMetricSpace inferInstance
    (@IsUltrahomogeneous.isHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace hu 1)

/-- Every $k$-homogeneous metric space $X$ of cardinality $n > 0$ satisfies
$\delta(X) \le \Delta_k(n)$. -/
theorem distCard_le_deltaHom {X : Type*} [MetricSpace X] {k n : ℕ} (hn : 0 < n)
    (hcard : Nat.card X = n) (hhom : IsHomogeneousOfDegree X k) :
    distCard X ≤ deltaHom k n := by
  obtain ⟨m, ⟨e⟩⟩ := exists_metricSpace_fin_equiv hn hcard
  have hmem : @distCard (Fin n) m.toPseudoMetricSpace ∈
      {d : ℕ | ∃ m' : MetricSpace (Fin n),
        @IsHomogeneousOfDegree (Fin n) m'.toPseudoMetricSpace k ∧
          @distCard (Fin n) m'.toPseudoMetricSpace = d} :=
    ⟨m, (@isHomogeneousOfDegree_congr (Fin n) X m.toPseudoMetricSpace _ e k).mpr hhom, rfl⟩
  rw [← @distCard_isometryEquiv (Fin n) X m.toPseudoMetricSpace _ e]
  exact le_csSup (deltaHom_set_bddAbove k n) hmem

/-- Every ultrahomogeneous metric space $X$ of cardinality $n > 0$ satisfies
$\delta(X) \le \Delta_\omega(n)$. -/
theorem distCard_le_deltaUltra {X : Type*} [MetricSpace X] {n : ℕ} (hn : 0 < n)
    (hcard : Nat.card X = n) (hultra : IsUltrahomogeneous X) :
    distCard X ≤ deltaUltra n := by
  obtain ⟨m, ⟨e⟩⟩ := exists_metricSpace_fin_equiv hn hcard
  have hmem : @distCard (Fin n) m.toPseudoMetricSpace ∈
      {d : ℕ | ∃ m' : MetricSpace (Fin n),
        @IsUltrahomogeneous (Fin n) m'.toPseudoMetricSpace ∧
          @distCard (Fin n) m'.toPseudoMetricSpace = d} :=
    ⟨m, (@isUltrahomogeneous_congr (Fin n) X m.toPseudoMetricSpace _ e).mpr hultra, rfl⟩
  rw [← @distCard_isometryEquiv (Fin n) X m.toPseudoMetricSpace _ e]
  exact le_csSup (deltaUltra_set_bddAbove n) hmem

/-- For every $k$ and $n > 0$, there is a $k$-homogeneous metric space on `Fin n` attaining
$\Delta_k(n)$ distances. -/
theorem exists_metricSpace_card_eq_deltaHom {k n : ℕ} (hn : 0 < n) :
    ∃ m : MetricSpace (Fin n),
      @IsHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace k ∧
        @distCard (Fin n) m.toPseudoMetricSpace = deltaHom k n :=
  Nat.sSup_mem (deltaHom_set_nonempty hn) (deltaHom_set_bddAbove k n)

/-- For every $n > 0$, there is an ultrahomogeneous metric space on `Fin n` attaining
$\Delta_\omega(n)$ distances. -/
theorem exists_metricSpace_card_eq_deltaUltra {n : ℕ} (hn : 0 < n) :
    ∃ m : MetricSpace (Fin n),
      @IsUltrahomogeneous (Fin n) m.toPseudoMetricSpace ∧
        @distCard (Fin n) m.toPseudoMetricSpace = deltaUltra n :=
  Nat.sSup_mem (deltaUltra_set_nonempty hn) (deltaUltra_set_bddAbove n)

/-- Monotonicity of $\Delta_k(n)$: for $k_1 \le k_2$ and $n > 0$,
$\Delta_{k_2}(n) \le \Delta_{k_1}(n)$. -/
theorem deltaHom_le_of_le {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (hn : 0 < n) :
    deltaHom k₂ n ≤ deltaHom k₁ n := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := k₂) hn
  rw [← hd]
  exact @distCard_le_deltaHom (Fin n) m k₁ n hn (Nat.card_fin n)
    (@IsHomogeneousOfDegree.mono (Fin n) m.toPseudoMetricSpace _ _ hm hk)

/-- For every $k$ and $n > 0$, $\Delta_\omega(n) \le \Delta_k(n)$. -/
theorem deltaUltra_le_deltaHom {k n : ℕ} (hn : 0 < n) :
    deltaUltra n ≤ deltaHom k n := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaUltra hn
  rw [← hd]
  exact @distCard_le_deltaHom (Fin n) m k n hn (Nat.card_fin n)
    (@IsUltrahomogeneous.isHomogeneousOfDegree (Fin n) m.toPseudoMetricSpace hm k)

/-- For every $k > 0$ and $n > 0$, $\Delta_k(n) \le n$. -/
theorem deltaHom_le_self {k n : ℕ} (hk : 0 < k) (hn : 0 < n) : deltaHom k n ≤ n := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := k) hn
  rw [← hd]
  simpa using @distCard_le_card_of_one_homogeneous (Fin n) m.toPseudoMetricSpace inferInstance
    (@IsHomogeneousOfDegree.mono (Fin n) m.toPseudoMetricSpace _ _ hm hk)

/-- For every $n > 0$, the circle graph space $C_n$ gives
$\Delta_\omega(n) \ge \lfloor n / 2 \rfloor + 1$. -/
theorem cycleSpace_deltaUltra_ge {n : ℕ} (hn : 0 < n) : n / 2 + 1 ≤ deltaUltra n := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have hle := distCard_le_deltaUltra hn (by rw [Nat.card_eq_fintype_card, card_cycleSpace])
    (CycleSpace.isUltrahomogeneous n)
  rwa [cycleSpace_distCard n] at hle

end DistanceCardDefinitions

/-! ### Singleton distance bound and extremal $n$-distance characterization -/

section SingletonAndNDistances

/-- Fiber-counting inequality for a finite nonempty $1$-homogeneous metric space:
$|X| \ge |S_X| + 2 (\delta(X) - |S_X|)$. -/
theorem ncard_singletonDistSet_add_two_mul_le_card {X : Type*} [MetricSpace X] [Nonempty X]
    [Finite X] (h1 : IsHomogeneousOfDegree X 1) :
    (singletonDistSet X).ncard + 2 * (distCard X - (singletonDistSet X).ncard) ≤ Nat.card X := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have _ : Fintype X := Fintype.ofFinite X
  have hD_fin : (distSet X).Finite := distSet_finite X
  have hSD : singletonDistSet X ⊆ distSet X := singletonDistSet_subset_distSet
  have hS_fin : (singletonDistSet X).Finite := hD_fin.subset hSD
  let Dfin : Finset ℝ := hD_fin.toFinset
  let Sfin : Finset ℝ := hS_fin.toFinset
  have hSD_fin : Sfin ⊆ Dfin := by
    intro r hr
    rw [Set.Finite.mem_toFinset] at hr ⊢
    exact hSD hr
  let fiber : ℝ → Finset X := fun r ↦ Finset.univ.filter fun y : X ↦ dist x₀ y = r
  have hdisj : Set.PairwiseDisjoint (Dfin : Set ℝ) fiber := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    exact hne (hy₁.symm.trans hy₂)
  have hcover : Dfin.biUnion fiber = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, fiber, Finset.mem_filter]
    refine ⟨dist x₀ y, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset]
    exact dist_mem_distSet x₀ y
  have hsum : (∑ r ∈ Dfin, (fiber r).card) = Nat.card X := by
    rw [← Finset.card_biUnion hdisj, hcover, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsplit : ∑ r ∈ Dfin, (fiber r).card =
      (∑ r ∈ Sfin, (fiber r).card) + ∑ r ∈ Dfin \ Sfin, (fiber r).card := by
    have h := Finset.sum_sdiff hSD_fin (f := fun r ↦ (fiber r).card)
    omega
  have hS_one : ∀ r ∈ Sfin, (fiber r).card = 1 := by
    intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    obtain ⟨y, hy, huniq⟩ := hr x₀
    have hfib : fiber r = {y} := by
      ext z
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hz ↦ huniq z hz, fun hz ↦ hz ▸ hy⟩
    rw [hfib, Finset.card_singleton]
  have hS_sum : (∑ r ∈ Sfin, (fiber r).card) = Sfin.card := by
    rw [Finset.sum_congr rfl hS_one, Finset.sum_const, smul_eq_mul, mul_one]
  have hNS_sum : 2 * (Dfin \ Sfin).card ≤ ∑ r ∈ Dfin \ Sfin, (fiber r).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hr
    obtain ⟨y₁, hy₁⟩ := h1.exists_dist_eq_of_mem_distSet hr.1 x₀
    have hnot : ¬ ∃! y : X, dist x₀ y = r :=
      fun hu ↦ hr.2 ((h1.mem_singletonDistSet_iff_existsUnique_at x₀).mpr hu)
    obtain ⟨y₂, hy₂, hyne⟩ : ∃ y₂ : X, dist x₀ y₂ = r ∧ y₂ ≠ y₁ := by
      by_contra hall
      push Not at hall
      exact hnot ⟨y₁, hy₁, hall⟩
    have hpair : {y₁, y₂} ⊆ fiber r := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({y₁, y₂} : Finset X).card := (Finset.card_pair hyne.symm).symm
      _ ≤ (fiber r).card := Finset.card_le_card hpair
  have hS_card : Sfin.card = (singletonDistSet X).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Sfin]
  have hD_card : Dfin.card = distCard X := by
    rw [distCard_def, ← Set.ncard_coe_finset]
    simp [Dfin]
  have hsdiff_card : (Dfin \ Sfin).card = Dfin.card - Sfin.card :=
    Finset.card_sdiff_of_subset hSD_fin
  omega

/-- Singleton distance bound: $2\delta(X) \le |S_X| + |X|$ for every finite nonempty
$1$-homogeneous metric space. -/
theorem two_mul_distCard_le_singleton_add_card {X : Type*} [MetricSpace X] [Nonempty X] [Finite X]
    (h1 : IsHomogeneousOfDegree X 1) :
    2 * distCard X ≤ (singletonDistSet X).ncard + Nat.card X := by
  have h := ncard_singletonDistSet_add_two_mul_le_card h1
  omega

/-- Natural-number singleton distance bound $\delta(X) \le (|S_X| + |X|) / 2$. -/
theorem distCard_le_half_singleton_add_card {X : Type*} [MetricSpace X] [Nonempty X] [Finite X]
    (h1 : IsHomogeneousOfDegree X 1) :
    distCard X ≤ ((singletonDistSet X).ncard + Nat.card X) / 2 :=
  Nat.le_div_iff_mul_le zero_lt_two |>.mpr (by
    linarith [two_mul_distCard_le_singleton_add_card h1])

/-- Real-valued singleton distance bound $\delta(X) \le (|S_X| + |X|) / 2$. -/
theorem real_distCard_le_half_singleton_add_card {X : Type*} [MetricSpace X] [Nonempty X]
    [Finite X] (h1 : IsHomogeneousOfDegree X 1) :
    (distCard X : ℝ) ≤ (((singletonDistSet X).ncard : ℝ) + Nat.card X) / 2 := by
  have h : (2 : ℝ) * distCard X ≤ (singletonDistSet X).ncard + Nat.card X := by
    exact_mod_cast two_mul_distCard_le_singleton_add_card h1
  linarith

/-- A finite $1$-homogeneous metric space attains $|X|$ distances iff it is isosceles-free. -/
theorem distCard_eq_card_iff_isIsoscelesFree {X : Type*} [MetricSpace X] [Finite X]
    (h1 : IsHomogeneousOfDegree X 1) :
    distCard X = Nat.card X ↔ IsIsoscelesFree X := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨a⟩⟩
  · have hD : distSet X = ∅ := by ext r; simp [mem_distSet]
    have hcard0 : Nat.card X = 0 := Nat.card_eq_zero.mpr (Or.inl ‹_›)
    have hdist0 : distCard X = 0 := by rw [distCard_def, hD, Set.ncard_empty]
    simp only [hcard0, hdist0, true_iff]
    exact ⟨fun {x} _ ↦ isEmptyElim x⟩
  · have _ : Fintype X := Fintype.ofFinite X
    have _ : Fintype (distSet X) := (distSet_finite X).fintype
    have hsurj : Function.Surjective (distMap a) := h1.surjective_distMap a
    have hcard_dist : Nat.card (distSet X) = distCard X := by rw [distCard_def, Nat.card_coe_set_eq]
    constructor
    · intro heq
      have hfc : Fintype.card X = Fintype.card (distSet X) := by
        simpa only [← Nat.card_eq_fintype_card, hcard_dist] using heq.symm
      let e : X ≃ distSet X :=
        (Fintype.equivFinOfCardEq hfc).trans (Fintype.equivFin (distSet X)).symm
      have hinj_a : Function.Injective (distMap a) := by
        have hinj_comp : Function.Injective (e.symm ∘ distMap a) :=
          Finite.injective_iff_surjective.mpr (e.symm.surjective.comp hsurj)
        exact hinj_comp.of_comp
      refine isIsoscelesFree_iff_injective_distMap.mpr fun b x y hxy ↦ ?_
      obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 b a
      have hd : distMap a (F x) = distMap a (F y) := Subtype.ext <| by
        simpa only [distMap_coe, ← hF, F.dist_eq] using congrArg Subtype.val hxy
      exact F.injective (hinj_a hd)
    · intro hfree
      have hbij : Function.Bijective (distMap a) :=
        (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨h1, hfree⟩ a).1
      rw [← hcard_dist]
      exact (Nat.card_congr (Equiv.ofBijective (distMap a) hbij)).symm

/-- Any nonempty finite $1$-homogeneous metric space with $\delta(X) = |X|$ is ultrahomogeneous
and has cardinality $2^m$ for some $m$. -/
theorem isUltrahomogeneous_and_two_pow_of_distCard_eq_card {X : Type*} [MetricSpace X]
    [Nonempty X] [Finite X] (h1 : IsHomogeneousOfDegree X 1) (heq : distCard X = Nat.card X) :
    IsUltrahomogeneous X ∧ ∃ m : ℕ, Nat.card X = 2 ^ m := by
  have _ : IsIsoscelesFree X := (distCard_eq_card_iff_isIsoscelesFree h1).mp heq
  exact ⟨IsIsoscelesFree.isUltrahomogeneous h1, IsIsoscelesFree.exists_card_eq_two_pow h1⟩

/-- For any $m : \mathbb{N}$, $\Delta_\omega(2^m) = \Delta_1(2^m) = 2^m$. -/
theorem deltaUltra_eq_deltaHom_one_eq_of_two_pow (m : ℕ) :
    deltaUltra (2 ^ m) = 2 ^ m ∧ deltaHom 1 (2 ^ m) = 2 ^ m := by
  have hpos : 0 < 2 ^ m := pow_pos zero_lt_two m
  have hge : 2 ^ m ≤ deltaUltra (2 ^ m) := by
    have hle := distCard_le_deltaUltra hpos (by rw [Nat.card_eq_fintype_card, BinExpFinite.card])
      (BinExpFinite.isUltrahomogeneous m)
    rwa [binExpFinite_distCard m] at hle
  have hu_le : deltaUltra (2 ^ m) ≤ deltaHom 1 (2 ^ m) := deltaUltra_le_deltaHom hpos
  have h1_le : deltaHom 1 (2 ^ m) ≤ 2 ^ m := deltaHom_le_self Nat.one_pos hpos
  omega

/-- For every $n > 0$ that is not a power of two, $\Delta_1(n) < n$. -/
theorem deltaHom_one_lt_of_not_two_pow {n : ℕ} (hn : 0 < n) (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    deltaHom 1 n < n := by
  have hle : deltaHom 1 n ≤ n := deltaHom_le_self Nat.one_pos hn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 1) hn
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have heq' : @distCard (Fin n) m.toPseudoMetricSpace = Nat.card (Fin n) := by
    rw [hd, heq, Nat.card_fin]
  obtain ⟨k, hk⟩ := (@isUltrahomogeneous_and_two_pow_of_distCard_eq_card (Fin n) m _ _ hm heq').2
  rw [Nat.card_fin] at hk
  exact hnot k hk

/-- For every $n > 0$, $\Delta_1(n) = n$ iff $n$ is a power of two. -/
theorem deltaHom_one_eq_iff_exists_two_pow {n : ℕ} (hn : 0 < n) :
    deltaHom 1 n = n ↔ ∃ m : ℕ, n = 2 ^ m :=
  ⟨fun h ↦ by
    by_contra hnot
    push Not at hnot
    exact (deltaHom_one_lt_of_not_two_pow hn hnot).ne h,
   fun ⟨m, hm⟩ ↦ hm ▸ (deltaUltra_eq_deltaHom_one_eq_of_two_pow m).2⟩

/-- For every $n > 0$, $\Delta_\omega(n) = n$ iff $n$ is a power of two. -/
theorem deltaUltra_eq_iff_exists_two_pow {n : ℕ} (hn : 0 < n) :
    deltaUltra n = n ↔ ∃ m : ℕ, n = 2 ^ m :=
  ⟨fun h ↦ (deltaHom_one_eq_iff_exists_two_pow hn).mp
    (le_antisymm (deltaHom_le_self Nat.one_pos hn)
      (calc n = deltaUltra n := h.symm
        _ ≤ deltaHom 1 n := deltaUltra_le_deltaHom (k := 1) hn)),
   fun ⟨m, hm⟩ ↦ hm ▸ (deltaUltra_eq_deltaHom_one_eq_of_two_pow m).1⟩

end SingletonAndNDistances

/-! ### The $2$-homogeneous bound $\beta_n$ and odd-cardinality spaces -/

section BetaAndOddBounds

/-- The $2$-homogeneous bound $\beta_n = 2^m(k+1)$ for $n = 2^m(2k+1)$ (and $0$ at $n = 0$). -/
def betaBound (n : ℕ) : ℕ :=
  if n = 0 then 0 else ordProj[2] n * (ordCompl[2] n / 2 + 1)

/-- Closed form $\beta_{2^m(2k+1)} = 2^m(k+1)$. -/
theorem betaBound_eq {n m k : ℕ} (hn : n = 2 ^ m * (2 * k + 1)) :
    betaBound n = 2 ^ m * (k + 1) := by
  have hpos : 0 < n := by rw [hn]; positivity
  have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
  have hproj : ordProj[2] n = 2 ^ m := by
    rw [hn, Nat.ordProj_mul 2 (pow_ne_zero m two_ne_zero) (by omega),
      Nat.ordProj_self_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero,
      mul_one]
  have hcompl : ordCompl[2] n = 2 * k + 1 := by
    rw [hn, Nat.ordCompl_pow_mul_of_not_dvd m Nat.prime_two hndvd]
  simp only [betaBound, hpos.ne', ↓reduceIte]
  rw [hcompl, hproj, show (2 * k + 1) / 2 = k by omega]

/-- At powers of two, $\beta_{2^m} = 2^m$. -/
theorem betaBound_two_pow (m : ℕ) : betaBound (2 ^ m) = 2 ^ m := by
  simpa using betaBound_eq (n := 2 ^ m) (m := m) (k := 0) (by ring)

/-- At odd positive integers, $\beta_{2k+1} = k + 1$. -/
theorem betaBound_odd (k : ℕ) : betaBound (2 * k + 1) = k + 1 := by
  simpa using betaBound_eq (n := 2 * k + 1) (m := 0) (k := k) (by ring)

/-- Canonical factorization $n = 2^m(2k+1)$ for every positive natural number $n$. -/
theorem exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ m k : ℕ, n = 2 ^ m * (2 * k + 1) := by
  refine ⟨n.factorization 2, ordCompl[2] n / 2, ?_⟩
  have hndvd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hodd : 2 * (ordCompl[2] n / 2) + 1 = ordCompl[2] n := by omega
  rw [hodd]
  exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

/-- For every $n > 0$, $\beta_n \le n$. -/
theorem betaBound_le_self {n : ℕ} (hn : 0 < n) : betaBound n ≤ n := by
  obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
  rw [betaBound_eq hnk, hnk]
  exact Nat.mul_le_mul_left (2 ^ m) (by omega)

/-- For every $n > 0$, $2\beta_n = n + \mathrm{ordProj}_2(n)$. -/
theorem two_mul_betaBound_eq {n : ℕ} (hn : 0 < n) :
    2 * betaBound n = n + ordProj[2] n := by
  have hndvd : ¬ 2 ∣ ordCompl[2] n := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hodd : 2 * (ordCompl[2] n / 2) + 1 = ordCompl[2] n := by omega
  calc 2 * betaBound n = 2 * (ordProj[2] n * (ordCompl[2] n / 2 + 1)) := by
        simp [betaBound, hn.ne']
    _ = ordProj[2] n * (2 * (ordCompl[2] n / 2) + 1 + 1) := by ring
    _ = ordProj[2] n * (ordCompl[2] n + 1) := by rw [hodd]
    _ = ordProj[2] n * ordCompl[2] n + ordProj[2] n := by ring
    _ = n + ordProj[2] n := by rw [Nat.ordProj_mul_ordCompl_eq_self]

/-- For a $2$-homogeneous metric space $X$, $|S_X|$ equals the cardinality of any component
$C \in X/{\sim}$ of the isosceles-free decomposition. -/
theorem singletonDistSet_ncard_eq_card_equivClass_isoFreeSetoid {X : Type*} [MetricSpace X]
    (h2 : IsHomogeneousOfDegree X 2) (c : Quotient (isoFreeSetoid X h2)) :
    (singletonDistSet X).ncard = Nat.card (EquivClass (isoFreeSetoid X h2) c) := by
  let x₀ : X := c.out
  have hx₀ : x₀ ∈ EquivClass (isoFreeSetoid X h2) c := EquivClass.out_mem _ c
  let e : EquivClass (isoFreeSetoid X h2) c ≃ singletonDistSet X :=
    { toFun := fun y ↦ ⟨dist x₀ y.1, (isoFreeSetoid_iff h2).mp (EquivClass.eq_of_mem hx₀ y.2)⟩
      invFun := fun r ↦ ⟨(r.2 x₀).choose, mem_equivClass.mpr <|
        (Quotient.sound ((isoFreeSetoid_iff h2).mpr
          ((r.2 x₀).choose_spec.1.symm ▸ r.2))).symm.trans (mem_equivClass.mp hx₀)⟩
      left_inv := fun y ↦ Subtype.ext <| by
        have hyS : dist x₀ y.1 ∈ singletonDistSet X :=
          (isoFreeSetoid_iff h2).mp (EquivClass.eq_of_mem hx₀ y.2)
        exact ((hyS x₀).choose_spec.2 y.1 rfl).symm
      right_inv := fun r ↦ Subtype.ext (r.2 x₀).choose_spec.1 }
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr e).symm

/-- Every finite $2$-homogeneous metric space $X$ of cardinality $n > 0$ satisfies
$\delta(X) \le \beta_n$. -/
theorem distCard_le_betaBound_of_two_homogeneous {X : Type*} [MetricSpace X] [Finite X]
    {n : ℕ} (hn : 0 < n) (hcard : Nat.card X = n) (h2 : IsHomogeneousOfDegree X 2) :
    distCard X ≤ betaBound n := by
  have _ : Fintype X := Fintype.ofFinite X
  have hfc : 0 < Fintype.card X := by rw [← Nat.card_eq_fintype_card, hcard]; exact hn
  have _ : Nonempty X := Fintype.card_pos_iff.mp hfc
  obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let s := isoFreeSetoid X h2
  let c₀ : Quotient s := ⟦x₀⟧
  have _ : Nonempty (EquivClass s c₀) := ⟨⟨x₀, rfl⟩⟩
  have _ : IsIsoscelesFree (EquivClass s c₀) := isIsoscelesFree_equivClass_isoFreeSetoid h2 c₀
  have h1c : IsHomogeneousOfDegree (EquivClass s c₀) 1 :=
    (isUltrahomogeneous_equivClass_isoFreeSetoid h2 c₀).isHomogeneousOfDegree 1
  obtain ⟨r, hr⟩ := IsIsoscelesFree.exists_card_eq_two_pow h1c
  have hcard_mul : Nat.card X = Nat.card (Quotient s) * Nat.card (EquivClass s c₀) := by
    have _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
    have _ (c : Quotient s) : Finite (EquivClass s c) := Subtype.finite
    let eFib : (c : Quotient s) × EquivClass s c ≃ X :=
      Equiv.sigmaFiberEquiv (Quotient.mk s)
    rw [← Nat.card_congr eFib, Nat.card_sigma]
    have hconst : ∀ c : Quotient s,
        Nat.card (EquivClass s c) = Nat.card (EquivClass s c₀) := fun c ↦ by
      obtain ⟨ec⟩ := equivClass_isoFreeSetoid_isometryEquiv h2 c c₀
      exact Nat.card_congr ec.toEquiv
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card]
  have hdvd : 2 ^ r ∣ 2 ^ m * (2 * k + 1) := by
    rw [← hnk, ← hcard, ← hr, hcard_mul]
    exact dvd_mul_left _ _
  have hcop : Nat.Coprime (2 ^ r) (2 * k + 1) :=
    Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  have hdvd2 : 2 ^ r ∣ 2 ^ m := hcop.dvd_of_dvd_mul_right hdvd
  have hle2 : 2 ^ r ≤ 2 ^ m := Nat.le_of_dvd (pow_pos zero_lt_two m) hdvd2
  have hS : (singletonDistSet X).ncard = 2 ^ r :=
    (singletonDistSet_ncard_eq_card_equivClass_isoFreeSetoid h2 c₀).trans hr
  have hbound := two_mul_distCard_le_singleton_add_card (h2.mono (by omega : 1 ≤ 2))
  rw [hS, hcard, hnk] at hbound
  have h2le : 2 * distCard X ≤ 2 * (2 ^ m * (k + 1)) := by
    calc 2 * distCard X ≤ 2 ^ r + 2 ^ m * (2 * k + 1) := hbound
      _ ≤ 2 ^ m + 2 ^ m * (2 * k + 1) := Nat.add_le_add_right hle2 _
      _ = 2 * (2 ^ m * (k + 1)) := by ring
  rw [betaBound_eq hnk]
  omega

/-- For every $n > 0$, $\Delta_2(n) \le \beta_n$. -/
theorem deltaHom_two_le_betaBound {n : ℕ} (hn : 0 < n) : deltaHom 2 n ≤ betaBound n := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 2) hn
  rw [← hd]
  exact @distCard_le_betaBound_of_two_homogeneous (Fin n) m inferInstance n hn (Nat.card_fin n) hm

private lemma even_finset_card_of_involution {α : Type*} (f : α → α)
    (hf_ne : ∀ x, f x ≠ x) (hf_inv : ∀ x, f (f x) = x) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → (∀ x ∈ s, f x ∈ s) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s := hs x hx
      have hne : f x ≠ x := hf_ne x
      let s' := (s.erase x).erase (f x)
      have hs' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        refine ⟨fun hfy ↦ hy.2.1 (by rw [← hf_inv y, hfy, hf_inv x]),
          fun hfy ↦ hy.1 (by rw [← hf_inv y, hfy]), hs y hy.2.2⟩
      have hfx' : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have h1 : ((s.erase x).erase (f x)).card + 1 = (s.erase x).card :=
        Finset.card_erase_add_one hfx'
      have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
      have hcard' : s'.card + 2 = s.card := by
        change ((s.erase x).erase (f x)).card + 2 = s.card; omega
      have heven := ih s'.card (by omega) s' rfl hs'
      rw [← hcard']
      exact heven.add even_two

private lemma even_card_of_involution {α : Type*} [Finite α] (f : α → α)
    (hf_ne : ∀ x, f x ≠ x) (hf_inv : ∀ x, f (f x) = x) : Even (Nat.card α) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact even_finset_card_of_involution f hf_ne hf_inv _ Finset.univ rfl fun x _ ↦ Finset.mem_univ _

/-- In a finite metric space of odd cardinality, the only singleton distance is $0$. -/
theorem singletonDistSet_eq_zero_of_odd_card {X : Type*} [MetricSpace X] [Finite X] {k : ℕ}
    (hcard : Nat.card X = 2 * k + 1) : singletonDistSet X = {0} := by
  ext r
  rw [Set.mem_singleton_iff]
  refine ⟨fun hr ↦ ?_, fun h0 ↦ h0 ▸ zero_mem_singletonDistSet⟩
  by_contra hr0
  let f : X → X := fun x ↦ (hr x).choose
  have hdist : ∀ x : X, dist x (f x) = r := fun x ↦ (hr x).choose_spec.1
  have hne : ∀ x : X, f x ≠ x := fun x hx ↦
    hr0 (by simpa [hx, dist_self] using (hdist x).symm)
  have hinv : ∀ x : X, f (f x) = x := fun x ↦
    ((hr (f x)).choose_spec.2 x ((dist_comm _ _).trans (hdist x))).symm
  have heven : Even (Nat.card X) := even_card_of_involution f hne hinv
  rw [hcard] at heven
  exact Nat.not_even_two_mul_add_one k heven

/-- Every finite $1$-homogeneous metric space of odd cardinality $2k + 1$ has at most $k + 1$
distances. -/
theorem distCard_le_of_odd_card {X : Type*} [MetricSpace X] [Finite X] {k : ℕ}
    (hcard : Nat.card X = 2 * k + 1) (h1 : IsHomogeneousOfDegree X 1) :
    distCard X ≤ k + 1 := by
  have _ : Fintype X := Fintype.ofFinite X
  have hfc : 0 < Fintype.card X := by rw [← Nat.card_eq_fintype_card, hcard]; omega
  have _ : Nonempty X := Fintype.card_pos_iff.mp hfc
  have hbound := two_mul_distCard_le_singleton_add_card h1
  rw [singletonDistSet_eq_zero_of_odd_card hcard, Set.ncard_singleton, hcard] at hbound
  omega

/-- For every odd integer $2k + 1$, $\Delta_1(2k + 1) \le k + 1$. -/
theorem deltaHom_one_le_of_odd (k : ℕ) : deltaHom 1 (2 * k + 1) ≤ k + 1 := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace_card_eq_deltaHom (k := 1) (Nat.succ_pos (2 * k))
  rw [← hd]
  exact @distCard_le_of_odd_card (Fin (2 * k + 1)) m inferInstance k (Nat.card_fin _) hm

end BetaAndOddBounds

end Papers.arxiv_2305_03163
