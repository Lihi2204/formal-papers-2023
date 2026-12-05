module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.ExceptionalVariety
public import Papers.arxiv_2301_12771.PredecessorDimension
public import Papers.arxiv_2301_12771.UniversalIncidence

import Mathlib.Algebra.CharZero.Infinite

/-!
# Large Antichains and Maximal Finite Polynomial Classes

This module completes Section 2.5.1 ("Large antichains and maximal elements", lines 1631–1672) of
Riccardo Camerlo and Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`), proved under standard Lean axioms.

Combining the universal incidence dimension bound for $(n - 1)\gamma > n + 1$
(`UniversalIncidence.lean`) with the predecessor dimension formula for $n = 2$
(`PredecessorDimension.lean`) and the quadratic exceptional dimension bound for $\gamma = 2$
(`QuadraticReductions.lean` and `ExceptionalVariety.lean`), we prove that for every $m \ge 3$ the
polynomial classes in $\Sigma_m$ that are not $\le_p$-maximal below $\Sigma_1$ are contained in a
proper Zariski-closed subvariety of $\Sigma_m$, yielding Theorem `\label{propactwo}`.

## Main declarations

- **Maximal classes below $\Sigma_1$**: `SigmaGeTwo`, `MaxBelowSingletonClasses`,
  `mem_maxBelowSingletonClasses_iff_below_sigmaFin_one`, `isAntichain_maxBelowSingletonClasses`,
  `MaxSliceSigmaFin`, `mem_maxSliceSigmaFin_iff`.
- **Proper closed containment of reducible classes and tuples**:
  `exists_isClosed_proper_superset_degReducibleClassSet`,
  `exists_isClosed_proper_superset_compl_maxSliceSigmaFin`, `NonMaxTupleSet`,
  `exists_isClosed_proper_superset_nonMaxTupleSet`.
- **Large antichain theorem**: `exists_open_nonempty_subset_maxSliceSigmaFin`,
  `cardinal_mk_maxBelowSingletonClasses_inter_sigmaFin`, `exists_large_antichain_sigmaGeTwo`.

## Source correspondence

- `\label{propactwo}` (lines 1639–1672): `SigmaGeTwo`, `MaxBelowSingletonClasses`,
  `isAntichain_maxBelowSingletonClasses`, `MaxSliceSigmaFin`, `NonMaxTupleSet`,
  `exists_isClosed_proper_superset_nonMaxTupleSet`,
  `exists_isClosed_proper_superset_compl_maxSliceSigmaFin`,
  `exists_open_nonempty_subset_maxSliceSigmaFin`,
  `cardinal_mk_maxBelowSingletonClasses_inter_sigmaFin`, `exists_large_antichain_sigmaGeTwo`.
- Proof of `\label{orderexcp}` ($r = 1$ case, lines 1036–1047):
  `erratum_orderexcp_arithProg_card_ne_one`.

## Formalization Notes

- `main.tex` lines 1036–1047 (proof of `\label{orderexcp}`,
  `arXiv:2301.12771v1`): for $r = 1$ ($1 \mid n$), the proof's formula
  $B = \bigcup_{h=1}^n \{h\} = \{1, \dots, n\}$ gives $|G_B| = 2 \ne 1$ for $n = 3$
  (`erratum_orderexcp_arithProg_card_ne_one`); Corollary `\label{orderexcp}` itself holds via the
  asymmetric witness in `exists_finSubsetSet_card_charPermGroup_eq` (`Exceptional.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Order Polynomial Set TopologicalSpace

universe u

section LargeAntichains

/-- The union $\bigcup_{m \ge 2} \Sigma_m \subseteq \mathrm{PolyClass}\ k$ of polynomial classes
of finite sets of cardinality at least `2`. -/
def SigmaGeTwo (k : Type*) [Field k] : Set (PolyClass k) :=
  ⋃ (m : ℕ) (_ : 2 ≤ m), Set.range (Subtype.val : SigmaFin k m → PolyClass k)

theorem sigmaGeTwo_def (k : Type*) [Field k] :
    SigmaGeTwo k =
      ⋃ (m : ℕ) (_ : 2 ≤ m), Set.range (Subtype.val : SigmaFin k m → PolyClass k) := rfl

@[simp, grind =]
theorem mem_sigmaGeTwo_iff {k : Type*} [Field k] {Ξ : PolyClass k} :
    Ξ ∈ SigmaGeTwo k ↔ ∃ m : ℕ, 2 ≤ m ∧ ∃ Θ : SigmaFin k m, Θ.1 = Ξ := by
  simp only [sigmaGeTwo_def, Set.mem_iUnion, Set.mem_range, exists_prop]; rfl

/-- The family $\mathcal{C}$ of polynomial classes in $\bigcup_{m \ge 2} \Sigma_m$ that are
$\le_p$-maximal within $\bigcup_{m \ge 2} \Sigma_m$ (equivalently, maximal below the unique
element of $\Sigma_1$; lines 1645–1646). -/
def MaxBelowSingletonClasses (k : Type*) [Field k] : Set (PolyClass k) :=
  {Ξ ∈ SigmaGeTwo k | ∀ Ψ ∈ SigmaGeTwo k, Ξ ≤ Ψ → Ψ = Ξ}

theorem maxBelowSingletonClasses_def (k : Type*) [Field k] :
    MaxBelowSingletonClasses k = {Ξ ∈ SigmaGeTwo k | ∀ Ψ ∈ SigmaGeTwo k, Ξ ≤ Ψ → Ψ = Ξ} := rfl

@[simp, grind =]
theorem mem_maxBelowSingletonClasses_iff {k : Type*} [Field k] {Ξ : PolyClass k} :
    Ξ ∈ MaxBelowSingletonClasses k ↔
      Ξ ∈ SigmaGeTwo k ∧ ∀ Ψ ∈ SigmaGeTwo k, Ξ ≤ Ψ → Ψ = Ξ := Iff.rfl

/-- Inclusion $\mathcal{C} \subseteq \bigcup_{m \ge 2} \Sigma_m$. -/
theorem maxBelowSingletonClasses_subset_sigmaGeTwo (k : Type*) [Field k] :
    MaxBelowSingletonClasses k ⊆ SigmaGeTwo k := fun _ h ↦ h.1

/-- Over an algebraically closed field `k`, any upper bound in `PolyClass k` of an element of
`SigmaGeTwo k` either belongs to `SigmaGeTwo k` or lies in `SigmaFin k 1`, so maximality in
`SigmaGeTwo k` coincides with $\le_p$-maximality strictly below $\Sigma_1$. -/
theorem mem_maxBelowSingletonClasses_iff_below_sigmaFin_one {k : Type*} [Field k] [IsAlgClosed k]
    {Ξ : PolyClass k} (hΞ : Ξ ∈ SigmaGeTwo k) :
    Ξ ∈ MaxBelowSingletonClasses k ↔
      ∀ Ψ : PolyClass k, Ξ ≤ Ψ → Ψ ∉ Set.range (Subtype.val : SigmaFin k 1 → PolyClass k) →
        Ψ = Ξ := by
  refine ⟨fun hmax Ψ hle hnot1 ↦ ?_, fun h ↦ ⟨hΞ, fun Ψ hΨ hle ↦ h Ψ hle ?_⟩⟩
  · obtain ⟨m, hm2, Θ, rfl⟩ := mem_sigmaGeTwo_iff.mp hΞ
    obtain ⟨A, hA, hAΘ⟩ := Θ.exists_rep
    have hA' := mem_finSubsetSet_iff.mp hA
    have hAne : A ≠ ∅ := fun h0 ↦ by have := hA'.2; rw [h0, Set.ncard_empty] at this; omega
    have hAu : A ≠ Set.univ := fun hu ↦ Set.infinite_univ (hu ▸ hA'.1)
    induction Ψ using PolyClass.induction with | h B =>
    have hA_mk : PolyClass.mk A = Θ.1 := congrArg Subtype.val hAΘ
    have hAB : PolyReducible A B := PolyClass.le_iff.mp (hA_mk.symm ▸ hle)
    have hBe : B ≠ ∅ := fun h0 ↦ hAne (eq_empty_of_polyReducible_empty (h0 ▸ hAB))
    rcases polyReducible_cardinality hAne hAu hAB with ⟨_, hBfin, _⟩ | ⟨hAinf, _, _⟩
    · have hBn_pos : 1 ≤ B.ncard := by
        have hne0 : B.ncard ≠ 0 := fun h0 ↦ hBe ((Set.ncard_eq_zero hBfin).mp h0)
        omega
      have hBm : B ∈ FinSubsetSet k B.ncard := mem_finSubsetSet_iff.mpr ⟨hBfin, rfl⟩
      rcases eq_or_lt_of_le hBn_pos with h1 | h2
      · exfalso
        exact hnot1 ⟨SigmaFin.mk B (h1 ▸ hBm), rfl⟩
      · exact hmax.2 (PolyClass.mk B)
          (mem_sigmaGeTwo_iff.mpr ⟨B.ncard, h2, SigmaFin.mk B hBm, rfl⟩) hle
    · exact (hAinf hA'.1).elim
  · obtain ⟨n, hn2, Θ_n, rfl⟩ := mem_sigmaGeTwo_iff.mp hΨ
    rintro ⟨Θ₁, heq⟩
    obtain ⟨B, hB, hBn⟩ := SigmaFin.exists_rep Θ_n
    obtain ⟨C, hC, hC1⟩ := SigmaFin.exists_rep Θ₁
    have hbi : PolyBireducible B C := PolyClass.eq_iff.mp
      ((congrArg Subtype.val hBn).trans (heq.symm.trans (congrArg Subtype.val hC1).symm))
    have hcard := hbi.ncard_eq
    rw [(mem_finSubsetSet_iff.mp hB).2, (mem_finSubsetSet_iff.mp hC).2] at hcard
    omega

/-- `MaxBelowSingletonClasses k` is an antichain with respect to $\le_p$. -/
theorem isAntichain_maxBelowSingletonClasses (k : Type*) [Field k] :
    IsAntichain (· ≤ ·) (MaxBelowSingletonClasses k) :=
  fun _ h₁ _ h₂ hne hle ↦ hne (h₁.2 _ h₂.1 hle).symm

/-- The slice of `MaxBelowSingletonClasses k` inside `SigmaFin k m`. -/
def MaxSliceSigmaFin (k : Type*) [Field k] (m : ℕ) : Set (SigmaFin k m) :=
  Subtype.val ⁻¹' MaxBelowSingletonClasses k

theorem maxSliceSigmaFin_def (k : Type*) [Field k] (m : ℕ) :
    MaxSliceSigmaFin k m = Subtype.val ⁻¹' MaxBelowSingletonClasses k := rfl

@[simp, grind =]
theorem mem_maxSliceSigmaFin_iff_mem {k : Type*} [Field k] {m : ℕ} {Ξ : SigmaFin k m} :
    Ξ ∈ MaxSliceSigmaFin k m ↔ Ξ.1 ∈ MaxBelowSingletonClasses k := Iff.rfl

/-- Characterization of `MaxSliceSigmaFin k m` (`2 ≤ m`) over an algebraically closed field of
characteristic zero: `Ξ ∈ MaxSliceSigmaFin k m` iff `Ξ` reduces to no element of `SigmaFin k n`
for `2 ≤ n < m`. -/
theorem mem_maxSliceSigmaFin_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {m : ℕ} (hm : 2 ≤ m) {Ξ : SigmaFin k m} :
    Ξ ∈ MaxSliceSigmaFin k m ↔ ∀ n : ℕ, 2 ≤ n → n < m → ∀ Θ : SigmaFin k n, ¬ (Ξ.1 ≤ Θ.1) := by
  rw [mem_maxSliceSigmaFin_iff_mem, mem_maxBelowSingletonClasses_iff]
  have hΞ_mem : Ξ.1 ∈ SigmaGeTwo k := mem_sigmaGeTwo_iff.mpr ⟨m, hm, Ξ, rfl⟩
  refine ⟨fun ⟨_, hmax⟩ n hn hnm Θ hle ↦ ?_, fun hno ↦ ⟨hΞ_mem, fun Ψ hΨ hle ↦ ?_⟩⟩
  · have hΘ_mem : Θ.1 ∈ SigmaGeTwo k := mem_sigmaGeTwo_iff.mpr ⟨n, hn, Θ, rfl⟩
    have heq := hmax Θ.1 hΘ_mem hle
    obtain ⟨A, hA, hAΞ⟩ := Ξ.exists_rep
    obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
    have hbi : PolyBireducible B A := PolyClass.eq_iff.mp
      ((congrArg Subtype.val hBΘ).trans (heq.trans (congrArg Subtype.val hAΞ).symm))
    have hcard := hbi.ncard_eq
    rw [(mem_finSubsetSet_iff.mp hB).2, (mem_finSubsetSet_iff.mp hA).2] at hcard
    omega
  · obtain ⟨n, hn, Θ, rfl⟩ := mem_sigmaGeTwo_iff.mp hΨ
    obtain ⟨A, hA, hAΞ⟩ := Ξ.exists_rep
    obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
    have hA_mk : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
    have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
    have hAB : PolyReducible A B := PolyClass.le_iff.mp (hA_mk.symm ▸ hB_mk.symm ▸ hle)
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact (hno n hn hlt Θ hle).elim
    · exact congrArg Subtype.val (SigmaFin.eq_of_le hle).symm
    · exfalso
      exact not_polyReducible_of_finSubsetSet_lt (by omega : 1 ≤ m) hgt hA hB hAB

private lemma ne_univ_of_topologicalKrullDim_lt {X : Type*} [TopologicalSpace X] {F : Set X}
    (hlt : topologicalKrullDim F < topologicalKrullDim X) : F ≠ Set.univ := by
  rintro rfl
  exact hlt.ne (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

private lemma exists_isClosed_proper_superset_predClasses_two {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {m γ : ℕ} (hm : 3 ≤ m) (hvt : ValidDegreeTriple 2 m γ) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧ DegReducibleClassSet k 2 m γ ⊆ F ∧ F ≠ Set.univ := by
  let Θ₂ : SigmaFin k 2 := (sigmaFinTwoEquivUnit k).symm ()
  have hsub : DegReducibleClassSet k 2 m γ ⊆ PredClasses k 2 m Θ₂ := by
    intro Ξ hΞ
    obtain ⟨Θ, B, hB, A, hA, P, _, hpre⟩ := mem_degReducibleClassSet_iff.mp hΞ
    have hΘ_eq : Θ = Θ₂ := (sigmaFinTwoEquivUnit k).injective (Subsingleton.elim _ _)
    subst hΘ_eq
    rw [mem_predClasses_iff, ← hA, ← hB, PolyClass.le_iff]
    exact ⟨P, hpre⟩
  refine ⟨PredClasses k 2 m Θ₂, isClosed_predClasses (by omega) Θ₂, hsub, ?_⟩
  apply ne_univ_of_topologicalKrullDim_lt
  rw [topologicalKrullDim_predClasses ⟨γ, hvt⟩ Θ₂, topologicalKrullDim_sigmaFin (by omega : 2 ≤ m)]
  by_cases hmod : m % 2 = 0
  · simp only [hmod, ↓reduceIte]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))
  · simp only [hmod, ↓reduceIte]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))

private lemma exists_isClosed_proper_superset_deg_two {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hn : 2 ≤ n) (hm : 4 ≤ m) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧ DegReducibleClassSet k n m 2 ⊆ F ∧ F ≠ Set.univ := by
  have hsub : DegReducibleClassSet k n m 2 ⊆ EvenExceptionalClasses k m := by
    intro Ξ hΞ
    obtain ⟨Θ, B, hB, A, hA, P, hdeg, hpre⟩ := mem_degReducibleClassSet_iff.mp hΞ
    have hBn : B ∈ FinSubsetSet k n := Θ.mem_finSubsetSet_of_eq hB
    have hAm : A ∈ FinSubsetSet k m := Ξ.mem_finSubsetSet_of_eq hA
    rcases isEvenExceptionalSet_of_quadratic_reduction hn hBn hdeg hpre with
      ⟨hAodd, hex_odd⟩ | ⟨hAeven, hex_even⟩
    · have hm_eq : m = 2 * n - 1 :=
        (mem_finSubsetSet_iff.mp hAm).2.symm.trans (mem_finSubsetSet_iff.mp hAodd).2
      subst hm_eq
      exact mem_evenExceptionalClasses_iff.mpr ⟨A, hA, hex_odd⟩
    · have hm_eq : m = 2 * n :=
        (mem_finSubsetSet_iff.mp hAm).2.symm.trans (mem_finSubsetSet_iff.mp hAeven).2
      subst hm_eq
      exact mem_evenExceptionalClasses_iff.mpr ⟨A, hA, hex_even⟩
  refine ⟨EvenExceptionalClasses k m, isClosed_evenExceptionalClasses m, hsub, ?_⟩
  apply ne_univ_of_topologicalKrullDim_lt
  rw [topologicalKrullDim_evenExceptionalClasses (by omega : 3 ≤ m),
    topologicalKrullDim_sigmaFin (by omega : 2 ≤ m)]
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))

/-- For every `3 ≤ m` and `ValidDegreeTriple n m γ`, the set `DegReducibleClassSet k n m γ` of
classes in `SigmaFin k m` reducing by a degree-`γ` polynomial to some `n`-element class is
contained in a proper Zariski-closed subset of `SigmaFin k m`. -/
theorem exists_isClosed_proper_superset_degReducibleClassSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m γ : ℕ} (hm : 3 ≤ m) (hvt : ValidDegreeTriple n m γ) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧ DegReducibleClassSet k n m γ ⊆ F ∧ F ≠ Set.univ := by
  obtain ⟨hn, hnm, hlo, _⟩ := validDegreeTriple_iff.mp hvt
  by_cases hgt : n + 1 < (n - 1) * γ
  · exact exists_isClosed_proper_superset_reducible_sigmaFin_of_gt hn hnm hgt
  · rcases le_of_not_gt_univ_bound hn hvt.two_le_deg hgt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exists_isClosed_proper_superset_predClasses_two hm hvt
    · exact exists_isClosed_proper_superset_deg_two (by decide) (by omega)
    · exact exists_isClosed_proper_superset_predClasses_two hm hvt

private lemma biUnion_ne_univ_of_irreducibleSpace {X ι : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] (S : Finset ι) {F : ι → Set X} (hF : ∀ i ∈ S, IsClosed (F i))
    (hne : ∀ i ∈ S, F i ≠ Set.univ) : (⋃ i ∈ S, F i) ≠ Set.univ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact Set.empty_ne_univ
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    intro huniv
    have hcl_s : IsClosed (⋃ i ∈ s, F i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ha_ne : F a ≠ Set.univ := hne a (Finset.mem_insert_self a s)
    have hs_ne : (⋃ i ∈ s, F i) ≠ Set.univ :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨x₁, hx₁⟩ := Set.nonempty_compl.mpr ha_ne
    obtain ⟨x₂, hx₂⟩ := Set.nonempty_compl.mpr hs_ne
    obtain ⟨z, -, hz₁, hz₂⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible
        (F a)ᶜ (⋃ i ∈ s, F i)ᶜ
        (hF a (Finset.mem_insert_self a s)).isOpen_compl hcl_s.isOpen_compl
        ⟨x₁, trivial, hx₁⟩ ⟨x₂, trivial, hx₂⟩
    have hz_mem : z ∈ F a ∪ ⋃ i ∈ s, F i := huniv ▸ trivial
    exact hz_mem.elim hz₁ hz₂

/-- For every `3 ≤ m`, the classes in `SigmaFin k m` that are not $\le_p$-maximal below $\Sigma_1$
are contained in a proper Zariski-closed subvariety of `SigmaFin k m` (lines 1646–1647). -/
theorem exists_isClosed_proper_superset_compl_maxSliceSigmaFin {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {m : ℕ} (hm : 3 ≤ m) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧ (MaxSliceSigmaFin k m)ᶜ ⊆ F ∧ F ≠ Set.univ := by
  classical
  have _ : Infinite k := CharZero.infinite k
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.Ico 2 m).biUnion fun n ↦
      (Finset.Icc ((m + n - 1) / n) ((m - 1) / (n - 1))).map
        ⟨fun γ ↦ (n, γ), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpairs : ∀ p ∈ pairs, ValidDegreeTriple p.1 m p.2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨n, hn_mem, hγ_mem⟩
    rcases Finset.mem_map.mp hγ_mem with ⟨γ, hγ_Icc, rfl⟩
    rw [Finset.mem_Ico] at hn_mem
    exact (validDegreeTriple_iff_mem_Icc hn_mem.1 hn_mem.2).mpr hγ_Icc
  have hex : ∀ p : {p // p ∈ pairs},
      ∃ F : Set (SigmaFin k m), IsClosed F ∧
        DegReducibleClassSet k p.1.1 m p.1.2 ⊆ F ∧ F ≠ Set.univ :=
    fun p ↦ exists_isClosed_proper_superset_degReducibleClassSet hm (hpairs p.1 p.2)
  choose F hF_cl hF_sub hF_ne using hex
  refine ⟨⋃ p : {p // p ∈ pairs}, F p, isClosed_iUnion_of_finite hF_cl, ?_, ?_⟩
  · intro Ξ hΞ
    rw [Set.mem_compl_iff, mem_maxSliceSigmaFin_iff (by omega : 2 ≤ m)] at hΞ
    push Not at hΞ
    obtain ⟨n, hn2, hnm, Θ, hle⟩ := hΞ
    have hmem_pred : Ξ ∈ PredClasses k n m Θ := mem_predClasses_iff.mpr hle
    rw [predClasses_eq_biUnion_predClassesDeg hn2 hnm Θ, Set.mem_iUnion₂] at hmem_pred
    obtain ⟨γ, hγ_Icc, hΞ_deg⟩ := hmem_pred
    have hp_mem : (n, γ) ∈ pairs := Finset.mem_biUnion.mpr
      ⟨n, Finset.mem_Ico.mpr ⟨hn2, hnm⟩, Finset.mem_map.mpr ⟨γ, hγ_Icc, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨⟨(n, γ), hp_mem⟩, hF_sub ⟨(n, γ), hp_mem⟩ ⟨Θ, hΞ_deg⟩⟩
  · have heq : (⋃ p : {p // p ∈ pairs}, F p) =
        ⋃ p ∈ Finset.univ, F p := by simp
    rw [heq]
    exact biUnion_ne_univ_of_irreducibleSpace Finset.univ (fun p _ ↦ hF_cl p) (fun p _ ↦ hF_ne p)

/-- The non-maximal tuple locus $\mathcal{S} \subseteq D(f_m)$ consisting of distinct `m`-tuples
whose underlying set reduces polynomially to an `n`-element set for some `2 ≤ n < m`
(lines 1648–1650). -/
def NonMaxTupleSet (k : Type*) [Field k] (m : ℕ) : Set (DistinctTuple k m) :=
  {a | ∃ n : ℕ, 2 ≤ n ∧ n < m ∧ ∃ B ∈ FinSubsetSet k n, PolyReducible (Set.range a.1) B}

theorem nonMaxTupleSet_def (k : Type*) [Field k] (m : ℕ) :
    NonMaxTupleSet k m =
      {a | ∃ n : ℕ, 2 ≤ n ∧ n < m ∧ ∃ B ∈ FinSubsetSet k n,
        PolyReducible (Set.range a.1) B} := rfl

@[simp, grind =]
theorem mem_nonMaxTupleSet_iff {k : Type*} [Field k] {m : ℕ} {a : DistinctTuple k m} :
    a ∈ NonMaxTupleSet k m ↔
      ∃ n : ℕ, 2 ≤ n ∧ n < m ∧ ∃ B ∈ FinSubsetSet k n,
        PolyReducible (Set.range a.1) B := Iff.rfl

/-- For every `3 ≤ m`, `NonMaxTupleSet k m` is contained in a proper Zariski-closed subvariety of
`DistinctTuple k m` (lines 1647–1651). -/
theorem exists_isClosed_proper_superset_nonMaxTupleSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 3 ≤ m) :
    ∃ S_cl : Set (DistinctTuple k m), IsClosed S_cl ∧
      NonMaxTupleSet k m ⊆ S_cl ∧ S_cl ≠ Set.univ := by
  obtain ⟨F, hF_cl, hF_sub, hF_ne⟩ := exists_isClosed_proper_superset_compl_maxSliceSigmaFin
    (k := k) hm
  refine ⟨thetaCompMap k m ⁻¹' F, hF_cl.preimage (continuous_thetaCompMap k m), ?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn2, hnm, B, hB, hred⟩ := mem_nonMaxTupleSet_iff.mp ha
    apply hF_sub
    rw [Set.mem_compl_iff, mem_maxSliceSigmaFin_iff (by omega : 2 ≤ m)]
    push Not
    exact ⟨n, hn2, hnm, SigmaFin.mk B hB, PolyClass.le_iff.mpr hred⟩
  · intro huniv
    apply hF_ne
    ext Ξ
    obtain ⟨a, rfl⟩ := thetaCompMap_surjective k m Ξ
    exact ⟨fun _ ↦ trivial, fun _ ↦ by
      have ha : a ∈ thetaCompMap k m ⁻¹' F := huniv ▸ Set.mem_univ a
      exact ha⟩

/-- For every `2 ≤ m`, `MaxSliceSigmaFin k m` contains a nonempty Zariski-open subset of
`SigmaFin k m`. -/
theorem exists_open_nonempty_subset_maxSliceSigmaFin {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 2 ≤ m) :
    ∃ U : Set (SigmaFin k m), IsOpen U ∧ U.Nonempty ∧ U ⊆ MaxSliceSigmaFin k m := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · refine ⟨Set.univ, isOpen_univ, @Set.univ_nonempty _ (sigmaFin_two_nonempty k), fun Ξ _ ↦ ?_⟩
    rw [mem_maxSliceSigmaFin_iff le_rfl]
    intro n hn2 hlt
    omega
  · obtain ⟨F, hF_cl, hF_sub, hF_ne⟩ :=
      exists_isClosed_proper_superset_compl_maxSliceSigmaFin (k := k) hm3
    refine ⟨Fᶜ, hF_cl.isOpen_compl, Set.nonempty_compl.mpr hF_ne, ?_⟩
    intro Ξ hΞ
    by_contra hnot
    exact hΞ (hF_sub hnot)

/-- For every `3 ≤ m`, the intersection of `MaxBelowSingletonClasses k` with `SigmaFin k m` has
cardinality equal to `Cardinal.mk k`. -/
theorem cardinal_mk_maxBelowSingletonClasses_inter_sigmaFin (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 3 ≤ m) :
    Cardinal.mk ↥(MaxBelowSingletonClasses k ∩
      Set.range (Subtype.val : SigmaFin k m → PolyClass k)) = Cardinal.mk k := by
  obtain ⟨U, hU_open, hU_ne, hU_sub⟩ :=
    exists_open_nonempty_subset_maxSliceSigmaFin (k := k) (by omega : 2 ≤ m)
  have hcard_slice : Cardinal.mk (MaxSliceSigmaFin k m) = Cardinal.mk k :=
    cardinal_mk_of_superset_isOpen_nonempty_sigmaFin hm hU_open hU_ne hU_sub
  let e : MaxSliceSigmaFin k m ≃
      ↥(MaxBelowSingletonClasses k ∩ Set.range (Subtype.val : SigmaFin k m → PolyClass k)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1, rfl⟩
      invFun := fun y ↦
        ⟨⟨y.1, by obtain ⟨Ξ, hΞ⟩ := y.2.2; exact hΞ ▸ Ξ.2⟩, y.2.1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  exact (Cardinal.mk_congr e).symm.trans hcard_slice

/-- **Theorem `\label{propactwo}`** (lines 1639–1642): over an algebraically closed field `k` of
characteristic zero, there exists an antichain `C` in `SigmaGeTwo k` ($\bigcup_{m \ge 2} \Sigma_m$)
such that for every `m ≥ 2`, the slice `Subtype.val ⁻¹' C` contains a nonempty Zariski-open subset
of `SigmaFin k m`, and in particular for every `m ≥ 3`,
`C ∩ Set.range (Subtype.val : SigmaFin k m → PolyClass k)` has cardinality `Cardinal.mk k`. -/
theorem exists_large_antichain_sigmaGeTwo (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ C : Set (PolyClass k),
      C ⊆ SigmaGeTwo k ∧
      IsAntichain (· ≤ ·) C ∧
      (∀ m : ℕ, 2 ≤ m →
        ∃ U : Set (SigmaFin k m), IsOpen U ∧ U.Nonempty ∧ U ⊆ Subtype.val ⁻¹' C) ∧
      (∀ m : ℕ, 3 ≤ m →
        Cardinal.mk ↥(C ∩ Set.range (Subtype.val : SigmaFin k m → PolyClass k)) =
          Cardinal.mk k) :=
  ⟨MaxBelowSingletonClasses k,
    maxBelowSingletonClasses_subset_sigmaGeTwo k,
    isAntichain_maxBelowSingletonClasses k,
    fun _ hm ↦ exists_open_nonempty_subset_maxSliceSigmaFin hm,
    fun _ hm ↦ cardinal_mk_maxBelowSingletonClasses_inter_sigmaFin k hm⟩

/-- Counterexample to the literal $r = 1$ instance of the formula
$B = \bigcup_{h=1}^s \{h, \varepsilon h, \dots, \varepsilon^{r-1}h\}$ in the proof of Corollary
`\label{orderexcp}` (lines 1036–1047, `arXiv:2301.12771v1`): for $n = 3, r = 1, s = 3,
\varepsilon = 1$, the set $B = \{1, 2, 3\}$ belongs to `FinSubsetSet k 3`, yet the affine
involution $X \mapsto 4 - X$ stabilizes $B$, so `Nat.card (charPermGroup B) = 2 ≠ 1`. -/
theorem erratum_orderexcp_arithProg_card_ne_one (k : Type*) [Field k] [CharZero k] :
    let B : Set k := {1, 2, 3}
    B ∈ FinSubsetSet k 3 ∧
      Nat.card (charPermGroup B) = 2 ∧
      Nat.card (charPermGroup B) ≠ 1 := by
  intro B
  have hBfin : B.Finite :=
    ((Set.finite_singleton (3 : k)).insert (2 : k)).insert (1 : k)
  have hBcard : B.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by norm_num [Set.mem_insert_iff, Set.mem_singleton_iff])
        ((Set.finite_singleton (3 : k)).insert (2 : k)),
      Set.ncard_insert_of_notMem (by norm_num [Set.mem_singleton_iff])
        (Set.finite_singleton (3 : k)),
      Set.ncard_singleton]
  have hB : B ∈ FinSubsetSet k 3 := ⟨hBfin, hBcard⟩
  have h1ltB : 1 < B.ncard := by omega
  let L : LinearPoly k := ⟨-1, 4, by norm_num⟩
  have hL_B : L ∈ MulAction.stabilizer (LinearPoly k) B := by
    rw [MulAction.mem_stabilizer_iff, LinearPoly.smul_set_def]
    ext y
    simp only [B, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, LinearPoly.eval_def, L]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> [right; right; left] <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨3, Or.inr (Or.inr rfl), by norm_num⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨1, Or.inl rfl, by norm_num⟩
  let L_elem : charPolyGroup h1ltB hBfin :=
    ⟨L, (charPolyGroup_eq_stabilizer h1ltB hBfin).symm ▸ hL_B⟩
  have hL_ord : orderOf L_elem = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← Subgroup.orderOf_coe, orderOf_eq_prime (p := 2)]
    · exact LinearPoly.ext (by simp [LinearPoly.coeff_pow, L, L_elem])
        (by simp [LinearPoly.const_pow, L, L_elem])
    · intro h1
      have hc := congrArg LinearPoly.coeff h1
      norm_num [L, L_elem] at hc
  let τ := (charPermEquivPoly h1ltB hBfin).symm L_elem
  have : Finite B := hBfin.to_subtype
  have h2dvd : 2 ∣ Nat.card (charPermGroup B) := by
    have hτ : orderOf τ = 2 := (MulEquiv.orderOf_eq _ _).trans hL_ord
    exact hτ ▸ orderOf_dvd_natCard τ
  have hdvd32 := card_charPermGroup_dvd hB
  have hcard2 : Nat.card (charPermGroup B) = 2 := by
    rcases hdvd32 with h3 | h2
    · exfalso
      have h23 : 2 ∣ 3 := dvd_trans h2dvd h3
      omega
    · exact Nat.dvd_antisymm h2 h2dvd
  exact ⟨hB, hcard2, by omega⟩

end LargeAntichains

end Papers.arxiv_2301_12771
