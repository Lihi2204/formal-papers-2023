module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.IncidenceVariety
public import Papers.arxiv_2301_12771.QuadraticReductions
public import Papers.arxiv_2301_12771.SigmaDimension

import TauCeti.Topology.KrullDimension.Basic

/-!
# Krull Dimension of Predecessor Subvarieties, Partition of $\mathcal{E}_{2n}^*$, and Non-Minimality

This module formalizes the Zariski Krull dimension formulas for the degree-$\gamma$ predecessor
subvarieties $\mathcal{A}_m^\gamma(\Theta)$ and full predecessor subvarieties
$\mathcal{A}_m(\Theta) \subseteq \Sigma_m$, the one-dimensional quadratic predecessor locus and
partition of $\mathcal{E}_{2n}^*$, and the absence of $\le_p$-minimal finite-set polynomial classes
other than $[\emptyset]$ from Riccardo Camerlo and Carla Massaza, *Reducibility by polynomial
functions* (`arXiv:2301.12771v1`, `main.tex`, lines 1461–1518, 1577,
1595–1596, and 1637), proved under standard Lean axioms.

## Main declarations

- **Tuple locus $\mathcal{A}'(\gamma)$ and dimension of $\mathcal{A}_m^\gamma(\Theta)$**:
  `PredTupleSetDeg`, `incidProjPoly`, `image_incidProj_incidVariety`,
  `image_val_preimage_thetaCompMap_predClassesDeg`, `topologicalKrullDim_predTupleSetDeg`,
  `topologicalKrullDim_preimage_thetaCompMap_predClassesDeg`, `two_le_incidDim`,
  `topologicalKrullDim_predClassesDeg`.
- **Krull dimension of $\mathcal{A}_m(\Theta)$**:
  `le_div_add_mod_of_exists_validDegreeTriple`, `topologicalKrullDim_preimage_predClasses`,
  `topologicalKrullDim_predClasses`, `topologicalKrullDim_predClasses_of_dvd`,
  `topologicalKrullDim_predClasses_of_mod_pos`, `predClasses_nonempty`.
- **Quadratic predecessor dimension and partition of $\mathcal{E}_{2n}^*$**:
  `topologicalKrullDim_predClassesDeg_two_mul_two`,
  `topologicalKrullDim_predClasses_two_mul_of_three_le`,
  `evenExceptionalClasses_two_mul_eq_iUnion_predClassesDeg`,
  `evenExceptionalClasses_two_mul_eq_iUnion`, `disjoint_predClasses_two_mul`,
  `pairwise_disjoint_predClasses_two_mul`, `disjoint_predClassesDeg_two_mul_two`.
- **Absence of $\le_p$-minimal finite classes above $[\emptyset]$**:
  `FinPolyClasses`, `FinNonemptyPolyClasses`, `exists_strict_lt_of_sigmaFin_pos`,
  `not_isMin_finNonempty_polyClass`, `isMin_finPolyClasses_iff`.

## Source correspondence

- `\label{030820221312}` and Remark on positivity (lines 1461–1503): `PredTupleSetDeg`,
  `image_incidProj_incidVariety`, `topologicalKrullDim_predTupleSetDeg`,
  `topologicalKrullDim_preimage_thetaCompMap_predClassesDeg`, `two_le_incidDim`,
  `topologicalKrullDim_predClassesDeg`, `le_div_add_mod_of_exists_validDegreeTriple`,
  `topologicalKrullDim_preimage_predClasses`, `topologicalKrullDim_predClasses`,
  `topologicalKrullDim_predClasses_of_dvd`, `topologicalKrullDim_predClasses_of_mod_pos`,
  `predClasses_nonempty`.
- `\label{twontwo}`(3a), Remark on redundant degree condition, and partition of
  $\mathcal{E}_{2n}^*$ (lines 1511–1512, 1517, 1577, 1595–1596):
  `topologicalKrullDim_predClassesDeg_two_mul_two`,
  `topologicalKrullDim_predClasses_two_mul_of_three_le`,
  `evenExceptionalClasses_two_mul_eq_iUnion_predClassesDeg`,
  `evenExceptionalClasses_two_mul_eq_iUnion`, `disjoint_predClasses_two_mul`,
  `pairwise_disjoint_predClasses_two_mul`, `disjoint_predClassesDeg_two_mul_two`.
- Remark on $\le_p$-minimal classes of finite sets (line 1637): `FinPolyClasses`,
  `FinNonemptyPolyClasses`, `exists_strict_lt_of_sigmaFin_pos`,
  `not_isMin_finNonempty_polyClass`, `isMin_finPolyClasses_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Order Polynomial Set TopologicalSpace Topology

/-! ### 1. Dimension of $\mathcal{A}'(\gamma)$ and $\mathcal{A}_m^\gamma(\Theta)$ -/

section DegreePredecessorDimension

/-- The tuple locus $\mathcal{A}'(\gamma) \subseteq D(f_m) \subseteq k^m$ of distinct `m`-tuples
`a` whose underlying set `Set.range a` equals `P.eval ⁻¹' B` for some polynomial `P` of exact
degree `γ`. -/
def PredTupleSetDeg (k : Type*) [Field k] (m γ : ℕ) (B : Set k) : Set (Fin m → k) :=
  {a | a ∈ DistinctTupleSet k m ∧
    ∃ P : Polynomial k, P.natDegree = γ ∧ Set.range a = P.eval ⁻¹' B}

theorem predTupleSetDeg_def (k : Type*) [Field k] (m γ : ℕ) (B : Set k) :
    PredTupleSetDeg k m γ B =
      {a | a ∈ DistinctTupleSet k m ∧
        ∃ P : Polynomial k, P.natDegree = γ ∧ Set.range a = P.eval ⁻¹' B} := rfl

@[simp, grind =]
theorem mem_predTupleSetDeg_iff {k : Type*} [Field k] {m γ : ℕ} {B : Set k} {a : Fin m → k} :
    a ∈ PredTupleSetDeg k m γ B ↔
      a ∈ DistinctTupleSet k m ∧
        ∃ P : Polynomial k, P.natDegree = γ ∧ Set.range a = P.eval ⁻¹' B := Iff.rfl

/-- Coordinate polynomials projecting `(Fin m ⊕ Fin (γ + 1)) → k` onto the first `m` coordinates
`Fin m → k`. -/
noncomputable def incidProjPoly (k : Type*) [CommSemiring k] (m γ : ℕ) (j : Fin m) :
    MvPolynomial (Fin m ⊕ Fin (γ + 1)) k :=
  MvPolynomial.X (Sum.inl j)

theorem incidProjPoly_def (k : Type*) [CommSemiring k] (m γ : ℕ) (j : Fin m) :
    incidProjPoly k m γ j = MvPolynomial.X (Sum.inl j) := rfl

@[simp, grind =]
theorem eval_incidProjPoly {k : Type*} [CommSemiring k] {m γ : ℕ}
    (z : (Fin m ⊕ Fin (γ + 1)) → k) (j : Fin m) :
    MvPolynomial.eval z (incidProjPoly k m γ j) = z (Sum.inl j) := by
  simp [incidProjPoly_def]

/-- Projecting `IncidVariety k m γ B` onto the first `m` coordinates yields
`PredTupleSetDeg k m γ B`. -/
theorem image_incidProj_incidVariety {k : Type*} [Field k] (m γ : ℕ) (B : Set k) :
    (fun z j ↦ MvPolynomial.eval z (incidProjPoly k m γ j)) '' IncidVariety k m γ B =
      PredTupleSetDeg k m γ B := by
  ext a
  simp only [Set.mem_image, mem_incidVariety_iff, eval_incidProjPoly, mem_predTupleSetDeg_iff]
  constructor
  · rintro ⟨z, ⟨hz_amb, hdeg, hpre⟩, rfl⟩
    exact ⟨hz_amb, Matrix.polyOfCoeff (z ∘ Sum.inr), hdeg, hpre⟩
  · rintro ⟨ha_amb, P, hdeg, hpre⟩
    have hdegLT : P ∈ Polynomial.degreeLT k (γ + 1) := by
      rw [Polynomial.mem_degreeLT]
      by_cases hP0 : P = 0
      · subst hP0; exact WithBot.bot_lt_coe (γ + 1)
      · rw [Polynomial.degree_eq_natDegree hP0, hdeg]
        exact_mod_cast Nat.lt_succ_self γ
    let c : Fin (γ + 1) → k :=
      (Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).symm ⟨P, hdegLT⟩
    have hc : Matrix.polyOfCoeff c = P :=
      congrArg Subtype.val
        ((Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).apply_symm_apply ⟨P, hdegLT⟩)
    refine ⟨Sum.elim a c, ⟨ha_amb, ?_, ?_⟩, rfl⟩
    · simpa [hc] using hdeg
    · simpa [hc] using hpre

/-- Over an algebraically closed field of characteristic zero, for any representative `B` of `Θ`,
the image in `Fin m → k` of `(thetaCompMap k m) ⁻¹' PredClassesDeg k n m γ Θ` equals
`PredTupleSetDeg k m γ B`. -/
theorem image_val_preimage_thetaCompMap_predClassesDeg {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m γ : ℕ} {Θ : SigmaFin k n} {B : Set k} (hB : PolyClass.mk B = Θ.1) :
    Subtype.val '' (thetaCompMap k m ⁻¹' PredClassesDeg k n m γ Θ) =
      PredTupleSetDeg k m γ B := by
  ext a
  simp only [Set.mem_image, mem_predTupleSetDeg_iff]
  constructor
  · rintro ⟨aT, haT, rfl⟩
    have ha_mk : PolyClass.mk (Set.range aT.1) = (thetaCompMap k m aT).1 := rfl
    exact ⟨aT.2, (mem_predClassesDeg_iff_of_rep hB ha_mk).mp haT⟩
  · rintro ⟨ha_amb, hP⟩
    let aT : DistinctTuple k m := ⟨a, ha_amb⟩
    have ha_mk : PolyClass.mk (Set.range aT.1) = (thetaCompMap k m aT).1 := rfl
    exact ⟨aT, (mem_predClassesDeg_iff_of_rep hB ha_mk).mpr hP, rfl⟩

private lemma finite_fiber_incidProj {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) {B : Set k} (hB : B ∈ FinSubsetSet k n)
    (y : Fin m → k) :
    (IncidVariety k m γ B ∩
      (fun z j ↦ MvPolynomial.eval z (incidProjPoly k m γ j)) ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ DistinctTupleSet k m
  · have hy_inj : Function.Injective y := DistinctTupleSet.mem_iff_injective.mp hy
    have hAy : Set.range y ∈ FinSubsetSet k m :=
      mem_finSubsetSet_iff.mpr
        ⟨Set.finite_range y, by rw [Set.ncard_range_of_injective hy_inj, Nat.card_fin]⟩
    have hfinP := finite_polynomials_reducing_finSubsetSet hn hnm hAy hB
    let F := IncidVariety k m γ B ∩
      (fun z j ↦ MvPolynomial.eval z (incidProjPoly k m γ j)) ⁻¹' {y}
    let φ : ((Fin m ⊕ Fin (γ + 1)) → k) → Polynomial k := fun z ↦ Matrix.polyOfCoeff (z ∘ Sum.inr)
    have hsub : φ '' F ⊆ {P : Polynomial k | P.eval ⁻¹' B = Set.range y} := by
      rintro _ ⟨z, ⟨hzV, hzy⟩, rfl⟩
      have hzl : z ∘ Sum.inl = y := funext fun j ↦ by
        simpa [eval_incidProjPoly] using congrFun hzy j
      exact (hzl ▸ (mem_incidVariety_iff.mp hzV).2.2).symm
    have hinj : Set.InjOn φ F := by
      intro z₁ hz₁ z₂ hz₂ hφ
      have hz₁l : z₁ ∘ Sum.inl = y := funext fun j ↦ by
        simpa [eval_incidProjPoly] using congrFun hz₁.2 j
      have hz₂l : z₂ ∘ Sum.inl = y := funext fun j ↦ by
        simpa [eval_incidProjPoly] using congrFun hz₂.2 j
      ext u
      cases u with
      | inl j => exact (congrFun hz₁l j).trans (congrFun hz₂l j).symm
      | inr d =>
        have hc := congrArg (fun P : Polynomial k ↦ P.coeff d.1) hφ
        simpa only [φ, Matrix.coeff_polyOfCoeff, Function.comp_apply] using hc
    exact (hfinP.subset hsub).of_finite_image hinj
  · refine Set.Finite.subset Set.finite_empty fun z ⟨hzV, hzy⟩ ↦ ?_
    have hzl : z ∘ Sum.inl = y := funext fun j ↦ by
      simpa [eval_incidProjPoly] using congrFun hzy j
    exact hy (hzl ▸ (mem_incidVariety_iff.mp hzV).1)

/-- Over an algebraically closed field `k` of characteristic zero, under `ValidDegreeTriple n m γ`
and `B ∈ FinSubsetSet k n`, the projected tuple locus `PredTupleSetDeg k m γ B` has Zariski Krull
dimension `γ + 1 - (n * γ - m)`. -/
theorem topologicalKrullDim_predTupleSetDeg {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    @topologicalKrullDim {a // a ∈ PredTupleSetDeg k m γ B}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin m))) =
      ((γ + 1 - (n * γ - m) : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hn, hnm, hlo, hhi⟩ := validDegreeTriple_iff.mp hvt
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  have hcongr :=
    (Homeomorph.setCongr (image_incidProj_incidVariety m γ B)).isHomeomorph.topologicalKrullDim_eq
  rw [← hcongr,
    AlgebraicGeometry.topologicalKrullDim_image_eq_of_finite_fibers (incidProjPoly k m γ)
      (isConstructible_incidVariety hn hnm hB) (finite_fiber_incidProj hn hnm hB),
    topologicalKrullDim_incidVariety hn hnm hlo hhi hB]

/-- Over an algebraically closed field `k` of characteristic zero, under `ValidDegreeTriple n m γ`,
the tuple preimage `(thetaCompMap k m) ⁻¹' PredClassesDeg k n m γ Θ` in `DistinctTuple k m` has
topological Krull dimension `γ + 1 - (n * γ - m)`. -/
theorem topologicalKrullDim_preimage_thetaCompMap_predClassesDeg {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ)
    (Θ : SigmaFin k n) :
    topologicalKrullDim (thetaCompMap k m ⁻¹' PredClassesDeg k n m γ Θ) =
      ((γ + 1 - (n * γ - m) : ℕ) : WithBot ℕ∞) := by
  obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
  have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let emb : DistinctTuple k m → (Fin m → k) := Subtype.val
  have hemb : Topology.IsEmbedding emb := Topology.IsEmbedding.subtypeVal
  have hcongr := (Homeomorph.setCongr
    (image_val_preimage_thetaCompMap_predClassesDeg (m := m) (γ := γ)
      hB_mk)).isHomeomorph.topologicalKrullDim_eq
  exact (hemb.homeomorphImage
      (thetaCompMap k m ⁻¹' PredClassesDeg k n m γ Θ)).isHomeomorph.topologicalKrullDim_eq.trans
    (hcongr.trans (topologicalKrullDim_predTupleSetDeg hvt hB))

/-- Under `ValidDegreeTriple n m γ`, the incidence dimension `γ + 1 - (n * γ - m)` is at least
`2`. -/
theorem two_le_incidDim {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) :
    2 ≤ γ + 1 - (n * γ - m) := by
  obtain ⟨hn, _, hlo, hhi⟩ := validDegreeTriple_iff.mp hvt
  have hγ2 : 2 ≤ γ := hvt.two_le_deg
  have hmul : γ * (n - 1) = n * γ - γ := by rw [Nat.mul_sub_one, mul_comm]
  have hle : γ ≤ n * γ := Nat.le_mul_of_pos_left γ (by omega)
  rw [hmul] at hlo
  rw [mul_comm] at hhi
  omega

/-- Over an algebraically closed field `k` of characteristic zero, under `ValidDegreeTriple n m γ`,
the degree-`γ` predecessor subvariety `PredClassesDeg k n m γ Θ` in `SigmaFin k m` has topological
Krull dimension `γ + 1 - (n * γ - m) - 2`. -/
theorem topologicalKrullDim_predClassesDeg {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClassesDeg k n m γ Θ) =
      ((γ + 1 - (n * γ - m) - 2 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hn, hnm, _, _⟩ := validDegreeTriple_iff.mp hvt
  have h2le : 2 ≤ γ + 1 - (n * γ - m) := two_le_incidDim hvt
  have hpre := topologicalKrullDim_preimage_thetaCompMap_predClassesDeg hvt Θ
  have hadd : (γ + 1 - (n * γ - m) - 2) + 2 = γ + 1 - (n * γ - m) := Nat.sub_add_cancel h2le
  rw [← hadd] at hpre
  exact topologicalKrullDim_sigmaFin_of_isClosed_preimage_thetaCompMap (by omega : 2 ≤ m)
    (isClosed_predClassesDeg hnm γ Θ) hpre

end DegreePredecessorDimension

/-! ### 2. Krull Dimension of $\mathcal{A}_m(\Theta)$ -/

section FullPredecessorDimension

private lemma incidDim_sub_two_eq {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) :
    γ + 1 - (n * γ - m) - 2 = m - 1 - (n - 1) * γ := by
  obtain ⟨hn, _, hlo, hhi⟩ := validDegreeTriple_iff.mp hvt
  have hγ2 : 2 ≤ γ := hvt.two_le_deg
  have hmul : (n - 1) * γ = n * γ - γ := by rw [mul_comm, Nat.mul_sub_one, mul_comm]
  have hle : γ ≤ n * γ := Nat.le_mul_of_pos_left γ (by omega)
  rw [mul_comm γ (n - 1), hmul] at hlo
  rw [mul_comm] at hhi
  rw [hmul]
  omega

/-- When `m` and `n` admit a valid degree `γ` (`∃ γ, ValidDegreeTriple n m γ`) and `0 < m % n`,
the quotient `e = m / n` and remainder `t = m % n` satisfy `n ≤ e + t`. -/
theorem le_div_add_mod_of_exists_validDegreeTriple {n m : ℕ}
    (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (hmod : 0 < m % n) :
    n ≤ m / n + m % n := by
  have ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨hn, _, hlo₀, hhi₀⟩ := validDegreeTriple_iff.mp hγ₀
  have hdiv : (m / n) * n + m % n = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  have he_lt : m / n < γ₀ := by
    by_contra hle
    have hge : γ₀ * n ≤ (m / n) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have he1_le : (m / n + 1) * (n - 1) + 1 ≤ m :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.succ_le_of_lt he_lt)) 1).trans hlo₀
  have h1 : (m / n + 1) * (n - 1) = (m / n) * (n - 1) + (n - 1) :=
    Nat.succ_mul (m / n) (n - 1)
  have h2 : (m / n) * (n - 1) = (m / n) * n - m / n := Nat.mul_sub_one (m / n) n
  have h3 : m / n ≤ (m / n) * n := Nat.le_mul_of_pos_right (m / n) (by omega)
  rw [h1, h2] at he1_le
  omega

private lemma validDegreeTriple_div_of_mod_eq_zero {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hmod : m % n = 0) : ValidDegreeTriple n m (m / n) := by
  have hdiv : (m / n) * n = m := by
    rw [mul_comm]
    have h := Nat.div_add_mod m n
    rwa [hmod, add_zero] at h
  have he_ge1 : 1 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul : (m / n) * (n - 1) = (m / n) * n - m / n := Nat.mul_sub_one (m / n) n
  have hle : m / n ≤ (m / n) * n := Nat.le_mul_of_pos_right (m / n) (by omega)
  refine validDegreeTriple_iff.mpr ⟨hn, hnm, ?_, hdiv.ge⟩
  rw [hmul]
  omega

private lemma validDegreeTriple_div_succ_of_mod_pos {n m : ℕ}
    (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (hmod : 0 < m % n) :
    ValidDegreeTriple n m (m / n + 1) := by
  have ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨hn, hnm, hlo₀, hhi₀⟩ := validDegreeTriple_iff.mp hγ₀
  have hdiv : (m / n) * n + m % n = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  have hlt : m % n < n := Nat.mod_lt m (by omega)
  have he_lt : m / n < γ₀ := by
    by_contra hle
    have hge : γ₀ * n ≤ (m / n) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have he1_lo : (m / n + 1) * (n - 1) + 1 ≤ m :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.succ_le_of_lt he_lt)) 1).trans hlo₀
  have he1_hi : m ≤ (m / n + 1) * n := by
    rw [Nat.succ_mul]
    omega
  exact validDegreeTriple_iff.mpr ⟨hn, hnm, he1_lo, he1_hi⟩

private lemma max_predClassesDeg_dim_nat {n m : ℕ} (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) :
    (∀ γ : ℕ, ValidDegreeTriple n m γ →
      γ + 1 - (n * γ - m) - 2 ≤
        if m % n = 0 then m / n - 1 else m / n + m % n - n) ∧
    ∃ γ_opt : ℕ, ValidDegreeTriple n m γ_opt ∧
      γ_opt + 1 - (n * γ_opt - m) - 2 =
        if m % n = 0 then m / n - 1 else m / n + m % n - n := by
  have ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨hn, hnm, _, _⟩ := validDegreeTriple_iff.mp hγ₀
  have hdiv : (m / n) * n + m % n = m := by rw [mul_comm]; exact Nat.div_add_mod m n
  by_cases ht0 : m % n = 0
  · simp only [ht0, ↓reduceIte]
    have hm_eq : (m / n) * n = m := by omega
    have hvt_e : ValidDegreeTriple n m (m / n) := validDegreeTriple_div_of_mod_eq_zero hn hnm ht0
    have hval_e : m / n + 1 - (n * (m / n) - m) - 2 = m / n - 1 := by
      have hcomm : n * (m / n) = (m / n) * n := mul_comm n (m / n)
      have he_ge2 : 2 ≤ m / n := hvt_e.two_le_deg
      omega
    refine ⟨fun γ hvt ↦ ?_, m / n, hvt_e, hval_e⟩
    have hhi := (validDegreeTriple_iff.mp hvt).2.2.2
    have he_le : m / n ≤ γ := by
      by_contra hlt
      have hle : (γ + 1) * n ≤ (m / n) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at hle
      omega
    rw [incidDim_sub_two_eq hvt, ← hval_e, incidDim_sub_two_eq hvt_e]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left (n - 1) he_le) (m - 1)
  · have ht_pos : 0 < m % n := Nat.pos_of_ne_zero ht0
    simp only [ht0, ↓reduceIte]
    have hvt_e1 : ValidDegreeTriple n m (m / n + 1) :=
      validDegreeTriple_div_succ_of_mod_pos hex ht_pos
    have hn_le : n ≤ m / n + m % n := le_div_add_mod_of_exists_validDegreeTriple hex ht_pos
    have hval_e1 : (m / n + 1) + 1 - (n * (m / n + 1) - m) - 2 = m / n + m % n - n := by
      have hexp : n * (m / n + 1) = (m / n) * n + n := by rw [Nat.mul_succ, mul_comm]
      have hlt : m % n < n := Nat.mod_lt m (by omega)
      omega
    refine ⟨fun γ hvt ↦ ?_, m / n + 1, hvt_e1, hval_e1⟩
    have hhi := (validDegreeTriple_iff.mp hvt).2.2.2
    have he1_le : m / n + 1 ≤ γ := by
      by_contra hlt
      have hle : γ * n ≤ (m / n) * n := Nat.mul_le_mul_right n (by omega)
      omega
    rw [incidDim_sub_two_eq hvt, ← hval_e1, incidDim_sub_two_eq hvt_e1]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left (n - 1) he1_le) (m - 1)

/-- Over an algebraically closed field `k` of characteristic zero, when `m` and `n` satisfy
`∃ γ, ValidDegreeTriple n m γ`, the predecessor subvariety `PredClasses k n m Θ` in `SigmaFin k m`
has topological Krull dimension `m / n - 1` if `m % n = 0` and `m / n + m % n - n` if
`0 < m % n`. -/
theorem topologicalKrullDim_predClasses {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClasses k n m Θ) =
      if m % n = 0 then ((m / n - 1 : ℕ) : WithBot ℕ∞)
      else ((m / n + m % n - n : ℕ) : WithBot ℕ∞) := by
  have ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨hn, hnm, _, _⟩ := validDegreeTriple_iff.mp hγ₀
  let I : Finset ℕ := Finset.Icc ((m + n - 1) / n) ((m - 1) / (n - 1))
  have hiun : PredClasses k n m Θ = ⋃ γ : I, PredClassesDeg k n m γ.1 Θ := by
    rw [predClasses_eq_biUnion_predClassesDeg hn hnm Θ]
    ext Ξ; simp [I]
  have hcl : ∀ γ : I, IsClosed (PredClassesDeg k n m γ.1 Θ) := fun γ ↦
    isClosed_predClassesDeg hnm γ.1 Θ
  rw [(Homeomorph.setCongr hiun).isHomeomorph.topologicalKrullDim_eq,
    AlgebraicGeometry.topologicalKrullDim_iUnion_of_isClosed hcl]
  set d_max : ℕ := if m % n = 0 then m / n - 1 else m / n + m % n - n
  have hrhs : (if m % n = 0 then ((m / n - 1 : ℕ) : WithBot ℕ∞)
      else ((m / n + m % n - n : ℕ) : WithBot ℕ∞)) = ((d_max : ℕ) : WithBot ℕ∞) := by
    dsimp only [d_max]; split_ifs <;> rfl
  rw [hrhs]
  obtain ⟨hub, γ_opt, hvt_opt, hval_opt⟩ := max_predClassesDeg_dim_nat hex
  refine le_antisymm (iSup_le fun γ ↦ ?_) ?_
  · have hvt : ValidDegreeTriple n m γ.1 := (validDegreeTriple_iff_mem_Icc hn hnm).mpr γ.2
    rw [topologicalKrullDim_predClassesDeg hvt Θ]
    exact_mod_cast hub γ.1 hvt
  · let idx_opt : I := ⟨γ_opt, (validDegreeTriple_iff_mem_Icc hn hnm).mp hvt_opt⟩
    refine le_iSup_of_le idx_opt ?_
    rw [topologicalKrullDim_predClassesDeg hvt_opt Θ, hval_opt]

/-- Over an algebraically closed field `k` of characteristic zero, for `2 ≤ n`, `n < m`, `n ∣ m`,
and `Θ : SigmaFin k n`, `PredClasses k n m Θ` has topological Krull dimension `m / n - 1`. -/
theorem topologicalKrullDim_predClasses_of_dvd {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hdvd : n ∣ m) (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClasses k n m Θ) = ((m / n - 1 : ℕ) : WithBot ℕ∞) := by
  have hmod : m % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hex : ∃ γ : ℕ, ValidDegreeTriple n m γ :=
    ⟨m / n, validDegreeTriple_div_of_mod_eq_zero hn hnm hmod⟩
  rw [topologicalKrullDim_predClasses hex Θ]
  simp [hmod]

/-- Over an algebraically closed field `k` of characteristic zero, when
`∃ γ, ValidDegreeTriple n m γ` and `0 < m % n`, `PredClasses k n m Θ` has topological Krull
dimension `m / n + m % n - n`. -/
theorem topologicalKrullDim_predClasses_of_mod_pos {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (hmod : 0 < m % n)
    (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClasses k n m Θ) = ((m / n + m % n - n : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_predClasses hex Θ]
  simp [hmod.ne']

/-- Over an algebraically closed field `k` of characteristic zero, under
`∃ γ, ValidDegreeTriple n m γ`, the tuple preimage `(thetaCompMap k m) ⁻¹' PredClasses k n m Θ` in
`DistinctTuple k m` has topological Krull dimension `m / n + 1` if `m % n = 0` and
`m / n + m % n - n + 2` otherwise. -/
theorem topologicalKrullDim_preimage_predClasses {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n m : ℕ} (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (Θ : SigmaFin k n) :
    topologicalKrullDim (thetaCompMap k m ⁻¹' PredClasses k n m Θ) =
      if m % n = 0 then ((m / n + 1 : ℕ) : WithBot ℕ∞)
      else ((m / n + m % n - n + 2 : ℕ) : WithBot ℕ∞) := by
  have ⟨γ₀, hγ₀⟩ := hex
  obtain ⟨hn, hnm, _, _⟩ := validDegreeTriple_iff.mp hγ₀
  rw [topologicalKrullDim_preimage_thetaCompMap_of_isClosed (by omega : 2 ≤ m)
      (isClosed_predClasses hnm Θ),
    topologicalKrullDim_predClasses hex Θ]
  by_cases hmod : m % n = 0
  · simp only [hmod, ↓reduceIte]
    have he_pos : 1 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hadd : 2 + (m / n - 1) = m / n + 1 := by omega
    exact_mod_cast hadd
  · simp only [hmod, ↓reduceIte]
    have hadd : 2 + (m / n + m % n - n) = m / n + m % n - n + 2 := by omega
    exact_mod_cast hadd

/-- Over an algebraically closed field `k` of characteristic zero, whenever `m` and `n` satisfy
`∃ γ, ValidDegreeTriple n m γ`, every `Θ : SigmaFin k n` admits at least one predecessor in
`SigmaFin k m`. -/
theorem predClasses_nonempty {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ}
    (hex : ∃ γ : ℕ, ValidDegreeTriple n m γ) (Θ : SigmaFin k n) :
    (PredClasses k n m Θ).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdim := topologicalKrullDim_predClasses hex Θ
  rw [hempty] at hdim
  have _ : IsEmpty (IrreducibleCloseds ↥(∅ : Set (SigmaFin k m))) :=
    ⟨fun C ↦ by obtain ⟨⟨_, hx⟩, _⟩ := C.isIrreducible.nonempty; exact hx⟩
  rw [topologicalKrullDim, Order.krullDim_eq_bot] at hdim
  split_ifs at hdim <;> exact WithBot.bot_ne_coe hdim

end FullPredecessorDimension

/-! ### 3. Quadratic Predecessor Dimension and Partition of $\mathcal{E}_{2n}^*$ -/

section QuadraticPredecessorPartition

/-- Over an algebraically closed field `k` of characteristic zero, for `2 ≤ n` and
`Θ : SigmaFin k n`, the family `PredClassesDeg k n (2 * n) 2 Θ` of classes in `SigmaFin k (2 * n)`
reducing quadratically to `Θ` has topological Krull dimension `1`. -/
theorem topologicalKrullDim_predClassesDeg_two_mul_two {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 2 ≤ n) (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClassesDeg k n (2 * n) 2 Θ) = 1 := by
  have hvt : ValidDegreeTriple n (2 * n) 2 :=
    validDegreeTriple_iff.mpr ⟨hn, by omega, by omega, by omega⟩
  rw [topologicalKrullDim_predClassesDeg hvt Θ]
  have hval : 2 + 1 - (n * 2 - 2 * n) - 2 = 1 := by omega
  rw [hval]
  rfl

/-- Over an algebraically closed field `k` of characteristic zero, for `3 ≤ n` and
`Θ : SigmaFin k n`, the full predecessor family `PredClasses k n (2 * n) Θ` in `SigmaFin k (2 * n)`
coincides with `PredClassesDeg k n (2 * n) 2 Θ` and has topological Krull dimension `1`. -/
theorem topologicalKrullDim_predClasses_two_mul_of_three_le {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) (Θ : SigmaFin k n) :
    topologicalKrullDim (PredClasses k n (2 * n) Θ) = 1 := by
  rw [← predClassesDeg_two_eq_predClasses_of_three_le hn Θ]
  exact topologicalKrullDim_predClassesDeg_two_mul_two (by omega) Θ

/-- Over an algebraically closed field `k` of characteristic zero, for `2 ≤ n`, the even-order
exceptional locus `EvenExceptionalClasses k (2 * n)` is the union over `Θ : SigmaFin k n` of the
one-dimensional quadratic predecessor subvarieties `PredClassesDeg k n (2 * n) 2 Θ`. -/
theorem evenExceptionalClasses_two_mul_eq_iUnion_predClassesDeg {k : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n) :
    EvenExceptionalClasses k (2 * n) =
      ⋃ Θ : SigmaFin k n, PredClassesDeg k n (2 * n) 2 Θ := by
  ext Ξ
  simp only [Set.mem_iUnion]
  constructor
  · exact exists_quadratic_reduction_of_mem_evenExceptionalClasses_even hn
  · rintro ⟨Θ, B, hB, A, hA, P, hdeg, hpre⟩
    have hBn : B ∈ FinSubsetSet k n := Θ.mem_finSubsetSet_of_eq hB
    have hA2n : A ∈ FinSubsetSet k (2 * n) := Ξ.mem_finSubsetSet_of_eq hA
    rcases isEvenExceptionalSet_of_quadratic_reduction hn hBn hdeg hpre with
      ⟨hAodd, _⟩ | ⟨_, hex⟩
    · have hcard_odd : A.ncard = 2 * n - 1 := (mem_finSubsetSet_iff.mp hAodd).2
      have hcard_even : A.ncard = 2 * n := (mem_finSubsetSet_iff.mp hA2n).2
      omega
    · exact mem_evenExceptionalClasses_iff.mpr ⟨A, hA, hex⟩

/-- Over an algebraically closed field `k` of characteristic zero, for `3 ≤ n`,
`EvenExceptionalClasses k (2 * n)` is the union of the one-dimensional predecessor subvarieties
`PredClasses k n (2 * n) Θ` indexed by `Θ : SigmaFin k n`. -/
theorem evenExceptionalClasses_two_mul_eq_iUnion {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] {n : ℕ} (hn : 3 ≤ n) :
    EvenExceptionalClasses k (2 * n) =
      ⋃ Θ : SigmaFin k n, PredClasses k n (2 * n) Θ := by
  rw [evenExceptionalClasses_two_mul_eq_iUnion_predClassesDeg (by omega)]
  exact Set.iUnion_congr fun Θ ↦ predClassesDeg_two_eq_predClasses_of_three_le hn Θ

/-- Over an algebraically closed field `k` of characteristic zero, distinct classes `Θ₁ ≠ Θ₂` in
`SigmaFin k n` have disjoint predecessor loci in `SigmaFin k (2 * n)`. -/
theorem disjoint_predClasses_two_mul {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {Θ₁ Θ₂ : SigmaFin k n} (hne : Θ₁ ≠ Θ₂) :
    Disjoint (PredClasses k n (2 * n) Θ₁) (PredClasses k n (2 * n) Θ₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (eq_of_sigmaFin_two_mul_le (mem_predClasses_iff.mp h₁) (mem_predClasses_iff.mp h₂))

/-- Over an algebraically closed field `k` of characteristic zero, the predecessor loci
`Θ ↦ PredClasses k n (2 * n) Θ` on `SigmaFin k n` are pairwise disjoint. -/
theorem pairwise_disjoint_predClasses_two_mul (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℕ) :
    Pairwise (Function.onFun Disjoint (PredClasses k n (2 * n))) :=
  fun _ _ hne ↦ disjoint_predClasses_two_mul hne

/-- Over an algebraically closed field `k` of characteristic zero, distinct classes `Θ₁ ≠ Θ₂` in
`SigmaFin k n` have disjoint quadratic predecessor loci `PredClassesDeg k n (2 * n) 2 Θ₁` and
`PredClassesDeg k n (2 * n) 2 Θ₂`. -/
theorem disjoint_predClassesDeg_two_mul_two {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {Θ₁ Θ₂ : SigmaFin k n} (hne : Θ₁ ≠ Θ₂) :
    Disjoint (PredClassesDeg k n (2 * n) 2 Θ₁) (PredClassesDeg k n (2 * n) 2 Θ₂) := by
  have hsub : ∀ Θ : SigmaFin k n, PredClassesDeg k n (2 * n) 2 Θ ⊆ PredClasses k n (2 * n) Θ := by
    rintro Θ Ξ ⟨B, hB, A, hA, P, _, hpre⟩
    rw [mem_predClasses_iff, ← hA, ← hB, PolyClass.le_iff]
    exact ⟨P, hpre⟩
  exact (disjoint_predClasses_two_mul hne).mono (hsub Θ₁) (hsub Θ₂)

end QuadraticPredecessorPartition

/-! ### 4. Absence of $\le_p$-Minimal Finite-Set Classes Above $[\emptyset]$ -/

section NonMinimalityOfFiniteClasses

/-- The family of polynomial bireducibility classes of finite subsets of `k`. -/
def FinPolyClasses (k : Type*) [CommSemiring k] : Set (PolyClass k) :=
  {Θ | ∃ A : Set k, A.Finite ∧ PolyClass.mk A = Θ}

theorem finPolyClasses_def (k : Type*) [CommSemiring k] :
    FinPolyClasses k = {Θ | ∃ A : Set k, A.Finite ∧ PolyClass.mk A = Θ} := rfl

@[simp, grind =]
theorem mem_finPolyClasses_iff {k : Type*} [CommSemiring k] {Θ : PolyClass k} :
    Θ ∈ FinPolyClasses k ↔ ∃ A : Set k, A.Finite ∧ PolyClass.mk A = Θ := Iff.rfl

/-- The family of polynomial bireducibility classes of finite nonempty subsets of `k`. -/
def FinNonemptyPolyClasses (k : Type*) [CommSemiring k] : Set (PolyClass k) :=
  {Θ | ∃ A : Set k, A.Finite ∧ A.Nonempty ∧ PolyClass.mk A = Θ}

theorem finNonemptyPolyClasses_def (k : Type*) [CommSemiring k] :
    FinNonemptyPolyClasses k =
      {Θ | ∃ A : Set k, A.Finite ∧ A.Nonempty ∧ PolyClass.mk A = Θ} := rfl

@[simp, grind =]
theorem mem_finNonemptyPolyClasses_iff {k : Type*} [CommSemiring k] {Θ : PolyClass k} :
    Θ ∈ FinNonemptyPolyClasses k ↔ ∃ A : Set k, A.Finite ∧ A.Nonempty ∧ PolyClass.mk A = Θ :=
  Iff.rfl

/-- Over an algebraically closed field `k` of characteristic zero, every finite nonempty polynomial
class `Θ : SigmaFin k n` (`1 ≤ n`) admits a strictly smaller finite polynomial class
`Ξ : SigmaFin k m` with `n < m` and `Ξ.1 < Θ.1`. -/
theorem exists_strict_lt_of_sigmaFin_pos {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n) (Θ : SigmaFin k n) :
    ∃ m > n, ∃ Ξ : SigmaFin k m, Ξ.1 < Θ.1 := by
  obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
  have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hA2 : ({0, 1} : Set k) ∈ FinSubsetSet k 2 :=
      mem_finSubsetSet_iff.mpr ⟨(Set.finite_singleton 1).insert 0, Set.ncard_pair zero_ne_one⟩
    refine ⟨2, by decide, SigmaFin.mk ({0, 1} : Set k) hA2, ?_⟩
    rw [SigmaFin.val_mk, ← hB_mk, lt_iff_le_not_ge, PolyClass.le_iff, PolyClass.le_iff]
    exact ⟨polyReducible_finSubsetSet_one hA2 hB,
      not_polyReducible_of_finSubsetSet_lt (by decide) (by decide) hB hA2⟩
  · have hex : ∃ γ : ℕ, ValidDegreeTriple n (2 * n - 1) γ :=
      ⟨2, validDegreeTriple_two_mul_sub_one hn2⟩
    obtain ⟨Ξ, hΞ⟩ := predClasses_nonempty hex Θ
    obtain ⟨A, hA, hAΞ⟩ := Ξ.exists_rep
    have hA_mk : PolyClass.mk A = Ξ.1 := congrArg Subtype.val hAΞ
    refine ⟨2 * n - 1, by omega, Ξ, ?_⟩
    refine lt_of_le_not_ge (mem_predClasses_iff.mp hΞ) ?_
    rw [← hB_mk, ← hA_mk, PolyClass.le_iff]
    exact not_polyReducible_of_finSubsetSet_lt (by omega) (by omega) hB hA

/-- Over an algebraically closed field `k` of characteristic zero, no polynomial class of a finite
nonempty subset of `k` is minimal under polynomial reducibility among finite nonempty polynomial
classes. -/
theorem not_isMin_finNonempty_polyClass {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (Θ : FinNonemptyPolyClasses k) : ¬ IsMin Θ := by
  obtain ⟨A, hAfin, hAne, hA_mk⟩ := mem_finNonemptyPolyClasses_iff.mp Θ.2
  have hn_pos : 1 ≤ A.ncard := (Set.ncard_pos hAfin).mpr hAne
  have hAn : A ∈ FinSubsetSet k A.ncard := mem_finSubsetSet_iff.mpr ⟨hAfin, rfl⟩
  obtain ⟨m, hm, Ξ, hlt⟩ := exists_strict_lt_of_sigmaFin_pos hn_pos (SigmaFin.mk A hAn)
  rw [SigmaFin.val_mk, hA_mk] at hlt
  obtain ⟨B, hBm, hBΞ⟩ := Ξ.exists_rep
  obtain ⟨hBfin, hBcard⟩ := mem_finSubsetSet_iff.mp hBm
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let Ξ' : FinNonemptyPolyClasses k :=
    ⟨Ξ.1, mem_finNonemptyPolyClasses_iff.mpr ⟨B, hBfin, hBne, congrArg Subtype.val hBΞ⟩⟩
  intro hmin
  have hle : (Ξ' : PolyClass k) ≤ (Θ : PolyClass k) := hlt.le
  exact hlt.not_ge (hmin hle)

/-- Over an algebraically closed field `k` of characteristic zero, among all polynomial classes of
finite subsets of `k`, `[∅]` is the unique minimal element under polynomial reducibility. -/
theorem isMin_finPolyClasses_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (Θ : FinPolyClasses k) :
    IsMin Θ ↔ Θ.1 = PolyClass.mk ∅ := by
  constructor
  · intro hmin
    obtain ⟨A, hAfin, hA_mk⟩ := mem_finPolyClasses_iff.mp Θ.2
    by_cases hAe : A = ∅
    · rw [← hA_mk, hAe]
    · have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAe
      let Θ' : FinNonemptyPolyClasses k :=
        ⟨Θ.1, mem_finNonemptyPolyClasses_iff.mpr ⟨A, hAfin, hAne, hA_mk⟩⟩
      refine (not_isMin_finNonempty_polyClass Θ' fun Ξ' hle ↦ ?_).elim
      obtain ⟨B, hBfin, _, hB_mk⟩ := mem_finNonemptyPolyClasses_iff.mp Ξ'.2
      exact hmin (b := ⟨Ξ'.1, mem_finPolyClasses_iff.mpr ⟨B, hBfin, hB_mk⟩⟩) hle
  · intro h0 Ξ hle
    obtain ⟨B, _, hB_mk⟩ := mem_finPolyClasses_iff.mp Ξ.2
    change Θ.1 ≤ Ξ.1
    have hle' : Ξ.1 ≤ PolyClass.mk ∅ := h0 ▸ hle
    rw [← hB_mk, PolyClass.le_iff] at hle'
    have hBe : B = ∅ := eq_empty_of_polyReducible_empty hle'
    rw [h0, ← hB_mk, hBe]

end NonMinimalityOfFiniteClasses

end Papers.arxiv_2301_12771
