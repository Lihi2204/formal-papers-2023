module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Geometry.Sphere.RotationAveraging
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Papers.arxiv_2309_07956.TwistedPurity
import Mathlib.Algebra.Order.Chebyshev

/-!
# Haar-Random Fermionic Sphere Measure, 4-Point Moments, and Exact Haar Purity

This module formalizes the exact finite-$l$ Haar-measure results of Appendix E
(`\label{app:Haar_purity}`, lines 642–673) of *Classifying fermionic states via many-body
correlation measures* (`arXiv:2309.07956v1`). All results are proved under standard Lean axioms.

## Main declarations

* `NParticleIndex`, `card_nParticleIndex`, `realSphereToFock`,
  `isNParticleState_realSphereToFock`, `fockNormSq_realSphereToFock`: occupation-basis index
  type of cardinality $d = \binom{l}{n}$ and canonical embedding of the real unit sphere
  $S^{d-1} \subset \mathbb{R}^d$ into normalized $n$-particle states in `FockSpace l`.
* `TauCeti.Probability.uniformSphereMeasure`, `Convex.orthogonalHaarMeasure`,
  `Convex.specialOrthogonalHaarMeasure`, `Convex.specialOrthogonalSubgroup`,
  `Convex.isGroupInvariantMeasure_uniformSphereMeasure`,
  `haarAvgTwistedPurity_eq_integral_orthogonalHaarMeasure`,
  `haarAvgTwistedPurity_eq_integral_specialOrthogonalHaarMeasure`: canonical normalized
  spherical probability measure on the real $n$-fermion state sphere with its $O(d)$- and
  $SO(d)$-invariance, and bridge identities to the normalized Haar measures on $O(d)$ and
  (for $d \ge 2$) $SO(d)$.
* `four_point_haar_moment`: exact four-point spherical moment identity via orthogonal symmetry
  (sign flips, coordinate transpositions, and $45^\circ$ planar involutions) and unit-sphere
  contraction.
* `haarAvgTwistedPurity`, `haarContractionTerm1`, `haarContractionTerm2`, `haarContractionTerm3`,
  `haarAvgTwistedPurity_eq_sum_contractions`, `haarContractionTerm1_eq`,
  `haarContractionTerm2_eq`, `haarContractionTerm3_eq_zero`: definition of $\langle \omega_k
  \rangle$, expansion into the three Kronecker contractions, and exact combinatorial evaluation
  of each contraction, including the $(-1)^k$ fermionic exchange sign in the second contraction.
* `haarAvgTwistedPurity_eq`, `haarAvgTwistedPurity_eq_paper_binomial`,
  `haarAvgTwistedPurity_eq_paper_factorial`, `haarAvgTwistedPurityPrinted`,
  `haarAvgTwistedPurity_eq_printed_of_even`, `haarAvgTwistedPurity_four_two_one`,
  `haarAvgTwistedPurityPrinted_four_two_one`, `haarAvgTwistedPurity_six_three_three`:
  closed-form binomial and factorial formulas for $\langle \omega_k \rangle$, agreement with the
  printed formula for even $k$, and real-carrier counterexamples for odd $k$ at
  $(l, n, k) = (4, 2, 1)$ and $(6, 3, 3)$.

## Source correspondence

* Lines 644–647, Eq. (45): `NParticleIndex`, `realSphereToFock`,
  `TauCeti.Probability.uniformSphereMeasure`, `haarAvgTwistedPurity`,
  `haarAvgTwistedPurity_eq_integral_twoCopyNormSq`,
  `haarAvgTwistedPurity_eq_integral_orthogonalHaarMeasure`,
  `haarAvgTwistedPurity_eq_integral_specialOrthogonalHaarMeasure`.
* Lines 648–652, Eq. (46): `four_point_haar_moment`.
* Lines 654–657, Eqs. (47)–(48): `haarAvgTwistedPurity_eq_sum_contractions`.
* Lines 659–667, Eqs. (49)–(51): `haarContractionTerm1_eq`, `haarContractionTerm2_eq`,
  `haarContractionTerm3_eq_zero`.
* Lines 669–672, Eq. (52): `haarAvgTwistedPurity_eq`,
  `haarAvgTwistedPurity_eq_paper_binomial`, `haarAvgTwistedPurity_eq_paper_factorial`,
  `haarAvgTwistedPurityPrinted`.

## Formalization Notes

* Appendix E, Eqs. (50) and (52) (`\label{eq:Haar}`, lines 663, 671): each nonvanishing summand
  in the second contraction $\sum \langle A | \Psi_I \Psi^\dagger_J | B \rangle \langle B |
  \Psi^\dagger_I \Psi_J | A \rangle$ carries the fermionic shuffle-sign product
  $\sigma(I, J) \sigma(J, I) = (-1)^{k^2} = (-1)^k$ rather than $+1$, and the third contraction
  vanishes for $k \ge 1$ (equaling $\binom{l}{n}$ at $k = 0$). Consequently the second term in
  Eq. (52) carries a factor $(-1)^k$: it agrees with the printed formula for all even $k$,
  whereas for $(l, n, k) = (4, 2, 1)$ the true Haar average is $1/4 \le 1$ while the printed
  formula gives $5/4 > 1$ (exceeding $\omega_1 \le 1$), and for $(l, n, k) = (6, 3, 3)$ the true
  twisted purity vanishes identically on the real sphere ($\langle \omega_3 \rangle = 0$) while
  the printed formula gives $1/11$.
-/

public section

namespace Papers.arxiv_2309_07956

open MeasureTheory
open scoped BigOperators Convex Topology

/-! ### 1. Real $n$-fermion unit sphere and $O(d)$/$SO(d)$-invariant Haar measure -/

section RealHaarSphere

/-- Index type of $n$-fermion occupation subsets of `Fin l`, of cardinality $d = \binom{l}{n}$. -/
abbrev NParticleIndex (l n : ℕ) : Type := {A : Finset (Fin l) // A.card = n}

/-- The number of $n$-fermion basis states on `l` modes is $\binom{l}{n}$. -/
theorem card_nParticleIndex (l n : ℕ) :
    Fintype.card (NParticleIndex l n) = l.choose n := by
  simp

/-- When $n \le l$, the $n$-particle index set is nonempty. -/
theorem nonempty_nParticleIndex {l n : ℕ} (hnl : n ≤ l) : Nonempty (NParticleIndex l n) :=
  Fintype.card_pos_iff.mp (by rw [card_nParticleIndex]; exact Nat.choose_pos hnl)

/-- Dimension of the real $n$-fermion amplitude space `EuclideanSpace ℝ (NParticleIndex l n)`. -/
theorem finrank_nParticleEuclideanSpace (l n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (NParticleIndex l n)) = l.choose n := by
  rw [finrank_euclideanSpace, card_nParticleIndex]

/-- When $n \le l$, the real $n$-fermion Euclidean space is nontrivial. -/
theorem nontrivial_nParticleEuclideanSpace {l n : ℕ} (hnl : n ≤ l) :
    Nontrivial (EuclideanSpace ℝ (NParticleIndex l n)) := by
  obtain ⟨i₀⟩ := nonempty_nParticleIndex hnl
  refine ⟨0, WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0), fun h ↦ ?_⟩
  have hi := congrArg (fun x : EuclideanSpace ℝ (NParticleIndex l n) ↦ x i₀) h
  simp at hi

/-- Canonical embedding of a unit vector $u$ on the real $n$-fermion sphere into `FockSpace l` via
$\ket{u} = \sum_{|A|=n} u_A \ket{A}$. -/
def realSphereToFock {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) : FockSpace l :=
  fun S ↦ if h : S.card = n then (u.1 ⟨S, h⟩ : ℂ) else 0

theorem realSphereToFock_def {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    realSphereToFock u = fun S ↦ if h : S.card = n then (u.1 ⟨S, h⟩ : ℂ) else 0 := by rfl

@[simp] theorem realSphereToFock_apply {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) (S : Finset (Fin l)) :
    realSphereToFock u S = if h : S.card = n then (u.1 ⟨S, h⟩ : ℂ) else 0 := by rfl

theorem realSphereToFock_apply_coe {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) (A : NParticleIndex l n) :
    realSphereToFock u A.1 = (u.1 A : ℂ) := by simp [A.2]

theorem realSphereToFock_apply_of_card_ne {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) {S : Finset (Fin l)}
    (hS : S.card ≠ n) : realSphereToFock u S = 0 := by simp [hS]

/-- Basis expansion $\ket{u} = \sum_{|A|=n} u_A \ket{A}$ of `realSphereToFock u`. -/
theorem realSphereToFock_eq_sum_fockBasis {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    realSphereToFock u = ∑ A : NParticleIndex l n, (u.1 A : ℂ) • fockBasis A.1 := by
  ext S
  simp only [Finset.sum_apply, Pi.smul_apply, fockBasis_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, realSphereToFock_apply]
  by_cases hS : S.card = n
  · simp only [hS, dite_true]
    have hsum :
        (∑ A : NParticleIndex l n, if S = A.1 then (u.1 A : ℂ) else 0) =
          ∑ A : NParticleIndex l n, if A = ⟨S, hS⟩ then (u.1 A : ℂ) else 0 :=
      Finset.sum_congr rfl fun A _ ↦ by
        simp [show (S = A.1) ↔ (A = ⟨S, hS⟩) from
          ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩]
    simp [hsum]
  · simp only [hS, dite_false]
    exact (Finset.sum_eq_zero fun A _ ↦ ite_eq_right_iff.mpr fun hSA ↦ absurd (hSA ▸ A.2) hS).symm

/-- Every point on the real $n$-fermion sphere embeds as an $n$-particle Fock state. -/
theorem isNParticleState_realSphereToFock {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    IsNParticleState n (realSphereToFock u) := by
  rw [isNParticleState_iff]
  intro S hS; by_contra hne; exact hS (realSphereToFock_apply_of_card_ne u hne)

/-- Coordinates of any unit vector in `EuclideanSpace ℝ ι` have sum of squares equal to `1`. -/
theorem sum_sq_euclideanSphere {ι : Type*} [Fintype ι]
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i : ι, (u.1 i) ^ 2 = 1 := by
  have hsq : ‖u.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Every point on the real $n$-fermion sphere embeds as a normalized Fock state. -/
@[simp] theorem fockNormSq_realSphereToFock {l n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    fockNormSq (realSphereToFock u) = 1 := by
  rw [fockNormSq_def]
  have hsub :
      ∑ S : Finset (Fin l), Complex.normSq (realSphereToFock u S) =
        ∑ A : NParticleIndex l n, (u.1 A) ^ 2 := by
    have hsplit :
        ∑ S : Finset (Fin l), Complex.normSq (realSphereToFock u S) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S ↦ S.card = n),
            (if h : S.card = n then (u.1 ⟨S, h⟩) ^ 2 else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : S.card = n <;> simp [hS, Complex.normSq_ofReal, sq]
    rw [hsplit]
    refine Finset.sum_bij (fun S hS ↦ ⟨S, (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun A _ ↦ ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, Subtype.ext rfl⟩)
      (fun S hS ↦ by simp [(Finset.mem_filter.mp hS).2])
  rw [hsub, sum_sq_euclideanSphere]

private lemma continuous_sphere_coord {ι : Type*} [Fintype ι] (i : ι) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.1 i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ ι)).continuous).comp
    continuous_subtype_val

private lemma continuous_sum_aux {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset α) {f : α → X → Y}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The embedding `realSphereToFock` is continuous. -/
theorem continuous_realSphereToFock (l n : ℕ) :
    Continuous (realSphereToFock (l := l) (n := n)) := by
  refine continuous_pi fun S ↦ ?_
  by_cases hS : S.card = n
  · simp only [realSphereToFock_apply, hS, dite_true]
    exact Complex.continuous_ofReal.comp (continuous_sphere_coord (⟨S, hS⟩ : NParticleIndex l n))
  · simp only [realSphereToFock_apply, hS, dite_false]; exact continuous_const

/-- The twisted purity restricted to the real $n$-fermion sphere is continuous. -/
theorem continuous_twistedPurity_realSphereToFock (l n k : ℕ) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
      twistedPurity k (realSphereToFock u)) := by
  have hcoord : ∀ S : Finset (Fin l),
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        realSphereToFock u S) :=
    fun S ↦ (continuous_apply S).comp (continuous_realSphereToFock l n)
  simp only [twistedPurity_eq_sum_pluckerComponent, pluckerComponent_def]
  refine continuous_sum_aux _ fun A _ ↦ continuous_sum_aux _ fun B _ ↦ ?_
  exact Continuous.pow (Continuous.norm (continuous_sum_aux _ fun R _ ↦
    (continuous_const.mul (hcoord (A ∪ R))).mul (hcoord (B \ R)))) 2

private lemma integrable_of_continuous_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ hC u (Set.mem_univ u))

private lemma integral_sum_of_continuous_sphere {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] (s : Finset α)
    {f : α → Metric.sphere (0 : E) 1 → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    ∫ u, (∑ a ∈ s, f a u) ∂μ = ∑ a ∈ s, ∫ u, f a u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (integrable_of_continuous_sphere (hf a (Finset.mem_insert_self a s)))
      (integrable_of_continuous_sphere
        (continuous_sum_aux s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma continuous_sum_fintype {α X Y : Type*} [Fintype α] [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] {f : α → X → Y}
    (hf : ∀ a : α, Continuous (f a)) : Continuous (fun x ↦ ∑ a : α, f a x) :=
  continuous_sum_aux Finset.univ fun a _ ↦ hf a

private lemma integral_sum_fintype {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {f : α → Metric.sphere (0 : E) 1 → ℝ} (hf : ∀ a : α, Continuous (f a)) :
    ∫ u, (∑ a : α, f a u) ∂μ = ∑ a : α, ∫ u, f a u ∂μ :=
  integral_sum_of_continuous_sphere Finset.univ fun a _ ↦ hf a

end RealHaarSphere

/-! ### 2. Exact four-point spherical moment via orthogonal symmetry -/

section FourPointMoment

private noncomputable def coordSignFlip {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ if k = i then -x k else x k)
      map_add' := fun x y ↦ by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hinv : Function.Involutive f := fun x ↦ by
    ext k; simp only [f, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring
  { LinearEquiv.ofInvolutive f hinv with
    norm_map' := fun x ↦ by
      change ‖f x‖ = ‖x‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
      split_ifs <;> ring }

private lemma coordSignFlip_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace ℝ ι) (k : ι) :
    coordSignFlip i x k = if k = i then -x k else x k := rfl

private noncomputable def planeHalfTurn {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  let s : ℝ := Real.sqrt 2
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦
        if k = i then (x i + x j) / s else if k = j then (x i - x j) / s else x k
      map_add' := fun x y ↦ by ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : Function.Involutive f := fun x ↦ by
    ext k
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, hij.symm]
      rw [← add_div, div_div, hs2]; ring
    · by_cases hkj : k = j
      · subst hkj; simp only [hki, ↓reduceIte]
        rw [← sub_div, div_div, hs2]; ring
      · simp [hki, hkj]
  { LinearEquiv.ofInvolutive f hinv with
    norm_map' := fun x ↦ by
      change ‖f x‖ = ‖x‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      have hpair : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
      have hrest :
          ∑ k ∈ Finset.univ \ {i, j}, (f x k) ^ 2 = ∑ k ∈ Finset.univ \ {i, j}, (x k) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])
          have hkj : k ≠ j := fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])
          simp [f, hki, hkj]
      rw [hrest, Finset.sum_pair hij, Finset.sum_pair hij]
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hij.symm]
      rw [div_pow, div_pow, ← add_div, sq s, hs2]; ring }

private lemma planeHalfTurn_apply_left {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (x : EuclideanSpace ℝ ι) :
    planeHalfTurn hij x i = (x i + x j) / Real.sqrt 2 := by simp [planeHalfTurn]

private lemma four_point_eq_zero_of_unpaired {ι : Type*} [Fintype ι]
    {μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hμ : Convex.IsGroupInvariantMeasure ⊤ μ) {A B C D : ι}
    (hnot : ¬ ((A = B ∧ C = D) ∨ (A = C ∧ B = D) ∨ (A = D ∧ B = C))) :
    ∫ u, u.1 A * u.1 B * u.1 C * u.1 D ∂μ = 0 := by
  classical
  have hex : ∃ i : ι,
      (A = i ∧ B ≠ i ∧ C ≠ i ∧ D ≠ i) ∨ (A ≠ i ∧ B = i ∧ C ≠ i ∧ D ≠ i) ∨
      (A ≠ i ∧ B ≠ i ∧ C = i ∧ D ≠ i) ∨ (A ≠ i ∧ B ≠ i ∧ C ≠ i ∧ D = i) := by
    by_cases hAB : A = B
    · subst hAB
      have hCD : C ≠ D := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
      by_cases hAC : A = C
      · subst hAC; exact ⟨D, Or.inr <| Or.inr <| Or.inr ⟨hCD, hCD, hCD, rfl⟩⟩
      · exact ⟨C, Or.inr <| Or.inr <| Or.inl ⟨hAC, hAC, rfl, hCD.symm⟩⟩
    · by_cases hAC : A = C
      · subst hAC
        have hBD : B ≠ D := fun h ↦ hnot (Or.inr (Or.inl ⟨rfl, h⟩))
        exact ⟨B, Or.inr <| Or.inl ⟨hAB, rfl, hAB, hBD.symm⟩⟩
      · by_cases hAD : A = D
        · subst hAD
          have hBC : B ≠ C := fun h ↦ hnot (Or.inr (Or.inr ⟨rfl, h⟩))
          exact ⟨B, Or.inr <| Or.inl ⟨hAB, rfl, hBC.symm, hAB⟩⟩
        · exact ⟨A, Or.inl ⟨rfl, Ne.symm hAB, Ne.symm hAC, Ne.symm hAD⟩⟩
  obtain ⟨i, hi⟩ := hex
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
    fun u ↦ u.1 A * u.1 B * u.1 C * u.1 D
  have hinv := hμ.integral_comp_toHomeomorphSphere (Subgroup.mem_top (coordSignFlip i)) ψ
  have hneg : ∀ u, ψ (Convex.toHomeomorphSphere (coordSignFlip i) u) = -ψ u := fun u ↦ by
    simp only [ψ, Convex.toHomeomorphSphere_apply, coordSignFlip_apply]
    rcases hi with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      simp [h1, h2, h3, h4]
  simp only [hneg, integral_neg] at hinv
  dsimp only [ψ] at hinv; linarith

/-- Any $O(E)$-invariant probability measure on the unit sphere of `EuclideanSpace ℝ ι` (`ι`
nonempty) satisfies the exact four-point isotropic moment formula. -/
theorem four_point_spherical_moment {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)} [IsProbabilityMeasure μ]
    (hμ : Convex.IsGroupInvariantMeasure ⊤ μ) (A B C D : ι) :
    ∫ u, u.1 A * u.1 B * u.1 C * u.1 D ∂μ =
      (1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) *
        ((if A = B ∧ C = D then 1 else 0) +
          (if A = C ∧ B = D then 1 else 0) +
          (if A = D ∧ B = C then 1 else 0)) := by
  have hcont : ∀ k : ι, Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ u.1 k) :=
    continuous_sphere_coord
  have hα_eq : ∀ i j : ι, ∫ u, (u.1 i) ^ 4 ∂μ = ∫ u, (u.1 j) ^ 4 ∂μ := fun i j ↦ by
    let g := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hinv := hμ.integral_comp_toHomeomorphSphere (Subgroup.mem_top g) (fun u ↦ (u.1 i) ^ 4)
    have hcomp : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (v.1 i) ^ 4)
          (Convex.toHomeomorphSphere g u) = (u.1 j) ^ 4 := fun u ↦ by
      simp [Convex.toHomeomorphSphere_apply, g, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft'_apply]
    simp_rw [hcomp] at hinv
    exact hinv.symm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set α : ℝ := ∫ u, (u.1 i₀) ^ 4 ∂μ
  set β : ℝ := α / 3
  have hβ_eq : ∀ {i j : ι}, i ≠ j → ∫ u, (u.1 i) ^ 2 * (u.1 j) ^ 2 ∂μ = β := by
    intro i j hij
    have hinv := hμ.integral_comp_toHomeomorphSphere (Subgroup.mem_top (planeHalfTurn hij))
      (fun u ↦ (u.1 i) ^ 4)
    have hsqrt4 : (Real.sqrt 2) ^ 4 = 4 := by
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    let f : Fin 5 → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
      ![fun u ↦ (u.1 i) ^ 4,
        fun u ↦ 4 * (u.1 i * u.1 i * u.1 i * u.1 j),
        fun u ↦ 6 * ((u.1 i) ^ 2 * (u.1 j) ^ 2),
        fun u ↦ 4 * (u.1 i * u.1 j * u.1 j * u.1 j),
        fun u ↦ (u.1 j) ^ 4]
    have hf_cont : ∀ m ∈ (Finset.univ : Finset (Fin 5)), Continuous (f m) := fun m _ ↦ by
      fin_cases m <;> dsimp [f]
      · exact (hcont i).pow 4
      · exact continuous_const.mul ((((hcont i).mul (hcont i)).mul (hcont i)).mul (hcont j))
      · exact continuous_const.mul (((hcont i).pow 2).mul ((hcont j).pow 2))
      · exact continuous_const.mul ((((hcont i).mul (hcont j)).mul (hcont j)).mul (hcont j))
      · exact (hcont j).pow 4
    have hexpand : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (v.1 i) ^ 4)
          (Convex.toHomeomorphSphere (planeHalfTurn hij) u) =
          (∑ m : Fin 5, f m u) * (1 / 4 : ℝ) := fun u ↦ by
      simp only [Convex.toHomeomorphSphere_apply, planeHalfTurn_apply_left, div_pow, hsqrt4,
        Fin.sum_univ_five, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hexpand] at hinv
    rw [integral_mul_const, integral_sum_of_continuous_sphere Finset.univ hf_cont,
      Fin.sum_univ_five] at hinv
    dsimp [f] at hinv
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      four_point_eq_zero_of_unpaired hμ (by simp [hij] : ¬ ((i = i ∧ i = j) ∨ _)),
      four_point_eq_zero_of_unpaired hμ (by simp [hij] : ¬ ((i = j ∧ j = j) ∨ _)),
      hα_eq i i₀, hα_eq j i₀] at hinv
    simp only [β]; linarith
  have hpair_int : ∀ i j : ι,
      ∫ u, (u.1 i) ^ 2 * (u.1 j) ^ 2 ∂μ = β + if i = j then 2 * β else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      have h4 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          (u.1 i) ^ 2 * (u.1 i) ^ 2 = (u.1 i) ^ 4 := fun _ ↦ by ring
      simp only [h4, ↓reduceIte, hα_eq i i₀, β]; ring
    · simp [hij, hβ_eq hij]
  have hsum_one : ∑ i : ι, ∑ j : ι, ∫ u, (u.1 i) ^ 2 * (u.1 j) ^ 2 ∂μ = 1 := by
    have hc_ij : ∀ p : ι × ι, Continuous
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ (u.1 p.1) ^ 2 * (u.1 p.2) ^ 2) :=
      fun p ↦ ((hcont p.1).pow 2).mul ((hcont p.2).pow 2)
    rw [← Fintype.sum_prod_type (f := fun p : ι × ι ↦ ∫ u, (u.1 p.1) ^ 2 * (u.1 p.2) ^ 2 ∂μ),
      ← integral_sum_fintype hc_ij]
    have hsq1 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (∑ p : ι × ι, (u.1 p.1) ^ 2 * (u.1 p.2) ^ 2) = 1 := fun u ↦ by
      rw [Fintype.sum_prod_type (f := fun p : ι × ι ↦ (u.1 p.1) ^ 2 * (u.1 p.2) ^ 2)]
      calc ∑ i : ι, ∑ j : ι, (u.1 i) ^ 2 * (u.1 j) ^ 2
          = (∑ i : ι, (u.1 i) ^ 2) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [sum_sq_euclideanSphere u, one_pow]
    simp [hsq1]
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_denom : d * (d + 2) ≠ 0 := by
    have : 0 < d := Nat.cast_pos.mpr Fintype.card_pos; positivity
  have hβ_val : β = 1 / (d * (d + 2)) := by
    have heval : (∑ i : ι, ∑ j : ι, ∫ u, (u.1 i) ^ 2 * (u.1 j) ^ 2 ∂μ) = d * (d + 2) * β := by
      simp_rw [hpair_int, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      simp only [d]; ring
    rw [hsum_one] at heval; rw [eq_div_iff hd_denom]; linear_combination -heval
  rw [← hβ_val]
  by_cases hpair : (A = B ∧ C = D) ∨ (A = C ∧ B = D) ∨ (A = D ∧ B = C)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hfn : (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          u.1 A * u.1 A * u.1 C * u.1 C) = fun u ↦ (u.1 A) ^ 2 * (u.1 C) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hfn, hpair_int A C]
      by_cases hAC : A = C
      · simp [hAC]; ring
      · simp [hAC]
    · have hfn : (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          u.1 A * u.1 B * u.1 A * u.1 B) = fun u ↦ (u.1 A) ^ 2 * (u.1 B) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hfn, hpair_int A B]
      by_cases hAB : A = B
      · simp [hAB]; ring
      · simp [hAB, eq_comm]
    · have hfn : (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          u.1 A * u.1 B * u.1 B * u.1 A) = fun u ↦ (u.1 A) ^ 2 * (u.1 B) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hfn, hpair_int A B]
      by_cases hAB : A = B
      · simp [hAB]; ring
      · simp [hAB, eq_comm]
  · rw [four_point_eq_zero_of_unpaired hμ hpair]
    simp [show ¬ (A = B ∧ C = D) from fun h ↦ hpair (Or.inl h),
      show ¬ (A = C ∧ B = D) from fun h ↦ hpair (Or.inr (Or.inl h)),
      show ¬ (A = D ∧ B = C) from fun h ↦ hpair (Or.inr (Or.inr h))]

/-- Exact four-point Haar correlation function on the real $n$-fermion unit sphere ($n \le l$,
$d = \binom{l}{n}$):
$\langle u_A u_B u_C u_D \rangle = \frac{1}{d(d+2)} (\delta_{AB}\delta_{CD} +
\delta_{AC}\delta_{BD} + \delta_{AD}\delta_{BC})$. -/
theorem four_point_haar_moment {l n : ℕ} (hnl : n ≤ l)
    (A B C D : NParticleIndex l n) :
    ∫ u, u.1 A * u.1 B * u.1 C * u.1 D
        ∂(TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (NParticleIndex l n))) =
      (1 / ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))) *
        ((if A = B ∧ C = D then 1 else 0) +
          (if A = C ∧ B = D then 1 else 0) +
          (if A = D ∧ B = C then 1 else 0)) := by
  classical
  have : Nonempty (NParticleIndex l n) := nonempty_nParticleIndex hnl
  have : Nontrivial (EuclideanSpace ℝ (NParticleIndex l n)) :=
    nontrivial_nParticleEuclideanSpace hnl
  simpa [card_nParticleIndex] using
    four_point_spherical_moment
      (Convex.isGroupInvariantMeasure_uniformSphereMeasure ⊤) A B C D

end FourPointMoment

/-! ### 3. Exact Haar-averaged twisted purity and real-carrier erratum counterexamples -/

section ExactHaarPurity

/-- Haar-averaged order-$k$ twisted purity $\langle \omega_k \rangle$ over real $n$-fermion states
on $l$ modes. -/
noncomputable def haarAvgTwistedPurity (l n k : ℕ) : ℝ :=
  ∫ u, twistedPurity k (realSphereToFock u)
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (NParticleIndex l n)))

theorem haarAvgTwistedPurity_def (l n k : ℕ) :
    haarAvgTwistedPurity l n k =
      ∫ u, twistedPurity k (realSphereToFock u)
        ∂(TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (NParticleIndex l n))) := by rfl

/-- Two-copy Plücker norm-squared representation
$\langle \omega_k \rangle = \frac{1}{(k!)^2} \langle \|\Omega^k (\ket{u} \otimes \ket{u})\|^2
\rangle$. -/
theorem haarAvgTwistedPurity_eq_integral_twoCopyNormSq (l n k : ℕ) :
    haarAvgTwistedPurity l n k =
      (1 / ((k.factorial : ℝ) ^ 2)) *
        ∫ u, twoCopyNormSq ((pluckerOp l ^ k)
          (twoCopyState (realSphereToFock u) (realSphereToFock u)))
          ∂(TauCeti.Probability.uniformSphereMeasure
            (EuclideanSpace ℝ (NParticleIndex l n))) := by
  rw [haarAvgTwistedPurity_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [twistedPurity_def, twoCopyNormSq_smul]
  simp

/-- At order $k = 0$, the Haar-averaged twisted purity equals `1` whenever $n \le l$. -/
@[simp] theorem haarAvgTwistedPurity_zero {l n : ℕ} (hnl : n ≤ l) :
    haarAvgTwistedPurity l n 0 = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (NParticleIndex l n)) :=
    nontrivial_nParticleEuclideanSpace hnl
  rw [haarAvgTwistedPurity_def]; simp [twistedPurity_zero]

/-- Haar-averaged order-$k$ twisted purity expressed as an integral over the normalized Haar
measure on the orthogonal group $O(d)$ acting on any base unit state `v`. -/
theorem haarAvgTwistedPurity_eq_integral_orthogonalHaarMeasure {l n : ℕ} (k : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    haarAvgTwistedPurity l n k =
      ∫ g : EuclideanSpace ℝ (NParticleIndex l n) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (NParticleIndex l n),
        twistedPurity k (realSphereToFock (Convex.toHomeomorphSphere g v))
        ∂(Convex.orthogonalHaarMeasure (EuclideanSpace ℝ (NParticleIndex l n))) := by
  have hev : Measurable (fun g : EuclideanSpace ℝ (NParticleIndex l n) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (NParticleIndex l n) ↦ Convex.toHomeomorphSphere g v) :=
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_id.prodMk continuous_const)).measurable
  rw [haarAvgTwistedPurity_def, ← Convex.map_orthogonalHaarMeasure_toHomeomorphSphere v]
  exact integral_map hev.aemeasurable
    (continuous_twistedPurity_realSphereToFock l n k).aestronglyMeasurable

/-- For $d = \binom{l}{n} \ge 2$, Haar-averaged order-$k$ twisted purity equals the integral over
the normalized Haar measure on $SO(d)$ acting on any base unit state `v`. -/
theorem haarAvgTwistedPurity_eq_integral_specialOrthogonalHaarMeasure {l n : ℕ}
    (hd : 2 ≤ l.choose n) (k : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    haarAvgTwistedPurity l n k =
      ∫ g : Convex.specialOrthogonalSubgroup (EuclideanSpace ℝ (NParticleIndex l n)),
        twistedPurity k (realSphereToFock (Convex.toHomeomorphSphere g.1 v))
        ∂(Convex.specialOrthogonalHaarMeasure (EuclideanSpace ℝ (NParticleIndex l n))) := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (NParticleIndex l n)) := by
    rw [finrank_nParticleEuclideanSpace]; exact hd
  have hev : Measurable (fun g : Convex.specialOrthogonalSubgroup
        (EuclideanSpace ℝ (NParticleIndex l n)) ↦ Convex.toHomeomorphSphere g.1 v) :=
    (Convex.continuous_toHomeomorphSphere_prod.comp
      (continuous_subtype_val.prodMk continuous_const)).measurable
  rw [haarAvgTwistedPurity_def,
    ← Convex.map_specialOrthogonalHaarMeasure_toHomeomorphSphere hfin v]
  exact integral_map hev.aemeasurable
    (continuous_twistedPurity_realSphereToFock l n k).aestronglyMeasurable

/-- Real matrix element $\mathrm{Re}\,\langle A | \Psi_I \Psi^\dagger_J | C \rangle$ in the
occupation basis. -/
def twistedBasisMatrixElem {l : ℕ} (A I J C : Finset (Fin l)) : ℝ :=
  (fockInner (fockBasis A) (annihMonomial I (createMonomial J (fockBasis C)))).re

/-- Real matrix element $\mathrm{Re}\,\langle B | \Psi^\dagger_I \Psi_J | D \rangle$ in the
occupation basis. -/
def normalBasisMatrixElem {l : ℕ} (B I J D : Finset (Fin l)) : ℝ :=
  (fockInner (fockBasis B) (createMonomial I (annihMonomial J (fockBasis D)))).re

theorem fockInner_annihMonomial_createMonomial_fockBasis {l : ℕ} (A I J C : Finset (Fin l)) :
    fockInner (fockBasis A) (annihMonomial I (createMonomial J (fockBasis C))) =
      if Disjoint C J ∧ Disjoint A I ∧ A ∪ I = C ∪ J then
        ((shuffleSign C J * shuffleSign A I : ℤ) : ℂ)
      else 0 := by
  rw [createMonomial_fockBasis]
  split_ifs with hCJ hcond hcond'
  · rcases hcond with ⟨_, hAI, hAunion⟩
    have hIsub : I ⊆ C ∪ J := hAunion ▸ Finset.subset_union_right
    have hAeq : A = (C ∪ J) \ I := by rw [← hAunion, Finset.union_sdiff_cancel_right hAI]
    rw [map_smul, annihMonomial_fockBasis, ite_eq_left_iff.mpr fun h ↦ absurd hIsub h,
      smul_smul, fockInner_smul_right, fockInner_fockBasis,
      ite_eq_left_iff.mpr fun h ↦ absurd hAeq h, ← hAeq]
    push_cast; ring
  · rw [map_smul, annihMonomial_fockBasis]
    split_ifs with hIsub
    · rw [smul_smul, fockInner_smul_right, fockInner_fockBasis,
        ite_eq_right_iff.mpr fun hAeq ↦ ?_, mul_zero]
      exact absurd ⟨hCJ, hAeq ▸ Finset.sdiff_disjoint,
        hAeq ▸ Finset.sdiff_union_of_subset hIsub⟩ hcond
    · simp
  · exact absurd hcond'.1 hCJ
  · simp

theorem fockInner_createMonomial_annihMonomial_fockBasis {l : ℕ} (B I J D : Finset (Fin l)) :
    fockInner (fockBasis B) (createMonomial I (annihMonomial J (fockBasis D))) =
      if J ⊆ D ∧ I ⊆ B ∧ D \ J = B \ I then
        ((shuffleSign (D \ J) J * shuffleSign (B \ I) I : ℤ) : ℂ)
      else 0 := by
  rw [annihMonomial_fockBasis]
  split_ifs with hJD hcond hcond'
  · rcases hcond with ⟨_, hIB, hsdiff⟩
    have hdisj : Disjoint (D \ J) I := hsdiff ▸ Finset.sdiff_disjoint
    have hBeq : B = (D \ J) ∪ I := by rw [hsdiff, Finset.sdiff_union_of_subset hIB]
    rw [map_smul, createMonomial_fockBasis, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h,
      smul_smul, fockInner_smul_right, fockInner_fockBasis,
      ite_eq_left_iff.mpr fun h ↦ absurd hBeq h, hsdiff]
    push_cast; ring
  · rw [map_smul, createMonomial_fockBasis]
    split_ifs with hdisj
    · rw [smul_smul, fockInner_smul_right, fockInner_fockBasis,
        ite_eq_right_iff.mpr fun hBeq ↦ ?_, mul_zero]
      exact absurd ⟨hJD, hBeq ▸ Finset.subset_union_right,
        by rw [hBeq, Finset.union_sdiff_cancel_right hdisj]⟩ hcond
    · simp
  · exact absurd hcond'.1 hJD
  · simp

theorem twistedBasisMatrixElem_eq {l : ℕ} (A I J C : Finset (Fin l)) :
    twistedBasisMatrixElem A I J C =
      if Disjoint C J ∧ Disjoint A I ∧ A ∪ I = C ∪ J then
        ((shuffleSign C J * shuffleSign A I : ℤ) : ℝ)
      else 0 := by
  rw [twistedBasisMatrixElem, fockInner_annihMonomial_createMonomial_fockBasis]
  split_ifs <;> simp

theorem normalBasisMatrixElem_eq {l : ℕ} (B I J D : Finset (Fin l)) :
    normalBasisMatrixElem B I J D =
      if J ⊆ D ∧ I ⊆ B ∧ D \ J = B \ I then
        ((shuffleSign (D \ J) J * shuffleSign (B \ I) I : ℤ) : ℝ)
      else 0 := by
  rw [normalBasisMatrixElem, fockInner_createMonomial_annihMonomial_fockBasis]
  split_ifs <;> simp

private lemma coe_twistedBasisMatrixElem {l : ℕ} (A I J C : Finset (Fin l)) :
    (twistedBasisMatrixElem A I J C : ℂ) =
      fockInner (fockBasis A) (annihMonomial I (createMonomial J (fockBasis C))) := by
  rw [twistedBasisMatrixElem_eq, fockInner_annihMonomial_createMonomial_fockBasis]
  split_ifs <;> simp

private lemma coe_normalBasisMatrixElem {l : ℕ} (B I J D : Finset (Fin l)) :
    (normalBasisMatrixElem B I J D : ℂ) =
      fockInner (fockBasis B) (createMonomial I (annihMonomial J (fockBasis D))) := by
  rw [normalBasisMatrixElem_eq, fockInner_createMonomial_annihMonomial_fockBasis]
  split_ifs <;> simp

/-- First Wick contraction sum
$\sum_{|I|,|J|=k} \sum_{|A|,|B|=n} \langle A | \Psi_I \Psi^\dagger_J | A \rangle
\langle B | \Psi^\dagger_I \Psi_J | B \rangle$. -/
def haarContractionTerm1 (l n k : ℕ) : ℝ :=
  ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
    ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
      twistedBasisMatrixElem A.1 I.1 J.1 A.1 * normalBasisMatrixElem B.1 I.1 J.1 B.1

/-- Second Wick contraction sum
$\sum_{|I|,|J|=k} \sum_{|A|,|B|=n} \langle A | \Psi_I \Psi^\dagger_J | B \rangle
\langle B | \Psi^\dagger_I \Psi_J | A \rangle$. -/
def haarContractionTerm2 (l n k : ℕ) : ℝ :=
  ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
    ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
      twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem B.1 I.1 J.1 A.1

/-- Third Wick contraction sum
$\sum_{|I|,|J|=k} \sum_{|A|,|B|=n} \langle A | \Psi_I \Psi^\dagger_J | B \rangle
\langle A | \Psi^\dagger_I \Psi_J | B \rangle$. -/
def haarContractionTerm3 (l n k : ℕ) : ℝ :=
  ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
    ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
      twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem A.1 I.1 J.1 B.1

theorem haarContractionTerm1_def (l n k : ℕ) :
    haarContractionTerm1 l n k =
      ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
        ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
          twistedBasisMatrixElem A.1 I.1 J.1 A.1 * normalBasisMatrixElem B.1 I.1 J.1 B.1 := by rfl

theorem haarContractionTerm2_def (l n k : ℕ) :
    haarContractionTerm2 l n k =
      ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
        ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
          twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem B.1 I.1 J.1 A.1 := by rfl

theorem haarContractionTerm3_def (l n k : ℕ) :
    haarContractionTerm3 l n k =
      ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
        ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
          twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem A.1 I.1 J.1 B.1 := by rfl

/-- Quartic coordinate expansion of `twistedPurity k (realSphereToFock u)` on the real sphere. -/
theorem twistedPurity_realSphereToFock_eq_quartic_sum {l n k : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1) :
    twistedPurity k (realSphereToFock u) =
      ∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k,
        ∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n,
          ∑ B : NParticleIndex l n, ∑ D : NParticleIndex l n,
            (u.1 A * u.1 C * u.1 B * u.1 D) *
              (twistedBasisMatrixElem A.1 I.1 J.1 C.1 * normalBasisMatrixElem B.1 I.1 J.1 D.1) := by
  apply Complex.ofReal_injective
  rw [twistedPurity_eq_trace_rdm_mul_twistedRdm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  have htw : twistedRdm k (realSphereToFock u) I J =
      ∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n,
        (u.1 A : ℂ) * (u.1 C : ℂ) * (twistedBasisMatrixElem A.1 I.1 J.1 C.1 : ℂ) := by
    rw [twistedRdm_apply, realSphereToFock_eq_sum_fockBasis, fockInner_sum_left]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [map_sum, map_sum, fockInner_sum_right]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [map_smul, map_smul, fockInner_smul_left, fockInner_smul_right, Complex.star_def,
      Complex.conj_ofReal, coe_twistedBasisMatrixElem, mul_assoc]
  have hrdm : rdm k (realSphereToFock u) J I =
      ∑ B : NParticleIndex l n, ∑ D : NParticleIndex l n,
        (u.1 B : ℂ) * (u.1 D : ℂ) * (normalBasisMatrixElem B.1 I.1 J.1 D.1 : ℂ) := by
    rw [rdm_apply, realSphereToFock_eq_sum_fockBasis, fockInner_sum_left]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [map_sum, map_sum, fockInner_sum_right]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [map_smul, map_smul, fockInner_smul_left, fockInner_smul_right, Complex.star_def,
      Complex.conj_ofReal, coe_normalBasisMatrixElem, mul_assoc]
  rw [hrdm, htw, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun D _ ↦ by ring

private lemma sum_three_delta_contractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ι → ι → ℝ) :
    (∑ A : ι, ∑ C : ι, ∑ B : ι, ∑ D : ι,
      ((if A = C ∧ B = D then (1 : ℝ) else 0) + (if A = B ∧ C = D then 1 else 0) +
        (if A = D ∧ C = B then 1 else 0)) * g A C B D) =
      (∑ A : ι, ∑ B : ι, g A A B B) + (∑ A : ι, ∑ B : ι, g A B B A) +
        (∑ A : ι, ∑ B : ι, g A B A B) := by
  have ht : ∀ (X Y u v : ι) (x : ℝ),
      (if u = X ∧ v = Y then (1 : ℝ) else 0) * x =
        if X = u then if Y = v then x else 0 else 0 := fun X Y u v x ↦ by
    by_cases h1 : X = u <;> by_cases h2 : Y = v <;> simp [h1, h2, eq_comm]
  have h1 : ∀ A C B D : ι, (if A = C ∧ B = D then (1 : ℝ) else 0) * g A C B D =
      if C = A then if D = B then g A C B D else 0 else 0 := fun A C B D ↦ ht C D A B _
  have h2 : ∀ A C B D : ι, (if A = B ∧ C = D then (1 : ℝ) else 0) * g A C B D =
      if B = A then if D = C then g A C B D else 0 else 0 := fun A C B D ↦ ht B D A C _
  have h3 : ∀ A C B D : ι, (if A = D ∧ C = B then (1 : ℝ) else 0) * g A C B D =
      if D = A then if B = C then g A C B D else 0 else 0 := fun A C B D ↦ ht D B A C _
  simp_rw [add_mul, h1, h2, h3, Finset.sum_add_distrib]
  have hs1 : (∑ A : ι, ∑ C : ι, ∑ B : ι, ∑ D : ι,
      if C = A then if D = B then g A C B D else 0 else 0) =
      ∑ A : ι, ∑ B : ι, g A A B B := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hinner : ∀ C : ι, (∑ B : ι, ∑ D : ι,
        if C = A then if D = B then g A C B D else 0 else 0) =
        if C = A then ∑ B : ι, g A C B B else 0 := fun C ↦ by
      split_ifs with hCA <;> simp [Finset.sum_ite_eq']
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs2 : (∑ A : ι, ∑ C : ι, ∑ B : ι, ∑ D : ι,
      if B = A then if D = C then g A C B D else 0 else 0) =
      ∑ A : ι, ∑ C : ι, g A C A C := by
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    have hinner : ∀ B : ι, (∑ D : ι, if B = A then if D = C then g A C B D else 0 else 0) =
        if B = A then g A C B C else 0 := fun B ↦ by
      split_ifs with hBA <;> simp [Finset.sum_ite_eq']
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs3 : (∑ A : ι, ∑ C : ι, ∑ B : ι, ∑ D : ι,
      if D = A then if B = C then g A C B D else 0 else 0) =
      ∑ A : ι, ∑ C : ι, g A C C A := by
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
    have hinner : ∀ B : ι, (∑ D : ι, if D = A then if B = C then g A C B D else 0 else 0) =
        if B = C then g A C B A else 0 := fun B ↦ by simp [Finset.sum_ite_eq']
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs1, hs2, hs3]; ring

/-- Expansion of $\langle \omega_k \rangle$ into the three four-point Haar contractions. -/
theorem haarAvgTwistedPurity_eq_sum_contractions {l n k : ℕ} (hnl : n ≤ l) :
    haarAvgTwistedPurity l n k =
      (1 / ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))) *
        (haarContractionTerm1 l n k + haarContractionTerm2 l n k +
          haarContractionTerm3 l n k) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (NParticleIndex l n))
  have hcont : ∀ p : NParticleIndex l n,
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦ u.1 p) :=
    continuous_sphere_coord
  have hmon : ∀ (A C B D : NParticleIndex l n) (c : ℝ),
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        (u.1 A * u.1 C * u.1 B * u.1 D) * c) := fun A C B D _ ↦
    ((((hcont A).mul (hcont C)).mul (hcont B)).mul (hcont D)).mul continuous_const
  have hcD (A C B : NParticleIndex l n) (f : NParticleIndex l n → ℝ) :
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        ∑ D : NParticleIndex l n, (u.1 A * u.1 C * u.1 B * u.1 D) * f D) :=
    continuous_sum_fintype fun D ↦ hmon A C B D (f D)
  have hcB (A C : NParticleIndex l n) (f : NParticleIndex l n → NParticleIndex l n → ℝ) :
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        ∑ B : NParticleIndex l n, ∑ D : NParticleIndex l n,
          (u.1 A * u.1 C * u.1 B * u.1 D) * f B D) :=
    continuous_sum_fintype fun B ↦ hcD A C B (f B)
  have hcC (A : NParticleIndex l n)
      (f : NParticleIndex l n → NParticleIndex l n → NParticleIndex l n → ℝ) :
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n, ∑ D : NParticleIndex l n,
          (u.1 A * u.1 C * u.1 B * u.1 D) * f C B D) :=
    continuous_sum_fintype fun C ↦ hcB A C (f C)
  have hcA (f : NParticleIndex l n → NParticleIndex l n → NParticleIndex l n →
      NParticleIndex l n → ℝ) :
      Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex l n)) 1 ↦
        ∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n,
          ∑ D : NParticleIndex l n, (u.1 A * u.1 C * u.1 B * u.1 D) * f A C B D) :=
    continuous_sum_fintype fun A ↦ hcC A (f A)
  rw [haarAvgTwistedPurity_def]
  simp_rw [twistedPurity_realSphereToFock_eq_quartic_sum]
  rw [integral_sum_fintype fun I ↦ continuous_sum_fintype fun J ↦ hcA _]
  simp_rw [integral_sum_fintype (fun J ↦ hcA _), integral_sum_fintype (fun A ↦ hcC A _),
    integral_sum_fintype (fun C ↦ hcB _ C _), integral_sum_fintype (fun B ↦ hcD _ _ B _),
    integral_sum_fintype (fun D ↦ hmon _ _ _ D _), integral_mul_const]
  have hm : ∀ (I J : NParticleIndex l k) (A C B D : NParticleIndex l n),
      (∫ u, u.1 A * u.1 C * u.1 B * u.1 D ∂μ) *
        (twistedBasisMatrixElem A.1 I.1 J.1 C.1 * normalBasisMatrixElem B.1 I.1 J.1 D.1) =
      (1 / ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))) *
        (((if A = C ∧ B = D then (1 : ℝ) else 0) + (if A = B ∧ C = D then 1 else 0) +
          (if A = D ∧ C = B then 1 else 0)) *
          (twistedBasisMatrixElem A.1 I.1 J.1 C.1 * normalBasisMatrixElem B.1 I.1 J.1 D.1)) :=
    fun I J A C B D ↦ by
      rw [show μ = TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (NParticleIndex l n)) from rfl,
        four_point_haar_moment hnl A C B D, mul_assoc]
  have hIJ : ∀ I J : NParticleIndex l k,
      (∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n,
        ∑ D : NParticleIndex l n, (∫ u, u.1 A * u.1 C * u.1 B * u.1 D ∂μ) *
          (twistedBasisMatrixElem A.1 I.1 J.1 C.1 * normalBasisMatrixElem B.1 I.1 J.1 D.1)) =
      (1 / ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))) *
        ((∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
            twistedBasisMatrixElem A.1 I.1 J.1 A.1 * normalBasisMatrixElem B.1 I.1 J.1 B.1) +
          (∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
            twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem B.1 I.1 J.1 A.1) +
          (∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
            twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem A.1 I.1 J.1 B.1)) := by
    intro I J
    let g : NParticleIndex l n → NParticleIndex l n → NParticleIndex l n →
        NParticleIndex l n → ℝ :=
      fun A C B D ↦
        twistedBasisMatrixElem A.1 I.1 J.1 C.1 * normalBasisMatrixElem B.1 I.1 J.1 D.1
    let c : ℝ := 1 / ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))
    calc (∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n,
          ∑ D : NParticleIndex l n, (∫ u, u.1 A * u.1 C * u.1 B * u.1 D ∂μ) * g A C B D)
        = ∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n,
            ∑ D : NParticleIndex l n, c *
              (((if A = C ∧ B = D then (1 : ℝ) else 0) + (if A = B ∧ C = D then 1 else 0) +
                (if A = D ∧ C = B then 1 else 0)) * g A C B D) := by
          refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦
            Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun D _ ↦ hm I J A C B D
      _ = c * (∑ A : NParticleIndex l n, ∑ C : NParticleIndex l n, ∑ B : NParticleIndex l n,
              ∑ D : NParticleIndex l n,
                ((if A = C ∧ B = D then (1 : ℝ) else 0) + (if A = B ∧ C = D then 1 else 0) +
                  (if A = D ∧ C = B then 1 else 0)) * g A C B D) := by
          simp_rw [← Finset.mul_sum]
      _ = c * ((∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n, g A A B B) +
              (∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n, g A B B A) +
              (∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n, g A B A B)) :=
          congrArg (c * ·) (sum_three_delta_contractions g)
  refine (Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ hIJ I J).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [haarContractionTerm1_def, haarContractionTerm2_def, haarContractionTerm3_def]
  congr 1
  simp_rw [Finset.sum_add_distrib]
  simp only [Finset.mul_sum]

private lemma card_filter_subset_nParticleIndex {l k : ℕ} (S : Finset (Fin l)) :
    ((Finset.univ : Finset (NParticleIndex l k)).filter (fun I ↦ I.1 ⊆ S)).card =
      S.card.choose k := by
  rw [← Finset.card_powersetCard k S]
  refine Finset.card_bij (fun I _ ↦ I.1)
    (fun I hI ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hI).2, I.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun T hT ↦ ⟨⟨T, (Finset.mem_powersetCard.mp hT).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hT).1⟩, rfl⟩)

private lemma card_filter_disjoint_nParticleIndex {l k : ℕ} (S : Finset (Fin l)) :
    ((Finset.univ : Finset (NParticleIndex l k)).filter (fun I ↦ Disjoint S I.1)).card =
      (l - S.card).choose k := by
  have heq :
      (Finset.univ : Finset (NParticleIndex l k)).filter (fun I ↦ Disjoint S I.1) =
        (Finset.univ : Finset (NParticleIndex l k)).filter (fun I ↦ I.1 ⊆ Finset.univ \ S) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_sdiff,
      Finset.subset_univ, disjoint_comm]
  rw [heq, card_filter_subset_nParticleIndex, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

/-- Summand-level Kronecker delta formula for the first contraction:
$\langle A | \Psi_I \Psi^\dagger_J | A \rangle \langle B | \Psi^\dagger_I \Psi_J | B \rangle =
\delta_{I = J} \delta_{I \cap A = \varnothing} \delta_{J \subseteq B}$. -/
theorem haarContractionTerm1_summand {l : ℕ} (A B I J : Finset (Fin l)) :
    twistedBasisMatrixElem A I J A * normalBasisMatrixElem B I J B =
      if I = J ∧ Disjoint I A ∧ J ⊆ B then 1 else 0 := by
  rw [twistedBasisMatrixElem_eq, normalBasisMatrixElem_eq]
  by_cases hcond : I = J ∧ Disjoint I A ∧ J ⊆ B
  · rcases hcond with ⟨rfl, hIA, hIB⟩
    have hc1 : Disjoint A I ∧ Disjoint A I ∧ A ∪ I = A ∪ I := ⟨hIA.symm, hIA.symm, rfl⟩
    have hc2 : I ⊆ B ∧ I ⊆ B ∧ B \ I = B \ I := ⟨hIB, hIB, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hc2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hIA, hIB⟩ h]
    norm_cast; rw [shuffleSign_mul_self, shuffleSign_mul_self, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    by_cases hc1 : Disjoint A J ∧ Disjoint A I ∧ A ∪ I = A ∪ J
    · rcases hc1 with ⟨hAJ, hAI, hunion⟩
      have hIJ : I = J := by
        calc I = (A ∪ I) \ A := (Finset.union_sdiff_cancel_left hAI).symm
          _ = (A ∪ J) \ A := by rw [hunion]
          _ = J := Finset.union_sdiff_cancel_left hAJ
      subst hIJ
      have hc2 : ¬ (I ⊆ B ∧ I ⊆ B ∧ B \ I = B \ I) := fun h ↦ hcond ⟨rfl, hAI.symm, h.1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, zero_mul]

/-- Exact evaluation of the first contraction for all $l, n, k$. -/
theorem haarContractionTerm1_eq (l n k : ℕ) :
    haarContractionTerm1 l n k = (l.choose n * n.choose k * (l - k).choose n : ℝ) := by
  classical
  rw [haarContractionTerm1_def]
  simp_rw [haarContractionTerm1_summand]
  have hJ : ∀ I : NParticleIndex l k,
      ∑ J : NParticleIndex l k, ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
        (if I.1 = J.1 ∧ Disjoint I.1 A.1 ∧ J.1 ⊆ B.1 then (1 : ℝ) else 0) =
      ∑ B : NParticleIndex l n, (if I.1 ⊆ B.1 then ((l - k).choose n : ℝ) else 0) := fun I ↦ by
    have heqJ : (∑ J : NParticleIndex l k, ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
        (if I.1 = J.1 ∧ Disjoint I.1 A.1 ∧ J.1 ⊆ B.1 then (1 : ℝ) else 0)) =
      ∑ J : NParticleIndex l k, if J = I then
        ∑ A : NParticleIndex l n, ∑ B : NParticleIndex l n,
          (if Disjoint I.1 A.1 ∧ I.1 ⊆ B.1 then (1 : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun J _ ↦ by
        by_cases hJI : J = I
        · subst hJI; simp
        · simp only [hJI, ite_false]
          exact Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.1.symm) hJI
    rw [heqJ, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ I) h,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hIB : I.1 ⊆ B.1
    · simp only [hIB, and_true, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (I.2 ▸ card_filter_disjoint_nParticleIndex (k := n) I.1)
    · simp [hIB]
  simp_rw [hJ]
  rw [Finset.sum_comm]
  have hB : ∀ B : NParticleIndex l n,
      ∑ I : NParticleIndex l k, (if I.1 ⊆ B.1 then ((l - k).choose n : ℝ) else 0) =
        (n.choose k * (l - k).choose n : ℝ) := fun B ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_subset_nParticleIndex, B.2,
      nsmul_eq_mul]
  simp_rw [hB, Finset.sum_const, Finset.card_univ, card_nParticleIndex, nsmul_eq_mul]
  ring

/-- Summand-level identity for the second contraction, exhibiting the $(-1)^k$ fermionic exchange
sign on every nonvanishing term ($|I| = |J| = k$). -/
theorem haarContractionTerm2_summand {l k : ℕ} (A B : Finset (Fin l))
    (I J : NParticleIndex l k) :
    twistedBasisMatrixElem A I.1 J.1 B * normalBasisMatrixElem B I.1 J.1 A =
      if J.1 ⊆ A ∧ Disjoint A I.1 ∧ B = (A \ J.1) ∪ I.1 then (-1 : ℝ) ^ k else 0 := by
  rw [twistedBasisMatrixElem_eq, normalBasisMatrixElem_eq]
  have hiff :
      ((Disjoint B J.1 ∧ Disjoint A I.1 ∧ A ∪ I.1 = B ∪ J.1) ∧
        (J.1 ⊆ A ∧ I.1 ⊆ B ∧ A \ J.1 = B \ I.1)) ↔
        (J.1 ⊆ A ∧ Disjoint A I.1 ∧ B = (A \ J.1) ∪ I.1) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hAI, _⟩, ⟨hJA, hIB, hsdiff⟩⟩
      exact ⟨hJA, hAI, by rw [hsdiff, Finset.sdiff_union_of_subset hIB]⟩
    · rintro ⟨hJA, hAI, rfl⟩
      have hdisj_sI : Disjoint (A \ J.1) I.1 :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset hAI
      have hIJ : Disjoint I.1 J.1 := (Finset.disjoint_of_subset_left hJA hAI).symm
      have hBJ : Disjoint ((A \ J.1) ∪ I.1) J.1 :=
        Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hIJ⟩
      have hunion : A ∪ I.1 = ((A \ J.1) ∪ I.1) ∪ J.1 := by
        calc A ∪ I.1 = ((A \ J.1) ∪ J.1) ∪ I.1 := by rw [Finset.sdiff_union_of_subset hJA]
          _ = ((A \ J.1) ∪ I.1) ∪ J.1 := by ac_rfl
      exact ⟨⟨hBJ, hAI, hunion⟩, ⟨hJA, Finset.subset_union_right,
        (Finset.union_sdiff_cancel_right hdisj_sI).symm⟩⟩
  by_cases hcond : J.1 ⊆ A ∧ Disjoint A I.1 ∧ B = (A \ J.1) ∪ I.1
  · have hboth := hiff.mpr hcond
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hboth.1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hboth.2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    rcases hcond with ⟨hJA, hAI, hBeq⟩
    set S : Finset (Fin l) := A \ J.1
    have hSJ : Disjoint S J.1 := Finset.sdiff_disjoint
    have hSI : Disjoint S I.1 := Finset.disjoint_of_subset_left Finset.sdiff_subset hAI
    have hIJ : Disjoint I.1 J.1 := (Finset.disjoint_of_subset_left hJA hAI).symm
    have hAeq : A = S ∪ J.1 := (Finset.sdiff_union_of_subset hJA).symm
    have hBsdiff : B \ I.1 = S := by rw [hBeq, Finset.union_sdiff_cancel_right hSI]
    have hsign :
        shuffleSign B J.1 * shuffleSign A I.1 * (shuffleSign S J.1 * shuffleSign (B \ I.1) I.1) =
          (-1 : ℤ) ^ k := by
      rw [hBsdiff, hBeq, shuffleSign_union_left hSI J.1,
        show shuffleSign A I.1 = shuffleSign (S ∪ J.1) I.1 from congrArg (shuffleSign · I.1) hAeq,
        shuffleSign_union_left hSJ I.1]
      calc shuffleSign S J.1 * shuffleSign I.1 J.1 * (shuffleSign S I.1 * shuffleSign J.1 I.1) *
            (shuffleSign S J.1 * shuffleSign S I.1)
          = (shuffleSign S J.1 * shuffleSign S J.1) * (shuffleSign S I.1 * shuffleSign S I.1) *
              (shuffleSign I.1 J.1 * shuffleSign J.1 I.1) := by ring
        _ = shuffleSign I.1 J.1 * shuffleSign J.1 I.1 := by
            rw [shuffleSign_mul_self, shuffleSign_mul_self, one_mul, one_mul]
        _ = (-1 : ℤ) ^ (I.1.card * J.1.card) := by
            rw [shuffleSign_comm hIJ, mul_assoc, shuffleSign_mul_self, mul_one]
        _ = (-1 : ℤ) ^ (k * k) := by rw [I.2, J.2]
        _ = (-1 : ℤ) ^ k := by
            rcases Nat.even_or_odd k with hk | hk
            · rw [hk.neg_one_pow, (hk.mul_left k).neg_one_pow]
            · rw [hk.neg_one_pow, (hk.mul hk).neg_one_pow]
    rw [← Int.cast_mul, hsign]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    by_cases h1 : Disjoint B J.1 ∧ Disjoint A I.1 ∧ A ∪ I.1 = B ∪ J.1
    · have h2 : ¬ (J.1 ⊆ A ∧ I.1 ⊆ B ∧ A \ J.1 = B \ I.1) := fun h ↦ hcond (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]

/-- Exact evaluation of the second contraction for all $l, n, k$:
`(-1)^k * l.choose n * n.choose k * (l - n).choose k`. -/
theorem haarContractionTerm2_eq (l n k : ℕ) :
    haarContractionTerm2 l n k =
      (-1 : ℝ) ^ k * (l.choose n * n.choose k * (l - n).choose k : ℝ) := by
  classical
  rw [haarContractionTerm2_def]
  simp_rw [haarContractionTerm2_summand]
  have hB : ∀ (I J : NParticleIndex l k) (A : NParticleIndex l n),
      ∑ B : NParticleIndex l n,
        (if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 ∧ B.1 = (A.1 \ J.1) ∪ I.1 then (-1 : ℝ) ^ k else 0) =
      if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 then (-1 : ℝ) ^ k else 0 := fun I J A ↦ by
    by_cases hJA : J.1 ⊆ A.1 ∧ Disjoint A.1 I.1
    · rcases hJA with ⟨hsub, hdisj⟩
      simp only [hsub, hdisj, true_and, and_self, ite_true]
      have hdisj_sI : Disjoint (A.1 \ J.1) I.1 :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj
      have hcardB : ((A.1 \ J.1) ∪ I.1).card = n := by
        rw [Finset.card_union_of_disjoint hdisj_sI, Finset.card_sdiff_of_subset hsub,
          A.2, J.2, I.2]
        have hkn : k ≤ n := A.2 ▸ J.2 ▸ Finset.card_le_card hsub
        omega
      let B₀ : NParticleIndex l n := ⟨(A.1 \ J.1) ∪ I.1, hcardB⟩
      have heq : (∑ B : NParticleIndex l n,
          if B.1 = (A.1 \ J.1) ∪ I.1 then (-1 : ℝ) ^ k else 0) =
          ∑ B : NParticleIndex l n, if B = B₀ then (-1 : ℝ) ^ k else 0 :=
        Finset.sum_congr rfl fun B _ ↦ by
          have hbiff : (B.1 = (A.1 \ J.1) ∪ I.1) ↔ B = B₀ :=
            ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
          simp [hbiff]
      simp [heq]
    · simp only [hJA, ite_false]
      exact Finset.sum_eq_zero fun B _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hJA
  simp_rw [hB]
  have hreord :
      (∑ I : NParticleIndex l k, ∑ J : NParticleIndex l k, ∑ A : NParticleIndex l n,
        if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 then (-1 : ℝ) ^ k else 0) =
      ∑ A : NParticleIndex l n, ∑ J : NParticleIndex l k, ∑ I : NParticleIndex l k,
        if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 then (-1 : ℝ) ^ k else 0 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hreord]
  have hA : ∀ A : NParticleIndex l n,
      ∑ J : NParticleIndex l k, ∑ I : NParticleIndex l k,
        (if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 then (-1 : ℝ) ^ k else 0) =
      (-1 : ℝ) ^ k * (n.choose k * (l - n).choose k : ℝ) := fun A ↦ by
    have hJ : ∀ J : NParticleIndex l k,
        ∑ I : NParticleIndex l k, (if J.1 ⊆ A.1 ∧ Disjoint A.1 I.1 then (-1 : ℝ) ^ k else 0) =
          if J.1 ⊆ A.1 then (-1 : ℝ) ^ k * ((l - n).choose k : ℝ) else 0 := fun J ↦ by
      by_cases hJA : J.1 ⊆ A.1
      · simp only [hJA, true_and, ite_true]
        rw [← Finset.sum_filter, Finset.sum_const, card_filter_disjoint_nParticleIndex, A.2,
          nsmul_eq_mul]; ring
      · simp [hJA]
    simp_rw [hJ]
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_subset_nParticleIndex, A.2,
      nsmul_eq_mul]; ring
  simp_rw [hA, Finset.sum_const, Finset.card_univ, card_nParticleIndex, nsmul_eq_mul]
  ring

/-- For all $k \ge 1$, the third contraction vanishes identically. -/
theorem haarContractionTerm3_eq_zero {l n k : ℕ} (hk : 1 ≤ k) :
    haarContractionTerm3 l n k = 0 := by
  rw [haarContractionTerm3_def]
  refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦
    Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
  rw [twistedBasisMatrixElem_eq, normalBasisMatrixElem_eq]
  by_cases h1 : Disjoint B.1 J.1 ∧ Disjoint A.1 I.1 ∧ A.1 ∪ I.1 = B.1 ∪ J.1
  · have h2 : ¬ (J.1 ⊆ B.1 ∧ I.1 ⊆ A.1 ∧ B.1 \ J.1 = A.1 \ I.1) := by
      rintro ⟨hJB, _, _⟩
      have hJempty : J.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Finset.disjoint_left.mp h1.1 (hJB hx) hx
      have hc := J.2; rw [hJempty, Finset.card_empty] at hc; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]

/-- At $k = 0$, the third contraction equals $d = \binom{l}{n}$. -/
@[simp] theorem haarContractionTerm3_zero (l n : ℕ) :
    haarContractionTerm3 l n 0 = (l.choose n : ℝ) := by
  classical
  rw [haarContractionTerm3_def]
  have huniq : ∀ I : NParticleIndex l 0, I.1 = ∅ := fun I ↦ Finset.card_eq_zero.mp I.2
  have hcard0 : Fintype.card (NParticleIndex l 0) = 1 := by simp
  have hAB : ∀ (I J : NParticleIndex l 0) (A B : NParticleIndex l n),
      twistedBasisMatrixElem A.1 I.1 J.1 B.1 * normalBasisMatrixElem A.1 I.1 J.1 B.1 =
        if B = A then 1 else 0 := fun I J A B ↦ by
    rw [huniq I, huniq J, twistedBasisMatrixElem_eq, normalBasisMatrixElem_eq]
    by_cases hBA : B = A
    · subst hBA; simp
    · have hne1 : A.1 ≠ B.1 := fun h ↦ hBA (Subtype.ext h.symm)
      simp [hBA, hne1]
  simp_rw [hAB, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h,
    Finset.sum_const, Finset.card_univ, hcard0, card_nParticleIndex, nsmul_eq_mul]
  ring

/-- Clean junk-free binomial formula for $\langle \omega_k \rangle$ valid for all $k \ge 1$ and
$n \le l$ (including $k > n$ or $k > l - n$, where out-of-range binomials vanish automatically). -/
theorem haarAvgTwistedPurity_eq {l n k : ℕ} (hk : 1 ≤ k) (hnl : n ≤ l) :
    haarAvgTwistedPurity l n k =
      ((l.choose n * n.choose k * (l - k).choose n : ℝ) +
        (-1 : ℝ) ^ k * (l.choose n * n.choose k * (l - n).choose k : ℝ)) /
        ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2)) := by
  rw [haarAvgTwistedPurity_eq_sum_contractions hnl, haarContractionTerm1_eq,
    haarContractionTerm2_eq, haarContractionTerm3_eq_zero hk]
  ring

/-- Simplified binomial formula obtained by canceling $\binom{l}{n} > 0$ from numerator and
denominator ($k \ge 1$, $n \le l$). -/
theorem haarAvgTwistedPurity_eq_cancelled {l n k : ℕ} (hk : 1 ≤ k) (hnl : n ≤ l) :
    haarAvgTwistedPurity l n k =
      ((n.choose k * (l - k).choose n : ℝ) +
        (-1 : ℝ) ^ k * (n.choose k * (l - n).choose k : ℝ)) /
        ((l.choose n : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < (l.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnl)
  rw [haarAvgTwistedPurity_eq hk hnl]; field_simp [hd_pos.ne']

/-- Repaired paper binomial formula for $\langle \omega_k \rangle$ when $1 \le k \le n$ and
$n + k \le l$. -/
theorem haarAvgTwistedPurity_eq_paper_binomial {l n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnkl : n + k ≤ l) :
    haarAvgTwistedPurity l n k =
      ((l.choose k * (l - k).choose n * (l - k).choose (n - k) : ℝ) +
        (-1 : ℝ) ^ k * (l.choose (n - k) * (l - n).choose k * (l - n + k).choose k : ℝ)) /
        ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2)) := by
  have hnl : n ≤ l := by omega
  rw [haarAvgTwistedPurity_eq hk hnl]
  have hid1 : l.choose n * n.choose k * (l - k).choose n =
      l.choose k * (l - k).choose n * (l - k).choose (n - k) := by
    rw [Nat.choose_mul hkn (n := l)]; ring
  have hid2 : l.choose n * n.choose k * (l - n).choose k =
      l.choose (n - k) * (l - n).choose k * (l - n + k).choose k := by
    have hm := Nat.choose_mul (Nat.sub_le n k) (n := l)
    rw [Nat.choose_symm hkn, show l - (n - k) = l - n + k by omega,
      show n - (n - k) = k by omega] at hm
    rw [hm]; ring
  have hid1R : (l.choose n * n.choose k * (l - k).choose n : ℝ) =
      (l.choose k * (l - k).choose n * (l - k).choose (n - k) : ℝ) := by exact_mod_cast hid1
  have hid2R : (l.choose n * n.choose k * (l - n).choose k : ℝ) =
      (l.choose (n - k) * (l - n).choose k * (l - n + k).choose k : ℝ) := by exact_mod_cast hid2
  rw [hid1R, hid2R]

/-- Repaired paper factorial formula for $\langle \omega_k \rangle$ when $1 \le k \le n$ and
$n + k \le l$. -/
theorem haarAvgTwistedPurity_eq_paper_factorial {l n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnkl : n + k ≤ l) :
    haarAvgTwistedPurity l n k =
      (1 / ((l.choose n : ℝ) + 2)) *
        ((((k.factorial * (l - k).factorial : ℕ) : ℝ) +
          (-1 : ℝ) ^ k * ((n.factorial * (l - n).factorial : ℕ) : ℝ)) /
          (((k.factorial ^ 2 * (n - k).factorial * (l - n - k).factorial : ℕ) : ℝ))) := by
  have hnl : n ≤ l := by omega
  have hnlk : n ≤ l - k := by omega
  have hkln : k ≤ l - n := by omega
  rw [haarAvgTwistedPurity_eq_cancelled hk hnl]
  set D : ℕ := k.factorial ^ 2 * (n - k).factorial * (l - n - k).factorial
  have hf1 : n.choose k * (l - k).choose n * D = k.factorial * (l - k).factorial := by
    simp only [D]
    calc n.choose k * (l - k).choose n *
          (k.factorial ^ 2 * (n - k).factorial * (l - n - k).factorial)
        = (n.choose k * k.factorial * (n - k).factorial) *
            (l - k).choose n * ((l - k) - n).factorial * k.factorial := by
          rw [show l - n - k = (l - k) - n by omega]; ring
      _ = ((l - k).choose n * n.factorial * ((l - k) - n).factorial) * k.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hkn]; ring
      _ = k.factorial * (l - k).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hnlk]; ring
  have hf2 : n.choose k * (l - n).choose k * D = n.factorial * (l - n).factorial := by
    simp only [D]
    calc n.choose k * (l - n).choose k *
          (k.factorial ^ 2 * (n - k).factorial * (l - n - k).factorial)
        = (n.choose k * k.factorial * (n - k).factorial) *
            ((l - n).choose k * k.factorial * ((l - n) - k).factorial) := by ring
      _ = n.factorial * (l - n).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hkn,
            Nat.choose_mul_factorial_mul_factorial hkln]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.mul_pos (pow_pos (Nat.factorial_pos k) 2) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  have hd2_pos : (0 : ℝ) < (l.choose n : ℝ) + 2 := by positivity
  have hf1R : (n.choose k * (l - k).choose n : ℝ) * (D : ℝ) =
      ((k.factorial * (l - k).factorial : ℕ) : ℝ) := by exact_mod_cast hf1
  have hf2R : (n.choose k * (l - n).choose k : ℝ) * (D : ℝ) =
      ((n.factorial * (l - n).factorial : ℕ) : ℝ) := by exact_mod_cast hf2
  field_simp [hd2_pos.ne', hD_pos.ne']
  linear_combination hf1R + (-1 : ℝ) ^ k * hf2R

/-- The printed unsigned formula for $\langle \omega_k \rangle$ omitting the $(-1)^k$ exchange
sign on the second contraction. -/
noncomputable def haarAvgTwistedPurityPrinted (l n k : ℕ) : ℝ :=
  ((l.choose k * (l - k).choose n * (l - k).choose (n - k) : ℝ) +
    (l.choose (n - k) * (l - n).choose k * (l - n + k).choose k : ℝ)) /
    ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2))

theorem haarAvgTwistedPurityPrinted_def (l n k : ℕ) :
    haarAvgTwistedPurityPrinted l n k =
      ((l.choose k * (l - k).choose n * (l - k).choose (n - k) : ℝ) +
        (l.choose (n - k) * (l - n).choose k * (l - n + k).choose k : ℝ)) /
        ((l.choose n : ℝ) * ((l.choose n : ℝ) + 2)) := by rfl

/-- For every even $k \ge 2$ with $k \le n$ and $n + k \le l$, `haarAvgTwistedPurity` agrees
with the printed formula `haarAvgTwistedPurityPrinted`. -/
theorem haarAvgTwistedPurity_eq_printed_of_even {l n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hnkl : n + k ≤ l) (heven : Even k) :
    haarAvgTwistedPurity l n k = haarAvgTwistedPurityPrinted l n k := by
  rw [haarAvgTwistedPurity_eq_paper_binomial hk hkn hnkl, haarAvgTwistedPurityPrinted_def,
    heven.neg_one_pow, one_mul]

/-- General single-body purity upper bound $\omega_1(\ket{v}) \le n - n^2 / l$ for any normalized
$n$-fermion state $\ket{v}$ on $l > 0$ modes. -/
theorem twistedPurity_one_le_sub_sq_div {l n : ℕ} (hl : 0 < l) {v : FockSpace l}
    (hv : IsNParticleState n v) (hnorm : fockNormSq v = 1) :
    twistedPurity 1 v ≤ (n : ℝ) - (n : ℝ) ^ 2 / (l : ℝ) := by
  have htr1 : (oneRdm v).trace = (n : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, oneRdm_apply]
    have hmode : ∀ p : Fin l, create p (annih p v) = modeNumberOp p v := fun p ↦ by
      rw [modeNumberOp_def, LinearMap.comp_apply]
    simp_rw [hmode, ← fockInner_sum_right, ← LinearMap.sum_apply, ← totalNumberOp_def,
      totalNumberOp_apply_of_isNParticleState hv, fockInner_smul_right,
      fockInner_self_eq_fockNormSq, hnorm]
    simp
  have hdiag_real : ∀ p : Fin l, oneRdm v p p = ((fockNormSq (annih p v) : ℝ) : ℂ) := fun p ↦ by
    rw [oneRdm_eq_fockInner_annih, fockInner_self_eq_fockNormSq]
  have hsum_diag : ∑ p : Fin l, fockNormSq (annih p v) = (n : ℝ) := by
    have h := congrArg Complex.re htr1
    simp only [Matrix.trace, Matrix.diag_apply, hdiag_real, Complex.re_sum, Complex.ofReal_re,
      Complex.natCast_re] at h
    exact h
  have htr2 : (n : ℝ) ^ 2 / (l : ℝ) ≤ ((oneRdm v * oneRdm v).trace).re := by
    have hcs : (∑ p ∈ (Finset.univ : Finset (Fin l)), fockNormSq (annih p v)) ^ 2 ≤
        ((Finset.univ : Finset (Fin l)).card : ℝ) *
          ∑ p ∈ (Finset.univ : Finset (Fin l)), fockNormSq (annih p v) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsum_diag, Finset.card_univ, Fintype.card_fin] at hcs
    have hlR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    refine ((div_le_iff₀ hlR).mpr (by linarith)).trans ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hpp : (oneRdm v p p * oneRdm v p p).re = fockNormSq (annih p v) ^ 2 := by
      rw [hdiag_real]; norm_cast; ring
    have hrest : 0 ≤ ∑ q ∈ Finset.univ.erase p, (oneRdm v p q * oneRdm v q p).re :=
      Finset.sum_nonneg fun q _ ↦ by
        have hqp : oneRdm v q p = star (oneRdm v p q) := (star_oneRdm_apply v p q).symm
        rw [hqp, Complex.star_def, Complex.mul_conj]
        simpa using Complex.normSq_nonneg (oneRdm v p q)
    linarith
  have hsub := congrArg Complex.re (twistedPurity_one_eq_trace_sub_sq hnorm)
  rw [Matrix.trace_sub, Complex.sub_re, htr1, Complex.ofReal_re, Complex.natCast_re] at hsub
  linarith

/-- For $(l, n, k) = (4, 2, 1)$, the true Haar-averaged twisted purity is $1 / 4$. -/
theorem haarAvgTwistedPurity_four_two_one :
    haarAvgTwistedPurity 4 2 1 = 1 / 4 := by
  rw [haarAvgTwistedPurity_eq (by decide) (by decide)]
  rw [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show Nat.choose 4 2 = 6 by decide, show Nat.choose 2 1 = 2 by decide,
    show Nat.choose 3 2 = 3 by decide]
  norm_num

/-- For $(l, n, k) = (4, 2, 1)$, the printed formula evaluates to $5 / 4$, exceeding the
deterministic upper bound $\omega_1(\ket{u}) \le 1$ on $S^5$ and refuting the unsigned formula. -/
theorem haarAvgTwistedPurityPrinted_four_two_one :
    (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex 4 2)) 1,
      twistedPurity 1 (realSphereToFock u) ≤ 1) ∧
    haarAvgTwistedPurity 4 2 1 = 1 / 4 ∧
    haarAvgTwistedPurityPrinted 4 2 1 = 5 / 4 ∧
    haarAvgTwistedPurityPrinted 4 2 1 ≠ haarAvgTwistedPurity 4 2 1 := by
  have hprint : haarAvgTwistedPurityPrinted 4 2 1 = 5 / 4 := by
    rw [haarAvgTwistedPurityPrinted_def, show (4 - 1 : ℕ) = 3 by rfl,
      show (2 - 1 : ℕ) = 1 by rfl, show (4 - 2 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl,
      show Nat.choose 4 1 = 4 by decide, show Nat.choose 3 2 = 3 by decide,
      show Nat.choose 3 1 = 3 by decide, show Nat.choose 2 1 = 2 by decide,
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  refine ⟨fun u ↦ ?_, haarAvgTwistedPurity_four_two_one, hprint, ?_⟩
  · have h := twistedPurity_one_le_sub_sq_div (by decide : 0 < 4)
      (isNParticleState_realSphereToFock u) (fockNormSq_realSphereToFock u)
    norm_num at h; exact h
  · rw [hprint, haarAvgTwistedPurity_four_two_one]; norm_num

/-- At half-filling $l = 2 n$ with odd $n$, every real $n$-fermion state $u$ has vanishing
top-order Plücker components $\omega_n(\ket{u}) = 0$ by complement involution $R \mapsto R^c$. -/
theorem pluckerComponent_realSphereToFock_half_odd {n : ℕ} (hn : Odd n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex (2 * n) n)) 1)
    (A B : Finset (Fin (2 * n))) :
    pluckerComponent n (realSphereToFock u) A B = 0 := by
  rw [pluckerComponent_def]
  by_cases hA : A = ∅
  · subst hA
    by_cases hB : B = Finset.univ
    · subst hB
      rw [Finset.sdiff_empty]
      refine Finset.sum_involution (fun R _ ↦ Finset.univ \ R) ?_ ?_ ?_ ?_
      · intro R hR
        have hRc : R.card = n := (Finset.mem_powersetCard.mp hR).2
        have hcompc : (Finset.univ \ R).card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
            Fintype.card_fin, hRc]; omega
        have hsdiff2 : Finset.univ \ (Finset.univ \ R) = R :=
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)
        have hsign : shuffleSign R (Finset.univ \ R) = -shuffleSign (Finset.univ \ R) R := by
          rw [shuffleSign_comm Finset.disjoint_sdiff, hRc, hcompc, (hn.mul hn).neg_one_pow,
            neg_one_mul]
        simp only [shuffleSign_empty_left, Int.cast_one, one_mul, Finset.empty_union, hsdiff2,
          hsign, Int.cast_neg]
        ring
      · intro R hR _ hfix
        have hRc : R.card = n := (Finset.mem_powersetCard.mp hR).2
        have hempty : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          (Finset.mem_sdiff.mp (hfix.symm ▸ hx)).2 hx
        rw [hempty, Finset.card_empty] at hRc
        rcases hn with ⟨m, hm⟩; omega
      · intro R hR
        have hRc : R.card = n := (Finset.mem_powersetCard.mp hR).2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
          hRc]; omega
      · intro R _; exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ R)
    · refine Finset.sum_eq_zero fun R hR ↦ ?_
      have hRB : R ⊆ B := Finset.sdiff_empty (s := B) ▸ (Finset.mem_powersetCard.mp hR).1
      have hRc : R.card = n := (Finset.mem_powersetCard.mp hR).2
      have hBcard : B.card < 2 * n := lt_of_le_of_ne (by simpa using Finset.card_le_univ B)
        fun heq ↦ hB (Finset.eq_univ_of_card B (by simpa using heq))
      have hne : (B \ R).card ≠ n := by rw [Finset.card_sdiff_of_subset hRB, hRc]; omega
      rw [realSphereToFock_apply_of_card_ne u hne, mul_zero]
  · refine Finset.sum_eq_zero fun R hR ↦ ?_
    have hAR : Disjoint A R :=
      disjoint_sdiff_self_right.mono_right (Finset.mem_powersetCard.mp hR).1
    have hRc : R.card = n := (Finset.mem_powersetCard.mp hR).2
    have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hne : (A ∪ R).card ≠ n := by rw [Finset.card_union_of_disjoint hAR, hRc]; omega
    rw [realSphereToFock_apply_of_card_ne u hne, mul_zero, zero_mul]

/-- At $(l, n, k) = (6, 3, 3)$, every real $3$-fermion state on $S^{19}$ has $\omega_3(\ket{u}) = 0$
identically, so $\langle \omega_3 \rangle = 0$, whereas the printed formula gives $1 / 11$. -/
theorem haarAvgTwistedPurity_six_three_three :
    (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex 6 3)) 1,
      twistedPurity 3 (realSphereToFock u) = 0) ∧
    haarAvgTwistedPurity 6 3 3 = 0 ∧
    haarAvgTwistedPurityPrinted 6 3 3 = 1 / 11 ∧
    haarAvgTwistedPurityPrinted 6 3 3 ≠ haarAvgTwistedPurity 6 3 3 := by
  have hpt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (NParticleIndex 6 3)) 1,
      twistedPurity 3 (realSphereToFock u) = 0 := fun u ↦ by
    rw [twistedPurity_eq_sum_pluckerComponent]
    refine Finset.sum_eq_zero fun A _ ↦ Finset.sum_eq_zero fun B _ ↦ ?_
    simp [pluckerComponent_realSphereToFock_half_odd (n := 3) ⟨1, rfl⟩ u A B]
  have havg : haarAvgTwistedPurity 6 3 3 = 0 := by
    rw [haarAvgTwistedPurity_def]; simp [hpt]
  have hprint : haarAvgTwistedPurityPrinted 6 3 3 = 1 / 11 := by
    rw [haarAvgTwistedPurityPrinted_def, show (6 - 3 : ℕ) = 3 by rfl,
      show (3 - 3 : ℕ) = 0 by rfl, show (3 + 3 : ℕ) = 6 by rfl,
      show Nat.choose 6 3 = 20 by decide, show Nat.choose 3 3 = 1 by decide,
      show Nat.choose 3 0 = 1 by decide, show Nat.choose 6 0 = 1 by decide]
    norm_num
  exact ⟨hpt, havg, hprint, by rw [hprint, havg]; norm_num⟩

end ExactHaarPurity

end Papers.arxiv_2309_07956
