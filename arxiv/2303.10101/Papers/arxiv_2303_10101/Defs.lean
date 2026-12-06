module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Rolfes, Robert Schüler, Marc Christian
   Zimmermann, "Bounds on polarization problems on compact sets via mixed integer programming",
   arXiv:2303.10101, https://arxiv.org/abs/2303.10101. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Theorem
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Polarization Definitions and Kernel Foundations

Core objects, notations, and Section 1 foundational properties for unconstrained polarization
problems on compact subsets of Euclidean space $\mathbb{R}^n$:

- General $K$-potential $U_{K, A}(p, C)$, polarization $P_{K, A}(C)$, and maximal polarization
  $\mathcal{P}_K(A)$ (`EReal`-valued, with covering-problem equivalence for indicator kernels).
- Radial kernel predicate `IsRadialKernel` for continuous, strictly decreasing, nonnegative
  functions $f : \mathbb{R}_+ \to \mathbb{R}_+$, Gaussian and completely monotone Bernstein
  integral representations via `TauCeti.exists_representsLaplace_of_isCompletelyMonotone`.
- Finite multiset point configurations (`multisetConfig`, `multisetOfFn`), discrete $f$-potential
  `potential`, polarization `polarization`, maximal polarization `maxPolarization`, darkest point
  set `darkestPoints`, and local optimality `IsLocalOptimal`.
- Existence and compactness of darkest points and their convex hull on compact nonempty $A$,
  alongside the unbounded-$A$ and non-closed-$A$ remarks.

## Main declarations

- `multisetConfig`, `multisetOfFn`
- `genPotential`, `genPolarization`, `genMaxPolarization`
- `ballKernel`, `ballCoveringExists`, `one_le_genMaxPolarization_iff_ballCoveringExists`
- `IsRadialKernel`, `isRadialKernel_gaussian`, `isRadialKernel_of_isCompletelyMonotone`
- `potential`, `polarization`, `maxPolarization`, `darkestPoints`, `IsLocalOptimal`
- `exists_mem_darkestPoints`, `isCompact_convexHull_darkestPoints`
- `polarization_eq_of_not_isBounded`, `darkestPoints_ball_singleton_zero_eq_empty`

## Source correspondence

- Section 1 (`sn-article.tex`, lines 151–215):
  Eq. (1) (`eq:potential_polarization`), covering equivalence (L172), Eq. (2) (`eq:polarization`),
  Gaussian and completely monotone kernels / Bernstein representation (L190–199), darkest points
  (L202–205), unbounded and non-closed set remarks (L207–208).

## Formalization Notes

None for Section 1 definitions and remarks.
-/

public section

namespace Papers.arxiv_2303_10101

open Set Metric Filter Topology
open scoped NNReal

section GeneralKernel

variable {n : ℕ}

/-- The set of all $N$-point multiset configurations supported on $D \subseteq \mathbb{R}^n$. -/
def multisetConfig (D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    Set (Multiset (EuclideanSpace ℝ (Fin n))) :=
  {C | C.card = N ∧ ∀ c ∈ C, c ∈ D}

@[simp, grind =]
theorem mem_multisetConfig {D : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} :
    C ∈ multisetConfig D N ↔ C.card = N ∧ ∀ c ∈ C, c ∈ D := Iff.rfl

/-- Converts an ordered tuple $\omega : \mathrm{Fin}\, N \to E$ into its $N$-point multiset. -/
def multisetOfFn {E : Type*} {N : ℕ} (ω : Fin N → E) : Multiset E :=
  (List.ofFn ω : Multiset E)

theorem multisetOfFn_def {E : Type*} {N : ℕ} (ω : Fin N → E) :
    multisetOfFn ω = (List.ofFn ω : Multiset E) := by rfl

@[simp, grind =]
theorem card_multisetOfFn {E : Type*} {N : ℕ} (ω : Fin N → E) :
    (multisetOfFn ω).card = N := by
  simp [multisetOfFn]

@[simp, grind =]
theorem mem_multisetOfFn {E : Type*} {N : ℕ} {ω : Fin N → E} {x : E} :
    x ∈ multisetOfFn ω ↔ ∃ i, ω i = x := by
  simp [multisetOfFn]

@[simp]
theorem map_multisetOfFn {E F : Type*} {N : ℕ} (ω : Fin N → E) (g : E → F) :
    (multisetOfFn ω).map g = multisetOfFn (g ∘ ω) := by
  simp [multisetOfFn]

theorem multisetOfFn_eq_map_univ {E : Type*} {N : ℕ} (ω : Fin N → E) :
    multisetOfFn ω = (Finset.univ : Finset (Fin N)).val.map ω := by
  rw [multisetOfFn, List.ofFn_eq_map, Fin.univ_def]
  simp

theorem multisetOfFn_comp_equiv {E : Type*} {N : ℕ} (ω : Fin N → E)
    (σ : Equiv.Perm (Fin N)) :
    multisetOfFn (ω ∘ σ) = multisetOfFn ω := by
  rw [multisetOfFn_eq_map_univ, multisetOfFn_eq_map_univ, ← Multiset.map_map]
  congr 1
  simp

theorem exists_multisetOfFn_eq {E : Type*} (C : Multiset E) :
    ∃ ω : Fin C.card → E, multisetOfFn ω = C := by
  refine ⟨fun i ↦ C.toList[i.1]'(by simp), ?_⟩
  rw [multisetOfFn_def]
  have hlen : List.ofFn (fun i : Fin C.card ↦ C.toList[i.1]'(by simp)) =
      C.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hlen, Multiset.coe_toList]

theorem exists_perm_of_multisetOfFn_eq {E : Type*} {N : ℕ}
    {ω₁ ω₂ : Fin N → E} (h : multisetOfFn ω₁ = multisetOfFn ω₂) :
    ∃ σ : Equiv.Perm (Fin N), ω₁ ∘ σ = ω₂ := by
  classical
  have hcount : ∀ x : E,
      (Finset.univ.filter fun i ↦ ω₁ i = x).card =
      (Finset.univ.filter fun i ↦ ω₂ i = x).card := by
    intro x
    have hc := congrArg (Multiset.count x) h
    simpa [multisetOfFn_eq_map_univ, Multiset.count_map] using hc
  let f : ∀ x : E,
      (Finset.univ.filter fun i ↦ ω₂ i = x) ≃ (Finset.univ.filter fun i ↦ ω₁ i = x) :=
    fun x ↦ Finset.equivOfCardEq (hcount x).symm
  let equivLeft : Fin N ≃ Σ x : E, {i : Fin N // i ∈ Finset.univ.filter fun j ↦ ω₂ j = x} :=
    { toFun := fun i ↦ ⟨ω₂ i, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨x, ⟨i, hi⟩⟩
        have hxi : ω₂ i = x := (Finset.mem_filter.mp hi).2
        subst hxi
        rfl }
  let equivRight : (Σ x : E, {i : Fin N // i ∈ Finset.univ.filter fun j ↦ ω₁ j = x}) ≃ Fin N :=
    { toFun := fun p ↦ p.2.1
      invFun := fun i ↦ ⟨ω₁ i, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      left_inv := fun p ↦ by
        rcases p with ⟨x, ⟨i, hi⟩⟩
        have hxi : ω₁ i = x := (Finset.mem_filter.mp hi).2
        subst hxi
        rfl
      right_inv := fun _ ↦ rfl }
  let equivMid :
      (Σ x : E, {i : Fin N // i ∈ Finset.univ.filter fun j ↦ ω₂ j = x}) ≃
      (Σ x : E, {i : Fin N // i ∈ Finset.univ.filter fun j ↦ ω₁ j = x}) :=
    Equiv.sigmaCongrRight fun x ↦ f x
  refine ⟨equivLeft.trans (equivMid.trans equivRight), ?_⟩
  ext i
  dsimp [equivLeft, equivMid, equivRight]
  have hmem := (f (ω₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2
  exact (Finset.mem_filter.mp hmem).2

theorem multisetOfFn_mem_multisetConfig {D : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    {ω : Fin N → EuclideanSpace ℝ (Fin n)} (hω : ∀ i, ω i ∈ D) :
    multisetOfFn ω ∈ multisetConfig D N := by
  refine ⟨card_multisetOfFn ω, ?_⟩
  intro c hc
  obtain ⟨i, rfl⟩ := mem_multisetOfFn.1 hc
  exact hω i

/-- The discrete $K$-potential $U_K(p, C) = \sum_{c \in C} K(p, c)$ in
$\mathbb{R} \cup \{+\infty\}$. -/
noncomputable def genPotential (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) : EReal :=
  (C.map (K p)).sum

theorem genPotential_def (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    genPotential K p C = (C.map (K p)).sum := by rfl

@[simp]
theorem genPotential_zero (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (p : EuclideanSpace ℝ (Fin n)) : genPotential K p 0 = 0 := by
  simp [genPotential]

@[simp]
theorem genPotential_cons (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (p c : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    genPotential K p (c ::ₘ C) = K p c + genPotential K p C := by
  simp [genPotential]

/-- The $K$-polarization $P_{K, A}(C) = \inf_{p \in A} U_{K, A}(p, C)$ of configuration $C$. -/
noncomputable def genPolarization
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (A : Set (EuclideanSpace ℝ (Fin n))) (C : Multiset (EuclideanSpace ℝ (Fin n))) : EReal :=
  sInf ((fun p ↦ genPotential K p C) '' A)

theorem genPolarization_def (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (A : Set (EuclideanSpace ℝ (Fin n))) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    genPolarization K A C = sInf ((fun p ↦ genPotential K p C) '' A) := by rfl

/-- The maximal $K$-polarization $\mathcal{P}_K(A) = \sup_{C \in \mathcal{C}} P_{K, A}(C)$
over $N$-point configurations supported on $D$. -/
noncomputable def genMaxPolarization
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (A D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) : EReal :=
  sSup (genPolarization K A '' multisetConfig D N)

theorem genMaxPolarization_def
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal)
    (A D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    genMaxPolarization K A D N = sSup (genPolarization K A '' multisetConfig D N) := by rfl

/-- Boundedness below of $K$ on $A \times D$ guarantees $P_{K, A}(C) \neq -\infty$ for any
$C \in \multibinom{D}{N}$. -/
theorem genPolarization_ne_bot {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal}
    {A D : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hb : ∃ b : ℝ, ∀ p ∈ A, ∀ c ∈ D, (b : EReal) ≤ K p c)
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C ∈ multisetConfig D N) :
    genPolarization K A C ≠ ⊥ := by
  obtain ⟨b, hbd⟩ := hb
  have hsum : ∀ p ∈ A, (((C.card : ℝ) * b : ℝ) : EReal) ≤ genPotential K p C := by
    intro p hp
    have hmem : ∀ c ∈ C, (b : EReal) ≤ K p c := fun c hc ↦ hbd p hp c (hC.2 c hc)
    clear hC
    induction C using Multiset.induction_on with
    | empty => simp
    | cons a C ih =>
      rw [genPotential_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul,
        add_comm ((C.card : ℝ) * b) b, EReal.coe_add]
      exact add_le_add (hmem a (Multiset.mem_cons_self _ _))
        (ih fun c hc ↦ hmem c (Multiset.mem_cons_of_mem hc))
  have hle : (((C.card : ℝ) * b : ℝ) : EReal) ≤ genPolarization K A C := by
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hsum p hp
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle)

/-- Indicator kernel $K_r(x, y) = \mathbf{1}_{[0, r]}(\|x - y\|)$ for closed-ball covering. -/
noncomputable def ballKernel (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  if dist x y ≤ r then 1 else 0

theorem ballKernel_def (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ballKernel r x y = if dist x y ≤ r then 1 else 0 := by rfl

@[simp]
theorem ballKernel_nonneg (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ ballKernel r x y := by
  unfold ballKernel
  split_ifs <;> simp

/-- Existence of a covering of $A$ by $N$ closed balls of radius $r$ centered in $D$. -/
def ballCoveringExists (A D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) (r : ℝ) : Prop :=
  ∃ C ∈ multisetConfig D N, A ⊆ ⋃ c ∈ C, Metric.closedBall c r

theorem ballCoveringExists_def (A D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) (r : ℝ) :
    ballCoveringExists A D N r ↔
      ∃ C ∈ multisetConfig D N, A ⊆ ⋃ c ∈ C, Metric.closedBall c r := Iff.rfl

private theorem genPotential_ballKernel_nonneg (r : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    (0 : EReal) ≤ genPotential (ballKernel r) p C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons d C' ih' =>
    rw [genPotential_cons]
    exact add_nonneg (ballKernel_nonneg r p d) ih'

private theorem genPotential_ballKernel_eq_zero_or_one_le (r : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    genPotential (ballKernel r) p C = 0 ∨ (1 : EReal) ≤ genPotential (ballKernel r) p C := by
  induction C using Multiset.induction_on with
  | empty => left; simp
  | cons c C ih =>
    rw [genPotential_cons]
    by_cases hpc : dist p c ≤ r
    · have hball : ballKernel r p c = 1 := by simp [ballKernel, hpc]
      have hnn := genPotential_ballKernel_nonneg r p C
      right
      rw [hball]
      simpa using add_le_add le_rfl hnn
    · have hball : ballKernel r p c = 0 := by simp [ballKernel, hpc]
      simpa [hball] using ih

private theorem one_le_genPotential_ballKernel_iff (r : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    (1 : EReal) ≤ genPotential (ballKernel r) p C ↔ ∃ c ∈ C, p ∈ Metric.closedBall c r := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons c C ih =>
    rw [genPotential_cons]
    by_cases hpc : dist p c ≤ r
    · have hball : ballKernel r p c = 1 := by simp [ballKernel, hpc]
      have hnn := genPotential_ballKernel_nonneg r p C
      constructor
      · intro _
        exact ⟨c, Multiset.mem_cons_self _ _, mem_closedBall.mpr hpc⟩
      · intro _
        rw [hball]
        simpa using add_le_add le_rfl hnn
    · have hball : ballKernel r p c = 0 := by simp [ballKernel, hpc]
      rw [hball, zero_add, ih]
      constructor
      · rintro ⟨d, hd, hpd⟩
        exact ⟨d, Multiset.mem_cons_of_mem hd, hpd⟩
      · rintro ⟨d, hd, hpd⟩
        rw [Multiset.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact False.elim (hpc (mem_closedBall.mp hpd))
        · exact ⟨d, hd', hpd⟩

/-- Covering equivalence (Section 1): $A$ can be covered by $N$ closed balls of radius $r$
centered in $D$ if and only if $1 \le \mathcal{P}_{K_r}(A)$ for the ball-indicator kernel
$K_r(x, y) = \mathbf{1}_{[0, r]}(\|x - y\|)$. -/
theorem one_le_genMaxPolarization_iff_ballCoveringExists
    (A D : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) (r : ℝ) :
    (1 : EReal) ≤ genMaxPolarization (ballKernel r) A D N ↔ ballCoveringExists A D N r := by
  constructor
  · intro hsup
    by_contra hnocov
    have hle0 : ∀ C ∈ multisetConfig D N, genPolarization (ballKernel r) A C ≤ 0 := by
      intro C hC
      have hnot : ¬ A ⊆ ⋃ c ∈ C, Metric.closedBall c r := fun hsub ↦
        hnocov ⟨C, hC, hsub⟩
      rw [not_subset] at hnot
      obtain ⟨p, hpA, hpnot⟩ := hnot
      have hp0 : genPotential (ballKernel r) p C = 0 := by
        rcases genPotential_ballKernel_eq_zero_or_one_le r p C with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨c, hc, hpc⟩ := (one_le_genPotential_ballKernel_iff r p C).1 h1
          exact hpnot (mem_iUnion₂.mpr ⟨c, hc, hpc⟩)
      exact (sInf_le (mem_image_of_mem _ hpA)).trans_eq hp0
    have hmax0 : genMaxPolarization (ballKernel r) A D N ≤ 0 := by
      refine sSup_le ?_
      rintro _ ⟨C, hC, rfl⟩
      exact hle0 C hC
    have h10 : (1 : EReal) ≤ 0 := hsup.trans hmax0
    exact (by norm_num : ¬ ((1 : EReal) ≤ 0)) h10
  · rintro ⟨C, hC, hsub⟩
    have hpol1 : (1 : EReal) ≤ genPolarization (ballKernel r) A C := by
      refine le_sInf ?_
      rintro _ ⟨p, hpA, rfl⟩
      obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.mp (hsub hpA)
      exact (one_le_genPotential_ballKernel_iff r p C).2 ⟨c, hc, hpc⟩
    exact hpol1.trans (le_sSup (mem_image_of_mem _ hC))

end GeneralKernel

section RadialKernel

/-- A continuous, strictly decreasing, nonnegative radial profile $f : \mathbb{R}_+ \to
\mathbb{R}_+$ defining the kernel $K(x, y) = f(\|x - y\|)$. -/
def IsRadialKernel (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ StrictAntiOn f (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ f t

theorem isRadialKernel_iff {f : ℝ → ℝ} :
    IsRadialKernel f ↔
      ContinuousOn f (Ici 0) ∧ StrictAntiOn f (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := Iff.rfl

namespace IsRadialKernel

variable {f : ℝ → ℝ}

theorem continuousOn (hf : IsRadialKernel f) : ContinuousOn f (Ici 0) := hf.1

theorem strictAntiOn (hf : IsRadialKernel f) : StrictAntiOn f (Ici 0) := hf.2.1

theorem antitoneOn (hf : IsRadialKernel f) : AntitoneOn f (Ici 0) := hf.2.1.antitoneOn

theorem nonneg (hf : IsRadialKernel f) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := hf.2.2 t ht

theorem lt_of_lt (hf : IsRadialKernel f) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    f t < f s :=
  hf.strictAntiOn (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans hst.le)) hst

theorem le_of_le (hf : IsRadialKernel f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    f t ≤ f s :=
  hf.antitoneOn (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans hst)) hst

end IsRadialKernel

/-- Every Gaussian radial profile $t \mapsto e^{-a t^2}$ with $a > 0$ satisfies
`IsRadialKernel`. -/
theorem isRadialKernel_gaussian {a : ℝ} (ha : 0 < a) :
    IsRadialKernel (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) := by
  refine ⟨by fun_prop, ?_, fun t _ ↦ (Real.exp_pos _).le⟩
  intro s hs t _ hst
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  have hs2 : s ^ 2 < t ^ 2 := by nlinarith
  have hexp : -a * t ^ 2 < -a * s ^ 2 := by nlinarith
  exact Real.exp_lt_exp.mpr hexp

/-- A completely monotone function $g$ on $[0, \infty)$ gives a continuous, nonincreasing,
nonnegative radial function $t \mapsto g(t^2)$ represented via Bernstein's theorem as a Laplace
mixture of Gaussians $e^{-\alpha t^2}$. -/
theorem exists_laplace_gaussian_of_isCompletelyMonotone {g : ℝ → ℝ}
    (hg : TauCeti.IsCompletelyMonotone g) :
    ContinuousOn (fun t : ℝ ↦ g (t ^ 2)) (Ici 0) ∧
      AntitoneOn (fun t : ℝ ↦ g (t ^ 2)) (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ g (t ^ 2)) ∧
      ∃ μ : MeasureTheory.Measure ℝ≥0, TauCeti.RepresentsLaplace μ g ∧
        ∀ t : ℝ, 0 ≤ t →
          g (t ^ 2) = ∫ α : ℝ≥0, Real.exp (-((α : ℝ) * t ^ 2)) ∂μ := by
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplace_of_isCompletelyMonotone hg
  refine ⟨?_, ?_, fun t _ ↦ hg.nonneg (sq_nonneg t), μ, hμ, fun t _ ↦ ?_⟩
  · refine hg.contDiffOn.continuousOn.comp (by fun_prop) fun t _ ↦ ?_
    exact mem_Ici.mpr (sq_nonneg t)
  · intro s hs t _ hst
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
    exact hg.antitoneOn (mem_Ici.mpr (sq_nonneg s)) (mem_Ici.mpr (sq_nonneg t)) hsq
  · rw [hμ.eq_laplaceTransform (sq_nonneg t), TauCeti.laplaceTransform_apply]
    simp_rw [mul_comm (t ^ 2)]

/-- If a completely monotone function $g$ on $[0, \infty)$ has a Bernstein representing measure
assigning nonzero mass to $(0, \infty)$, then $t \mapsto g(t^2)$ is strictly decreasing and
satisfies `IsRadialKernel`. -/
theorem isRadialKernel_of_isCompletelyMonotone {g : ℝ → ℝ}
    (hg : TauCeti.IsCompletelyMonotone g)
    (hpos : ∃ μ : MeasureTheory.Measure ℝ≥0,
      TauCeti.RepresentsLaplace μ g ∧ μ (Ioi (0 : ℝ≥0)) ≠ 0) :
    IsRadialKernel (fun t : ℝ ↦ g (t ^ 2)) := by
  obtain ⟨hcont, _, hnn, _⟩ := exists_laplace_gaussian_of_isCompletelyMonotone hg
  obtain ⟨μ, hμ, hμpos⟩ := hpos
  refine ⟨hcont, ?_, hnn⟩
  intro s hs t _ hst
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  have hsq : s ^ 2 < t ^ 2 := by nlinarith
  have hisFinite : MeasureTheory.IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hint_s : MeasureTheory.Integrable (fun α : ℝ≥0 ↦ Real.exp (-(s ^ 2 * (α : ℝ)))) μ :=
    TauCeti.integrable_exp_neg_mul μ (sq_nonneg s)
  have hint_t : MeasureTheory.Integrable (fun α : ℝ≥0 ↦ Real.exp (-(t ^ 2 * (α : ℝ)))) μ :=
    TauCeti.integrable_exp_neg_mul μ (sq_nonneg t)
  have hs_eq : g (s ^ 2) = ∫ α : ℝ≥0, Real.exp (-(s ^ 2 * (α : ℝ))) ∂μ := by
    rw [hμ.eq_laplaceTransform (sq_nonneg s), TauCeti.laplaceTransform_apply]
  have ht_eq : g (t ^ 2) = ∫ α : ℝ≥0, Real.exp (-(t ^ 2 * (α : ℝ))) ∂μ := by
    rw [hμ.eq_laplaceTransform (sq_nonneg t), TauCeti.laplaceTransform_apply]
  change g (t ^ 2) < g (s ^ 2)
  rw [ht_eq, hs_eq]
  have hle : ∀ α : ℝ≥0, Real.exp (-(t ^ 2 * (α : ℝ))) ≤ Real.exp (-(s ^ 2 * (α : ℝ))) := by
    intro α
    exact Real.exp_le_exp.mpr (by nlinarith [α.coe_nonneg])
  have hlt_on : ∀ α ∈ Ioi (0 : ℝ≥0),
      Real.exp (-(t ^ 2 * (α : ℝ))) < Real.exp (-(s ^ 2 * (α : ℝ))) := by
    intro α hα
    have hα0 : (0 : ℝ) < (α : ℝ) := hα
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hsub_int := hint_s.sub hint_t
  have hnn_sub : ∀ α : ℝ≥0, 0 ≤ Real.exp (-(s ^ 2 * (α : ℝ))) -
      Real.exp (-(t ^ 2 * (α : ℝ))) := fun α ↦ sub_nonneg.mpr (hle α)
  have hset_int :
      0 < ∫ α in Ioi (0 : ℝ≥0),
        (Real.exp (-(s ^ 2 * (α : ℝ))) - Real.exp (-(t ^ 2 * (α : ℝ)))) ∂μ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall hnn_sub) hsub_int.integrableOn]
    have hsub : Ioi (0 : ℝ≥0) ⊆ Function.support (fun α : ℝ≥0 ↦
        Real.exp (-(s ^ 2 * (α : ℝ))) - Real.exp (-(t ^ 2 * (α : ℝ)))) ∩ Ioi (0 : ℝ≥0) :=
      fun α hα ↦ ⟨Function.mem_support.mpr (sub_pos.mpr (hlt_on α hα)).ne', hα⟩
    exact pos_iff_ne_zero.mpr fun hnull ↦ hμpos (MeasureTheory.measure_mono_null hsub hnull)
  have hmono :
      ∫ α in Ioi (0 : ℝ≥0),
        (Real.exp (-(s ^ 2 * (α : ℝ))) - Real.exp (-(t ^ 2 * (α : ℝ)))) ∂μ ≤
      ∫ α : ℝ≥0,
        (Real.exp (-(s ^ 2 * (α : ℝ))) - Real.exp (-(t ^ 2 * (α : ℝ)))) ∂μ :=
    MeasureTheory.setIntegral_le_integral hsub_int (.of_forall hnn_sub)
  have hsub_pos := hset_int.trans_le hmono
  rw [MeasureTheory.integral_sub hint_s hint_t] at hsub_pos
  linarith

end RadialKernel

section RadialPolarization

variable {n : ℕ}

/-- The discrete radial $f$-potential $U_f(p, C) = \sum_{c \in C} f(\|p - c\|)$ at $p$. -/
noncomputable def potential (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (C.map fun c ↦ f (dist p c)).sum

theorem potential_def (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    potential f p C = (C.map fun c ↦ f (dist p c)).sum := by rfl

theorem potential_eq_sum_norm (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    potential f p C = (C.map fun c ↦ f ‖p - c‖).sum := by
  simp [potential, dist_eq_norm]

@[simp]
theorem potential_zero (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    potential f p 0 = 0 := by
  simp [potential]

@[simp]
theorem potential_cons (f : ℝ → ℝ) (p c : EuclideanSpace ℝ (Fin n))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    potential f p (c ::ₘ C) = f (dist p c) + potential f p C := by
  simp [potential]

@[simp]
theorem potential_add (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (C₁ C₂ : Multiset (EuclideanSpace ℝ (Fin n))) :
    potential f p (C₁ + C₂) = potential f p C₁ + potential f p C₂ := by
  simp [potential]

@[simp]
theorem potential_singleton (f : ℝ → ℝ) (p c : EuclideanSpace ℝ (Fin n)) :
    potential f p {c} = f (dist p c) := by
  simp [potential]

@[simp]
theorem potential_ofFn (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    potential f p (multisetOfFn ω) = ∑ i : Fin N, f (dist p (ω i)) := by
  rw [potential, multisetOfFn_eq_map_univ, Multiset.map_map]
  rfl

theorem potential_nonneg {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) (p : EuclideanSpace ℝ (Fin n))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : 0 ≤ potential f p C := by
  unfold potential
  exact Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hx
    exact hf (dist p c) dist_nonneg

theorem potential_le_card_mul_zero {f : ℝ → ℝ} (hf : IsRadialKernel f)
    (p : EuclideanSpace ℝ (Fin n)) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    potential f p C ≤ (C.card : ℝ) * f 0 := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons c C ih =>
    rw [potential_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm ((C.card : ℝ) * f 0) (f 0)]
    exact add_le_add (hf.le_of_le le_rfl dist_nonneg) ih

/-- Continuity of $p \mapsto U_f(p, C)$ on $\mathbb{R}^n$ when $f$ is continuous on $[0, \infty)$.
-/
theorem continuous_potential {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : Continuous (fun p ↦ potential f p C) := by
  induction C using Multiset.induction_on with
  | empty =>
    simpa using continuous_const
  | cons c C ih =>
    simp_rw [potential_cons]
    refine Continuous.add ?_ ih
    exact hf.comp_continuous (continuous_id.dist continuous_const) fun p ↦ mem_Ici.mpr dist_nonneg

private theorem continuous_fin_sum {α : Type*} [TopologicalSpace α] {k : ℕ}
    {g : Fin k → α → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i : Fin k, g i x) := by
  classical
  have hfin : ∀ s : Finset (Fin k), Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hg i).add ih
  exact hfin Finset.univ

/-- Continuity of $(p, \omega) \mapsto U_f(p, \mathrm{multisetOfFn}(\omega))$ jointly in
$(p, \omega)$. -/
theorem continuous_potential_prod_ofFn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {N : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × (Fin N → EuclideanSpace ℝ (Fin n)) ↦
      potential f q.1 (multisetOfFn q.2)) := by
  simp_rw [potential_ofFn]
  refine continuous_fin_sum fun i ↦ ?_
  exact hf.comp_continuous (continuous_fst.dist ((continuous_apply i).comp continuous_snd))
    fun q ↦ mem_Ici.mpr dist_nonneg

/-- The radial polarization $P_{f, A}(C) = \inf_{p \in A} U_f(p, C)$ of configuration $C$. -/
noncomputable def polarization (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun p ↦ potential f p C) '' A)

theorem polarization_def (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    polarization f A C = sInf ((fun p ↦ potential f p C) '' A) := by rfl

theorem bddBelow_potential_image {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t)
    (A : Set (EuclideanSpace ℝ (Fin n))) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    BddBelow ((fun p ↦ potential f p C) '' A) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact potential_nonneg hf p C⟩

theorem polarization_le_potential {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t)
    {A : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ A)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    polarization f A C ≤ potential f p C :=
  csInf_le (bddBelow_potential_image hf A C) (mem_image_of_mem _ hp)

theorem le_polarization {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty) {C : Multiset (EuclideanSpace ℝ (Fin n))} {x : ℝ}
    (hx : ∀ p ∈ A, x ≤ potential f p C) :
    x ≤ polarization f A C := by
  refine le_csInf (hA.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hx p hp

theorem polarization_nonneg {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    0 ≤ polarization f A C :=
  le_polarization hA fun p _ ↦ potential_nonneg hf p C

theorem polarization_le_card_mul_zero {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    polarization f A C ≤ (C.card : ℝ) * f 0 := by
  obtain ⟨p, hp⟩ := hA
  exact (polarization_le_potential hf.2.2 hp C).trans (potential_le_card_mul_zero hf p C)

/-- Continuity of $\omega \mapsto P_{f, A}(\text{multisetOfFn}(\omega))$ on compact nonempty $A$.
-/
theorem continuous_polarization_ofFn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hfnn : ∀ t ≥ 0, 0 ≤ f t)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (N : ℕ) :
    Continuous (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦
      polarization f A (multisetOfFn ω)) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  obtain ⟨R₀, hR₀⟩ := hAcpt.isBounded.exists_norm_le
  set R : ℝ := max 0 R₀ + (∑ j : Fin N, ‖ω j‖) + 1
  have hIcc_sub : Icc 0 R ⊆ Ici 0 := Icc_subset_Ici_self
  have hunif : UniformContinuousOn f (Icc 0 R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono hIcc_sub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := hunif (ε / (2 * ((N : ℝ) + 1))) (by positivity)
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun ω' hω' ↦ ?_⟩
  have hpot : ∀ p ∈ A,
      |potential f p (multisetOfFn ω') - potential f p (multisetOfFn ω)| ≤
        (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by
    intro p hp
    simp only [potential_ofFn, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        |f (dist p (ω' i)) - f (dist p (ω i))| ≤ ε / (2 * ((N : ℝ) + 1)) := by
      intro i _
      have hi_dist : dist (ω' i) (ω i) < min 1 δ₀ :=
        (dist_pi_lt_iff (lt_min zero_lt_one hδ₀)).1 hω' i
      have hdiff_dist : dist (dist p (ω' i)) (dist p (ω i)) < δ₀ := by
        rw [Real.dist_eq, dist_comm p (ω' i), dist_comm p (ω i)]
        exact (abs_dist_sub_le (ω' i) (ω i) p).trans_lt
          (hi_dist.trans_le (min_le_right _ _))
      have hnorm_wi : ‖ω i‖ ≤ ∑ j : Fin N, ‖ω j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (ω j)) (Finset.mem_univ i)
      have hnorm_w'i : ‖ω' i‖ ≤ ‖ω i‖ + 1 := by
        have h1 : dist (ω' i) (ω i) ≤ 1 := (hi_dist.trans_le (min_le_left _ _)).le
        rw [dist_eq_norm] at h1
        linarith [norm_sub_norm_le (ω' i) (ω i)]
      have hmem₁ : dist p (ω i) ∈ Icc 0 R := by
        refine ⟨dist_nonneg, ?_⟩
        calc dist p (ω i) = ‖p - ω i‖ := dist_eq_norm _ _
          _ ≤ ‖p‖ + ‖ω i‖ := norm_sub_le _ _
          _ ≤ R := by
            dsimp [R]
            linarith [le_trans (hR₀ p hp) (le_max_right 0 R₀), hnorm_wi]
      have hmem₂ : dist p (ω' i) ∈ Icc 0 R := by
        refine ⟨dist_nonneg, ?_⟩
        calc dist p (ω' i) = ‖p - ω' i‖ := dist_eq_norm _ _
          _ ≤ ‖p‖ + ‖ω' i‖ := norm_sub_le _ _
          _ ≤ R := by
            dsimp [R]
            linarith [le_trans (hR₀ p hp) (le_max_right 0 R₀), hnorm_wi, hnorm_w'i]
      exact (hδ_unif _ hmem₂ _ hmem₁ hdiff_dist).le
    calc ∑ i : Fin N, |f (dist p (ω' i)) - f (dist p (ω i))|
        ≤ ∑ _i : Fin N, (ε / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
  have hbound : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) < ε := by
    have hN1 : (N : ℝ) < 2 * ((N : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 : polarization f A (multisetOfFn ω) - (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤
      polarization f A (multisetOfFn ω') := by
    refine le_polarization hAne fun p hp ↦ ?_
    have hp1 := polarization_le_potential hfnn hp (multisetOfFn ω)
    have hp2 := (abs_le.mp (hpot p hp)).1
    linarith
  have h2 : polarization f A (multisetOfFn ω') - (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤
      polarization f A (multisetOfFn ω) := by
    refine le_polarization hAne fun p hp ↦ ?_
    have hp1 := polarization_le_potential hfnn hp (multisetOfFn ω')
    have hp2 := (abs_le.mp (hpot p hp)).2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The maximal radial polarization $\mathcal{P}_f(A) = \sup_{C \in \mathcal{C}} P_{f, A}(C)$
over unconstrained $N$-point configurations in $\mathbb{R}^n$. -/
noncomputable def maxPolarization (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) : ℝ :=
  sSup (polarization f A '' multisetConfig Set.univ N)

theorem maxPolarization_def (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ) :
    maxPolarization f A N = sSup (polarization f A '' multisetConfig Set.univ N) := by rfl

theorem bddAbove_polarization_image {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) (N : ℕ) :
    BddAbove (polarization f A '' multisetConfig Set.univ N) := by
  refine ⟨(N : ℝ) * f 0, ?_⟩
  rintro _ ⟨C, ⟨hCcard, _⟩, rfl⟩
  simpa [hCcard] using polarization_le_card_mul_zero hf hA C

theorem polarization_le_maxPolarization {f : ℝ → ℝ} (hf : IsRadialKernel f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) {N : ℕ}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} (hC : C.card = N) :
    polarization f A C ≤ maxPolarization f A N :=
  le_csSup (bddAbove_polarization_image hf hA N)
    (mem_image_of_mem _ ⟨hC, fun _ _ ↦ Set.mem_univ _⟩)

/-- The set of darkest points $\mathrm{Dark}_A(C) = \{p \in A \mid U_f(p, C) = P_{f, A}(C)\}$. -/
def darkestPoints (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ A | potential f p C = polarization f A C}

@[simp, grind =]
theorem mem_darkestPoints {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ darkestPoints f A C ↔ p ∈ A ∧ potential f p C = polarization f A C := Iff.rfl

/-- Local optimality of $C$ in the configuration space $(\mathbb{R}^n)^N / S_N$ for the
unconstrained polarization problem. -/
def IsLocalOptimal (f : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ω : Fin C.card → EuclideanSpace ℝ (Fin n), multisetOfFn ω = C ∧
    ∃ δ > 0, ∀ ω' : Fin C.card → EuclideanSpace ℝ (Fin n), (∀ i, dist (ω' i) (ω i) < δ) →
      polarization f A (multisetOfFn ω') ≤ polarization f A C

theorem isLocalOptimal_iff_forall_rep {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {C : Multiset (EuclideanSpace ℝ (Fin n))} :
    IsLocalOptimal f A C ↔
      ∀ ω : Fin C.card → EuclideanSpace ℝ (Fin n), multisetOfFn ω = C →
        ∃ δ > 0, ∀ ω' : Fin C.card → EuclideanSpace ℝ (Fin n), (∀ i, dist (ω' i) (ω i) < δ) →
          polarization f A (multisetOfFn ω') ≤ polarization f A C := by
  constructor
  · rintro ⟨ω₀, hω₀, δ, hδ, hmax⟩ ω hω
    obtain ⟨σ, hσ⟩ := exists_perm_of_multisetOfFn_eq (hω₀.trans hω.symm)
    refine ⟨δ, hδ, fun ω' hω' ↦ ?_⟩
    have hcomp : multisetOfFn (ω' ∘ ⇑σ.symm) = multisetOfFn ω' :=
      multisetOfFn_comp_equiv ω' σ.symm
    rw [← hcomp]
    refine hmax (ω' ∘ ⇑σ.symm) fun i ↦ ?_
    have hi : ω₀ i = ω (σ.symm i) := by
      have h := congrFun hσ (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      exact h
    rw [Function.comp_apply, hi]
    exact hω' (σ.symm i)
  · intro hforall
    obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
    exact ⟨ω, hω, hforall ω hω⟩

theorem IsLocalOptimal.of_isGreatest {f : ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {N : ℕ} {C : Multiset (EuclideanSpace ℝ (Fin n))}
    (hmax : IsGreatest (polarization f A '' multisetConfig Set.univ N) (polarization f A C))
    (hC : C.card = N) : IsLocalOptimal f A C := by
  subst hC
  obtain ⟨ω, hω⟩ := exists_multisetOfFn_eq C
  refine ⟨ω, hω, 1, zero_lt_one, fun ω' _ ↦ ?_⟩
  have hmem : multisetOfFn ω' ∈ multisetConfig Set.univ C.card :=
    multisetOfFn_mem_multisetConfig fun _ ↦ Set.mem_univ _
  exact hmax.2 (mem_image_of_mem _ hmem)

/-- On compact nonempty $A$ with continuous nonnegative radial kernel $f$, the polarization
infimum is attained at a darkest point in $A$. -/
theorem exists_mem_darkestPoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hfnn : ∀ t ≥ 0, 0 ≤ f t) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAcpt : IsCompact A) (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    (darkestPoints f A C).Nonempty := by
  obtain ⟨p, hpA, hpmin⟩ := hAcpt.exists_isMinOn hAne (continuous_potential hf C).continuousOn
  refine ⟨p, hpA, ?_⟩
  refine le_antisymm (le_polarization hAne fun q hq ↦ hpmin hq) ?_
  exact polarization_le_potential hfnn hpA C

/-- On closed $A$ (in particular compact $A$) with continuous $f$, $\mathrm{Dark}_A(C)$ is
closed. -/
theorem isClosed_darkestPoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAclosed : IsClosed A)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : IsClosed (darkestPoints f A C) := by
  change IsClosed (A ∩ {p | potential f p C = polarization f A C})
  exact hAclosed.inter (isClosed_eq (continuous_potential hf C) continuous_const)

/-- On compact $A$ with continuous $f$, $\mathrm{Dark}_A(C)$ is compact. -/
theorem isCompact_darkestPoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAcpt : IsCompact A)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) : IsCompact (darkestPoints f A C) :=
  hAcpt.of_isClosed_subset (isClosed_darkestPoints hf hAcpt.isClosed C) fun _ hp ↦ hp.1

/-- On compact $A$ with continuous $f$, $\mathrm{conv}(\mathrm{Dark}_A(C))$ is compact. -/
theorem isCompact_convexHull_darkestPoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAcpt : IsCompact A)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    IsCompact (convexHull ℝ (darkestPoints f A C)) :=
  (isCompact_darkestPoints hf hAcpt C).convexHull

/-- Unbounded-$A$ remark (Section 1): if $A \subseteq \mathbb{R}^n$ is unbounded and $f$ is
nonincreasing and nonnegative on $[0, \infty)$, then $P_{f, A}(C) = |C| \cdot \inf_{t \ge 0} f(t)$
for every configuration $C$. -/
theorem polarization_eq_of_not_isBounded {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (hfnn : ∀ t ≥ 0, 0 ≤ f t) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAunb : ¬ Bornology.IsBounded A)
    (C : Multiset (EuclideanSpace ℝ (Fin n))) :
    polarization f A C = (C.card : ℝ) * sInf (f '' Ici 0) := by
  set L : ℝ := sInf (f '' Ici 0)
  have hBdd : BddBelow (f '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hfnn t ht⟩
  have hL_le : ∀ t ≥ 0, L ≤ f t := fun t ht ↦ csInf_le hBdd (mem_image_of_mem _ ht)
  have hge : (C.card : ℝ) * L ≤ polarization f A C := by
    refine le_polarization hAne fun p _ ↦ ?_
    have hsum : (C.card : ℝ) * L ≤ potential f p C := by
      clear hAne hAunb
      induction C using Multiset.induction_on with
      | empty => simp
      | cons c C ih =>
        rw [Multiset.card_cons, Nat.cast_succ, add_mul, one_mul, potential_cons,
          add_comm ((C.card : ℝ) * L) L]
        exact add_le_add (hL_le (dist p c) dist_nonneg) ih
    exact hsum
  have hle : polarization f A C ≤ (C.card : ℝ) * L := by
    by_cases hC0 : C = 0
    · subst hC0
      obtain ⟨p, hp⟩ := hAne
      have h0 : polarization f A 0 ≤ potential f p 0 := polarization_le_potential hfnn hp 0
      simpa using h0
    · have hCpos_nat : 0 < C.card := Multiset.card_pos.mpr hC0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCpos_nat
      have hLt : ∃ t ≥ 0, f t < L + ε / (C.card : ℝ) := by
        have hmem : L < L + ε / (C.card : ℝ) := lt_add_of_pos_right _ (div_pos hε hCpos)
        obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_csInf_lt
          (Nonempty.image f ⟨0, mem_Ici.mpr le_rfl⟩) hmem
        exact ⟨t, ht, hy⟩
      obtain ⟨t, ht0, hft⟩ := hLt
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ c ∈ C, ‖c‖ ≤ M := by
        have hfin : (C.toFinset : Set (EuclideanSpace ℝ (Fin n))).Finite := C.toFinset.finite_toSet
        obtain ⟨M, hM⟩ := hfin.isBounded.exists_norm_le
        exact ⟨M, fun c hc ↦ hM c (Multiset.mem_toFinset.mpr hc)⟩
      have hnot_sub :
          ¬ A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max 0 M + t + 1) := by
        intro hsub
        exact hAunb (isBounded_closedBall.subset hsub)
      rw [not_subset] at hnot_sub
      obtain ⟨p, hpA, hpout⟩ := hnot_sub
      rw [mem_closedBall, dist_zero_right, not_le] at hpout
      have hp_dist : ∀ c ∈ C, t ≤ dist p c := by
        intro c hc
        have hcM : ‖c‖ ≤ M := hM c hc
        have htri : ‖p‖ - ‖c‖ ≤ dist p c := by
          rw [dist_eq_norm]
          exact norm_sub_norm_le p c
        linarith [le_max_right 0 M]
      have hpot_le : potential f p C ≤ (C.card : ℝ) * f t := by
        have hmem : ∀ c ∈ C, f (dist p c) ≤ f t := fun c hc ↦
          hfanti (mem_Ici.mpr ht0) (mem_Ici.mpr (ht0.trans (hp_dist c hc))) (hp_dist c hc)
        clear hAne hAunb hge hC0 hCpos_nat hCpos hft hpA hpout hM hp_dist hε
        induction C using Multiset.induction_on with
        | empty => simp
        | cons c C ih =>
          rw [potential_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul,
            add_comm ((C.card : ℝ) * f t) (f t)]
          exact add_le_add (hmem c (Multiset.mem_cons_self _ _))
            (ih fun d hd ↦ hmem d (Multiset.mem_cons_of_mem hd))
      have hmul : (C.card : ℝ) * f t < (C.card : ℝ) * L + ε := by
        have := mul_lt_mul_of_pos_left hft hCpos
        rw [mul_add, mul_div_cancel₀ _ hCpos.ne'] at this
        exact this
      exact (polarization_le_potential hfnn hpA C).trans (hpot_le.trans hmul.le)
  exact le_antisymm hle hge

/-- Unbounded-$A$ maximal polarization remark (Section 1): if $A \subseteq \mathbb{R}^n$ is
unbounded and $f$ is nonincreasing and nonnegative on $[0, \infty)$, then
$\mathcal{P}_f(A) = N \cdot \inf_{t \ge 0} f(t)$. -/
theorem maxPolarization_eq_of_not_isBounded {f : ℝ → ℝ} (hfanti : AntitoneOn f (Ici 0))
    (hfnn : ∀ t ≥ 0, 0 ≤ f t) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hAne : A.Nonempty) (hAunb : ¬ Bornology.IsBounded A) (N : ℕ) :
    maxPolarization f A N = (N : ℝ) * sInf (f '' Ici 0) := by
  rw [maxPolarization_def]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨multisetOfFn fun _ : Fin N ↦ hAne.some,
      multisetOfFn_mem_multisetConfig fun _ ↦ Set.mem_univ _, ?_⟩
    rw [polarization_eq_of_not_isBounded hfanti hfnn hAne hAunb, card_multisetOfFn]
  · rintro _ ⟨C, ⟨hCcard, _⟩, rfl⟩
    rw [polarization_eq_of_not_isBounded hfanti hfnn hAne hAunb, hCcard]

/-- Non-closed-$A$ remark (Section 1): on the open unit ball $A = B(0, 1) \subset \mathbb{R}^n$
with $n \ge 1$ and $C = \{\!\{0\}\!\}$, $P_{f, A}(C) = f(1)$ while
$\mathrm{Dark}_A(C) = \emptyset$. -/
theorem darkestPoints_ball_singleton_zero_eq_empty [NeZero n] {f : ℝ → ℝ}
    (hf : IsRadialKernel f) :
    polarization f (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) {(0 : EuclideanSpace ℝ (Fin n))} =
      f 1 ∧
    darkestPoints f (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      {(0 : EuclideanSpace ℝ (Fin n))} = ∅ := by
  set A : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  set C : Multiset (EuclideanSpace ℝ (Fin n)) := {0}
  have hAne : A.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hpol_ge : f 1 ≤ polarization f A C := by
    refine le_polarization hAne fun p hp ↦ ?_
    simp only [C, potential_singleton, dist_zero_right]
    have hp1 : ‖p‖ ≤ 1 := (by simpa [A, Metric.mem_ball, dist_zero_right] using hp : ‖p‖ < 1).le
    exact hf.le_of_le (norm_nonneg p) hp1
  have hpol_le : polarization f A C ≤ f 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont1 : ContinuousWithinAt f (Ici 0) 1 := hf.continuousOn 1 (mem_Ici.mpr zero_le_one)
    rw [Metric.continuousWithinAt_iff] at hcont1
    obtain ⟨δ, hδ, hδf⟩ := hcont1 ε hε
    set t : ℝ := 1 - min (1 / 2) (δ / 2)
    have ht_lt1 : t < 1 := by
      have : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ)
      linarith
    have ht_pos : 0 < t := by
      have : min (1 / 2 : ℝ) (δ / 2) ≤ 1 / 2 := min_le_left _ _
      linarith
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let p : EuclideanSpace ℝ (Fin n) := t • e₀
    have hpA : p ∈ A := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
      exact ht_lt1
    have hpt_dist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt1)]
      have : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    have hft : f t < f 1 + ε := by
      have := hδf (mem_Ici.mpr ht_pos.le) hpt_dist
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    have hpot_p : potential f p C = f t := by
      simp [C, potential_singleton, p, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le, he₀]
    exact (polarization_le_potential hf.2.2 hpA C).trans (by rw [hpot_p]; exact hft.le)
  have hpol_eq : polarization f A C = f 1 := le_antisymm hpol_le hpol_ge
  refine ⟨hpol_eq, ?_⟩
  ext p
  simp only [mem_darkestPoints, mem_empty_iff_false, iff_false, not_and]
  intro hpA
  rw [hpol_eq]
  simp only [C, potential_singleton, dist_zero_right]
  have hp1 : ‖p‖ < 1 := by simpa [A, Metric.mem_ball, dist_zero_right] using hpA
  exact (hf.lt_of_lt (norm_nonneg p) hp1).ne'

end RadialPolarization

end Papers.arxiv_2303_10101
