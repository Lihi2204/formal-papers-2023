module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

/-!
# Core Definitions for Universal Minima of Spherical Design Potentials

Core definitions and foundational APIs for Sergiy Borodachov's paper
*"Universal minima of potentials of certain spherical designs contained in the fewest parallel
hyperplanes"* (`arXiv:2301.06623`).

## Main declarations

* `Papers.«arxiv-2301.06623».IsAdmissiblePotential`: admissible potential functions
  `g : [-1, 1] → (-∞, ∞]` continuous on `[-1, 1)` with left limit `g(1)` and differentiable
  on `(-1, 1)`.
* `Papers.«arxiv-2301.06623».potential`, `Papers.«arxiv-2301.06623».infPotential`,
  `Papers.«arxiv-2301.06623».IsMinOnSphere`: the $g$-potential $p^g(x, \omega_N)$, its sphere
  infimum $P^g(\omega_N, S^d)$, and minimizing points (`\label{P1}`).
* `Papers.«arxiv-2301.06623».gegenbauerWeight`, `Papers.«arxiv-2301.06623».gegenbauerZeroCoeff`:
  the normalized sphere weight $w_d(t)$ and $0$-th Gegenbauer coefficient $a_0(q)$ (`\eqref{a0}`).
* `Papers.«arxiv-2301.06623».indexSet`: the index set $\mathcal{I}(\omega_N)$ (`\eqref{Pge}`).
* `Papers.«arxiv-2301.06623».dotSet`, `Papers.«arxiv-2301.06623».dualConfig`,
  `Papers.«arxiv-2301.06623».IsMStiff`: dot-product set $D(z, \omega_N)$, dual configuration
  $\mathcal{D}_m(\omega_N)$, and $m$-stiff configurations (`\label{D1}`).
* `Papers.«arxiv-2301.06623».sphereGegenbauerZero`,
  `Papers.«arxiv-2301.06623».lagrangeGegenbauer`, `Papers.«arxiv-2301.06623».sphereGaussWeight`:
  roots $\kappa_j^m$ of $P_m^{(d)}$, fundamental Lagrange polynomials $\varphi_j$, and
  Gauss–Gegenbauer weights.

## Source correspondence

* `main.tex` §1–§2 (`\label{P1}`, `\eqref{1}`, `\eqref{Pge}`,
  `\eqref{a0}`, `\label{D1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Filter MeasureTheory Metric Polynomial Quadrature Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Sphere Geometry Helpers -/

/-- The ambient inner product of two points on `UnitSphere d` lies in `[-1, 1]`. -/
theorem sphere_inner_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
      Set.Icc (-1 : ℝ) 1 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hcs := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin (d + 1)))
  rw [hx, hy, mul_one] at hcs
  exact abs_le.mp hcs

/-- The ambient inner product of two unit-sphere points equals `1` iff they are equal. -/
theorem sphere_inner_eq_one_iff {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 ↔ x = y := by
  constructor
  · intro h
    have hx : ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hy : ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hy, h]; ring
    have hxy : (x : EuclideanSpace ℝ (Fin (d + 1))) = (y : EuclideanSpace ℝ (Fin (d + 1))) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    exact Subtype.ext hxy
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

/-- The ambient inner product of two unit-sphere points equals `-1` iff they are antipodal. -/
theorem sphere_inner_eq_neg_one_iff {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = -1 ↔
      x = -y := by
  have h := sphere_inner_eq_one_iff x (-y)
  simpa only [coe_neg_sphere, inner_neg_right, neg_eq_iff_eq_neg] using h

/-- Distinct points on `UnitSphere d` have ambient inner product strictly less than `1`. -/
theorem sphere_inner_lt_one_of_ne {d : ℕ} {x y : UnitSphere d} (hxy : x ≠ y) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ < 1 :=
  lt_of_le_of_ne (sphere_inner_mem_Icc x y).2 ((sphere_inner_eq_one_iff x y).not.mpr hxy)

/-- Distinct points on `UnitSphere d` have ambient inner product in `[-1, 1)`. -/
theorem sphere_inner_mem_Ico_of_ne {d : ℕ} {x y : UnitSphere d} (hxy : x ≠ y) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
      Set.Ico (-1 : ℝ) 1 :=
  ⟨(sphere_inner_mem_Icc x y).1, sphere_inner_lt_one_of_ne hxy⟩

/-! ### 2. Admissible Potentials and Problem 1 -/

/-- **Admissible potential function** (`main.tex` §1): a function `g : [-1, 1] → (-∞, ∞]`
that is finite and continuous on `[-1, 1)`, satisfies `g(1) = lim_{t → 1⁻} g(t)`, and is
differentiable on `(-1, 1)`. -/
def IsAdmissiblePotential (g : ℝ → EReal) : Prop :=
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, (⊥ : EReal) < g t) ∧
  (∀ t ∈ Set.Ico (-1 : ℝ) 1, g t < (⊤ : EReal)) ∧
  ContinuousOn g (Set.Ico (-1 : ℝ) 1) ∧
  Tendsto g (𝓝[<] 1) (𝓝 (g 1)) ∧
  DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1 : ℝ) 1)

/-- Definitional equality for `IsAdmissiblePotential`. -/
theorem isAdmissiblePotential_def (g : ℝ → EReal) :
    IsAdmissiblePotential g =
      ((∀ t ∈ Set.Icc (-1 : ℝ) 1, (⊥ : EReal) < g t) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) 1, g t < (⊤ : EReal)) ∧
      ContinuousOn g (Set.Ico (-1 : ℝ) 1) ∧
      Tendsto g (𝓝[<] 1) (𝓝 (g 1)) ∧
      DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1 : ℝ) 1)) := by rfl

/-- Equivalence characterization of `IsAdmissiblePotential`. -/
theorem isAdmissiblePotential_iff (g : ℝ → EReal) :
    IsAdmissiblePotential g ↔
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, (⊥ : EReal) < g t) ∧
      (∀ t ∈ Set.Ico (-1 : ℝ) 1, g t < (⊤ : EReal)) ∧
      ContinuousOn g (Set.Ico (-1 : ℝ) 1) ∧
      Tendsto g (𝓝[<] 1) (𝓝 (g 1)) ∧
      DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1 : ℝ) 1) := by rfl

namespace IsAdmissiblePotential

theorem bot_lt {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (⊥ : EReal) < g t := hg.1 t ht

theorem lt_top {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) : g t < (⊤ : EReal) := hg.2.1 t ht

theorem continuousOn {g : ℝ → EReal} (hg : IsAdmissiblePotential g) :
    ContinuousOn g (Set.Ico (-1 : ℝ) 1) := hg.2.2.1

theorem tendsto_one {g : ℝ → EReal} (hg : IsAdmissiblePotential g) :
    Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := hg.2.2.2.1

theorem differentiableOn {g : ℝ → EReal} (hg : IsAdmissiblePotential g) :
    DifferentiableOn ℝ (fun t ↦ (g t).toReal) (Set.Ioo (-1 : ℝ) 1) := hg.2.2.2.2

theorem coe_toReal_eq {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) : ((g t).toReal : EReal) = g t :=
  EReal.coe_toReal (hg.lt_top ht).ne (hg.bot_lt (Set.Ico_subset_Icc_self ht)).ne'

theorem continuousOn_toReal {g : ℝ → EReal} (hg : IsAdmissiblePotential g) :
    ContinuousOn (fun t ↦ (g t).toReal) (Set.Ico (-1 : ℝ) 1) := by
  refine EReal.continuousOn_toReal.comp hg.continuousOn (fun t ht ↦ ?_)
  have hbot : g t ≠ ⊥ := (hg.bot_lt (Set.Ico_subset_Icc_self ht)).ne'
  have htop : g t ≠ ⊤ := (hg.lt_top ht).ne
  simp [hbot, htop]

theorem continuousOn_toReal_Icc_of_lt_top {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hg1 : g 1 < (⊤ : EReal)) :
    ContinuousOn (fun t ↦ (g t).toReal) (Set.Icc (-1 : ℝ) 1) := by
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hsub : 𝓝[Set.Ico (-1 : ℝ) 1] (1 : ℝ) ≤ 𝓝[<] (1 : ℝ) :=
        nhdsWithin_mono 1 (fun _ hx ↦ hx.2)
      have h1 := hg.tendsto_one.mono_left hsub
      have hinsert : Set.Icc (-1 : ℝ) 1 = insert 1 (Set.Ico (-1 : ℝ) 1) := by
        ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ico]
        constructor <;> intro h
        · rcases eq_or_lt_of_le h.2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h.1, hlt⟩
        · rcases h with rfl | h
          · exact ⟨by norm_num, le_rfl⟩
          · exact ⟨h.1, h.2.le⟩
      rw [hinsert]
      exact continuousWithinAt_insert_self.mpr h1
    · have hnhds : Set.Ico (-1 : ℝ) 1 ∈ 𝓝[Set.Icc (-1 : ℝ) 1] t :=
        mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, ht_lt,
          fun x hx ↦ ⟨hx.2.1, hx.1⟩⟩
      exact (hg.continuousOn t ⟨ht.1, ht_lt⟩).mono_of_mem_nhdsWithin hnhds
  refine EReal.continuousOn_toReal.comp hg_cont (fun t ht ↦ ?_)
  have hbot : g t ≠ ⊥ := (hg.bot_lt ht).ne'
  have htop : g t ≠ ⊤ := by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact hg1.ne
    · exact (hg.lt_top ⟨ht.1, ht_lt⟩).ne
  simp [hbot, htop]

end IsAdmissiblePotential

/-- The **$g$-potential** `p^g(x, ω_N) := ∑ i, g (x · x_i)` of a configuration `ω_N` at
`x : UnitSphere d` (`main.tex` §1). -/
def potential (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) (x : UnitSphere d) : EReal :=
  ∑ i : Fin N, g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `potential`. -/
theorem potential_def (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    potential g ω x =
      ∑ i : Fin N,
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by rfl

/-- Evaluation lemma for `potential`. -/
@[simp, grind =]
theorem potential_apply (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    potential g ω x =
      ∑ i : Fin N,
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by rfl

/-- The infimal potential value `P^g(ω_N, S^d) := ⨅ x, p^g(x, ω_N)`
(`Problem \ref{P1}`, `\eqref{1}`). -/
def infPotential (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) : EReal :=
  ⨅ x : UnitSphere d, potential g ω x

/-- Definitional unfolding of `infPotential`. -/
theorem infPotential_def (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    infPotential g ω = ⨅ x : UnitSphere d, potential g ω x := by rfl

/-- Predicate stating that `x : UnitSphere d` attains the absolute minimum of
`f : UnitSphere d → EReal` on `S^d`. -/
def IsMinOnSphere {d : ℕ} (f : UnitSphere d → EReal) (x : UnitSphere d) : Prop :=
  ∀ y : UnitSphere d, f x ≤ f y

/-- Definitional unfolding of `IsMinOnSphere`. -/
theorem isMinOnSphere_def {d : ℕ} (f : UnitSphere d → EReal) (x : UnitSphere d) :
    IsMinOnSphere f x = (∀ y : UnitSphere d, f x ≤ f y) := by rfl

/-- Equivalence characterization of `IsMinOnSphere`. -/
@[grind =]
theorem isMinOnSphere_iff {d : ℕ} (f : UnitSphere d → EReal) (x : UnitSphere d) :
    IsMinOnSphere f x ↔ ∀ y : UnitSphere d, f x ≤ f y := by rfl

/-- A minimizer on `S^d` achieves `infPotential g ω`. -/
theorem IsMinOnSphere.potential_eq_infPotential {g : ℝ → EReal} {d N : ℕ}
    {ω : Fin N → UnitSphere d} {x : UnitSphere d} (hx : IsMinOnSphere (potential g ω) x) :
    potential g ω x = infPotential g ω :=
  le_antisymm (le_iInf hx) (iInf_le (potential g ω) x)

/-- Achieving `infPotential g ω` characterizes `IsMinOnSphere (potential g ω)`. -/
theorem isMinOnSphere_iff_potential_eq_infPotential {g : ℝ → EReal} {d N : ℕ}
    {ω : Fin N → UnitSphere d} (x : UnitSphere d) :
    IsMinOnSphere (potential g ω) x ↔ potential g ω x = infPotential g ω :=
  ⟨IsMinOnSphere.potential_eq_infPotential, fun h y ↦ h ▸ iInf_le (potential g ω) y⟩

private theorem finset_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨hf i (Finset.mem_insert_self i s),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))⟩

private theorem finset_sum_eq_coe_of_ne {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add,
      ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ htop j (Finset.mem_insert_of_mem hj)),
      EReal.coe_toReal (htop i (Finset.mem_insert_self i s))
        (hbot i (Finset.mem_insert_self i s))]

/-- When `g` is admissible, `potential g ω x` is strictly above `⊥`. -/
theorem bot_lt_potential {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) : (⊥ : EReal) < potential g ω x := by
  rw [potential_def, bot_lt_iff_ne_bot]
  exact finset_sum_ne_bot Finset.univ _ fun i _ ↦ (hg.bot_lt (sphere_inner_mem_Icc x (ω i))).ne'

/-- If every inner product avoids `g = ⊤`, `potential g ω x` equals the coerced finite sum. -/
theorem potential_eq_coe_sum_of_lt_top {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {d N : ℕ}
    (ω : Fin N → UnitSphere d) {x : UnitSphere d}
    (htop : ∀ i : Fin N,
      g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ < ⊤) :
    potential g ω x =
      ((∑ i : Fin N,
        (g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫).toReal : ℝ) : EReal) := by
  rw [potential_def]
  exact finset_sum_eq_coe_of_ne Finset.univ _
    (fun i _ ↦ (hg.bot_lt (sphere_inner_mem_Icc x (ω i))).ne')
    (fun i _ ↦ (htop i).ne)

/-- If `x` is not in the range of `ω`, then `potential g ω x` is finite. -/
theorem potential_lt_top_of_notMem_range {g : ℝ → EReal} (hg : IsAdmissiblePotential g) {d N : ℕ}
    (ω : Fin N → UnitSphere d) {x : UnitSphere d} (hx : x ∉ Set.range ω) :
    potential g ω x < (⊤ : EReal) := by
  have htop : ∀ i : Fin N,
      g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ < ⊤ :=
    fun i ↦ hg.lt_top (sphere_inner_mem_Ico_of_ne fun heq ↦ hx ⟨i, heq.symm⟩)
  rw [potential_eq_coe_sum_of_lt_top hg ω htop]
  exact EReal.coe_lt_top _

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

/-- Any polynomial lower bound `q(t) ≤ g(t)` on `[-1, 1]` yields a lower bound on `potential`. -/
theorem sum_poly_le_potential {g : ℝ → EReal} (q : ℝ[X])
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ((q.eval t : ℝ) : EReal) ≤ g t) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    ((∑ i : Fin N,
      q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) ≤ potential g ω x := by
  rw [potential_def, ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ ↦ hq _ (sphere_inner_mem_Icc x (ω i))

/-- A polynomial lower bound on `[-1, 1]` that is strict at some `ω i₀` yields a strict
lower bound on `potential`. -/
theorem sum_poly_lt_potential {g : ℝ → EReal} (q : ℝ[X])
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ((q.eval t : ℝ) : EReal) ≤ g t) {d N : ℕ}
    (ω : Fin N → UnitSphere d) {x : UnitSphere d}
    (hstrict : ∃ i₀ : Fin N,
      ((q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) <
      g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫) :
    ((∑ i : Fin N,
      q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) < potential g ω x := by
  classical
  rcases hstrict with ⟨i₀, hi₀⟩
  rw [potential_def, ereal_coe_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest_le :
      ∑ i ∈ Finset.univ.erase i₀,
        ((q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) ≤
      ∑ i ∈ Finset.univ.erase i₀,
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
    Finset.sum_le_sum fun i _ ↦ hq _ (sphere_inner_mem_Icc x (ω i))
  have hrest_ne_bot :
      ∑ i ∈ Finset.univ.erase i₀,
        ((q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) : EReal) ≠ ⊥ := by
    rw [← ereal_coe_sum]
    exact EReal.coe_ne_bot _
  by_cases htop :
      ∑ i ∈ Finset.univ.erase i₀,
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = ⊤
  · have hb0_ne_bot :
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≠ ⊥ :=
      (lt_trans (EReal.bot_lt_coe _) hi₀).ne'
    have hsum_top :
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
        ∑ i ∈ Finset.univ.erase i₀,
          g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = ⊤ := by
      rw [htop, EReal.add_top_of_ne_bot hb0_ne_bot]
    rw [hsum_top, ← ereal_coe_sum]
    exact EReal.coe_lt_top _
  · exact EReal.add_lt_add_of_lt_of_le hi₀ hrest_le hrest_ne_bot htop

/-! ### 3. Normalized Gegenbauer Weight, Zero Coefficient, and Index Set -/

/-- Normalized weight function `w_d(t) = γ_d (1 - t^2)^{d/2 - 1}` on `[-1, 1]`
(`main.tex` §2). -/
def gegenbauerWeight (d : ℕ) (t : ℝ) : ℝ :=
  sphereZonalNormConst (d + 1) * jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) t

/-- Definitional unfolding of `gegenbauerWeight`. -/
theorem gegenbauerWeight_def (d : ℕ) (t : ℝ) :
    gegenbauerWeight d t =
      sphereZonalNormConst (d + 1) * jacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) t := by rfl

/-- `gegenbauerWeight d t` is non-negative on `[-1, 1]` for `1 ≤ d`. -/
theorem gegenbauerWeight_nonneg {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ gegenbauerWeight d t :=
  mul_nonneg (sphereZonalNormConst_pos (by omega)).le (jacobiWeight_nonneg _ _ ht)

/-- `gegenbauerWeight d t` is strictly positive on `(-1, 1)` for `1 ≤ d`. -/
theorem gegenbauerWeight_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < gegenbauerWeight d t :=
  mul_pos (sphereZonalNormConst_pos (by omega)) (jacobiWeight_pos _ _ ht)

/-- Integrability of `gegenbauerWeight d t * f t` on `[-1, 1]` for continuous `f` and `1 ≤ d`. -/
theorem intervalIntegrable_gegenbauerWeight_mul {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t ↦ gegenbauerWeight d t * f t) volume (-1) 1 := by
  have hα : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hint := intervalIntegrable_jacobiWeight_mul hα hα hf
  have hcongr : (fun t ↦ gegenbauerWeight d t * f t) =
      fun t ↦ sphereZonalNormConst (d + 1) *
        ((1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1) * f t) := by
    ext t; rw [gegenbauerWeight_def, jacobiWeight_def]; ring
  rw [hcongr]
  exact hint.const_mul _

/-- The `0`-th Gegenbauer coefficient `a_0(q) = ∫_{-1}^1 q(t) w_d(t) dt` (`\eqref{a0}`). -/
def gegenbauerZeroCoeff (d : ℕ) (q : ℝ[X]) : ℝ :=
  ∫ t in (-1 : ℝ)..1, gegenbauerWeight d t * q.eval t

/-- Definitional unfolding of `gegenbauerZeroCoeff`. -/
theorem gegenbauerZeroCoeff_def (d : ℕ) (q : ℝ[X]) :
    gegenbauerZeroCoeff d q = ∫ t in (-1 : ℝ)..1, gegenbauerWeight d t * q.eval t := by rfl

/-- Additivity of `gegenbauerZeroCoeff d` for `1 ≤ d`. -/
theorem gegenbauerZeroCoeff_add {d : ℕ} (hd : 1 ≤ d) (p q : ℝ[X]) :
    gegenbauerZeroCoeff d (p + q) = gegenbauerZeroCoeff d p + gegenbauerZeroCoeff d q := by
  rw [gegenbauerZeroCoeff_def, gegenbauerZeroCoeff_def, gegenbauerZeroCoeff_def]
  have hsplit : (fun t ↦ gegenbauerWeight d t * (p + q).eval t) =
      fun t ↦ gegenbauerWeight d t * p.eval t + gegenbauerWeight d t * q.eval t := by
    ext t; simp [mul_add]
  rw [hsplit]
  exact intervalIntegral.integral_add
    (intervalIntegrable_gegenbauerWeight_mul hd p.continuous.continuousOn)
    (intervalIntegrable_gegenbauerWeight_mul hd q.continuous.continuousOn)

/-- Scaling homogeneity of `gegenbauerZeroCoeff d`. -/
theorem gegenbauerZeroCoeff_smul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    gegenbauerZeroCoeff d (c • p) = c * gegenbauerZeroCoeff d p := by
  rw [gegenbauerZeroCoeff_def, gegenbauerZeroCoeff_def]
  have hcongr : (fun t ↦ gegenbauerWeight d t * (c • p).eval t) =
      fun t ↦ c * (gegenbauerWeight d t * p.eval t) := by
    ext t; simp [smul_eq_mul]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Scalar-polynomial multiplication linearity of `gegenbauerZeroCoeff d`. -/
theorem gegenbauerZeroCoeff_C_mul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    gegenbauerZeroCoeff d (C c * p) = c * gegenbauerZeroCoeff d p := by
  rw [← smul_eq_C_mul, gegenbauerZeroCoeff_smul]

/-- **The index set** `I(ω_N)` (`\eqref{Pge}`): the set of positive integers `n ≥ 1` such that
`∑ i j, P_n^{(d)}(x_i · x_j) = 0`. -/
def indexSet {d N : ℕ} (ω : Fin N → UnitSphere d) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧
    ∑ i : Fin N, ∑ j : Fin N,
      (sphericalGegenbauerPoly ℝ (d + 1) n).eval
        ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0}

/-- Definitional unfolding of `indexSet`. -/
theorem indexSet_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    indexSet ω = {n : ℕ | 1 ≤ n ∧
      ∑ i : Fin N, ∑ j : Fin N,
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0} :=
  by rfl

/-- Membership characterization for `indexSet`. -/
@[simp, grind =]
theorem mem_indexSet_iff {d N : ℕ} (ω : Fin N → UnitSphere d) (n : ℕ) :
    n ∈ indexSet ω ↔ 1 ≤ n ∧
      ∑ i : Fin N, ∑ j : Fin N,
        (sphericalGegenbauerPoly ℝ (d + 1) n).eval
          ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rw [indexSet_def]; rfl

/-! ### 4. Dot-Product Sets, Dual Configurations, and Stiff Configurations -/

/-- The set `D(z, ω_N) := {z · x_i : i = 1, ..., N}` of inner products formed by
`z : UnitSphere d` with points of `ω`. -/
def dotSet {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) : Set ℝ :=
  {t : ℝ | ∃ i : Fin N,
    ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t}

/-- Definitional unfolding of `dotSet`. -/
theorem dotSet_def {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    dotSet ω z = {t : ℝ | ∃ i : Fin N,
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t} := by rfl

/-- Membership characterization for `dotSet`. -/
@[simp, grind =]
theorem mem_dotSet_iff {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) (t : ℝ) :
    t ∈ dotSet ω z ↔
      ∃ i : Fin N,
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  rw [dotSet_def]; rfl

/-- `dotSet ω z` is always finite. -/
theorem finite_dotSet {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    (dotSet ω z).Finite := by
  have heq : dotSet ω z = Set.range (fun i : Fin N ↦
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
    ext t; simp
  rw [heq]
  exact Set.finite_range _

/-- Every dot product in `dotSet ω z` lies in `[-1, 1]`. -/
theorem dotSet_subset_Icc {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    dotSet ω z ⊆ Set.Icc (-1 : ℝ) 1 := by
  rintro t ht
  rw [mem_dotSet_iff] at ht
  rcases ht with ⟨i, rfl⟩
  exact sphere_inner_mem_Icc z (ω i)

/-- Negating `z` negates every element of `dotSet ω z`. -/
@[simp]
theorem dotSet_neg {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    dotSet ω (-z) = Neg.neg '' dotSet ω z := by
  ext t
  simp only [mem_dotSet_iff, coe_neg_sphere, inner_neg_left, Set.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-t, ⟨i, by linarith⟩, by linarith⟩
  · rintro ⟨s, ⟨i, hi⟩, rfl⟩
    exact ⟨i, by rw [hi]⟩

/-- Set-level dot-product set `D(z, S) := {z · y : y ∈ S}` for subsets `S ⊆ S^d`. -/
def dotSetOn {d : ℕ} (S : Set (UnitSphere d)) (z : UnitSphere d) : Set ℝ :=
  {t : ℝ | ∃ y ∈ S,
    ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t}

/-- Definitional unfolding of `dotSetOn`. -/
theorem dotSetOn_def {d : ℕ} (S : Set (UnitSphere d)) (z : UnitSphere d) :
    dotSetOn S z = {t : ℝ | ∃ y ∈ S,
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t} := by rfl

/-- Membership characterization for `dotSetOn`. -/
@[simp, grind =]
theorem mem_dotSetOn_iff {d : ℕ} (S : Set (UnitSphere d)) (z : UnitSphere d) (t : ℝ) :
    t ∈ dotSetOn S z ↔
      ∃ y ∈ S,
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  rw [dotSetOn_def]; rfl

/-- Compatibility between `dotSet` and `dotSetOn (Set.range ω)`. -/
theorem dotSet_eq_dotSetOn {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    dotSet ω z = dotSetOn (Set.range ω) z := by
  ext t; simp [dotSet_def, dotSetOn_def]

/-- **The dual configuration** `D_m(ω_N)` (`main.tex` §2): points `z ∈ S^d` forming at most
`m` distinct dot products with `ω_N`. -/
def dualConfig (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) : Set (UnitSphere d) :=
  {z : UnitSphere d | (dotSet ω z).encard ≤ m}

/-- Definitional unfolding of `dualConfig`. -/
theorem dualConfig_def (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    dualConfig m ω = {z : UnitSphere d | (dotSet ω z).encard ≤ m} := by rfl

/-- Membership characterization for `dualConfig`. -/
@[simp, grind =]
theorem mem_dualConfig_iff (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    z ∈ dualConfig m ω ↔ (dotSet ω z).encard ≤ m := by
  rw [dualConfig_def]; rfl

/-- Set-level dual configuration `D_m(S)` for subsets `S ⊆ S^d`. -/
def dualConfigSet (m : ℕ) {d : ℕ} (S : Set (UnitSphere d)) : Set (UnitSphere d) :=
  {z : UnitSphere d | (dotSetOn S z).encard ≤ m}

/-- Definitional unfolding of `dualConfigSet`. -/
theorem dualConfigSet_def (m : ℕ) {d : ℕ} (S : Set (UnitSphere d)) :
    dualConfigSet m S = {z : UnitSphere d | (dotSetOn S z).encard ≤ m} := by rfl

/-- Membership characterization for `dualConfigSet`. -/
@[simp, grind =]
theorem mem_dualConfigSet_iff (m : ℕ) {d : ℕ} (S : Set (UnitSphere d)) (z : UnitSphere d) :
    z ∈ dualConfigSet m S ↔ (dotSetOn S z).encard ≤ m := by
  rw [dualConfigSet_def]; rfl

/-- Compatibility between `dualConfig` and `dualConfigSet`. -/
theorem dualConfig_eq_dualConfigSet (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    dualConfig m ω = dualConfigSet m (Set.range ω) := by
  ext z; simp [dualConfig_def, dualConfigSet_def, dotSet_eq_dotSetOn]

/-- Antipodal invariance of `dualConfig m ω`. -/
theorem neg_mem_dualConfig_iff (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    -z ∈ dualConfig m ω ↔ z ∈ dualConfig m ω := by
  have h := Function.Injective.encard_image (neg_injective (G := ℝ)) (dotSet ω z)
  rw [mem_dualConfig_iff, mem_dualConfig_iff, dotSet_neg, h]

/-- **`m`-stiff configuration** (`Definition \ref{D1}`): `ω_N ⊂ S^d` (`d, m ≥ 1`) is
a spherical `(2m - 1)`-design with non-empty dual configuration `D_m(ω_N)`. -/
def IsMStiff (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  1 ≤ d ∧ 1 ≤ m ∧ IsSphericalDesign d (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty

/-- Definitional unfolding of `IsMStiff`. -/
theorem isMStiff_def (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsMStiff m ω =
      (1 ≤ d ∧ 1 ≤ m ∧ IsSphericalDesign d (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty) := by rfl

/-- Equivalence characterization of `IsMStiff`. -/
theorem isMStiff_iff (m : ℕ) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsMStiff m ω ↔
      1 ≤ d ∧ 1 ≤ m ∧ IsSphericalDesign d (2 * m - 1) ω ∧ (dualConfig m ω).Nonempty := by rfl

namespace IsMStiff

theorem one_le_dim {m d N : ℕ} {ω : Fin N → UnitSphere d} (h : IsMStiff m ω) : 1 ≤ d := h.1

theorem one_le_order {m d N : ℕ} {ω : Fin N → UnitSphere d} (h : IsMStiff m ω) : 1 ≤ m := h.2.1

theorem isSphericalDesign {m d N : ℕ} {ω : Fin N → UnitSphere d} (h : IsMStiff m ω) :
    IsSphericalDesign d (2 * m - 1) ω := h.2.2.1

theorem dualConfig_nonempty {m d N : ℕ} {ω : Fin N → UnitSphere d} (h : IsMStiff m ω) :
    (dualConfig m ω).Nonempty := h.2.2.2

theorem one_le_card {m d N : ℕ} {ω : Fin N → UnitSphere d} (h : IsMStiff m ω) : 1 ≤ N :=
  h.isSphericalDesign.one_le_card

end IsMStiff

/-! ### 5. Gegenbauer Zeros, Lagrange Fundamental Polynomials, and Quadrature Weights -/

/-- The `j`-th zero `κ_j^m` of `P_m^{(d)}` ordered strictly increasingly in `(-1, 1)`. -/
def sphereGegenbauerZero (d m : ℕ) (j : Fin m) : ℝ :=
  Polynomial.gegenbauerZero (((d : ℝ) - 1) / 2) m j

/-- Definitional unfolding of `sphereGegenbauerZero`. -/
theorem sphereGegenbauerZero_def (d m : ℕ) (j : Fin m) :
    sphereGegenbauerZero d m j = Polynomial.gegenbauerZero (((d : ℝ) - 1) / 2) m j := by rfl

private theorem neg_half_lt_lam {d : ℕ} (hd : 1 ≤ d) : (-1 / 2 : ℝ) < ((d : ℝ) - 1) / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Strict monotonicity of the zeros `κ_1^m < ... < κ_m^m` of `P_m^{(d)}`. -/
theorem strictMono_sphereGegenbauerZero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    StrictMono (sphereGegenbauerZero d m) :=
  fun _ _ hij ↦ Polynomial.strictMono_gegenbauerZero (neg_half_lt_lam hd) m hij

/-- Injectivity of `sphereGegenbauerZero d m` for `1 ≤ d`. -/
theorem injective_sphereGegenbauerZero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Function.Injective (sphereGegenbauerZero d m) :=
  (strictMono_sphereGegenbauerZero hd m).injective

/-- Every zero `κ_j^m` of `P_m^{(d)}` lies in `(-1, 1)`. -/
theorem sphereGegenbauerZero_mem_Ioo {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    sphereGegenbauerZero d m j ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [sphereGegenbauerZero_def]
  exact Polynomial.gegenbauerZero_mem_Ioo (neg_half_lt_lam hd) m j

/-- Antisymmetry of the zeros of `P_m^{(d)}`: `κ_j^m = -κ_{m-1-j}^m`. -/
theorem sphereGegenbauerZero_eq_neg_rev {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    sphereGegenbauerZero d m j = -sphereGegenbauerZero d m j.rev := by
  rw [sphereGegenbauerZero_def, sphereGegenbauerZero_def]
  exact Polynomial.gegenbauerZero_eq_neg_gegenbauerZero_rev (neg_half_lt_lam hd) m j

/-- Fundamental Lagrange interpolating polynomial `φ_j ∈ P_{m-1}` for the zeros of `P_m^{(d)}`. -/
def lagrangeGegenbauer (d m : ℕ) (j : Fin m) : ℝ[X] :=
  Lagrange.basis Finset.univ (sphereGegenbauerZero d m) j

/-- Definitional unfolding of `lagrangeGegenbauer`. -/
theorem lagrangeGegenbauer_def (d m : ℕ) (j : Fin m) :
    lagrangeGegenbauer d m j = Lagrange.basis Finset.univ (sphereGegenbauerZero d m) j := by rfl

/-- Evaluation of `φ_j` at its own node `κ_j^m` equals `1`. -/
@[simp, grind =]
theorem eval_lagrangeGegenbauer_self {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    (lagrangeGegenbauer d m j).eval (sphereGegenbauerZero d m j) = 1 := by
  rw [lagrangeGegenbauer_def]
  exact Lagrange.eval_basis_self (injective_sphereGegenbauerZero hd m).injOn (Finset.mem_univ j)

/-- Evaluation of `φ_j` at another node `κ_i^m` (`i ≠ j`) equals `0`. -/
theorem eval_lagrangeGegenbauer_of_ne (d m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    (lagrangeGegenbauer d m j).eval (sphereGegenbauerZero d m i) = 0 := by
  rw [lagrangeGegenbauer_def]
  exact Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)

/-- Degree bound `deg φ_j ≤ m - 1`. -/
theorem natDegree_lagrangeGegenbauer_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    (lagrangeGegenbauer d m j).natDegree ≤ m - 1 := by
  rw [lagrangeGegenbauer_def]
  have hdeg := Lagrange.degree_basis (injective_sphereGegenbauerZero hd m).injOn
    (Finset.mem_univ j)
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  exact natDegree_le_of_degree_le hdeg.le

/-- Exact degree of `lagrangeGegenbauer d m j`. -/
theorem degree_lagrangeGegenbauer {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    (lagrangeGegenbauer d m j).degree = ((m - 1 : ℕ) : WithBot ℕ) := by
  rw [lagrangeGegenbauer_def]
  simpa using Lagrange.degree_basis (injective_sphereGegenbauerZero hd m).injOn
    (Finset.mem_univ j)

/-- Gauss–Gegenbauer quadrature weight corresponding to `κ_j^m`. -/
def sphereGaussWeight (d m : ℕ) (j : Fin m) : ℝ :=
  sphereZonalNormConst (d + 1) *
    gaussJacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) m j

/-- Definitional unfolding of `sphereGaussWeight`. -/
theorem sphereGaussWeight_def (d m : ℕ) (j : Fin m) :
    sphereGaussWeight d m j =
      sphereZonalNormConst (d + 1) *
        gaussJacobiWeight ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) m j := by rfl

/-- Strict positivity of the Gauss–Gegenbauer quadrature weight for `1 ≤ d`. -/
theorem sphereGaussWeight_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (j : Fin m) :
    0 < sphereGaussWeight d m j := by
  have hα : (-1 : ℝ) < (d : ℝ) / 2 - 1 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [sphereGaussWeight_def]
  exact mul_pos (sphereZonalNormConst_pos (by omega)) (gaussJacobiWeight_pos hα hα m j)

end Papers.arxiv_2301_06623

end
