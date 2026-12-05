module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "Liminf
   approximation sets for abstract rationals", arXiv:2309.13338,
   https://arxiv.org/abs/2309.13338, DOI: https://doi.org/10.1007/s00209-025-03841-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.VitaliPacking
public import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Abstract Rationals, Liminf Approximation Sets, and Growth/Counting Preliminaries

Core definitions and elementary estimates for weighted liminf Diophantine approximation by
abstract rationals on products of open-ball Ahlfors-regular pseudometric spaces.

## Main declarations

- **Separated sets and abstract rational systems**: `Metric.IsSeparatedBy` (re-exported from
  `PaperLib.Topology.MetricSpace.SeparatedSet`),
  `Papers.arxiv_2309_13338.finite_of_isSeparatedBy_totallyBounded`,
  `Papers.arxiv_2309_13338.IsMaximalSeparatedSet`,
  `Papers.arxiv_2309_13338.IsWeakMaximalSeparatedSet`,
  `Papers.arxiv_2309_13338.IsAbstractRationalSystem`,
  `Papers.arxiv_2309_13338.IsWeakAbstractRationalSystem` (with `_def`, `@[simp, grind =]` `_iff`,
  and finiteness under total boundedness).
- **Layer and liminf approximation sets**: `Papers.arxiv_2309_13338.coordLayer`,
  `Papers.arxiv_2309_13338.prodLayer`, `Papers.arxiv_2309_13338.liminfApproxSet`,
  `Papers.arxiv_2309_13338.eventuallyLiminfApproxSet` (with `_def`, `@[simp, grind =]` membership
  characterizations, `Metric.infDist` equivalence, openness, and shift decomposition).
- **Growth invariants and dimension formula**: `Papers.arxiv_2309_13338.growthRatio`,
  `Papers.arxiv_2309_13338.cumLogRatio`, `Papers.arxiv_2309_13338.liminfDimTerm`,
  `Papers.arxiv_2309_13338.liminfDimFormula` (with bounds, monotonicity, Lipschitz stability,
  exponential growth of `Real.log (b j)`, vanishing of `j / Real.log (b j)`, boundedness and
  shift-invariance of `Filter.limsup (cumLogRatio b) Filter.atTop`, and the convergent-ratio
  limit `1 / (k - 1)`).
- **Ahlfors volume-counting and ball-covering bounds**:
  `Papers.arxiv_2309_13338.finite_inter_ball_of_isSeparatedBy_ahlfors`,
  `Papers.arxiv_2309_13338.ncard_inter_ball_le_of_isSeparatedBy_ahlfors`,
  `Papers.arxiv_2309_13338.le_ncard_inter_ball_of_isMaximalSeparatedSet_ahlfors`,
  `Papers.arxiv_2309_13338.le_ncard_inter_ball_of_isWeakMaximalSeparatedSet_ahlfors`,
  `Papers.arxiv_2309_13338.exists_finset_ball_cover_of_openBallAhlfors`, and direct
  corollaries `openBallAhlfors_finite_inter_ball_of_isSeparatedBy`,
  `openBallAhlfors_ncard_inter_ball_le`,
  `openBallAhlfors_le_ncard_inter_ball_of_isMaximalSeparatedSet`, and
  `openBallAhlfors_le_ncard_inter_ball_of_isWeakMaximalSeparatedSet`.
- **Nontrivial witnesses**: positive and negative witnesses on `ℝ` for `IsMaximalSeparatedSet`,
  `IsWeakMaximalSeparatedSet`, `IsAbstractRationalSystem`, and `IsWeakAbstractRationalSystem`.

## Source correspondence

- `liminf_approximation.tex`: Section 1.1 (abstract rationals),
  Section 1.2 (liminf approximation sets), Section 1.3 (`\label{main}`, `\label{corollary}`
  dimension formula), Section 3.1 (`\label{vol_arg}` volume-counting bounds,
  `\label{constant corrector}` growth-rate vanishing), Section 3.5 (convergent growth-ratio limit).

## Formalization Notes

- In `\label{vol_arg}`, the source omits scale-horizon bounds (`3 / 2 * r < r₀` for the upper
  bound; `r / 2 < r₀` and `ρ < r₀` or `2 * ρ < r₀` for the lower bound) and uses an invalid
  boundary-free upper bound `μ(B(x, r)) / μ(B(p, ρ / 2)) + 1`; repairing the inclusion
  `B(p, ρ / 2) ⊆ B(x, 3 / 2 * r)` yields `(c₂ / c₁) * 3 ^ δ * (r / ρ) ^ δ`, and the lower bound
  splits `r ≤ 2 * ρ` vs `2 * ρ < r` (`r ≤ 4 * ρ` vs `4 * ρ < r` for weak maximality).
- In `\label{constant corrector}`, the source omits the positivity guard `1 < b 0` needed so that
  `0 < Real.log (b 0)`.
- In `\label{main}` and `\label{corollary}`, the source writes `liminf` instead of `limsup` for the
  cumulative log-ratio exponent; here we establish the `Filter.limsup` theory of `cumLogRatio`.
- In Section 2.4 (missing-digit sets), only weak maximality (`dist p x ≤ ρ`) holds on endpoints,
  motivating `IsWeakMaximalSeparatedSet` and `IsWeakAbstractRationalSystem`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_13338

/-! ### Separated Sets, Maximal Separated Sets, and Abstract Rational Systems -/

section SeparatedSets

variable {X : Type*} [PseudoMetricSpace X]

/-- Any `ρ`-separated subset (`Metric.IsSeparatedBy ρ P`) with `0 < ρ` in a totally bounded
pseudometric space is finite. -/
theorem finite_of_isSeparatedBy_totallyBounded {ρ : ℝ} {P : Set X} (hP : Metric.IsSeparatedBy ρ P)
    (hρ : 0 < ρ) (htb : TotallyBounded (Set.univ : Set X)) : P.Finite := by
  obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (ρ / 2) (half_pos hρ)
  have hex : ∀ p : P, ∃ y : t, dist p.1 y.1 < ρ / 2 := fun p ↦
    let ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ p.1))
    ⟨⟨y, hy⟩, Metric.mem_ball.mp hball⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun p₁ p₂ heq ↦ by
    by_contra hne
    have hsep : ρ ≤ dist p₁.1 p₂.1 := hP p₁.2 p₂.2 (Subtype.coe_ne_coe.mpr hne)
    have h2 : dist p₂.1 (f p₁).1 < ρ / 2 := heq ▸ hf p₂
    rw [dist_comm] at h2
    linarith [hf p₁, dist_triangle p₁.1 (f p₁).1 p₂.1]
  have : Finite t := ht_fin.to_subtype
  have : Finite P := Finite.of_injective f hinj
  exact Set.toFinite P

/-- A subset `P` is a *maximal `ρ`-separated set* if it is `ρ`-separated
(`Metric.IsSeparatedBy ρ P`) and every point lies at distance strictly less than `ρ` from some
point of `P`. -/
def IsMaximalSeparatedSet (ρ : ℝ) (P : Set X) : Prop :=
  Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x < ρ

theorem isMaximalSeparatedSet_def (ρ : ℝ) (P : Set X) :
    IsMaximalSeparatedSet ρ P = (Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x < ρ) := rfl

@[simp, grind =]
theorem isMaximalSeparatedSet_iff {ρ : ℝ} {P : Set X} :
    IsMaximalSeparatedSet ρ P ↔ Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x < ρ := Iff.rfl

/-- A maximal `ρ`-separated set is `ρ`-separated (`Metric.IsSeparatedBy ρ P`). -/
theorem IsMaximalSeparatedSet.isSeparatedBy {ρ : ℝ} {P : Set X}
    (h : IsMaximalSeparatedSet ρ P) : Metric.IsSeparatedBy ρ P := h.1

/-- Any maximal `ρ`-separated set in a nonempty pseudometric space is nonempty. -/
theorem IsMaximalSeparatedSet.nonempty [Nonempty X] {ρ : ℝ} {P : Set X}
    (h : IsMaximalSeparatedSet ρ P) : P.Nonempty :=
  let ⟨p, hp, _⟩ := h.2 (Classical.arbitrary X); ⟨p, hp⟩

/-- A subset `P` is a *weakly maximal `ρ`-separated set* if it is `ρ`-separated
(`Metric.IsSeparatedBy ρ P`) and every point lies at distance at most `ρ` from some point of `P`. -/
def IsWeakMaximalSeparatedSet (ρ : ℝ) (P : Set X) : Prop :=
  Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x ≤ ρ

theorem isWeakMaximalSeparatedSet_def (ρ : ℝ) (P : Set X) :
    IsWeakMaximalSeparatedSet ρ P =
      (Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x ≤ ρ) := rfl

@[simp, grind =]
theorem isWeakMaximalSeparatedSet_iff {ρ : ℝ} {P : Set X} :
    IsWeakMaximalSeparatedSet ρ P ↔
      Metric.IsSeparatedBy ρ P ∧ ∀ x : X, ∃ p ∈ P, dist p x ≤ ρ := Iff.rfl

/-- A weakly maximal `ρ`-separated set is `ρ`-separated (`Metric.IsSeparatedBy ρ P`). -/
theorem IsWeakMaximalSeparatedSet.isSeparatedBy {ρ : ℝ} {P : Set X}
    (h : IsWeakMaximalSeparatedSet ρ P) : Metric.IsSeparatedBy ρ P := h.1

/-- Every maximal `ρ`-separated set is weakly maximal `ρ`-separated. -/
theorem IsMaximalSeparatedSet.isWeakMaximalSeparatedSet {ρ : ℝ} {P : Set X}
    (h : IsMaximalSeparatedSet ρ P) : IsWeakMaximalSeparatedSet ρ P :=
  ⟨h.1, fun x ↦ let ⟨p, hp, hlt⟩ := h.2 x; ⟨p, hp, hlt.le⟩⟩

/-- Any weakly maximal `ρ`-separated set in a nonempty pseudometric space is nonempty. -/
theorem IsWeakMaximalSeparatedSet.nonempty [Nonempty X] {ρ : ℝ} {P : Set X}
    (h : IsWeakMaximalSeparatedSet ρ P) : P.Nonempty :=
  let ⟨p, hp, _⟩ := h.2 (Classical.arbitrary X); ⟨p, hp⟩

end SeparatedSets

section RationalSystems

variable {𝒩 X : Type*} [PseudoMetricSpace X]

/-- A family `P : 𝒩 → Set X` with weights `β : 𝒩 → ℝ` is an *abstract rational system* if
`0 < β q` and `P q` is a maximal `(β q)⁻¹`-separated set for every `q : 𝒩`. -/
def IsAbstractRationalSystem (β : 𝒩 → ℝ) (P : 𝒩 → Set X) : Prop :=
  (∀ q, 0 < β q) ∧ ∀ q, IsMaximalSeparatedSet (β q)⁻¹ (P q)

theorem isAbstractRationalSystem_def (β : 𝒩 → ℝ) (P : 𝒩 → Set X) :
    IsAbstractRationalSystem β P =
      ((∀ q, 0 < β q) ∧ ∀ q, IsMaximalSeparatedSet (β q)⁻¹ (P q)) := rfl

@[simp, grind =]
theorem isAbstractRationalSystem_iff {β : 𝒩 → ℝ} {P : 𝒩 → Set X} :
    IsAbstractRationalSystem β P ↔
      (∀ q, 0 < β q) ∧ ∀ q, IsMaximalSeparatedSet (β q)⁻¹ (P q) := Iff.rfl

/-- A family `P : 𝒩 → Set X` with weights `β : 𝒩 → ℝ` is a *weak abstract rational system* if
`0 < β q` and `P q` is a weakly maximal `(β q)⁻¹`-separated set for every `q : 𝒩`. -/
def IsWeakAbstractRationalSystem (β : 𝒩 → ℝ) (P : 𝒩 → Set X) : Prop :=
  (∀ q, 0 < β q) ∧ ∀ q, IsWeakMaximalSeparatedSet (β q)⁻¹ (P q)

theorem isWeakAbstractRationalSystem_def (β : 𝒩 → ℝ) (P : 𝒩 → Set X) :
    IsWeakAbstractRationalSystem β P =
      ((∀ q, 0 < β q) ∧ ∀ q, IsWeakMaximalSeparatedSet (β q)⁻¹ (P q)) := rfl

@[simp, grind =]
theorem isWeakAbstractRationalSystem_iff {β : 𝒩 → ℝ} {P : 𝒩 → Set X} :
    IsWeakAbstractRationalSystem β P ↔
      (∀ q, 0 < β q) ∧ ∀ q, IsWeakMaximalSeparatedSet (β q)⁻¹ (P q) := Iff.rfl

variable {β : 𝒩 → ℝ} {P : 𝒩 → Set X}

/-- Strict positivity of weights in an abstract rational system. -/
theorem IsAbstractRationalSystem.beta_pos (h : IsAbstractRationalSystem β P) (q : 𝒩) :
    0 < β q := h.1 q

/-- Maximal separation at level `q` in an abstract rational system. -/
theorem IsAbstractRationalSystem.isMaximalSeparatedSet (h : IsAbstractRationalSystem β P) (q : 𝒩) :
    IsMaximalSeparatedSet (β q)⁻¹ (P q) := h.2 q

/-- Separation (`Metric.IsSeparatedBy`) at level `q` in an abstract rational system. -/
theorem IsAbstractRationalSystem.isSeparatedBy (h : IsAbstractRationalSystem β P) (q : 𝒩) :
    Metric.IsSeparatedBy (β q)⁻¹ (P q) := (h.2 q).1

/-- Every level of an abstract rational system in a nonempty space is nonempty. -/
theorem IsAbstractRationalSystem.nonempty [Nonempty X] (h : IsAbstractRationalSystem β P) (q : 𝒩) :
    (P q).Nonempty := (h.2 q).nonempty

/-- Every abstract rational system is a weak abstract rational system. -/
theorem IsAbstractRationalSystem.isWeakAbstractRationalSystem (h : IsAbstractRationalSystem β P) :
    IsWeakAbstractRationalSystem β P := ⟨h.1, fun q ↦ (h.2 q).isWeakMaximalSeparatedSet⟩

/-- Strict positivity of weights in a weak abstract rational system. -/
theorem IsWeakAbstractRationalSystem.beta_pos (h : IsWeakAbstractRationalSystem β P) (q : 𝒩) :
    0 < β q := h.1 q

/-- Weak maximal separation at level `q` in a weak abstract rational system. -/
theorem IsWeakAbstractRationalSystem.isWeakMaximalSeparatedSet
    (h : IsWeakAbstractRationalSystem β P) (q : 𝒩) :
    IsWeakMaximalSeparatedSet (β q)⁻¹ (P q) := h.2 q

/-- Separation (`Metric.IsSeparatedBy`) at level `q` in a weak abstract rational system. -/
theorem IsWeakAbstractRationalSystem.isSeparatedBy (h : IsWeakAbstractRationalSystem β P) (q : 𝒩) :
    Metric.IsSeparatedBy (β q)⁻¹ (P q) := (h.2 q).1

/-- Every level of a weak abstract rational system in a nonempty space is nonempty. -/
theorem IsWeakAbstractRationalSystem.nonempty [Nonempty X] (h : IsWeakAbstractRationalSystem β P)
    (q : 𝒩) : (P q).Nonempty := (h.2 q).nonempty

end RationalSystems

/-! ### Layer Sets and Liminf Approximation Sets -/

section CoordLayer

variable {𝒩 X : Type*} [PseudoMetricSpace X]

/-- Single-coordinate approximation layer of level `q` and exponent `τ`: the union of open balls
`B(p, β(q)^(-τ))` over `p ∈ P q`. -/
noncomputable def coordLayer (β : 𝒩 → ℝ) (P : 𝒩 → Set X) (q : 𝒩) (τ : ℝ) : Set X :=
  ⋃ p ∈ P q, Metric.ball p ((β q) ^ (-τ))

theorem coordLayer_def (β : 𝒩 → ℝ) (P : 𝒩 → Set X) (q : 𝒩) (τ : ℝ) :
    coordLayer β P q τ = ⋃ p ∈ P q, Metric.ball p ((β q) ^ (-τ)) := rfl

@[simp, grind =]
theorem mem_coordLayer_iff {β : 𝒩 → ℝ} {P : 𝒩 → Set X} {q : 𝒩} {τ : ℝ} {x : X} :
    x ∈ coordLayer β P q τ ↔ ∃ p ∈ P q, dist x p < (β q) ^ (-τ) := by
  simp [coordLayer_def, Metric.mem_ball]

/-- Every coordinate approximation layer is open. -/
theorem isOpen_coordLayer (β : 𝒩 → ℝ) (P : 𝒩 → Set X) (q : 𝒩) (τ : ℝ) :
    IsOpen (coordLayer β P q τ) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- Equivalence between `coordLayer` membership and `Metric.infDist < (β q) ^ (-τ)` when `P q` is
nonempty (guarding against the totalized default `Metric.infDist x ∅ = 0`). -/
theorem mem_coordLayer_iff_infDist {β : 𝒩 → ℝ} {P : 𝒩 → Set X} {q : 𝒩} {τ : ℝ} {x : X}
    (hne : (P q).Nonempty) :
    x ∈ coordLayer β P q τ ↔ Metric.infDist x (P q) < (β q) ^ (-τ) := by
  rw [mem_coordLayer_iff, Metric.infDist_lt_iff hne]

end CoordLayer

section ProdLayer

variable {ι 𝒩 : Type*} {F : ι → Type*} [∀ i, PseudoMetricSpace (F i)]

/-- Product approximation layer of level `q` and weight vector `τ`. -/
noncomputable def prodLayer (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (q : 𝒩) (τ : ι → ℝ) :
    Set (∀ i, F i) :=
  Set.univ.pi fun i ↦ coordLayer β (P i) q (τ i)

theorem prodLayer_def (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (q : 𝒩) (τ : ι → ℝ) :
    prodLayer β P q τ = Set.univ.pi fun i ↦ coordLayer β (P i) q (τ i) := rfl

@[simp, grind =]
theorem mem_prodLayer_iff {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {q : 𝒩} {τ : ι → ℝ}
    {x : ∀ i, F i} : x ∈ prodLayer β P q τ ↔ ∀ i, x i ∈ coordLayer β (P i) q (τ i) := by
  simp [prodLayer_def]

/-- A product layer equals the union of product balls centered at `Set.univ.pi (fun i ↦ P i q)`. -/
theorem prodLayer_eq_biUnion_pi_ball (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (q : 𝒩) (τ : ι → ℝ) :
    prodLayer β P q τ =
      ⋃ p ∈ Set.univ.pi (fun i ↦ P i q),
        Set.univ.pi (fun i ↦ Metric.ball (p i) ((β q) ^ (-τ i))) := by
  ext x
  simp only [mem_prodLayer_iff, mem_coordLayer_iff, Set.mem_iUnion, Set.mem_pi, Set.mem_univ,
    forall_true_left, Metric.mem_ball, exists_prop]
  exact ⟨fun h ↦ let ⟨p, hp⟩ := Classical.axiomOfChoice h; ⟨p, fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩,
    fun ⟨p, hpP, hdist⟩ i ↦ ⟨p i, hpP i, hdist i⟩⟩

/-- On a finite coordinate index type, every product approximation layer is open. -/
theorem isOpen_prodLayer [Finite ι] (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (q : 𝒩) (τ : ι → ℝ) :
    IsOpen (prodLayer β P q τ) :=
  isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_coordLayer β (P i) q (τ i)

/-- The liminf approximation set along `S : ℕ → 𝒩`: intersection of `prodLayer β P (S j) τ`. -/
noncomputable def liminfApproxSet (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (S : ℕ → 𝒩) (τ : ι → ℝ) :
    Set (∀ i, F i) :=
  ⋂ j : ℕ, prodLayer β P (S j) τ

theorem liminfApproxSet_def (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (S : ℕ → 𝒩) (τ : ι → ℝ) :
    liminfApproxSet β P S τ = ⋂ j : ℕ, prodLayer β P (S j) τ := rfl

@[simp, grind =]
theorem mem_liminfApproxSet_iff {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩} {τ : ι → ℝ}
    {x : ∀ i, F i} : x ∈ liminfApproxSet β P S τ ↔ ∀ j : ℕ, x ∈ prodLayer β P (S j) τ := by
  simp [liminfApproxSet_def]

/-- Characterization of `liminfApproxSet` via `Metric.infDist` when every level is nonempty. -/
theorem mem_liminfApproxSet_iff_infDist {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩}
    {τ : ι → ℝ} {x : ∀ i, F i} (hne : ∀ j i, (P i (S j)).Nonempty) :
    x ∈ liminfApproxSet β P S τ ↔
      ∀ j i, Metric.infDist (x i) (P i (S j)) < (β (S j)) ^ (-τ i) := by
  simp only [mem_liminfApproxSet_iff, mem_prodLayer_iff]
  exact forall_congr' fun j ↦ forall_congr' fun i ↦ mem_coordLayer_iff_infDist (hne j i)

/-- Left-shifting `S` monotonically enlarges `liminfApproxSet`. -/
theorem liminfApproxSet_shift_mono (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (S : ℕ → 𝒩) (τ : ι → ℝ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    liminfApproxSet β P (fun j ↦ S (j + t₁)) τ ⊆ liminfApproxSet β P (fun j ↦ S (j + t₂)) τ := by
  intro x hx
  rw [mem_liminfApproxSet_iff] at hx ⊢
  intro j
  have h := hx (j + (t₂ - t₁))
  rwa [show j + (t₂ - t₁) + t₁ = j + t₂ by omega] at h

/-- The eventually-liminf approximation set along `S : ℕ → 𝒩`. -/
noncomputable def eventuallyLiminfApproxSet (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (S : ℕ → 𝒩)
    (τ : ι → ℝ) : Set (∀ i, F i) :=
  {x | ∀ᶠ j in Filter.atTop, x ∈ prodLayer β P (S j) τ}

theorem eventuallyLiminfApproxSet_def (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i)) (S : ℕ → 𝒩)
    (τ : ι → ℝ) :
    eventuallyLiminfApproxSet β P S τ =
      {x | ∀ᶠ j in Filter.atTop, x ∈ prodLayer β P (S j) τ} := rfl

@[simp, grind =]
theorem mem_eventuallyLiminfApproxSet_iff {β : 𝒩 → ℝ} {P : ∀ i, 𝒩 → Set (F i)} {S : ℕ → 𝒩}
    {τ : ι → ℝ} {x : ∀ i, F i} :
    x ∈ eventuallyLiminfApproxSet β P S τ ↔
      ∀ᶠ j in Filter.atTop, x ∈ prodLayer β P (S j) τ := Iff.rfl

/-- Countable shift decomposition of `eventuallyLiminfApproxSet`. -/
theorem eventuallyLiminfApproxSet_eq_iUnion_shift (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i))
    (S : ℕ → 𝒩) (τ : ι → ℝ) :
    eventuallyLiminfApproxSet β P S τ =
      ⋃ t : ℕ, liminfApproxSet β P (fun j ↦ S (j + t)) τ := by
  ext x
  simp only [mem_eventuallyLiminfApproxSet_iff, Filter.eventually_atTop, Set.mem_iUnion,
    mem_liminfApproxSet_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, fun j ↦ ht (j + t) (Nat.le_add_left t j)⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, fun j hj ↦ by simpa [Nat.sub_add_cancel hj] using ht (j - t)⟩⟩

/-- Every point of `liminfApproxSet` lies in `eventuallyLiminfApproxSet`. -/
theorem liminfApproxSet_subset_eventuallyLiminfApproxSet (β : 𝒩 → ℝ) (P : ∀ i, 𝒩 → Set (F i))
    (S : ℕ → 𝒩) (τ : ι → ℝ) :
    liminfApproxSet β P S τ ⊆ eventuallyLiminfApproxSet β P S τ :=
  fun _ hx ↦ Filter.Eventually.of_forall (mem_liminfApproxSet_iff.mp hx)

end ProdLayer

/-! ### Growth Invariants, Dimension Formula, and Asymptotic Lemmas -/

section DimensionFormula

/-- Consecutive logarithmic growth ratio `log (b (j + 1)) / log (b j)` of `b : ℕ → ℝ`. -/
noncomputable def growthRatio (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.log (b (j + 1)) / Real.log (b j)

theorem growthRatio_def (b : ℕ → ℝ) (j : ℕ) :
    growthRatio b j = Real.log (b (j + 1)) / Real.log (b j) := rfl

/-- Cumulative logarithmic ratio `(∑ i < j, log (b i)) / log (b j)` of `b : ℕ → ℝ`. -/
noncomputable def cumLogRatio (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range j, Real.log (b i)) / Real.log (b j)

theorem cumLogRatio_def (b : ℕ → ℝ) (j : ℕ) :
    cumLogRatio b j = (∑ i ∈ Finset.range j, Real.log (b i)) / Real.log (b j) := rfl

@[simp]
theorem cumLogRatio_zero (b : ℕ → ℝ) : cumLogRatio b 0 = 0 := by simp [cumLogRatio_def]

variable {ι : Type*} [Fintype ι]

/-- The `k`-th candidate term in the weighted liminf Hausdorff dimension formula. -/
noncomputable def liminfDimTerm (δ τ : ι → ℝ) (α : ℝ) (k : ι) : ℝ :=
  (1 / τ k) * ((∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) +
    ∑ j ∈ Finset.univ.filter (fun j ↦ τ j ≤ τ k), (τ k - τ j) * δ j)

theorem liminfDimTerm_def (δ τ : ι → ℝ) (α : ℝ) (k : ι) :
    liminfDimTerm δ τ α k = (1 / τ k) * ((∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ τ j ≤ τ k), (τ k - τ j) * δ j) := rfl

/-- Restricting the trailing sum in `liminfDimTerm` from `τ j ≤ τ k` to `τ j < τ k` does not
change its value. -/
theorem liminfDimTerm_eq_lt (δ τ : ι → ℝ) (α : ℝ) (k : ι) :
    liminfDimTerm δ τ α k = (1 / τ k) * ((∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) +
      ∑ j ∈ Finset.univ.filter (fun j ↦ τ j < τ k), (τ k - τ j) * δ j) := by
  rw [liminfDimTerm_def]
  congr 2; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hnot
    simp [le_antisymm hj hnot]

section NonemptyDim

variable [Nonempty ι]

/-- The weighted liminf Hausdorff dimension formula: minimum of `liminfDimTerm δ τ α k` over `k`. -/
noncomputable def liminfDimFormula (δ τ : ι → ℝ) (α : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (liminfDimTerm δ τ α)

theorem liminfDimFormula_def (δ τ : ι → ℝ) (α : ℝ) :
    liminfDimFormula δ τ α = Finset.univ.inf' Finset.univ_nonempty (liminfDimTerm δ τ α) := rfl

/-- `liminfDimFormula` is bounded above by every coordinate term `liminfDimTerm`. -/
theorem liminfDimFormula_le (δ τ : ι → ℝ) (α : ℝ) (k : ι) :
    liminfDimFormula δ τ α ≤ liminfDimTerm δ τ α k :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Lower bound characterization for `liminfDimFormula`. -/
theorem le_liminfDimFormula_iff (δ τ : ι → ℝ) (α c : ℝ) :
    c ≤ liminfDimFormula δ τ α ↔ ∀ k : ι, c ≤ liminfDimTerm δ τ α k := by
  simp [liminfDimFormula_def, Finset.le_inf'_iff]

/-- Simplification of `liminfDimFormula` when all coordinate exponents equal `t`. -/
theorem liminfDimFormula_const_tau (δ : ι → ℝ) (t α : ℝ) :
    liminfDimFormula δ (fun _ ↦ t) α = ((∑ i, δ i) / t) * (1 - α * (t - 1)) := by
  have hterm : ∀ k : ι,
      liminfDimTerm δ (fun _ ↦ t) α k = ((∑ i, δ i) / t) * (1 - α * (t - 1)) := fun k ↦ by
    rw [liminfDimTerm_eq_lt]
    have hfilt : Finset.univ.filter (fun _ : ι ↦ t < t) = ∅ := by ext j; simp
    rw [hfilt, Finset.sum_empty, add_zero, ← Finset.mul_sum]; ring
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact le_antisymm ((liminfDimFormula_le δ (fun _ ↦ t) α k₀).trans_eq (hterm k₀))
    ((le_liminfDimFormula_iff δ (fun _ ↦ t) α _).mpr fun k ↦ (hterm k).ge)

/-- Nonnegativity of `liminfDimFormula` when `0 ≤ δ i`, `1 < τ i ≤ h`, and `α ≤ 1 / (h - 1)`. -/
theorem liminfDimFormula_nonneg {δ τ : ι → ℝ} {h α : ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ_gt : ∀ i, 1 < τ i) (hτ_le : ∀ i, τ i ≤ h) (hα : α ≤ 1 / (h - 1)) :
    0 ≤ liminfDimFormula δ τ α := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hh_sub : 0 < h - 1 := by linarith [hτ_gt i₀, hτ_le i₀]
  rw [le_liminfDimFormula_iff]
  intro k
  rw [liminfDimTerm_def]
  have hτk_pos : 0 < τ k := zero_lt_one.trans (hτ_gt k)
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · have hrew : (∑ i, δ i) - α * (∑ i, (τ i - 1) * δ i) = ∑ i, (1 - α * (τ i - 1)) * δ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hδ i)
    have hmul := mul_le_mul_of_nonneg_right hα (sub_pos.mpr (hτ_gt i)).le
    have hfrac : (1 / (h - 1)) * (τ i - 1) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hh_sub, mul_one]; linarith [hτ_le i]
    linarith
  · exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2) (hδ j)

/-- `liminfDimFormula` is antitone in `α` whenever `0 ≤ δ i` and `1 ≤ τ i` for all `i`. -/
theorem liminfDimFormula_anti_alpha {δ τ : ι → ℝ} {α₁ α₂ : ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ : ∀ i, 1 ≤ τ i) (hα : α₁ ≤ α₂) :
    liminfDimFormula δ τ α₂ ≤ liminfDimFormula δ τ α₁ := by
  rw [le_liminfDimFormula_iff]
  intro k
  refine (liminfDimFormula_le δ τ α₂ k).trans ?_
  rw [liminfDimTerm_def, liminfDimTerm_def]
  have hτk_pos : 0 < τ k := zero_lt_one.trans_le (hτ k)
  have hS_nn : 0 ≤ ∑ i, (τ i - 1) * δ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ i)) (hδ i)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hα hS_nn]

/-- One-sided Lipschitz bound for `liminfDimFormula` in `α` when `α₁ ≤ α₂`. -/
theorem liminfDimFormula_sub_le {δ τ : ι → ℝ} {α₁ α₂ : ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ : ∀ i, 1 ≤ τ i) (hα : α₁ ≤ α₂) :
    liminfDimFormula δ τ α₁ - liminfDimFormula δ τ α₂ ≤ (α₂ - α₁) * ∑ i, (τ i - 1) * δ i := by
  have hS_nn : 0 ≤ ∑ i, (τ i - 1) * δ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hτ i)) (hδ i)
  suffices liminfDimFormula δ τ α₁ - (α₂ - α₁) * ∑ i, (τ i - 1) * δ i ≤
      liminfDimFormula δ τ α₂ by linarith
  rw [le_liminfDimFormula_iff]
  intro k
  have hdiff : liminfDimTerm δ τ α₁ k - liminfDimTerm δ τ α₂ k =
      (1 / τ k) * ((α₂ - α₁) * ∑ i, (τ i - 1) * δ i) := by
    rw [liminfDimTerm_def, liminfDimTerm_def]; ring
  have hterm_le : liminfDimTerm δ τ α₁ k - liminfDimTerm δ τ α₂ k ≤
      (α₂ - α₁) * ∑ i, (τ i - 1) * δ i :=
    hdiff.le.trans (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hα) hS_nn)
      ((div_le_one (zero_lt_one.trans_le (hτ k))).mpr (hτ k)))
  linarith [liminfDimFormula_le δ τ α₁ k]

/-- Symmetric Lipschitz bound for `liminfDimFormula` in `α`. -/
theorem abs_liminfDimFormula_sub_le {δ τ : ι → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hτ : ∀ i, 1 ≤ τ i) (α₁ α₂ : ℝ) :
    |liminfDimFormula δ τ α₁ - liminfDimFormula δ τ α₂| ≤
      |α₁ - α₂| * ∑ i, (τ i - 1) * δ i := by
  rcases le_total α₁ α₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (liminfDimFormula_anti_alpha hδ hτ h)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact liminfDimFormula_sub_le hδ hτ h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (liminfDimFormula_anti_alpha hδ hτ h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact liminfDimFormula_sub_le hδ hτ h

end NonemptyDim

/-- On a unique coordinate index type, `liminfDimFormula` simplifies to
`(δ default / τ default) * (1 - α * (τ default - 1))`. -/
theorem liminfDimFormula_unique [Unique ι] (δ τ : ι → ℝ) (α : ℝ) :
    liminfDimFormula δ τ α = (δ default / τ default) * (1 - α * (τ default - 1)) := by
  have heq : liminfDimFormula δ τ α = liminfDimTerm δ τ α default :=
    le_antisymm (liminfDimFormula_le δ τ α default)
      ((le_liminfDimFormula_iff δ τ α _).mpr fun k ↦ by rw [Unique.eq_default k])
  have huniv : (Finset.univ : Finset ι) = {default} := by ext k; simp [Unique.eq_default k]
  have hfilt : Finset.univ.filter (fun j : ι ↦ τ j < τ default) = ∅ := by
    ext j; simp [Unique.eq_default j]
  rw [heq, liminfDimTerm_eq_lt, hfilt, Finset.sum_empty, add_zero, huniv,
    Finset.sum_singleton, Finset.sum_singleton]
  ring

end DimensionFormula

section GrowthRates

variable {b : ℕ → ℝ}

private lemma pow_mul_log_le_log_pos_of_growthRatio_ge {h' : ℝ} {j₀ : ℕ}
    (hh' : 1 < h') (hb₀ : 1 < b j₀) (hgrow : ∀ j ≥ j₀, h' ≤ growthRatio b j)
    {j : ℕ} (hj : j₀ ≤ j) :
    0 < Real.log (b j) ∧ h' ^ (j - j₀) * Real.log (b j₀) ≤ Real.log (b j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simpa using Real.log_pos hb₀
  | succ k ih =>
    obtain ⟨hlog_pos, hpow⟩ := ih
    have hstep : h' * Real.log (b (j₀ + k)) ≤ Real.log (b (j₀ + k + 1)) :=
      (le_div_iff₀ hlog_pos).mp (hgrow (j₀ + k) (Nat.le_add_right j₀ k))
    refine ⟨(mul_pos (zero_lt_one.trans hh') hlog_pos).trans_le hstep, ?_⟩
    calc h' ^ (k + 1) * Real.log (b j₀) = h' * (h' ^ k * Real.log (b j₀)) := by
            rw [pow_succ', mul_assoc]
      _ ≤ h' * Real.log (b (j₀ + k)) := mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hh').le
      _ ≤ Real.log (b (j₀ + k + 1)) := hstep

/-- Exponential growth of `Real.log (b j)` and positivity `1 < b j` along any tail where
`h' ≤ growthRatio b j` with `1 < h'`, `1 < b j₀`, and `0 < b j` (guarding `Real.log (-x) =
Real.log x`). -/
theorem pow_mul_log_le_log_of_growthRatio_ge {h' : ℝ} {j₀ : ℕ}
    (hh' : 1 < h') (hb₀ : 1 < b j₀) (hb_pos : ∀ j ≥ j₀, 0 < b j)
    (hgrow : ∀ j ≥ j₀, h' ≤ growthRatio b j) {j : ℕ} (hj : j₀ ≤ j) :
    1 < b j ∧ h' ^ (j - j₀) * Real.log (b j₀) ≤ Real.log (b j) :=
  let ⟨hlog, hpow⟩ := pow_mul_log_le_log_pos_of_growthRatio_ge hh' hb₀ hgrow hj
  ⟨(Real.log_pos_iff (hb_pos j hj).le).mp hlog, hpow⟩

/-- If `1 < h'` and eventually `1 < b j ∧ h' ≤ growthRatio b j`, then `Real.log (b j) → ∞`. -/
theorem tendsto_log_atTop_of_eventually_growthRatio_ge {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) :
    Filter.Tendsto (fun j ↦ Real.log (b j)) Filter.atTop Filter.atTop := by
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hevt
  have hsub : Filter.Tendsto (fun j : ℕ ↦ j - j₀) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n + j₀, fun j hj ↦ by omega⟩
  exact Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨j₀, fun j hj ↦ (pow_mul_log_le_log_pos_of_growthRatio_ge
      hh' (hj₀ j₀ le_rfl).1 (fun m hm ↦ (hj₀ m hm).2) hj).2⟩)
    (((tendsto_pow_atTop_atTop_of_one_lt hh').comp hsub).atTop_mul_const
      (Real.log_pos (hj₀ j₀ le_rfl).1))

/-- If `1 < h'` and eventually `1 < b j ∧ h' ≤ growthRatio b j`, then `b j → ∞`. -/
theorem tendsto_atTop_of_eventually_growthRatio_ge {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) :
    Filter.Tendsto b Filter.atTop Filter.atTop :=
  (Real.tendsto_exp_atTop.comp (tendsto_log_atTop_of_eventually_growthRatio_ge hh' hevt)).congr'
    (hevt.mono fun _ hj ↦ Real.exp_log (zero_lt_one.trans hj.1))

private lemma tendsto_nat_div_log_zero_of_growthRatio_ge {h' : ℝ} {j₀ : ℕ}
    (hh' : 1 < h') (hb₀ : 1 < b j₀) (hgrow : ∀ j ≥ j₀, h' ≤ growthRatio b j) :
    Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / Real.log (b j)) Filter.atTop (𝓝 0) := by
  have hh'_pos : 0 < h' := zero_lt_one.trans hh'
  have hlog₀ : 0 < Real.log (b j₀) := Real.log_pos hb₀
  have hupper : Filter.Tendsto
      (fun j : ℕ ↦ (h' ^ j₀ / Real.log (b j₀)) * ((j : ℝ) / h' ^ j)) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / h' ^ j) Filter.atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hh'
    simpa only [mul_zero] using h0.const_mul (h' ^ j₀ / Real.log (b j₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.eventually_atTop.mpr ⟨j₀, fun j hj ↦ div_nonneg (Nat.cast_nonneg j)
      (pow_mul_log_le_log_pos_of_growthRatio_ge hh' hb₀ hgrow hj).1.le⟩)
    (Filter.eventually_atTop.mpr ⟨j₀, fun j hj ↦ ?_⟩)
  obtain ⟨_, hpow⟩ := pow_mul_log_le_log_pos_of_growthRatio_ge hh' hb₀ hgrow hj
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg j)
    (mul_pos (pow_pos hh'_pos _) hlog₀) hpow).trans_eq ?_
  have hpow_eq : h' ^ (j - j₀) = h' ^ j / h' ^ j₀ := by
    rw [eq_div_iff (pow_pos hh'_pos j₀).ne', ← pow_add, Nat.sub_add_cancel hj]
  rw [hpow_eq]
  field_simp [(pow_pos hh'_pos j).ne', (pow_pos hh'_pos j₀).ne', hlog₀.ne']

/-- If `1 < h'` and eventually `1 < b j ∧ h' ≤ growthRatio b j`, then
`(j : ℝ) / Real.log (b j) → 0`. -/
theorem tendsto_nat_div_log_zero_of_eventually_growthRatio_ge {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) :
    Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / Real.log (b j)) Filter.atTop (𝓝 0) :=
  let ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hevt
  tendsto_nat_div_log_zero_of_growthRatio_ge hh' (hj₀ j₀ le_rfl).1 fun j hj ↦ (hj₀ j hj).2

/-- If `1 < b 0`, `1 < h`, and `h ≤ growthRatio b j` for all `j : ℕ`, then
`(j : ℝ) / Real.log (b j) → 0`. -/
theorem tendsto_nat_div_log_zero_of_sInf_growthRatio {h : ℝ}
    (hb₀ : 1 < b 0) (hh : 1 < h) (hgrow : ∀ j : ℕ, h ≤ growthRatio b j) :
    Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / Real.log (b j)) Filter.atTop (𝓝 0) :=
  tendsto_nat_div_log_zero_of_growthRatio_ge hh hb₀ fun j _ ↦ hgrow j

private lemma sum_Ico_inv_pow_eq (r : ℝ) (hr_ne : r ≠ 1) {j₀ j : ℕ} (hj : j₀ ≤ j) :
    ∑ i ∈ Finset.Ico j₀ j, r ^ (j - i) = r * (1 - r ^ (j - j₀)) / (1 - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right j₀ k), Nat.add_sub_cancel_left, pow_one]
    have hshift : ∑ i ∈ Finset.Ico j₀ (j₀ + k), r ^ (j₀ + k + 1 - i) =
        r * ∑ i ∈ Finset.Ico j₀ (j₀ + k), r ^ (j₀ + k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show j₀ + k + 1 - i = (j₀ + k - i) + 1 by have := Finset.mem_Ico.mp hi; omega, pow_succ']
    rw [hshift, ih]; field_simp [sub_ne_zero.mpr hr_ne.symm]; ring

/-- Eventual upper bound `cumLogRatio b j ≤ 1 / (h' - 1) + ε` whenever `1 < h'` and eventually
`1 < b j ∧ h' ≤ growthRatio b j`. -/
theorem eventually_cumLogRatio_le_of_eventually_growthRatio_ge {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, cumLogRatio b j ≤ 1 / (h' - 1) + ε := by
  have hlog_atTop := tendsto_log_atTop_of_eventually_growthRatio_ge hh' hevt
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hevt
  set C : ℝ := ∑ i ∈ Finset.range j₀, Real.log (b i)
  have hC_evt : ∀ᶠ j in Filter.atTop, C / Real.log (b j) ≤ ε :=
    ((tendsto_order.mp (tendsto_const_nhds.div_atTop hlog_atTop)).2 ε hε).mono fun _ h ↦ h.le
  filter_upwards [hC_evt, Filter.eventually_ge_atTop j₀] with j hCj hj
  have hlogj_pos : 0 < Real.log (b j) := Real.log_pos (hj₀ j hj).1
  rw [cumLogRatio_def, ← Finset.sum_range_add_sum_Ico _ hj, add_div]
  have htail : (∑ i ∈ Finset.Ico j₀ j, Real.log (b i)) / Real.log (b j) ≤ 1 / (h' - 1) := by
    rw [Finset.sum_div]
    have hsum_le : ∑ i ∈ Finset.Ico j₀ j, Real.log (b i) / Real.log (b j) ≤
        ∑ i ∈ Finset.Ico j₀ j, (h'⁻¹) ^ (j - i) := Finset.sum_le_sum fun i hi ↦ by
      have hi' := Finset.mem_Ico.mp hi
      have hpow := (pow_mul_log_le_log_pos_of_growthRatio_ge hh' (hj₀ i hi'.1).1
        (fun m hm ↦ (hj₀ m (hi'.1.trans hm)).2) hi'.2.le).2
      have hp_pos : 0 < h' ^ (j - i) := pow_pos (zero_lt_one.trans hh') _
      rw [inv_pow, div_le_iff₀ hlogj_pos]
      have h1 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at h1
    have hr_pos : 0 < h'⁻¹ := inv_pos.mpr (zero_lt_one.trans hh')
    have hr_lt : h'⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh'
    rw [sum_Ico_inv_pow_eq h'⁻¹ hr_lt.ne hj] at hsum_le
    have hnum_le : h'⁻¹ * (1 - (h'⁻¹) ^ (j - j₀)) ≤ h'⁻¹ := by
      have : 0 ≤ (h'⁻¹) ^ (j - j₀) := pow_nonneg hr_pos.le _; nlinarith
    refine hsum_le.trans ((div_le_div_of_nonneg_right hnum_le (sub_pos.mpr hr_lt).le).trans_eq ?_)
    field_simp [(zero_lt_one.trans hh').ne', (sub_pos.mpr hh').ne']
  linarith

private lemma eventually_neg_le_cumLogRatio_of_eventually_growthRatio_ge {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, -ε ≤ cumLogRatio b j := by
  have hlog_atTop := tendsto_log_atTop_of_eventually_growthRatio_ge hh' hevt
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hevt
  set C : ℝ := ∑ i ∈ Finset.range j₀, Real.log (b i)
  have hC_evt : ∀ᶠ j in Filter.atTop, -ε ≤ C / Real.log (b j) :=
    ((tendsto_order.mp (tendsto_const_nhds.div_atTop hlog_atTop)).1
      (-ε) (neg_lt_zero.mpr hε)).mono fun _ h ↦ h.le
  filter_upwards [hC_evt, Filter.eventually_ge_atTop j₀] with j hCj hj
  have htail_nn : 0 ≤ (∑ i ∈ Finset.Ico j₀ j, Real.log (b i)) / Real.log (b j) :=
    div_nonneg (Finset.sum_nonneg fun i hi ↦
      (Real.log_pos (hj₀ i (Finset.mem_Ico.mp hi).1).1).le) (Real.log_pos (hj₀ j hj).1).le
  rw [cumLogRatio_def, ← Finset.sum_range_add_sum_Ico _ hj, add_div]
  linarith

/-- Eventual upper boundedness of `cumLogRatio b` along `Filter.atTop`. -/
theorem isBoundedUnder_cumLogRatio {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (cumLogRatio b) :=
  ⟨1 / (h' - 1) + 1, eventually_cumLogRatio_le_of_eventually_growthRatio_ge hh' hevt zero_lt_one⟩

/-- Coboundedness of `cumLogRatio b` along `Filter.atTop` (guarding `Filter.limsup`). -/
theorem isCoboundedUnder_cumLogRatio {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (cumLogRatio b) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (eventually_neg_le_cumLogRatio_of_eventually_growthRatio_ge hh' hevt zero_lt_one)

/-- Nonnegativity of `Filter.limsup (cumLogRatio b) Filter.atTop` under an asymptotic lower bound
`h > 1` on `growthRatio b`. -/
theorem limsup_cumLogRatio_nonneg {h : ℝ} (hh : 1 < h)
    (hb : ∀ᶠ j in Filter.atTop, 1 < b j)
    (hgrow : ∀ h' < h, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio b j) :
    0 ≤ Filter.limsup (cumLogRatio b) Filter.atTop := by
  have hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ (1 + h) / 2 ≤ growthRatio b j :=
    hb.and (hgrow ((1 + h) / 2) (by linarith) (by linarith))
  have hbdd := isBoundedUnder_cumLogRatio (by linarith : 1 < (1 + h) / 2) hevt
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hneg : -ε ≤ Filter.limsup (cumLogRatio b) Filter.atTop :=
    Filter.le_limsup_of_le hbdd fun _ ha ↦
      let ⟨_, h1, h2⟩ := ((eventually_neg_le_cumLogRatio_of_eventually_growthRatio_ge
        (by linarith : 1 < (1 + h) / 2) hevt hε).and ha).exists
      h1.trans h2
  linarith

private lemma exists_lt_of_inv_sub_one_lt {h v : ℝ} (hh : 1 < h) (hv : 1 / (h - 1) < v) :
    ∃ h', 1 < h' ∧ h' < h ∧ 1 / (h' - 1) < v := by
  have hv_pos : 0 < v := (div_pos zero_lt_one (sub_pos.mpr hh)).trans hv
  have h1v_lt : 1 / v < h - 1 := by
    rw [div_lt_iff₀ hv_pos]; linarith [(div_lt_iff₀ (sub_pos.mpr hh)).mp hv]
  have h1v_pos : 0 < 1 / v := div_pos zero_lt_one hv_pos
  refine ⟨(1 + 1 / v + h) / 2, by linarith, by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith [(div_lt_iff₀ hv_pos).mp (by linarith : 1 / v < (1 + 1 / v + h) / 2 - 1)]

/-- Upper bound `Filter.limsup (cumLogRatio b) Filter.atTop ≤ 1 / (h - 1)` under an asymptotic
lower bound `h > 1` on `growthRatio b`. -/
theorem limsup_cumLogRatio_le_inv_sub_one {h : ℝ} (hh : 1 < h)
    (hb : ∀ᶠ j in Filter.atTop, 1 < b j)
    (hgrow : ∀ h' < h, 1 < h' → ∀ᶠ j in Filter.atTop, h' ≤ growthRatio b j) :
    Filter.limsup (cumLogRatio b) Filter.atTop ≤ 1 / (h - 1) := by
  by_contra hlt; push Not at hlt
  obtain ⟨h', hh'_gt, hh'_lt, hinv_lt⟩ := exists_lt_of_inv_sub_one_lt hh hlt
  have hevt := hb.and (hgrow h' hh'_lt hh'_gt)
  have hle : Filter.limsup (cumLogRatio b) Filter.atTop ≤ 1 / (h' - 1) :=
    le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
      (isCoboundedUnder_cumLogRatio hh'_gt hevt)
      (eventually_cumLogRatio_le_of_eventually_growthRatio_ge hh'_gt hevt hε)
  linarith

private lemma limsup_comp_add_right (u : ℕ → ℝ) (t : ℕ) :
    Filter.limsup (fun j ↦ u (j + t)) Filter.atTop = Filter.limsup u Filter.atTop := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext a; simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + t, fun j hj ↦ ?_⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun j hj ↦ hN (j + t) (by omega)⟩⟩
  have h := hN (j - t) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h

private lemma limsup_le_limsup_of_eventually_le_add {u v : ℕ → ℝ}
    (hcob_u : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hbdd_v : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (h : ∀ ε > 0, ∀ᶠ j in Filter.atTop, u j ≤ v j + ε) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices Filter.limsup u Filter.atTop - ε ≤ Filter.limsup v Filter.atTop by linarith
  refine Filter.le_limsup_of_le hbdd_v fun a ha ↦ ?_
  have hlim : Filter.limsup u Filter.atTop ≤ a + ε :=
    Filter.limsup_le_of_le hcob_u (by filter_upwards [h ε hε, ha] with j h1 h2; linarith)
  linarith

/-- Left-shifting `b` preserves `Filter.limsup (cumLogRatio b) Filter.atTop`. -/
theorem limsup_cumLogRatio_shift {h' : ℝ}
    (hh' : 1 < h') (hevt : ∀ᶠ j in Filter.atTop, 1 < b j ∧ h' ≤ growthRatio b j) (t : ℕ) :
    Filter.limsup (cumLogRatio (fun j ↦ b (j + t))) Filter.atTop =
      Filter.limsup (cumLogRatio b) Filter.atTop := by
  have hevt_shift : ∀ᶠ j in Filter.atTop,
      1 < b (j + t) ∧ h' ≤ growthRatio (fun i ↦ b (i + t)) j := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevt
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have h := hN (j + t) (by omega)
    exact ⟨h.1, by simpa only [growthRatio_def, Nat.add_right_comm] using h.2⟩
  set C : ℝ := ∑ i ∈ Finset.range t, Real.log (b i)
  have herr_zero : Filter.Tendsto (fun j ↦ C / Real.log (b (j + t))) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_log_atTop_of_eventually_growthRatio_ge hh' hevt).comp (tendsto_add_atTop_nat t))
  have hdecomp : ∀ j : ℕ, cumLogRatio b (j + t) =
      C / Real.log (b (j + t)) + cumLogRatio (fun i ↦ b (i + t)) j := fun j ↦ by
    rw [cumLogRatio_def, cumLogRatio_def, ← add_div, add_comm j t, Finset.sum_range_add]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm]
  rw [← limsup_comp_add_right (cumLogRatio b) t]
  have hbdd_bt : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun j ↦ cumLogRatio b (j + t)) := by
    obtain ⟨M, hM⟩ := isBoundedUnder_cumLogRatio hh' hevt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp hM)
    exact ⟨M, Filter.eventually_map.mpr
      (Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ hN (j + t) (by omega)⟩)⟩
  have hcob_bt : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun j ↦ cumLogRatio b (j + t)) := by
    obtain ⟨M, hM⟩ := isCoboundedUnder_cumLogRatio hh' hevt
    refine ⟨M, fun a ha ↦ hM a ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp ha)
    refine Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N + t, fun j hj ↦ ?_⟩)
    have h := hN (j - t) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
  refine le_antisymm
    (limsup_le_limsup_of_eventually_le_add (isCoboundedUnder_cumLogRatio hh' hevt_shift) hbdd_bt
      fun ε hε ↦ by
        filter_upwards [(tendsto_order.mp herr_zero).1 (-ε) (neg_lt_zero.mpr hε)] with j hj
        linarith [hdecomp j])
    (limsup_le_limsup_of_eventually_le_add hcob_bt (isBoundedUnder_cumLogRatio hh' hevt_shift)
      fun ε hε ↦ by
        filter_upwards [(tendsto_order.mp herr_zero).2 ε hε] with j hj
        linarith [hdecomp j])

private lemma log_le_pow_mul_log_of_growthRatio_le {k₂ : ℝ} {j₀ i j : ℕ}
    (hk₂ : 0 ≤ k₂) (hbound : ∀ m ≥ j₀, 1 < b m ∧ growthRatio b m ≤ k₂)
    (hi : j₀ ≤ i) (hij : i ≤ j) :
    Real.log (b j) ≤ k₂ ^ (j - i) * Real.log (b i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hid : j₀ ≤ i + d := hi.trans (Nat.le_add_right i d)
    have hstep : Real.log (b (i + d + 1)) ≤ k₂ * Real.log (b (i + d)) :=
      (div_le_iff₀ (Real.log_pos (hbound (i + d) hid).1)).mp (hbound (i + d) hid).2
    calc Real.log (b (i + d + 1)) ≤ k₂ * Real.log (b (i + d)) := hstep
      _ ≤ k₂ * (k₂ ^ d * Real.log (b i)) := mul_le_mul_of_nonneg_left ih hk₂
      _ = k₂ ^ (d + 1) * Real.log (b i) := by rw [pow_succ', mul_assoc]

/-- If `1 < k`, eventually `1 < b j`, and `growthRatio b j → k`, then
`cumLogRatio b j → 1 / (k - 1)`. -/
theorem tendsto_cumLogRatio_of_tendsto_growthRatio {k : ℝ}
    (hk : 1 < k) (hb : ∀ᶠ j in Filter.atTop, 1 < b j)
    (htend : Filter.Tendsto (growthRatio b) Filter.atTop (𝓝 k)) :
    Filter.Tendsto (cumLogRatio b) Filter.atTop (𝓝 (1 / (k - 1))) := by
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have hevt₁ : ∀ᶠ j in Filter.atTop, 1 < b j ∧ (1 + k) / 2 ≤ growthRatio b j :=
      hb.and (((tendsto_order.mp htend).1 ((1 + k) / 2) (by linarith)).mono fun _ h ↦ h.le)
    by_cases hu_neg : u < 0
    · filter_upwards [eventually_neg_le_cumLogRatio_of_eventually_growthRatio_ge
        (by linarith : 1 < (1 + k) / 2) hevt₁ (by linarith : 0 < -u / 2)] with j hj; linarith
    · push Not at hu_neg
      have hk₂_ex : ∃ k₂, k < k₂ ∧ u < 1 / (k₂ - 1) := by
        rcases eq_or_lt_of_le hu_neg with rfl | hu_gt
        · exact ⟨k + 1, by linarith, div_pos zero_lt_one (by linarith)⟩
        · have h1u : k - 1 < 1 / u := by
            rw [lt_div_iff₀ hu_gt]; linarith [(lt_div_iff₀ (sub_pos.mpr hk)).mp hu]
          refine ⟨(k + (1 + 1 / u)) / 2, by linarith, ?_⟩
          rw [lt_div_iff₀ (by linarith)]
          have := mul_lt_mul_of_pos_left (by linarith : (k + (1 + 1 / u)) / 2 - 1 < 1 / u) hu_gt
          rwa [mul_div_cancel₀ 1 hu_gt.ne'] at this
      obtain ⟨k₂, hk₂_gt, hu_lt⟩ := hk₂_ex
      have hk₂_one : 1 < k₂ := hk.trans hk₂_gt
      have hlog_atTop := tendsto_log_atTop_of_eventually_growthRatio_ge
        (by linarith : 1 < (1 + k) / 2) hevt₁
      obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
        (hb.and (((tendsto_order.mp htend).2 k₂ hk₂_gt).mono fun _ h ↦ h.le))
      set C : ℝ := ∑ i ∈ Finset.range j₀, Real.log (b i)
      have hr_lt : k₂⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk₂_one
      have hpow_zero : Filter.Tendsto (fun j ↦ (k₂⁻¹) ^ (j - j₀)) Filter.atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (inv_nonneg.mpr (zero_lt_one.trans hk₂_one).le) hr_lt).comp
          (Filter.tendsto_atTop.mpr fun n ↦
            Filter.eventually_atTop.mpr ⟨n + j₀, fun j hj ↦ by omega⟩)
      have hlim : Filter.Tendsto
          (fun j ↦ C / Real.log (b j) + (1 - (k₂⁻¹) ^ (j - j₀)) / (k₂ - 1))
          Filter.atTop (𝓝 (1 / (k₂ - 1))) := by
        simpa only [sub_zero, zero_add] using (tendsto_const_nhds.div_atTop hlog_atTop).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).div_const (k₂ - 1))
      filter_upwards [(tendsto_order.mp hlim).1 u hu_lt, Filter.eventually_ge_atTop j₀]
        with j hju hj
      have hlogj_pos : 0 < Real.log (b j) := Real.log_pos (hj₀ j hj).1
      have htail_ge : (1 - (k₂⁻¹) ^ (j - j₀)) / (k₂ - 1) ≤
          (∑ i ∈ Finset.Ico j₀ j, Real.log (b i)) / Real.log (b j) := by
        rw [Finset.sum_div]
        have hsum_ge : ∑ i ∈ Finset.Ico j₀ j, (k₂⁻¹) ^ (j - i) ≤
            ∑ i ∈ Finset.Ico j₀ j, Real.log (b i) / Real.log (b j) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' := Finset.mem_Ico.mp hi
            have hup := log_le_pow_mul_log_of_growthRatio_le (zero_lt_one.trans hk₂_one).le
              hj₀ hi'.1 hi'.2.le
            have hp_pos : 0 < k₂ ^ (j - i) := pow_pos (zero_lt_one.trans hk₂_one) _
            rw [inv_pow, le_div_iff₀ hlogj_pos]
            have h1 := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hp_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul] at h1
        rw [sum_Ico_inv_pow_eq k₂⁻¹ hr_lt.ne hj] at hsum_ge
        refine le_trans (le_of_eq ?_) hsum_ge
        field_simp [(zero_lt_one.trans hk₂_one).ne', (sub_pos.mpr hk₂_one).ne']
      rw [cumLogRatio_def, ← Finset.sum_range_add_sum_Ico _ hj, add_div]
      linarith
  · obtain ⟨k₁, hk₁_gt, hk₁_lt, hk₁_inv_lt⟩ := exists_lt_of_inv_sub_one_lt hk hv
    have hevt₁ := hb.and (((tendsto_order.mp htend).1 k₁ hk₁_lt).mono fun _ h ↦ h.le)
    filter_upwards [eventually_cumLogRatio_le_of_eventually_growthRatio_ge hk₁_gt hevt₁
      (by linarith : 0 < (v - 1 / (k₁ - 1)) / 2)] with j hj
    linarith

end GrowthRates

/-! ### Ahlfors Volume-Counting and Ball-Covering Bounds -/

section VolumeCounting

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {δ c₁ c₂ r₀ ρ r : ℝ} {P : Set X}

private lemma finset_card_le_of_isSeparatedBy_ahlfors [OpensMeasurableSpace X]
    {x : X} {F : Finset X} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hP : Metric.IsSeparatedBy ρ P) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr₀ : 3 / 2 * r < r₀)
    (hF : (F : Set X) ⊆ P ∩ Metric.ball x r) :
    (F.card : ℝ) ≤ (c₂ / c₁) * 3 ^ δ * (r / ρ) ^ δ := by
  have hr_pos : 0 < r := hρ.trans_le hρr
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ
  have h3r_pos : 0 < 3 / 2 * r := by linarith
  have hsub : ∀ p ∈ F, Metric.ball p (ρ / 2) ⊆ Metric.ball x (3 / 2 * r) := fun p hp y hy ↦
    Metric.mem_ball.mpr (by
      linarith [dist_triangle y p x, Metric.mem_ball.mp (hF hp).2, Metric.mem_ball.mp hy])
  have hdisj : (F : Set X).PairwiseDisjoint fun p ↦ Metric.ball p (ρ / 2) :=
    fun p₁ hp₁ p₂ hp₂ hne ↦
      hP.disjoint_ball (hF hp₁).1 (hF hp₂).1 hne (by linarith)
  have henn : (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * (ρ / 2) ^ δ) ≤
      ENNReal.ofReal (c₂ * (3 / 2 * r) ^ δ) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * (ρ / 2) ^ δ)
        = ∑ _p ∈ F, ENNReal.ofReal (c₁ * (ρ / 2) ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ F, μ (Metric.ball p (ρ / 2)) :=
          Finset.sum_le_sum fun p _ ↦ (hreg p (ρ / 2) hρ2_pos (by linarith)).1
      _ = μ (⋃ p ∈ F, Metric.ball p (ρ / 2)) :=
          (MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦
            Metric.isOpen_ball.measurableSet).symm
      _ ≤ μ (Metric.ball x (3 / 2 * r)) := MeasureTheory.measure_mono (Set.iUnion₂_subset hsub)
      _ ≤ ENNReal.ofReal (c₂ * (3 / 2 * r) ^ δ) := (hreg x (3 / 2 * r) h3r_pos hr₀).2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at henn
  have hreal : (F.card : ℝ) * (c₁ * (ρ / 2) ^ δ) ≤ c₂ * (3 / 2 * r) ^ δ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂.le (Real.rpow_nonneg h3r_pos.le δ))).mp henn
  refine ((le_div_iff₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hρ2_pos δ))).mpr hreal).trans_eq ?_
  have hquot : (3 / 2 * r) / (ρ / 2) = 3 * (r / ρ) := by field_simp [hρ.ne']
  rw [mul_div_mul_comm, ← Real.div_rpow h3r_pos.le hρ2_pos.le, hquot,
    Real.mul_rpow (by norm_num) (div_nonneg hr_pos.le hρ.le), mul_assoc]

/-- Finiteness of `P ∩ Metric.ball x r` for a `ρ`-separated set `P` in an open-ball
Ahlfors-regular space with `0 < ρ ≤ r` and `3 / 2 * r < r₀`. -/
theorem finite_inter_ball_of_isSeparatedBy_ahlfors [OpensMeasurableSpace X]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hP : Metric.IsSeparatedBy ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr₀ : 3 / 2 * r < r₀) :
    (P ∩ Metric.ball x r).Finite := by
  by_contra hinf
  have hInf : (P ∩ Metric.ball x r).Infinite := hinf
  set B : ℝ := (c₂ / c₁) * 3 ^ δ * (r / ρ) ^ δ
  obtain ⟨F, hF_sub, hF_card⟩ := hInf.exists_subset_card_eq (Nat.floor B + 1)
  have hle := finset_card_le_of_isSeparatedBy_ahlfors hc₁ hc₂ hreg hP hρ hρr hr₀ hF_sub
  rw [hF_card, Nat.cast_add, Nat.cast_one] at hle
  linarith [Nat.lt_floor_add_one B]

/-- Volume-counting upper bound on `(P ∩ Metric.ball x r).ncard` for a `ρ`-separated set `P` in an
open-ball Ahlfors-regular space with `0 < ρ ≤ r` and `3 / 2 * r < r₀`. -/
theorem ncard_inter_ball_le_of_isSeparatedBy_ahlfors [OpensMeasurableSpace X]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hP : Metric.IsSeparatedBy ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr₀ : 3 / 2 * r < r₀) :
    ((P ∩ Metric.ball x r).ncard : ℝ) ≤ (c₂ / c₁) * 3 ^ δ * (r / ρ) ^ δ := by
  have hfin := finite_inter_ball_of_isSeparatedBy_ahlfors hc₁ hc₂ hreg hP x hρ hρr hr₀
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finset_card_le_of_isSeparatedBy_ahlfors hc₁ hc₂ hreg hP hρ hρr hr₀ fun _ hp ↦
    (Set.Finite.mem_toFinset hfin).mp hp

private lemma le_ncard_inter_ball_of_cover_ahlfors {κ : ℝ} (x : X) (hδ : 0 ≤ δ) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hκ : 0 < κ) (hr₀ : r / 2 < r₀) (hκρ₀ : κ * ρ < r₀)
    (hfin : (P ∩ Metric.ball x r).Finite)
    (hsmall_ne : r ≤ 2 * κ * ρ → (P ∩ Metric.ball x r).Nonempty)
    (hlarge_cov : 2 * κ * ρ < r →
      Metric.ball x (r / 2) ⊆ ⋃ p ∈ P ∩ Metric.ball x r, Metric.ball p (κ * ρ)) :
    (c₁ / c₂) * (2 * κ) ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) := by
  have hr_pos : 0 < r := hρ.trans_le hρr
  have hκρ_pos : 0 < κ * ρ := mul_pos hκ hρ
  have h2κ_pos : 0 < 2 * κ := by linarith
  by_cases hsmall : r ≤ 2 * κ * ρ
  · have hcard_pos : (1 : ℝ) ≤ ((P ∩ Metric.ball x r).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hfin).mpr (hsmall_ne hsmall)
    have hc₁_le_c₂ : c₁ ≤ c₂ := le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc₂.le (Real.rpow_nonneg hκρ_pos.le δ))).mp
      ((hreg x (κ * ρ) hκρ_pos hκρ₀).1.trans (hreg x (κ * ρ) hκρ_pos hκρ₀).2))
      (Real.rpow_pos_of_pos hκρ_pos δ)
    have hpow_le : (r / ρ) ^ δ ≤ (2 * κ) ^ δ :=
      Real.rpow_le_rpow (div_nonneg hr_pos.le hρ.le) ((div_le_iff₀ hρ).mpr hsmall) hδ
    have hprod_le : (2 * κ) ^ (-δ) * (r / ρ) ^ δ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hpow_le
        (Real.rpow_pos_of_pos h2κ_pos (-δ)).le).trans_eq ?_
      rw [← Real.rpow_add h2κ_pos, neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc]
    exact (mul_le_mul ((div_le_one hc₂).mpr hc₁_le_c₂) hprod_le
      (mul_nonneg (Real.rpow_nonneg h2κ_pos.le _)
        (Real.rpow_nonneg (div_nonneg hr_pos.le hρ.le) _)) zero_le_one).trans (by linarith)
  · push Not at hsmall
    set F : Finset X := hfin.toFinset
    have hcov : Metric.ball x (r / 2) ⊆ ⋃ p ∈ F, Metric.ball p (κ * ρ) := fun y hy ↦
      let ⟨p, hp, hpy⟩ := Set.mem_iUnion₂.mp (hlarge_cov hsmall hy)
      Set.mem_iUnion₂.mpr ⟨p, (Set.Finite.mem_toFinset hfin).mpr hp, hpy⟩
    have henn : ENNReal.ofReal (c₁ * (r / 2) ^ δ) ≤
        (F.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (κ * ρ) ^ δ) := by
      calc ENNReal.ofReal (c₁ * (r / 2) ^ δ)
          ≤ μ (Metric.ball x (r / 2)) := (hreg x (r / 2) (half_pos hr_pos) hr₀).1
        _ ≤ μ (⋃ p ∈ F, Metric.ball p (κ * ρ)) := MeasureTheory.measure_mono hcov
        _ ≤ ∑ p ∈ F, μ (Metric.ball p (κ * ρ)) := MeasureTheory.measure_biUnion_finset_le F _
        _ ≤ ∑ _p ∈ F, ENNReal.ofReal (c₂ * (κ * ρ) ^ δ) :=
            Finset.sum_le_sum fun p _ ↦ (hreg p (κ * ρ) hκρ_pos hκρ₀).2
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (κ * ρ) ^ δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hup_pos : 0 < c₂ * (κ * ρ) ^ δ := mul_pos hc₂ (Real.rpow_pos_of_pos hκρ_pos δ)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)] at henn
    have hreal : c₁ * (r / 2) ^ δ ≤ (F.card : ℝ) * (c₂ * (κ * ρ) ^ δ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg F.card) hup_pos.le)).mp henn
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ hup_pos).mpr hreal)
    have hpow : (r / 2) ^ δ / (κ * ρ) ^ δ = (2 * κ) ^ (-δ) * (r / ρ) ^ δ := by
      rw [Real.div_rpow hr_pos.le zero_le_two, Real.mul_rpow hκ.le hρ.le,
        Real.div_rpow hr_pos.le hρ.le, Real.rpow_neg h2κ_pos.le, Real.mul_rpow zero_le_two hκ.le]
      field_simp [(Real.rpow_pos_of_pos zero_lt_two δ).ne', (Real.rpow_pos_of_pos hκ δ).ne',
        (Real.rpow_pos_of_pos hρ δ).ne']
    rw [mul_div_mul_comm, hpow, mul_assoc]

/-- Volume-counting lower bound on `(P ∩ Metric.ball x r).ncard` for a maximal `ρ`-separated set
`P` in an open-ball Ahlfors-regular space with `0 ≤ δ`, `0 < ρ ≤ r`, `r / 2 < r₀`, and `ρ < r₀`. -/
theorem le_ncard_inter_ball_of_isMaximalSeparatedSet_ahlfors (hδ : 0 ≤ δ) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hP : IsMaximalSeparatedSet ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr₀ : r / 2 < r₀) (hρ₀ : ρ < r₀) (hfin : (P ∩ Metric.ball x r).Finite) :
    (c₁ / c₂) * 2 ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) := by
  have h := le_ncard_inter_ball_of_cover_ahlfors (κ := 1) x hδ hc₂ hreg hρ hρr zero_lt_one hr₀
    (by simpa using hρ₀) hfin
    (fun _ ↦ let ⟨p, hpP, hpx⟩ := hP.2 x; ⟨p, hpP, Metric.mem_ball.mpr (hpx.trans_le hρr)⟩)
    (fun hlarge y hy ↦ let ⟨p, hpP, hpy⟩ := hP.2 y
      Set.mem_iUnion₂.mpr ⟨p,
        ⟨hpP, Metric.mem_ball.mpr (by linarith [dist_triangle p y x, Metric.mem_ball.mp hy])⟩,
        Metric.mem_ball.mpr (by rw [dist_comm, one_mul]; exact hpy)⟩)
  simpa only [mul_one] using h

/-- Volume-counting lower bound on `(P ∩ Metric.ball x r).ncard` for a weakly maximal
`ρ`-separated set `P` in an open-ball Ahlfors-regular space with `0 ≤ δ`, `0 < ρ < r`,
`r / 2 < r₀`, and `2 * ρ < r₀`. -/
theorem le_ncard_inter_ball_of_isWeakMaximalSeparatedSet_ahlfors (hδ : 0 ≤ δ) (hc₂ : 0 < c₂)
    (hreg : ∀ y s, 0 < s → s < r₀ →
      ENNReal.ofReal (c₁ * s ^ δ) ≤ μ (Metric.ball y s) ∧
        μ (Metric.ball y s) ≤ ENNReal.ofReal (c₂ * s ^ δ))
    (hP : IsWeakMaximalSeparatedSet ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ < r)
    (hr₀ : r / 2 < r₀) (h2ρ₀ : 2 * ρ < r₀) (hfin : (P ∩ Metric.ball x r).Finite) :
    (c₁ / c₂) * 4 ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) := by
  have h := le_ncard_inter_ball_of_cover_ahlfors (κ := 2) x hδ hc₂ hreg hρ hρr.le zero_lt_two hr₀
    h2ρ₀ hfin
    (fun _ ↦ let ⟨p, hpP, hpx⟩ := hP.2 x; ⟨p, hpP, Metric.mem_ball.mpr (hpx.trans_lt hρr)⟩)
    (fun hlarge y hy ↦ let ⟨p, hpP, hpy⟩ := hP.2 y
      Set.mem_iUnion₂.mpr ⟨p,
        ⟨hpP, Metric.mem_ball.mpr (by linarith [dist_triangle p y x, Metric.mem_ball.mp hy])⟩,
        Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩)
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using h

/-- Any open ball `Metric.ball x R` in an open-ball Ahlfors `(δ, C)`-regular space up to scale `r₀`
with `0 < ρ ≤ R` and `3 / 2 * R < r₀` can be covered by a finite collection of at most
`C ^ 2 * 3 ^ δ * (R / ρ) ^ δ` open balls of radius `ρ`. -/
theorem exists_finset_ball_cover_of_openBallAhlfors [OpensMeasurableSpace X]
    {C R : ℝ} (hμ : MeasureTheory.IsOpenBallAhlforsRegularWith μ δ C r₀) (x : X)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hR₀ : 3 / 2 * R < r₀) :
    ∃ M : Finset X, Metric.ball x R ⊆ ⋃ y ∈ M, Metric.ball y ρ ∧
      (M.card : ℝ) ≤ C ^ 2 * 3 ^ δ * (R / ρ) ^ δ := by
  obtain ⟨P, hP_sub, hP_sep, hcov_P, -⟩ :=
    Metric.exists_maximal_isSeparatedBy (C := Metric.ball x R) hρ
  have hreg : ∀ y s, 0 < s → s < r₀ → ENNReal.ofReal (C⁻¹ * s ^ δ) ≤ μ (Metric.ball y s) ∧
      μ (Metric.ball y s) ≤ ENNReal.ofReal (C * s ^ δ) :=
    fun y _ hs hs₀ ↦ ⟨hμ.le_measure_ball y hs hs₀, hμ.measure_ball_le y hs hs₀⟩
  have hfin := finite_inter_ball_of_isSeparatedBy_ahlfors hμ.C_inv_pos hμ.C_pos hreg hP_sep x
    hρ hρR hR₀
  have hcard := ncard_inter_ball_le_of_isSeparatedBy_ahlfors hμ.C_inv_pos hμ.C_pos hreg hP_sep x
    hρ hρR hR₀
  rw [Set.inter_eq_left.mpr hP_sub] at hfin hcard
  refine ⟨hfin.toFinset, fun z hz ↦ let ⟨y, hyP, hyz⟩ := Set.mem_iUnion₂.mp (hcov_P hz)
    Set.mem_iUnion₂.mpr ⟨y, (Set.Finite.mem_toFinset hfin).mpr hyP, hyz⟩, ?_⟩
  rw [← Set.ncard_eq_toFinset_card P hfin]
  exact hcard.trans_eq (by field_simp [hμ.C_pos.ne'])

end VolumeCounting

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The integers `ℤ ⊆ ℝ` form a maximal `1`-separated set on `ℝ`. -/
theorem isMaximalSeparatedSet_int_range_real :
    IsMaximalSeparatedSet (1 : ℝ) (Set.range (Int.cast : ℤ → ℝ)) := by
  refine ⟨Metric.isSeparatedBy_one_range_intCast, fun x ↦ ⟨((⌊x⌋ : ℤ) : ℝ), ⟨⌊x⌋, rfl⟩, ?_⟩⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  linarith [Int.lt_floor_add_one x]

/-- The singleton `{0} ⊆ ℝ` is not a weakly maximal `1`-separated set on `ℝ`. -/
theorem not_isWeakMaximalSeparatedSet_singleton_zero_real :
    ¬ IsWeakMaximalSeparatedSet (1 : ℝ) ({0} : Set ℝ) := by
  intro h
  obtain ⟨p, hp, hdist⟩ := h.2 (2 : ℝ)
  rw [Set.mem_singleton_iff] at hp; subst hp
  rw [Real.dist_eq] at hdist; norm_num at hdist

/-- Scaled integer lattices `(q + 1)⁻¹ ℤ` form an abstract rational system on `ℝ` with weight
`β q = q + 1`. -/
theorem isAbstractRationalSystem_nat_lattice_real :
    IsAbstractRationalSystem (fun q : ℕ ↦ (q : ℝ) + 1)
      (fun q : ℕ ↦ Set.range fun n : ℤ ↦ (n : ℝ) / ((q : ℝ) + 1)) := by
  refine ⟨fun q ↦ by positivity, fun q ↦ ⟨?_, ?_⟩⟩
  · have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have habs : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (by rw [h]))
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hq_pos, inv_eq_one_div]
    exact div_le_div_of_nonneg_right habs hq_pos.le
  · intro x
    have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    let n : ℤ := ⌊x * ((q : ℝ) + 1)⌋
    refine ⟨(n : ℝ) / ((q : ℝ) + 1), ⟨n, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, inv_eq_one_div,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hq_pos).mpr (Int.floor_le _))),
      sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hq_pos]
    linarith [Int.lt_floor_add_one (x * ((q : ℝ) + 1))]

/-- The constant singleton family `q ↦ {0}` on `ℝ` is not a weak abstract rational system for
weight `β q = q + 1`. -/
theorem not_isWeakAbstractRationalSystem_const_singleton_real :
    ¬ IsWeakAbstractRationalSystem (fun q : ℕ ↦ (q : ℝ) + 1) (fun _ : ℕ ↦ ({0} : Set ℝ)) := by
  intro h
  have h0 := h.2 0
  simp only [Nat.cast_zero, zero_add, inv_one] at h0
  exact not_isWeakMaximalSeparatedSet_singleton_zero_real h0

end Witnesses

/-! ### Open-Ball Ahlfors Regularity Corollaries for Separated Sets -/

section OpenBallAhlforsCounting

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : MeasureTheory.Measure X} {δ C r₀ : ℝ}

/-- Finiteness of `P ∩ Metric.ball x r` for a `ρ`-separated set `P` in an open-ball Ahlfors
`(δ, C)`-regular space up to scale `r₀` with `0 < ρ ≤ r` and `3 / 2 * r < r₀`. -/
theorem openBallAhlfors_finite_inter_ball_of_isSeparatedBy
    [OpensMeasurableSpace X] (hμ : MeasureTheory.IsOpenBallAhlforsRegularWith μ δ C r₀)
    {ρ r : ℝ} {P : Set X} (hP : Metric.IsSeparatedBy ρ P) (x : X)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr₀ : 3 / 2 * r < r₀) :
    (P ∩ Metric.ball x r).Finite :=
  finite_inter_ball_of_isSeparatedBy_ahlfors hμ.C_inv_pos hμ.C_pos
    (fun y _ hs hs₀ ↦ ⟨hμ.le_measure_ball y hs hs₀, hμ.measure_ball_le y hs hs₀⟩)
    hP x hρ hρr hr₀

/-- Volume-counting upper bound `((P ∩ Metric.ball x r).ncard : ℝ) ≤ C ^ 2 * 3 ^ δ * (r / ρ) ^ δ`
for a `ρ`-separated set `P` in an open-ball Ahlfors `(δ, C)`-regular space. -/
theorem openBallAhlfors_ncard_inter_ball_le
    [OpensMeasurableSpace X] (hμ : MeasureTheory.IsOpenBallAhlforsRegularWith μ δ C r₀)
    {ρ r : ℝ} {P : Set X} (hP : Metric.IsSeparatedBy ρ P) (x : X)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr₀ : 3 / 2 * r < r₀) :
    ((P ∩ Metric.ball x r).ncard : ℝ) ≤ C ^ 2 * 3 ^ δ * (r / ρ) ^ δ :=
  (ncard_inter_ball_le_of_isSeparatedBy_ahlfors hμ.C_inv_pos hμ.C_pos
    (fun y _ hs hs₀ ↦ ⟨hμ.le_measure_ball y hs hs₀, hμ.measure_ball_le y hs hs₀⟩)
    hP x hρ hρr hr₀).trans_eq (by field_simp [hμ.C_pos.ne'])

/-- Volume-counting lower bound `(C ^ 2)⁻¹ * 2 ^ (-δ) * (r / ρ) ^ δ ≤ (P ∩ Metric.ball x r).ncard`
for a maximal `ρ`-separated set `P` in an open-ball Ahlfors `(δ, C)`-regular space. -/
theorem openBallAhlfors_le_ncard_inter_ball_of_isMaximalSeparatedSet
    (hμ : MeasureTheory.IsOpenBallAhlforsRegularWith μ δ C r₀) {ρ r : ℝ} {P : Set X}
    (hP : IsMaximalSeparatedSet ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr₀ : r / 2 < r₀) (hρ₀ : ρ < r₀) (hfin : (P ∩ Metric.ball x r).Finite) :
    (C ^ 2)⁻¹ * 2 ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) :=
  le_trans (le_of_eq (by field_simp [hμ.C_pos.ne']))
    (le_ncard_inter_ball_of_isMaximalSeparatedSet_ahlfors hμ.nonneg_dim hμ.C_pos
      (fun y _ hs hs₀ ↦ ⟨hμ.le_measure_ball y hs hs₀, hμ.measure_ball_le y hs hs₀⟩)
      hP x hρ hρr hr₀ hρ₀ hfin)

/-- Volume-counting lower bound `(C ^ 2)⁻¹ * 4 ^ (-δ) * (r / ρ) ^ δ ≤ (P ∩ Metric.ball x r).ncard`
for a weakly maximal `ρ`-separated set `P` in an open-ball Ahlfors `(δ, C)`-regular space. -/
theorem openBallAhlfors_le_ncard_inter_ball_of_isWeakMaximalSeparatedSet
    (hμ : MeasureTheory.IsOpenBallAhlforsRegularWith μ δ C r₀) {ρ r : ℝ} {P : Set X}
    (hP : IsWeakMaximalSeparatedSet ρ P) (x : X) (hρ : 0 < ρ) (hρr : ρ < r)
    (hr₀ : r / 2 < r₀) (h2ρ₀ : 2 * ρ < r₀) (hfin : (P ∩ Metric.ball x r).Finite) :
    (C ^ 2)⁻¹ * 4 ^ (-δ) * (r / ρ) ^ δ ≤ ((P ∩ Metric.ball x r).ncard : ℝ) :=
  le_trans (le_of_eq (by field_simp [hμ.C_pos.ne']))
    (le_ncard_inter_ball_of_isWeakMaximalSeparatedSet_ahlfors hμ.nonneg_dim hμ.C_pos
      (fun y _ hs hs₀ ↦ ⟨hμ.le_measure_ball y hs hs₀, hμ.measure_ball_le y hs hs₀⟩)
      hP x hρ hρr hr₀ h2ρ₀ hfin)

end OpenBallAhlforsCounting

end Papers.arxiv_2309_13338
