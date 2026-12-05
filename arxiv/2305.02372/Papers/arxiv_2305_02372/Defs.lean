module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gomez, Haily Martinez, Mrinal K.
   Roychowdhury, Alexis Salazar, Daniel J. Vallez, "Quantization for a set of discrete
   distributions on the set of natural numbers", arXiv:2305.02372,
   https://arxiv.org/abs/2305.02372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Quantization.Basic
public import PaperLib.Probability.Quantization.VoronoiCVT
public import PaperLib.Probability.Quantization.DiscreteNat
public import Mathlib.Data.Finset.Sort

/-!
# Core Definitions and Dyadic-Tail Classification (`arXiv:2305.02372`)

Defines the family of discrete probability distributions on the positive natural numbers
obtained by permuting `(1/2, 1/2^2, ..., 1/2^(k-1))` on `{1, ..., k - 1}` with dyadic tail
`p j = 2⁻¹ ^ j` for `j ≥ k` (`\label{defi1}`), states Conjecture 1.5 (`\label{conj1}`),
re-exports the Centroidal Voronoi Tessellation property (`\label{prop10}`), and establishes the
general dyadic-tail optimal `n`-means classification used in Theorem 1.3 (`\label{main}`),
Section 4, and Proposition 5.1 (`\label{prop51}`).

## Main declarations

- `Papers.arxiv_2305_02372.prop_voronoi_cvt`: Centroidal Voronoi Tessellation properties of
  optimal sets of `n`-means (`\label{prop10}`).
- `Papers.arxiv_2305_02372.IsDyadicPrefixPermPMF`: Predicate characterizing probability mass
  functions supported on `{1, 2, ...}` whose initial `k - 1` weights permute
  `{2⁻¹, ..., 2⁻¹ ^ (k - 1)}` and whose tail weights equal `2⁻¹ ^ j` for `j ≥ k` (`\label{defi1}`).
- `Papers.arxiv_2305_02372.dyadicPermPMF`: Explicit probability mass function associated to a
  permutation `σ` of `Fin (k - 1)`.
- `Papers.arxiv_2305_02372.DyadicPrefixPermConjecture`: Conjecture 1.5 asserting that every
  optimal set of `n`-means (`n ≥ k + 2`) contains `{1, ..., n - 3}` (`\label{conj1}`).
- `Papers.arxiv_2305_02372.tail_dyadic_optimal_classification`: Complete classification of
  optimal sets of `n`-means and exact quantization error `(4 / 3) * 2⁻¹ ^ (n - 1)` whenever
  `n ≥ k + 2`, `p j = 2⁻¹ ^ j` for `j ≥ k`, and the first `n - 3` optimal quantizers are
  `1, ..., n - 3`.

## Source correspondence

- `main.tex`, `\label{prop10}` (lines 257–267), `\label{defi1}`
  (lines 282–286), `\label{conj1}` (lines 301–303), and proof engine for `\label{main}`
  (lines 331–365).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### 1. Centroidal Voronoi Tessellation property (`\label{prop10}`) -/

/-- Centroidal Voronoi Tessellation (CVT) properties of an optimal set of `n`-means `α` in
Euclidean space `E` for a probability measure `P` with finite second moment whose support has at
least `n` points (`\label{prop10}`). -/
theorem prop_voronoi_cvt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {n : ℕ} {α : Finset E} (hopt : IsOptimalNMeans n P α)
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (hsupp : (n : ENat) ≤ P.support.encard) :
    α.card = n ∧
      (⋃ b ∈ α, voronoiRegion α b) = Set.univ ∧
      (∀ a ∈ α,
        0 < P (voronoiRegion α a) ∧
          P (frontier (voronoiRegion α a)) = 0 ∧
          a = ⨍ x in voronoiRegion α a, x ∂P ∧
          ∀ b ∈ α, a ≠ b → P (voronoiRegion α a ∩ voronoiRegion α b) = 0) ∧
      distortionError P α =
        ∑ b ∈ α, ∫ x in voronoiRegion α b, ‖x - b‖ ^ 2 ∂P :=
  hopt.centroidalVoronoi_properties hP hsupp

/-! ### 2. Dyadic prefix-permutation probability distributions (`\label{defi1}`) -/

/-- A probability mass function `p : ℕ → ℝ` supported on `{1, 2, ...}` (`p 0 = 0`) arises from a
dyadic prefix permutation of order `k ≥ 2` (`\label{defi1}`) when `(p 1, ..., p (k - 1))` is a
permutation of `(2⁻¹, 2⁻¹ ^ 2, ..., 2⁻¹ ^ (k - 1))` and `p j = 2⁻¹ ^ j` for all `j ≥ k`. -/
@[expose] def IsDyadicPrefixPermPMF (k : ℕ) (p : ℕ → ℝ) : Prop :=
  2 ≤ k ∧
    p 0 = 0 ∧
    (∃ σ : Equiv.Perm (Fin (k - 1)),
      ∀ i : Fin (k - 1), p (i.1 + 1) = (2 : ℝ)⁻¹ ^ ((σ i).1 + 1)) ∧
    (∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j)

/-- Definitional unfolding of `IsDyadicPrefixPermPMF`. -/
theorem isDyadicPrefixPermPMF_def (k : ℕ) (p : ℕ → ℝ) :
    IsDyadicPrefixPermPMF k p =
      (2 ≤ k ∧
        p 0 = 0 ∧
        (∃ σ : Equiv.Perm (Fin (k - 1)),
          ∀ i : Fin (k - 1), p (i.1 + 1) = (2 : ℝ)⁻¹ ^ ((σ i).1 + 1)) ∧
        (∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j)) := rfl

/-- Simplification lemma for `IsDyadicPrefixPermPMF`. -/
@[simp, grind =]
theorem isDyadicPrefixPermPMF_iff {k : ℕ} {p : ℕ → ℝ} :
    IsDyadicPrefixPermPMF k p ↔
      2 ≤ k ∧
        p 0 = 0 ∧
        (∃ σ : Equiv.Perm (Fin (k - 1)),
          ∀ i : Fin (k - 1), p (i.1 + 1) = (2 : ℝ)⁻¹ ^ ((σ i).1 + 1)) ∧
        (∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) := Iff.rfl

/-- Explicit probability mass function on `ℕ` constructed from a permutation `σ` of
`Fin (k - 1)` on `{1, ..., k - 1}` and `2⁻¹ ^ j` on `{k, k + 1, ...}`. -/
@[expose] noncomputable def dyadicPermPMF (k : ℕ) (σ : Equiv.Perm (Fin (k - 1))) (j : ℕ) : ℝ :=
  if hj0 : j = 0 then 0
  else if hjk : j < k then (2 : ℝ)⁻¹ ^ ((σ ⟨j - 1, by omega⟩).1 + 1)
  else (2 : ℝ)⁻¹ ^ j

/-- Definitional unfolding of `dyadicPermPMF`. -/
theorem dyadicPermPMF_def (k : ℕ) (σ : Equiv.Perm (Fin (k - 1))) (j : ℕ) :
    dyadicPermPMF k σ j =
      if hj0 : j = 0 then 0
      else if hjk : j < k then (2 : ℝ)⁻¹ ^ ((σ ⟨j - 1, by omega⟩).1 + 1)
      else (2 : ℝ)⁻¹ ^ j := rfl

/-- `dyadicPermPMF` vanishes at `0`. -/
@[simp]
theorem dyadicPermPMF_zero (k : ℕ) (σ : Equiv.Perm (Fin (k - 1))) :
    dyadicPermPMF k σ 0 = 0 := by
  simp [dyadicPermPMF_def]

/-- Evaluation of `dyadicPermPMF` on the prefix `{1, ..., k - 1}`. -/
theorem dyadicPermPMF_lt {k : ℕ} (σ : Equiv.Perm (Fin (k - 1))) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j < k) :
    dyadicPermPMF k σ j = (2 : ℝ)⁻¹ ^ ((σ ⟨j - 1, by omega⟩).1 + 1) := by
  rw [dyadicPermPMF_def, dite_eq_right (by omega), dite_eq_left hjk]

/-- Evaluation of `dyadicPermPMF` on the dyadic tail `{k, k + 1, ...}`. -/
theorem dyadicPermPMF_ge {k : ℕ} (hk : 2 ≤ k) (σ : Equiv.Perm (Fin (k - 1))) {j : ℕ} (hjk : k ≤ j) :
    dyadicPermPMF k σ j = (2 : ℝ)⁻¹ ^ j := by
  rw [dyadicPermPMF_def, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Every `dyadicPermPMF k σ` with `2 ≤ k` satisfies `IsDyadicPrefixPermPMF k`. -/
theorem isDyadicPrefixPermPMF_dyadicPermPMF {k : ℕ} (hk : 2 ≤ k)
    (σ : Equiv.Perm (Fin (k - 1))) :
    IsDyadicPrefixPermPMF k (dyadicPermPMF k σ) := by
  refine ⟨hk, dyadicPermPMF_zero k σ, ⟨σ, fun i ↦ ?_⟩, fun j hj ↦ dyadicPermPMF_ge hk σ hj⟩
  rw [dyadicPermPMF_lt σ (by omega) (by omega)]
  simp

/-- Every `IsDyadicPrefixPermPMF k p` is equal to `dyadicPermPMF k σ` for some permutation `σ`. -/
theorem IsDyadicPrefixPermPMF.exists_eq_dyadicPermPMF {k : ℕ} {p : ℕ → ℝ}
    (hp : IsDyadicPrefixPermPMF k p) :
    ∃ σ : Equiv.Perm (Fin (k - 1)), p = dyadicPermPMF k σ := by
  obtain ⟨hk, hp0, ⟨σ, hσ⟩, htail⟩ := hp
  refine ⟨σ, funext fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact hp0.trans (dyadicPermPMF_zero k σ).symm
  · by_cases hjk : j < k
    · have heq := hσ ⟨j - 1, by omega⟩
      have hidx : (⟨j - 1, by omega⟩ : Fin (k - 1)).1 + 1 = j := by simp; omega
      rw [hidx] at heq
      exact heq.trans (dyadicPermPMF_lt σ hj1 hjk).symm
    · exact (htail j (by omega)).trans (dyadicPermPMF_ge hk σ (by omega)).symm

theorem IsDyadicPrefixPermPMF.two_le {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) :
    2 ≤ k := hp.1

theorem IsDyadicPrefixPermPMF.zero_eq {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) :
    p 0 = 0 := hp.2.1

theorem IsDyadicPrefixPermPMF.tail_eq {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p)
    {j : ℕ} (hj : k ≤ j) : p j = (2 : ℝ)⁻¹ ^ j := hp.2.2.2 j hj

/-- Every `IsDyadicPrefixPermPMF k p` is a positive natural-number probability mass function. -/
theorem IsDyadicPrefixPermPMF.isPosNatPMF {k : ℕ} {p : ℕ → ℝ} (hp : IsDyadicPrefixPermPMF k p) :
    IsPosNatPMF p := by
  obtain ⟨hk, hp0, ⟨σ, hσ⟩, htail⟩ := hp
  refine ⟨hp0, fun j hj1 ↦ ?_, ?_⟩
  · by_cases hjk : j < k
    · have heq := hσ ⟨j - 1, by omega⟩
      have hidx : (⟨j - 1, by omega⟩ : Fin (k - 1)).1 + 1 = j := by simp; omega
      rw [hidx] at heq
      rw [heq]
      positivity
    · rw [htail j (by omega)]
      positivity
  · have htail_sum : HasSum (fun m : ℕ ↦ p (m + k)) ((2 : ℝ)⁻¹ ^ (k - 1)) := by
      have hgeom := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ k)
      have hval : (2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹)⁻¹ = (2 : ℝ)⁻¹ ^ (k - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega, show m + 2 = m + 1 + 1 by omega, pow_succ]
        norm_num
        ring
      rw [hval] at hgeom
      refine hgeom.congr_fun fun m ↦ ?_
      rw [htail (m + k) (by omega), add_comm, pow_add]
    have hpref_sum : ∑ j ∈ Finset.range k, p j = 1 - (2 : ℝ)⁻¹ ^ (k - 1) := by
      have hsplit : ∑ j ∈ Finset.range k, p j =
          p 0 + ∑ i : Fin (k - 1), p (i.1 + 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega, Finset.sum_range_succ',
          ← Fin.sum_univ_eq_sum_range]
        ring
      rw [hsplit, hp0, zero_add]
      simp_rw [hσ]
      rw [Equiv.sum_comp σ (fun i : Fin (k - 1) ↦ (2 : ℝ)⁻¹ ^ (i.1 + 1)),
        Fin.sum_univ_eq_sum_range (f := fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ (r + 1))]
      have hgeom_fin : ∀ N : ℕ,
          ∑ r ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (r + 1) = 1 - (2 : ℝ)⁻¹ ^ N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      exact hgeom_fin (k - 1)
    rw [show (1 : ℝ) = (2 : ℝ)⁻¹ ^ (k - 1) + ∑ j ∈ Finset.range k, p j by linarith [hpref_sum],
      ← hasSum_nat_add_iff k]
    exact htail_sum

/-- Finite second moment for `IsDyadicPrefixPermPMF`. -/
theorem IsDyadicPrefixPermPMF.summable_mul_sq {k : ℕ} {p : ℕ → ℝ}
    (hp : IsDyadicPrefixPermPMF k p) :
    Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2 :=
  summable_mul_sq_of_eventually_dyadic hp.2.2.2

/-- `natPosMeasure p` is a probability measure for `IsDyadicPrefixPermPMF`. -/
theorem IsDyadicPrefixPermPMF.isProbabilityMeasure {k : ℕ} {p : ℕ → ℝ}
    (hp : IsDyadicPrefixPermPMF k p) :
    IsProbabilityMeasure (natPosMeasure p) :=
  isProbabilityMeasure_natPosMeasure hp.isPosNatPMF

/-- The support of `natPosMeasure p` is `{1, 2, ...}` for `IsDyadicPrefixPermPMF`. -/
theorem IsDyadicPrefixPermPMF.support_eq {k : ℕ} {p : ℕ → ℝ}
    (hp : IsDyadicPrefixPermPMF k p) :
    (natPosMeasure p).support = (Nat.cast : ℕ → ℝ) '' {j : ℕ | 1 ≤ j} :=
  support_natPosMeasure hp.isPosNatPMF

/-! ### 3. Conjecture 1.5 (`\label{conj1}`) -/

/-- Conjecture 1.5 (`\label{conj1}`): for every `k ≥ 2`, every dyadic prefix-permutation
distribution `p` of order `k`, every `n ≥ k + 2`, every optimal set of `n`-means `α` of
`natPosMeasure p`, and every strictly increasing enumeration `a : Fin n → ℝ` of `α`, the first
`n - 3` optimal quantizers satisfy `a i = i + 1` (`1, 2, ..., n - 3`). -/
@[expose] def DyadicPrefixPermConjecture : Prop :=
  ∀ (k : ℕ) (p : ℕ → ℝ), IsDyadicPrefixPermPMF k p →
    ∀ (n : ℕ), k + 2 ≤ n →
      ∀ (α : Finset ℝ), IsOptimalNMeans n (natPosMeasure p) α →
        ∀ (a : Fin n → ℝ), StrictMono a → Finset.univ.image a = α →
          ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)

/-- Definitional unfolding of `DyadicPrefixPermConjecture`. -/
theorem dyadicPrefixPermConjecture_def :
    DyadicPrefixPermConjecture =
      (∀ (k : ℕ) (p : ℕ → ℝ), IsDyadicPrefixPermPMF k p →
        ∀ (n : ℕ), k + 2 ≤ n →
          ∀ (α : Finset ℝ), IsOptimalNMeans n (natPosMeasure p) α →
            ∀ (a : Fin n → ℝ), StrictMono a → Finset.univ.image a = α →
              ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)) := rfl

/-- Simplification lemma for `DyadicPrefixPermConjecture`. -/
@[simp, grind =]
theorem dyadicPrefixPermConjecture_iff :
    DyadicPrefixPermConjecture ↔
      ∀ (k : ℕ) (p : ℕ → ℝ), IsDyadicPrefixPermPMF k p →
        ∀ (n : ℕ), k + 2 ≤ n →
          ∀ (α : Finset ℝ), IsOptimalNMeans n (natPosMeasure p) α →
            ∀ (a : Fin n → ℝ), StrictMono a → Finset.univ.image a = α →
              ∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ) := Iff.rfl

/-! ### 4. Ordered cutpoint bridge and dyadic-tail candidate cutpoints -/

/-- Every optimal set of `n`-means `α` for `natPosMeasure p` admits a strictly increasing
enumeration `a : Fin n → ℝ` with `Finset.univ.image a = α`. -/
theorem exists_strictMono_enum_of_isOptimalNMeans {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure p) α) :
    ∃ a : Fin n → ℝ, StrictMono a ∧ Finset.univ.image a = α := by
  have := isProbabilityMeasure_natPosMeasure hp
  have hcard : α.card = n := hopt.card_eq_of_infinite_support
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (infinite_support_natPosMeasure hp)
  let e : Fin n ≃o α := α.orderIsoOfFin hcard
  refine ⟨fun i ↦ (e i).1, fun _ _ hij ↦ e.strictMono hij, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
    fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Sufficient cutpoint criterion for optimality: if `1 = c₀ < c₁ < ... < c_{n-1}` has strict or
weak midpoint separation and `quantizationError n (natPosMeasure p) = natCutpointError p n c`,
then the cutpoint means form an optimal set of `n`-means. -/
theorem isOptimalNMeans_natCutpointMeans {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c)
    (hsep : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      ((c ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans p n c i + natCutpointMeans p n c ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans p n c i + natCutpointMeans p n c ⟨i.1 + 1, hi⟩) / 2 ≤
        (c ⟨i.1 + 1, hi⟩ : ℝ))
    (hq : quantizationError n (natPosMeasure p) = natCutpointError p n c) :
    IsOptimalNMeans n (natPosMeasure p) (Finset.univ.image (natCutpointMeans p n c)) := by
  rw [isOptimalNMeans_iff_distortionError_eq_quantizationError]
  refine ⟨⟨natCutpointMeans p n c ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    (Finset.card_image_le).trans (by simp), ?_⟩
  rw [distortionError_natCutpointMeans_eq hp hsq hn hc0 hc hsep, hq]

/-- If the first `m` optimal quantizers are `a i = i + 1` (`0 ≤ i < m`), then the first `m + 1`
optimal cutpoints satisfy `c i = i + 1` (`0 ≤ i ≤ m`). -/
theorem cutpoints_prefix_singleton_of_means {p : ℕ → ℝ} (hp : IsPosNatPMF p) {n : ℕ}
    (hn : 1 ≤ n) {a : Fin n → ℝ} {c : Fin n → ℕ} (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c)
    (hmeans : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      a i = natIntervalAv p (c i) (c ⟨i.1 + 1, hi⟩ - 1))
    {m : ℕ} (hpref : ∀ i : Fin n, i.1 < m → a i = (i.1 + 1 : ℝ)) :
    ∀ i : Fin n, i.1 ≤ m → c i = i.1 + 1 := by
  intro i hi
  rcases i with ⟨iv, ih⟩
  induction iv with
  | zero =>
      rw [show (⟨0, ih⟩ : Fin n) = ⟨0, hn⟩ from rfl, hc0]
  | succ r ih_r =>
      simp only at hi
      have hr_lt_m : r < m := by omega
      have hr_lt_n : r < n := by omega
      have hcr : c ⟨r, hr_lt_n⟩ = r + 1 := ih_r hr_lt_n (by simp only; omega)
      have hstrict : c ⟨r, hr_lt_n⟩ < c ⟨r + 1, ih⟩ :=
        hc (Fin.lt_def.2 (show (⟨r, hr_lt_n⟩ : Fin n).1 < (⟨r + 1, ih⟩ : Fin n).1 by simp))
      have ha_r : a ⟨r, hr_lt_n⟩ = (r + 1 : ℝ) := by
        simpa using hpref ⟨r, hr_lt_n⟩ hr_lt_m
      have hm_r : a ⟨r, hr_lt_n⟩ = natIntervalAv p (c ⟨r, hr_lt_n⟩) (c ⟨r + 1, ih⟩ - 1) :=
        hmeans ⟨r, hr_lt_n⟩ ih
      rw [hcr] at hm_r hstrict
      simp only
      by_cases heq : r + 1 = c ⟨r + 1, ih⟩ - 1
      · omega
      · exfalso
        have hlt_sub : r + 1 < c ⟨r + 1, ih⟩ - 1 := by omega
        have hoo := (natIntervalAv_mem_Ioo hp (by omega : 1 ≤ r + 1) hlt_sub).1
        push_cast at hoo
        linarith

/-- First candidate cutpoint sequence `cA` for the dyadic tail (`n ≥ 3`): singletons
`{1}, ..., {n - 2}`, pair `{n - 1, n}`, and tail `[n + 1, ∞)`. -/
@[expose] def dyadicTailCutpointsA (n : ℕ) (i : Fin n) : ℕ :=
  if i.1 ≤ n - 2 then i.1 + 1 else n + 1

/-- Definitional unfolding of `dyadicTailCutpointsA`. -/
theorem dyadicTailCutpointsA_def (n : ℕ) (i : Fin n) :
    dyadicTailCutpointsA n i = if i.1 ≤ n - 2 then i.1 + 1 else n + 1 := rfl

/-- Evaluation of `dyadicTailCutpointsA` on the singleton prefix `i ≤ n - 2`. -/
theorem dyadicTailCutpointsA_le {n : ℕ} {i : Fin n} (hi : i.1 ≤ n - 2) :
    dyadicTailCutpointsA n i = i.1 + 1 := by
  rw [dyadicTailCutpointsA_def, ite_eq_left hi]

/-- Evaluation of `dyadicTailCutpointsA` at the tail cutpoint `i > n - 2`. -/
theorem dyadicTailCutpointsA_gt {n : ℕ} {i : Fin n} (hi : n - 2 < i.1) :
    dyadicTailCutpointsA n i = n + 1 := by
  rw [dyadicTailCutpointsA_def, ite_eq_right (by omega)]

/-- Second candidate cutpoint sequence `cB` for the dyadic tail (`n ≥ 3`): singletons
`{1}, ..., {n - 3}`, pair `{n - 2, n - 1}`, pair `{n, n + 1}`, and tail `[n + 2, ∞)`. -/
@[expose] def dyadicTailCutpointsB (n : ℕ) (i : Fin n) : ℕ :=
  if i.1 ≤ n - 3 then i.1 + 1
  else if i.1 = n - 2 then n
  else n + 2

/-- Definitional unfolding of `dyadicTailCutpointsB`. -/
theorem dyadicTailCutpointsB_def (n : ℕ) (i : Fin n) :
    dyadicTailCutpointsB n i =
      if i.1 ≤ n - 3 then i.1 + 1
      else if i.1 = n - 2 then n
      else n + 2 := rfl

/-- Evaluation of `dyadicTailCutpointsB` on the singleton prefix `i ≤ n - 3`. -/
theorem dyadicTailCutpointsB_le {n : ℕ} {i : Fin n} (hi : i.1 ≤ n - 3) :
    dyadicTailCutpointsB n i = i.1 + 1 := by
  rw [dyadicTailCutpointsB_def, ite_eq_left hi]

/-- Evaluation of `dyadicTailCutpointsB` at the penultimate cutpoint `i = n - 2` (for `n ≥ 3`). -/
theorem dyadicTailCutpointsB_mid {n : ℕ} (hn : 3 ≤ n) {i : Fin n} (hi : i.1 = n - 2) :
    dyadicTailCutpointsB n i = n := by
  rw [dyadicTailCutpointsB_def, ite_eq_right (by omega), ite_eq_left hi]

/-- Evaluation of `dyadicTailCutpointsB` at the tail cutpoint `i > n - 2`. -/
theorem dyadicTailCutpointsB_gt {n : ℕ} {i : Fin n} (hi1 : n - 3 < i.1) (hi2 : i.1 ≠ n - 2) :
    dyadicTailCutpointsB n i = n + 2 := by
  rw [dyadicTailCutpointsB_def, ite_eq_right (by omega), ite_eq_right hi2]

end Papers.arxiv_2305_02372
