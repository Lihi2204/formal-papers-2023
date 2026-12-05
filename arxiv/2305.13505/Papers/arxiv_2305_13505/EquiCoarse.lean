module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent P. Baudier, Christian Rosendal,
   "Abstract embeddability ranks", arXiv:2305.13505, https://arxiv.org/abs/2305.13505, DOI:
   https://doi.org/10.1016/j.exmath.2024.125563. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.TowerNumber
public import Papers.arxiv_2305_13505.FunctionalModuli

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extracting Equi-Coarse Embeddings via Cardinal Invariants

Formalizes Section 1 and Section 3 ("A remark on extracting equi-coarse embeddings") of
Baudier–Rosendal, *Abstract embeddability ranks* (`arXiv:2305.13505`,
`main.tex` lines 225–230 and 662–790): equi-coarse families of
metric embeddings and their characterization via `coarseModuli`, Booth's diagonalization principle
and the cardinal-invariant chain $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le
\mathfrak{c}$, monotone-sequence sandwiching under $\mathfrak{b} > \aleph_1$, extraction of
uncountable equi-coarse subfamilies under $\mathfrak{b} > \aleph_1$ and under $\mathrm{MA} +
\neg\mathrm{CH}$, and concrete non-vacuity witnesses on $\mathbb{Z}$ and $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2305_13505.IsEquiCoarseEmbeddingFamily`,
  `Papers.arxiv_2305_13505.isEquiCoarseEmbeddingFamily_def`,
  `Papers.arxiv_2305_13505.isEquiCoarseEmbeddingFamily_iff`,
  `Papers.arxiv_2305_13505.IsEquiCoarseEmbeddingFamily.mono`,
  `Papers.arxiv_2305_13505.isEquiCoarseEmbeddingFamily_iff_exists_coarseModuli`.
- `Papers.arxiv_2305_13505.exists_pseudoIntersection_omega_one_of_ma_not_ch`,
  `Papers.arxiv_2305_13505.cardinal_invariants_chain`.
- `Papers.arxiv_2305_13505.exists_uncountable_monotone_sandwiched_of_aleph_one_lt_boundingNumber`.
- `Papers.arxiv_2305_13505.exists_uncountable_equiCoarse_of_aleph_one_lt_boundingNumber`.
- `Papers.arxiv_2305_13505.exists_uncountable_equiCoarse_omega_one_of_ma_not_ch`.
- `Papers.arxiv_2305_13505.isEquiCoarseEmbeddingFamily_const_int_real`,
  `Papers.arxiv_2305_13505.not_isEquiCoarseEmbeddingFamily_const_int_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2305.13505`):
  - Section 1, `\label{prop:equi-coarse}` (`lines 227–229`):
    `Papers.arxiv_2305_13505.exists_uncountable_equiCoarse_omega_one_of_ma_not_ch`.
  - Section 3, `\label{lem:tower}` (`lines 666–668`):
    `Papers.arxiv_2305_13505.exists_pseudoIntersection_omega_one_of_ma_not_ch`.
  - Section 3, cardinal-invariant inequalities (`lines 691–695`):
    `Papers.arxiv_2305_13505.cardinal_invariants_chain`.
  - Section 3, `\label{prop:expansion}` (`lines 701–766`):
    `exists_uncountable_monotone_sandwiched_of_aleph_one_lt_boundingNumber`.
  - Section 3, $\mathfrak{b} > \aleph_1$ equi-coarse extraction (`lines 772–788`):
    `Papers.arxiv_2305_13505.exists_uncountable_equiCoarse_of_aleph_one_lt_boundingNumber`.

## Formalization Notes

None for the theorem statements. In the proof of the $\mathfrak{b} > \aleph_1$ equi-coarse
extraction (`lines 780–782`), $d_Y(f(x_1), f_i(x_2))$ is a typographical slip for
$d_Y(f_i(x_1), f_i(x_2))$, and when $X_i$ is bounded the upper integer sequence
$f_i(n) = \lfloor \omega_i(n) + 1 \rfloor$ may remain bounded instead of diverging to $\infty$;
setting $f_i(n) = \lfloor \omega_i(n) + 1 \rfloor + n$ guarantees divergence to $\infty$ while
preserving monotonicity and $\omega_i(n) \le f_i(n)$.
-/

@[expose] public section

open Cardinal Filter Metric Set
open scoped Cardinal ENNReal

namespace Papers.arxiv_2305_13505

universe u

/-! ### Equi-Coarse Embedding Families -/

section EquiCoarseDef

/-- A subfamily `{X i | i ∈ J}` of pseudometric spaces **equi-coarsely embeds** into `Y` if there
exist shared non-decreasing non-negative moduli `κ, ω : ℝ → ℝ` on `[0, ∞)` with `κ(t) → ∞` as
`t → ∞` such that every `X i` (`i ∈ J`) admits a map `f : X i → Y` bounded between `κ ∘ dist`
and `ω ∘ dist`. -/
def IsEquiCoarseEmbeddingFamily {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y] (J : Set I) : Prop :=
  ∃ (κ ω : ℝ → ℝ), MonotoneOn κ (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ κ t) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧
    Filter.Tendsto κ Filter.atTop Filter.atTop ∧
    ∀ i ∈ J, ∃ f : X i → Y, ∀ x₁ x₂ : X i,
      κ (dist x₁ x₂) ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ ω (dist x₁ x₂)

/-- Definitional equality unfolding `IsEquiCoarseEmbeddingFamily`. -/
theorem isEquiCoarseEmbeddingFamily_def {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y] (J : Set I) :
    IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J =
      (∃ (κ ω : ℝ → ℝ), MonotoneOn κ (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ κ t) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧
        Filter.Tendsto κ Filter.atTop Filter.atTop ∧
        ∀ i ∈ J, ∃ f : X i → Y, ∀ x₁ x₂ : X i,
          κ (dist x₁ x₂) ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ ω (dist x₁ x₂)) :=
  rfl

/-- Characterization of `IsEquiCoarseEmbeddingFamily`. -/
theorem isEquiCoarseEmbeddingFamily_iff {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y] {J : Set I} :
    IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J ↔
      ∃ (κ ω : ℝ → ℝ), MonotoneOn κ (Set.Ici 0) ∧ MonotoneOn ω (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ κ t) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧
        Filter.Tendsto κ Filter.atTop Filter.atTop ∧
        ∀ i ∈ J, ∃ f : X i → Y, ∀ x₁ x₂ : X i,
          κ (dist x₁ x₂) ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ ω (dist x₁ x₂) :=
  Iff.rfl

/-- Passing to a subset of indices preserves `IsEquiCoarseEmbeddingFamily`. -/
theorem IsEquiCoarseEmbeddingFamily.mono {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y] {J₁ J₂ : Set I}
    (hJ : IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J₂) (hsub : J₁ ⊆ J₂) :
    IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J₁ := by
  rcases hJ with ⟨κ, ω, hκ_mono, hω_mono, hκ_nn, hω_nn, hκ_top, hmem⟩
  exact ⟨κ, ω, hκ_mono, hω_mono, hκ_nn, hω_nn, hκ_top, fun i hi ↦ hmem i (hsub hi)⟩

/-- Equivalence between `IsEquiCoarseEmbeddingFamily` and uniform modulus control by a single
pair `(κ, ω) ∈ coarseModuli` in `Modulus × Modulus`. -/
theorem isEquiCoarseEmbeddingFamily_iff_exists_coarseModuli {I : Type*} {X : I → Type*}
    [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y] {J : Set I} :
    IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J ↔
      ∃ κ ω : Modulus, (κ, ω) ∈ coarseModuli ∧ ∀ i ∈ J, ∃ f : X i → Y,
        (∀ r : Scale, κ.1 r ≤ (compressionModulus f).1 r) ∧
        (∀ r : Scale, (expansionModulus f).1 r ≤ ω.1 r) := by
  constructor
  · rintro ⟨κ₀, ω₀, hκ_mono, hω_mono, _, _, hκ_top, hmem⟩
    let κ : Modulus := ⟨fun r ↦ ENNReal.ofReal (κ₀ (r : ℝ)), fun r s hrs ↦
      ENNReal.ofReal_le_ofReal (hκ_mono r.pos.le s.pos.le (Scale.le_iff_coe.mp hrs))⟩
    let ω : Modulus := ⟨fun r ↦ ENNReal.ofReal (ω₀ (r : ℝ)), fun r s hrs ↦
      ENNReal.ofReal_le_ofReal (hω_mono r.pos.le s.pos.le (Scale.le_iff_coe.mp hrs))⟩
    refine ⟨κ, ω, (mem_coarseModuli_iff.mpr ⟨fun _ ↦ ENNReal.ofReal_lt_top, ?_⟩), ?_⟩
    · rw [ENNReal.tendsto_nhds_top_iff_nat]
      intro M
      obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hκ_top ((M : ℝ) + 1)
      obtain ⟨N, hN⟩ := exists_nat_gt T
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hge := hT ((n : ℝ) + 1) (hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
      have hlt : (M : ℝ≥0∞) < ENNReal.ofReal (κ₀ ((n : ℝ) + 1)) := by
        rw [← ENNReal.ofReal_natCast M, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
      simpa [κ, Scale.coe_ofNat, Nat.cast_add, Nat.cast_one] using hlt
    · intro i hi
      obtain ⟨f, hf⟩ := hmem i hi
      refine ⟨f, fun r ↦ ?_, fun r ↦ ?_⟩
      · rw [le_compressionModulus_iff]
        intro x₁ x₂ hx
        exact ENNReal.ofReal_le_ofReal ((hκ_mono r.pos.le dist_nonneg hx).trans (hf x₁ x₂).1)
      · rw [expansionModulus_le_iff]
        intro x₁ x₂ hx
        exact ENNReal.ofReal_le_ofReal ((hf x₁ x₂).2.trans (hω_mono dist_nonneg r.pos.le hx))
  · rintro ⟨κ, ω, hmod, hmem⟩
    rcases mem_coarseModuli_iff.mp hmod with ⟨hω_top, hκ_top⟩
    let κ₀ : ℝ → ℝ := fun t ↦ if ht : 1 ≤ t then
      (min (κ.1 (Scale.floor t (by linarith))) (ENNReal.ofReal t)).toReal else 0
    let ω₀ : ℝ → ℝ := fun t ↦ (ω.1 (Scale.ceil (max t 1) (by positivity))).toReal
    refine ⟨κ₀, ω₀, fun t₁ _ t₂ _ ht ↦ ?_, fun t₁ _ t₂ _ ht ↦ ?_,
      fun t _ ↦ ?_, fun _ _ ↦ ENNReal.toReal_nonneg, ?_, fun i hi ↦ ?_⟩
    · dsimp only [κ₀]
      split_ifs with h1 h2 h2
      · exact ENNReal.toReal_mono (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
          (min_le_min (κ.mono (Scale.floor_mono (by linarith) (by linarith) ht))
            (ENNReal.ofReal_le_ofReal ht))
      · exact absurd (h1.trans ht) h2
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · dsimp only [ω₀]
      exact ENNReal.toReal_mono (hω_top _).ne
        (ω.mono (Scale.ceil_mono (by positivity) (by positivity) (max_le_max_right 1 ht)))
    · dsimp only [κ₀]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · rw [tendsto_atTop_atTop]
      intro M
      let K : ℕ := ⌈max M 0⌉₊
      rw [ENNReal.tendsto_nhds_top_iff_nat] at hκ_top
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hκ_top K)
      refine ⟨max ((N : ℝ) + 1) (K : ℝ), fun t ht ↦ ?_⟩
      have h1 : 1 ≤ t := (by linarith [Nat.cast_nonneg (α := ℝ) N] : (1 : ℝ) ≤ N + 1).trans
        ((le_max_left _ _).trans ht)
      have hfl : Scale.ofNat (N + 1) (Nat.succ_pos N) ≤ Scale.floor t (by linarith) := by
        rw [Scale.le_floor_iff (by linarith), Scale.coe_ofNat]
        push_cast
        exact (le_max_left _ _).trans ht
      have hK_le : (K : ℝ≥0∞) ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_natCast K]
        exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans ht)
      have htoReal : (K : ℝ) ≤ κ₀ t := by
        dsimp only [κ₀]
        split_ifs
        simpa using ENNReal.toReal_mono
          (min_le_right _ _ |>.trans_lt ENNReal.ofReal_lt_top).ne
          (le_min ((hN N le_rfl).le.trans (κ.mono hfl)) hK_le)
      exact ((le_max_left M 0).trans (Nat.le_ceil _)).trans htoReal
    · obtain ⟨f, hfκ, hfω⟩ := hmem i hi
      refine ⟨f, fun x₁ x₂ ↦ ⟨?_, ?_⟩⟩
      · dsimp only [κ₀]
        split_ifs with hd
        · have hle : min (κ.1 (Scale.floor (dist x₁ x₂) (by linarith)))
              (ENNReal.ofReal (dist x₁ x₂)) ≤ ENNReal.ofReal (dist (f x₁) (f x₂)) :=
            (min_le_left _ _).trans ((hfκ _).trans
              (compressionModulus_le_of_le_dist f (Scale.floor_le (by linarith))))
          simpa [ENNReal.toReal_ofReal (dist_nonneg (x := f x₁) (y := f x₂))] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        · exact dist_nonneg
      · dsimp only [ω₀]
        have hle : ENNReal.ofReal (dist (f x₁) (f x₂)) ≤
            ω.1 (Scale.ceil (max (dist x₁ x₂) 1) (by positivity)) :=
          (dist_le_expansionModulus_of_dist_le f
            ((le_max_left (dist x₁ x₂) 1).trans (Scale.le_ceil (by positivity)))).trans (hfω _)
        simpa [ENNReal.toReal_ofReal (dist_nonneg (x := f x₁) (y := f x₂))] using
          ENNReal.toReal_mono (hω_top _).ne hle

end EquiCoarseDef

/-! ### Diagonalization, Cardinal Invariants, and Monotone Sandwiching -/

section CardinalInvariants

private lemma exists_orderIso_omegaOne_zero_to :
    Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ≃o
      Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := by
  have heq : Ordinal.lift.{u, 0} (Ordinal.type (α := (Ordinal.omega 1 : Ordinal.{0}).ToType)
      (· < ·)) = Ordinal.lift.{u, u}
      (Ordinal.type (α := (Ordinal.omega 1 : Ordinal.{u}).ToType) (· < ·)) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, Ordinal.lift_id,
      Ordinal.lift_omega, Ordinal.lift_one]
  obtain ⟨r⟩ := (Ordinal.lift_type_eq.{0, u, u}).mp heq
  exact ⟨Ordinal.ToType.mk.trans ((OrderIso.ofRelIsoLT r).trans Ordinal.ToType.mk.symm)⟩

/-- Under $\mathrm{MA} + \neg\mathrm{CH}$, every $\omega_1$-indexed $\subseteq^*$-decreasing
sequence of infinite subsets of $\mathbb{N}$ admits an infinite pseudo-intersection. -/
theorem exists_pseudoIntersection_omega_one_of_ma_not_ch
    (hma : MartinsAxiomFull.{0}) (hnc : ¬ ContinuumHypothesis)
    (A : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set ℕ) (hinf : ∀ i, (A i).Infinite)
    (hdec : ∀ i j, i < j → Set.AlmostContained (A j) (A i)) :
    ∃ D : Set ℕ, Set.IsPseudoIntersection D (Set.range A) := by
  obtain ⟨e⟩ := exists_orderIso_omegaOne_zero_to.{u}
  obtain ⟨D, hD_inf, hD_sub⟩ := Cardinal.exists_pseudoIntersection_omega_one_of_martinsAxiom hma hnc
    (A ∘ e) (fun i ↦ hinf (e i)) (fun i j hij ↦ hdec (e i) (e j) (e.strictMono hij))
  refine ⟨D, hD_inf, ?_⟩
  rintro S ⟨i, rfl⟩
  have hmem : A i ∈ Set.range (A ∘ e) := ⟨e.symm i, by simp⟩
  exact hD_sub (A i) hmem

/-- The ZFC cardinal-invariant inequality chain $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le
\mathfrak{c}$. -/
theorem cardinal_invariants_chain :
    ℵ₁ ≤ Cardinal.towerNumber ∧ Cardinal.towerNumber ≤ Cardinal.boundingNumber ∧
      Cardinal.boundingNumber ≤ 𝔠 :=
  ⟨Cardinal.aleph_one_le_towerNumber, Cardinal.towerNumber_le_boundingNumber,
    Cardinal.boundingNumber_le_continuum⟩

/-- Under $\mathfrak{b} > \aleph_1$, any uncountable pair of families of monotone divergent
sequences $\mathbb{N} \to \mathbb{N}$ admits an uncountable subfamily uniformly sandwiched between
two monotone divergent sequences. -/
theorem exists_uncountable_monotone_sandwiched_of_aleph_one_lt_boundingNumber
    (hb : ℵ₁ < Cardinal.boundingNumber) {I : Type u} (hI : ¬ Countable I) (g f : I → ℕ → ℕ)
    (hg_mono : ∀ i, Monotone (g i)) (hf_mono : ∀ i, Monotone (f i))
    (hg_top : ∀ i, Filter.Tendsto (g i) Filter.atTop Filter.atTop)
    (hf_top : ∀ i, Filter.Tendsto (f i) Filter.atTop Filter.atTop) :
    ∃ (G F : ℕ → ℕ) (J : Set I), Monotone G ∧ Monotone F ∧
      Filter.Tendsto G Filter.atTop Filter.atTop ∧
      Filter.Tendsto F Filter.atTop Filter.atTop ∧
      ¬ J.Countable ∧ ∀ i ∈ J, (∀ n, G n ≤ g i n) ∧ (∀ n, f i n ≤ F n) :=
  Cardinal.exists_uncountable_monotone_sandwiched hb hI g f hg_mono hf_mono hg_top hf_top

end CardinalInvariants

/-! ### Extracting Equi-Coarse Subfamilies -/

section EquiCoarseExtraction

private lemma exists_coarseModulus_real_bounds {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) (hf : IsCoarseEmbeddingMap f) :
    ∃ κ ω : ℝ → ℝ, Monotone κ ∧ Monotone ω ∧ (∀ t, 0 ≤ κ t) ∧ (∀ t, 0 ≤ ω t) ∧
      Filter.Tendsto κ Filter.atTop Filter.atTop ∧
      ∀ x₁ x₂ : X, κ (dist x₁ x₂) ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ ω (dist x₁ x₂) := by
  obtain ⟨ρ₁, ρ₂, hρ₁_mono, hρ₂_mono, hρ₁_top, hbd⟩ :=
    CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mp
      (isCoarseEmbeddingMap_iff_coarseSpace.mp hf)
  refine ⟨fun t ↦ max 0 (ρ₁ t), fun t ↦ max 0 (ρ₂ t),
    fun _ _ h ↦ max_le_max le_rfl (hρ₁_mono h),
    fun _ _ h ↦ max_le_max le_rfl (hρ₂_mono h),
    fun _ ↦ le_max_left _ _, fun _ ↦ le_max_left _ _, ?_, fun x₁ x₂ ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_atTop_mono (fun t ↦ le_max_right 0 (ρ₁ t)) hρ₁_top
  · exact max_le dist_nonneg (hbd x₁ x₂).1
  · exact (hbd x₁ x₂).2.trans (le_max_right 0 (ρ₂ _))

/-- Assuming $\mathfrak{b} > \aleph_1$, any uncountable family of pseudometric spaces `(X i)` each
coarsely embedding into `Y` admits an uncountable subfamily `(X i)_{i ∈ J}` that embeds
equi-coarsely into `Y`. -/
theorem exists_uncountable_equiCoarse_of_aleph_one_lt_boundingNumber
    (hb : ℵ₁ < Cardinal.boundingNumber) {Y : Type*} [PseudoMetricSpace Y]
    {I : Type u} (hI : ¬ Countable I) (X : I → Type*) [∀ i, PseudoMetricSpace (X i)]
    (hX : ∀ i : I, ∃ f : X i → Y, IsCoarseEmbeddingMap f) :
    ∃ J : Set I, ¬ J.Countable ∧ IsEquiCoarseEmbeddingFamily (X := X) (Y := Y) J := by
  classical
  choose f hf_emb using hX
  choose κᵢ ωᵢ hκᵢ_mono hωᵢ_mono hκᵢ_nn hωᵢ_nn hκᵢ_top hbd using
    fun i ↦ exists_coarseModulus_real_bounds (f i) (hf_emb i)
  let g : I → ℕ → ℕ := fun i n ↦ ⌊κᵢ i n + 1⌋₊
  let h : I → ℕ → ℕ := fun i n ↦ ⌊ωᵢ i n + 1⌋₊ + n
  have hg_mono : ∀ i, Monotone (g i) := fun i n₁ n₂ hn ↦
    Nat.floor_mono (add_le_add (hκᵢ_mono i (Nat.cast_le.mpr hn)) le_rfl)
  have hh_mono : ∀ i, Monotone (h i) := fun i n₁ n₂ hn ↦
    add_le_add (Nat.floor_mono (add_le_add (hωᵢ_mono i (Nat.cast_le.mpr hn)) le_rfl)) hn
  have hg_top : ∀ i, Filter.Tendsto (g i) Filter.atTop Filter.atTop := fun i ↦ by
    refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp (hκᵢ_top i) (M : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine ⟨N, fun n hn ↦ Nat.le_floor ?_⟩
    exact (hT n (hN.trans (Nat.cast_le.mpr hn))).trans (by linarith)
  have hh_top : ∀ i, Filter.Tendsto (h i) Filter.atTop Filter.atTop := fun i ↦
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n _) tendsto_id
  have hg_pos : ∀ i n, 1 ≤ g i n := fun i n ↦
    (Nat.one_le_floor_iff _).mpr (by linarith [hκᵢ_nn i n])
  obtain ⟨G, F, J, hG_mono, hF_mono, hG_top, _, hG_pos, _, hJ_unc, hJ_bd⟩ :=
    Cardinal.exists_uncountable_monotone_sandwiched_pos hb hI g h
      hg_mono hh_mono hg_top hh_top hg_pos
  let κ : ℝ → ℝ := fun t ↦ if t < 1 then 0 else (G ⌊t⌋₊ : ℝ) - 1
  let ω : ℝ → ℝ := fun t ↦ if t < 1 then (F 1 : ℝ) else (F ⌈t⌉₊ : ℝ)
  refine ⟨J, hJ_unc, κ, ω, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · intro t₁ _ t₂ _ ht
    dsimp only [κ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hG1 : (1 : ℝ) ≤ G ⌊t₂⌋₊ := by exact_mod_cast hG_pos ⌊t₂⌋₊
      linarith
    · linarith
    · exact sub_le_sub_right (Nat.cast_le.mpr (hG_mono (Nat.floor_mono ht))) 1
  · intro t₁ _ t₂ _ ht
    dsimp only [ω]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hceil : 1 ≤ ⌈t₂⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
      exact Nat.cast_le.mpr (hF_mono hceil)
    · linarith
    · exact Nat.cast_le.mpr (hF_mono (Nat.ceil_mono ht))
  · intro t _
    dsimp only [κ]
    split_ifs
    · exact le_rfl
    · have hG1 : (1 : ℝ) ≤ G ⌊t⌋₊ := by exact_mod_cast hG_pos ⌊t⌋₊
      linarith
  · intro t _
    dsimp only [ω]
    split_ifs <;> exact Nat.cast_nonneg _
  · refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    let K : ℕ := ⌈max M 0⌉₊ + 1
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hG_top K
    refine ⟨max 1 (N : ℝ), fun t ht ↦ ?_⟩
    have ht1 : ¬ t < 1 := not_lt.mpr ((le_max_left 1 _).trans ht)
    have hN_fl : N ≤ ⌊t⌋₊ := Nat.le_floor ((le_max_right 1 _).trans ht)
    have hK_le : (K : ℝ) ≤ G ⌊t⌋₊ := Nat.cast_le.mpr (hN ⌊t⌋₊ hN_fl)
    dsimp only [κ]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt ht1]
    have hM_le : M + 1 ≤ (K : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_one]
      linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
    linarith
  · refine ⟨f i, fun x₁ x₂ ↦ ⟨?_, ?_⟩⟩
    · dsimp only [κ]
      split_ifs with hd
      · exact dist_nonneg
      · have hG_le : (G ⌊dist x₁ x₂⌋₊ : ℝ) ≤ g i ⌊dist x₁ x₂⌋₊ :=
          Nat.cast_le.mpr ((hJ_bd i hi).1 ⌊dist x₁ x₂⌋₊)
        have hfl_le : (g i ⌊dist x₁ x₂⌋₊ : ℝ) ≤ κᵢ i (⌊dist x₁ x₂⌋₊ : ℕ) + 1 :=
          Nat.floor_le (by linarith [hκᵢ_nn i (⌊dist x₁ x₂⌋₊ : ℕ)])
        have hκ_mono_d : κᵢ i (⌊dist x₁ x₂⌋₊ : ℕ) ≤ κᵢ i (dist x₁ x₂) :=
          hκᵢ_mono i (Nat.floor_le dist_nonneg)
        linarith [(hbd i x₁ x₂).1]
    · dsimp only [ω]
      split_ifs with hd
      · have hω1 : ωᵢ i (dist x₁ x₂) ≤ ωᵢ i 1 := hωᵢ_mono i hd.le
        have hlt : ωᵢ i 1 + 1 < (⌊ωᵢ i 1 + 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hh1 : (⌊ωᵢ i 1 + 1⌋₊ : ℝ) ≤ (h i 1 : ℝ) := by
          simp only [h, Nat.cast_add, Nat.cast_one]
          linarith
        have hF1 : (h i 1 : ℝ) ≤ F 1 := Nat.cast_le.mpr ((hJ_bd i hi).2 1)
        linarith [(hbd i x₁ x₂).2]
      · have hle_ceil : dist x₁ x₂ ≤ (⌈dist x₁ x₂⌉₊ : ℕ) := Nat.le_ceil _
        have hωc : ωᵢ i (dist x₁ x₂) ≤ ωᵢ i (⌈dist x₁ x₂⌉₊ : ℕ) := hωᵢ_mono i hle_ceil
        have hlt : ωᵢ i (⌈dist x₁ x₂⌉₊ : ℕ) + 1 < (⌊ωᵢ i (⌈dist x₁ x₂⌉₊ : ℕ) + 1⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hhc : (⌊ωᵢ i (⌈dist x₁ x₂⌉₊ : ℕ) + 1⌋₊ : ℝ) ≤ (h i ⌈dist x₁ x₂⌉₊ : ℝ) := by
          simp only [h, Nat.cast_add]
          linarith [Nat.cast_nonneg (α := ℝ) ⌈dist x₁ x₂⌉₊]
        have hFc : (h i ⌈dist x₁ x₂⌉₊ : ℝ) ≤ F ⌈dist x₁ x₂⌉₊ :=
          Nat.cast_le.mpr ((hJ_bd i hi).2 ⌈dist x₁ x₂⌉₊)
        linarith [(hbd i x₁ x₂).2]

private lemma not_countable_Iio_omega_one :
    ¬ Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := by
  intro hcnt
  have hcnt_toType : Countable (Ordinal.omega 1 : Ordinal.{u}).ToType :=
    Ordinal.ToType.mk.symm.injective.countable
  have hle : #((Ordinal.omega 1 : Ordinal.{u}).ToType) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt_toType
  rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle

/-- Under $\mathrm{MA} + \neg\mathrm{CH}$, any $\omega_1$-indexed family `(X α)` of pseudometric
spaces each coarsely embedding into `M` admits an uncountable subfamily `(X α)_{α ∈ C}` that
embeds equi-coarsely into `M`. -/
theorem exists_uncountable_equiCoarse_omega_one_of_ma_not_ch
    (hma : MartinsAxiomFull.{0}) (hnc : ¬ ContinuumHypothesis)
    (X : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Type*) [∀ α, PseudoMetricSpace (X α)]
    {M : Type*} [PseudoMetricSpace M]
    (hX : ∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∃ f : X α → M, IsCoarseEmbeddingMap f) :
    ∃ C : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})), ¬ C.Countable ∧
      IsEquiCoarseEmbeddingFamily (X := X) (Y := M) C :=
  exists_uncountable_equiCoarse_of_aleph_one_lt_boundingNumber
    (Cardinal.aleph_one_lt_boundingNumber_of_martinsAxiomFull_not_ch hma hnc)
    not_countable_Iio_omega_one X hX

end EquiCoarseExtraction

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: the constant $\omega_1$-family of copies of $\mathbb{Z}$ embeds
equi-coarsely into $\mathbb{R}$ on `Set.univ`. -/
theorem isEquiCoarseEmbeddingFamily_const_int_real :
    IsEquiCoarseEmbeddingFamily (I := Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (X := fun _ ↦ ℤ)
      (Y := ℝ) Set.univ := by
  refine ⟨id, id, fun _ _ _ _ h ↦ h, fun _ _ _ _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
    tendsto_id, fun _ _ ↦ ⟨Int.cast, fun x₁ x₂ ↦ ?_⟩⟩
  simp only [id_eq, Int.dist_eq, Real.dist_eq]
  exact ⟨le_rfl, le_rfl⟩

/-- Negative witness: the constant $\omega_1$-family of copies of $\mathbb{Z}$ does not embed
equi-coarsely into the bounded interval `Set.Icc (0 : ℝ) 1` on `Set.univ`. -/
theorem not_isEquiCoarseEmbeddingFamily_const_int_Icc :
    ¬ IsEquiCoarseEmbeddingFamily (I := Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (X := fun _ ↦ ℤ)
      (Y := Set.Icc (0 : ℝ) 1) Set.univ := by
  rintro ⟨κ, _, _, _, _, _, hκ_top, hmem⟩
  obtain ⟨f, hf⟩ := hmem ⟨0, Ordinal.omega_pos 1⟩ (Set.mem_univ _)
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp hκ_top (2 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge T
  have hdist_int : dist (0 : ℤ) (N : ℤ) = (N : ℝ) := by
    simp [Int.dist_eq]
  have hκ_ge : 2 ≤ κ (dist (0 : ℤ) (N : ℤ)) := by
    rw [hdist_int]
    exact hT N hN
  have hbd : dist (f 0) (f (N : ℤ)) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have h0 := (f 0).2
    have hN' := (f (N : ℤ)).2
    constructor <;> linarith [h0.1, h0.2, hN'.1, hN'.2]
  linarith [(hf 0 (N : ℤ)).1]

end Witnesses

end Papers.arxiv_2305_13505

end
